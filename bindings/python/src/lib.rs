use std::panic::{catch_unwind, AssertUnwindSafe};

use lean_pq::{leanpcs, sphincs, vrf, xmss, Message};
use pyo3::buffer::PyUntypedBuffer;
use pyo3::create_exception;
use pyo3::exceptions::{PyException, PyValueError};
use pyo3::prelude::*;
use pyo3::pybacked::PyBackedBytes;
use pyo3::types::{PyBytes, PyInt, PyType};
use pyo3::wrap_pyfunction;

create_exception!(py_lean_pq, LeanPqError, PyException);

fn api_error(error: lean_pq::Error) -> PyErr {
    match error {
        lean_pq::Error::InvalidLength { .. }
        | lean_pq::Error::InvalidLeanpcsWords { .. }
        | lean_pq::Error::InvalidXmssCache
        | lean_pq::Error::InvalidVrfCache => PyValueError::new_err(error.to_string()),
        _ => LeanPqError::new_err(error.to_string()),
    }
}

/// Runs `work` without the GIL, and reports a Rust panic as a `LeanPqError`, as the other bindings
/// report one, not as pyo3's `PanicException`, a `BaseException` that `except Exception` misses.
fn native<T: Send>(py: Python<'_>, work: impl FnOnce() -> T + Send) -> PyResult<T> {
    py.detach(|| catch_unwind(AssertUnwindSafe(work)))
        .map_err(|panic| {
            let reason = panic
                .downcast_ref::<String>()
                .map(String::as_str)
                .or_else(|| panic.downcast_ref::<&str>().copied())
                .unwrap_or("");
            LeanPqError::new_err(format!("lean-pq panicked: {reason}"))
        })
}

fn fixed<const N: usize>(bytes: &[u8], name: &str) -> PyResult<[u8; N]> {
    bytes.try_into().map_err(|_| {
        PyValueError::new_err(format!(
            "{name} must be exactly {N} bytes, got {}",
            bytes.len()
        ))
    })
}

fn message(bytes: &[u8]) -> PyResult<Message> {
    fixed(bytes, "message")
}

fn xmss_public_key(bytes: &[u8]) -> PyResult<xmss::PublicKey> {
    xmss::PublicKey::from_bytes(bytes).map_err(api_error)
}

fn xmss_signature(bytes: &[u8]) -> PyResult<xmss::Signature> {
    xmss::Signature::from_bytes(bytes).map_err(api_error)
}

fn sphincs_public_key(bytes: &[u8]) -> PyResult<sphincs::PublicKey> {
    sphincs::PublicKey::from_bytes(bytes).map_err(api_error)
}

fn sphincs_signature(bytes: &[u8]) -> PyResult<sphincs::Signature> {
    sphincs::Signature::from_bytes(bytes).map_err(api_error)
}

type SignedMessage = (PyBackedBytes, PyBackedBytes, PyBackedBytes);
type Claim = (PyBackedBytes, PyBackedBytes);

#[pyclass(name = "XmssSecretKey", frozen, module = "py_lean_pq")]
struct PyXmssSecretKey {
    inner: xmss::SecretKey,
}

#[pymethods]
impl PyXmssSecretKey {
    #[classmethod]
    fn generate(_cls: &Bound<'_, PyType>, py: Python<'_>) -> PyResult<Self> {
        Ok(Self {
            inner: native(py, xmss::SecretKey::generate)?,
        })
    }

    #[classmethod]
    fn from_seed(_cls: &Bound<'_, PyType>, py: Python<'_>, seed: &[u8]) -> PyResult<Self> {
        let seed = fixed(seed, "seed")?;
        Ok(Self {
            inner: native(py, move || xmss::SecretKey::from_seed(seed))?,
        })
    }

    #[classmethod]
    fn from_seed_pruned(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        b: u32,
    ) -> PyResult<Self> {
        let seed = fixed(seed, "seed")?;
        Ok(Self {
            inner: native(py, move || xmss::SecretKey::pruned(seed, b))?.map_err(api_error)?,
        })
    }

    #[classmethod]
    fn from_bytes(_cls: &Bound<'_, PyType>, py: Python<'_>, data: &[u8]) -> PyResult<Self> {
        Ok(Self {
            inner: native(py, || xmss::SecretKey::from_bytes(data))?.map_err(api_error)?,
        })
    }

    #[classmethod]
    fn from_cache_bytes(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        public_key: &[u8],
        cache: &[u8],
    ) -> PyResult<Self> {
        let seed = fixed(seed, "seed")?;
        let public_key = xmss_public_key(public_key)?;
        Ok(Self {
            inner: native(py, move || {
                xmss::SecretKey::from_cache_bytes(seed, &public_key, cache)
            })?
            .map_err(api_error)?,
        })
    }

    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.to_bytes())
    }

    fn cache_to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.cache_to_bytes())
    }

    #[getter]
    fn public_key<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.public_key().to_bytes())
    }

    /// The first and the last leaf index the key signs at: `0` and `2^b - 1`.
    #[getter]
    fn leaf_indices(&self) -> (xmss::LeafIndex, xmss::LeafIndex) {
        self.inner.leaf_indices().into_inner()
    }

    fn sign<'py>(
        &self,
        py: Python<'py>,
        message: &[u8],
        leaf_index: xmss::LeafIndex,
    ) -> PyResult<Bound<'py, PyBytes>> {
        let message = self::message(message)?;
        let signature = native(py, || self.inner.sign(&message, leaf_index))?.map_err(api_error)?;
        Ok(PyBytes::new(py, &signature.to_bytes()))
    }
}

#[pyclass(name = "SphincsSecretKey", frozen, module = "py_lean_pq")]
struct PySphincsSecretKey {
    inner: sphincs::SecretKey,
}

#[pymethods]
impl PySphincsSecretKey {
    #[classmethod]
    fn generate(_cls: &Bound<'_, PyType>, py: Python<'_>) -> PyResult<Self> {
        Ok(Self {
            inner: native(py, sphincs::SecretKey::generate)?,
        })
    }

    #[classmethod]
    fn from_seed(_cls: &Bound<'_, PyType>, py: Python<'_>, seed: &[u8]) -> PyResult<Self> {
        let seed = fixed(seed, "seed")?;
        Ok(Self {
            inner: native(py, move || sphincs::SecretKey::from_seed(seed))?,
        })
    }

    #[classmethod]
    fn from_bytes(_cls: &Bound<'_, PyType>, py: Python<'_>, data: &[u8]) -> PyResult<Self> {
        Ok(Self {
            inner: native(py, || sphincs::SecretKey::from_bytes(data))?.map_err(api_error)?,
        })
    }

    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.to_bytes())
    }

    #[getter]
    fn public_key<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.public_key().to_bytes())
    }

    fn sign<'py>(&self, py: Python<'py>, message: &[u8]) -> PyResult<Bound<'py, PyBytes>> {
        let message = self::message(message)?;
        let signature = native(py, || self.inner.sign(&message))?;
        Ok(PyBytes::new(py, &signature.to_bytes()))
    }
}

#[pyclass(name = "VrfKey", frozen, module = "py_lean_pq")]
struct PyVrfKey {
    inner: vrf::Key,
}

#[pymethods]
impl PyVrfKey {
    #[classmethod]
    fn from_seed(_cls: &Bound<'_, PyType>, py: Python<'_>, seed: &[u8]) -> PyResult<Self> {
        let seed = fixed(seed, "seed")?;
        Ok(Self {
            inner: native(py, move || vrf::Key::new(seed))?,
        })
    }

    #[classmethod]
    fn from_seed_pruned(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        first: vrf::Slot,
        last: vrf::Slot,
    ) -> PyResult<Self> {
        let seed = fixed(seed, "seed")?;
        Ok(Self {
            inner: native(py, move || vrf::Key::pruned(seed, first..=last))?.map_err(api_error)?,
        })
    }

    #[classmethod]
    fn from_cache_bytes(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        seed: &[u8],
        root: &[u8],
        cache: &[u8],
    ) -> PyResult<Self> {
        let seed = fixed(seed, "seed")?;
        let root = fixed(root, "root")?;
        Ok(Self {
            inner: native(py, move || vrf::Key::from_cache_bytes(seed, &root, cache))?
                .map_err(api_error)?,
        })
    }

    fn cache_to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.cache_to_bytes())
    }

    fn root<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.root())
    }

    fn proof<'py>(&self, py: Python<'py>, slot: vrf::Slot) -> PyResult<Bound<'py, PyBytes>> {
        let proof = native(py, || self.inner.proof(slot))?.map_err(api_error)?;
        Ok(PyBytes::new(py, proof.as_flattened()))
    }
}

fn leanpcs_claim(bytes: &[u8]) -> PyResult<leanpcs::Claim> {
    leanpcs::Claim::from_bytes(bytes).map_err(api_error)
}

#[pyclass(name = "LeanpcsCommitted", frozen, module = "py_lean_pq")]
struct PyLeanpcsCommitted {
    inner: leanpcs::Committed,
}

#[pymethods]
impl PyLeanpcsCommitted {
    fn commitment<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.commitment())
    }

    /// Opens at `point`, `24 n` bytes, and returns `(claim, opening_proof)`. A commitment opens once.
    fn open<'py>(
        &self,
        py: Python<'py>,
        point: &[u8],
    ) -> PyResult<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        let (claim, opening_proof) = native(py, || self.inner.open(point))?.map_err(api_error)?;
        Ok((
            PyBytes::new(py, &claim.to_bytes()),
            PyBytes::new(py, &opening_proof),
        ))
    }
}

/// Commits to `2^n` words, `16 <= n <= 32`: a one-dimensional buffer of unsigned 64-bit integers.
#[pyfunction]
fn leanpcs_commit(py: Python<'_>, words: &Bound<'_, PyAny>) -> PyResult<PyLeanpcsCommitted> {
    let buffer = PyUntypedBuffer::get(words)?;
    if buffer.dimensions() != 1 {
        return Err(PyValueError::new_err(format!(
            "words must be one-dimensional, got {} dimensions",
            buffer.dimensions()
        )));
    }
    // An empty buffer's pointer need not be aligned, which the typed view refuses: the commitment
    // reports its length instead.
    let words = if buffer.item_count() == 0 {
        Vec::new()
    } else {
        // Copied while the GIL is held: the caller may write to the buffer once it is released.
        buffer.as_typed::<u64>()?.to_vec(py)?
    };
    let inner = native(py, move || leanpcs::commit(words))?.map_err(api_error)?;
    Ok(PyLeanpcsCommitted { inner })
}

/// Raises `LeanPqError` if `opening_proof` does not prove `claim`.
#[pyfunction]
fn leanpcs_verify(py: Python<'_>, claim: &[u8], opening_proof: &[u8]) -> PyResult<()> {
    let claim = leanpcs_claim(claim)?;
    native(py, || claim.verify(opening_proof))?.map_err(api_error)
}

/// A claim's 40-byte hash, which `leanpcs_statement_of_hashes` and `aggregate`'s `leanpcs_merge` take.
#[pyfunction]
fn leanpcs_claim_hash<'py>(py: Python<'py>, claim: &[u8]) -> PyResult<Bound<'py, PyBytes>> {
    let hash = leanpcs::claim_hash(&leanpcs_claim(claim)?);
    Ok(PyBytes::new(py, &hash))
}

/// The statement of the claims with these hashes, 1 to 255 of them.
#[pyfunction]
fn leanpcs_statement_of_hashes<'py>(
    py: Python<'py>,
    hashes: Vec<PyBackedBytes>,
) -> PyResult<Bound<'py, PyBytes>> {
    let hashes = leanpcs_hash_list(&hashes)?;
    let statement = leanpcs::statement_of_hashes(&hashes).map_err(api_error)?;
    Ok(PyBytes::new(py, &statement))
}

fn leanpcs_hash_list(hashes: &[PyBackedBytes]) -> PyResult<Vec<leanpcs::ClaimHash>> {
    hashes
        .iter()
        .map(|hash| fixed(hash, "claim hash"))
        .collect()
}

/// The statement of 1 to 255 claims, in their order and with their repeats. Checks no opening proof.
#[pyfunction]
fn leanpcs_statement<'py>(
    py: Python<'py>,
    claims: Vec<PyBackedBytes>,
) -> PyResult<Bound<'py, PyBytes>> {
    let claims = claims
        .iter()
        .map(|claim| leanpcs_claim(claim))
        .collect::<PyResult<Vec<_>>>()?;
    let statement = leanpcs::statement(&claims).map_err(api_error)?;
    Ok(PyBytes::new(py, &statement))
}

fn leanpcs_statement_list(statements: &[PyBackedBytes]) -> PyResult<Vec<leanpcs::Statement>> {
    statements
        .iter()
        .map(|statement| fixed(statement, "statement"))
        .collect()
}

#[pyclass(name = "Aggregate", frozen, module = "py_lean_pq")]
struct PyAggregate {
    inner: lean_pq::Aggregate,
}

fn claims<'py, const N: usize>(
    py: Python<'py>,
    claims: impl IntoIterator<Item = ([u8; N], Message)>,
) -> Vec<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
    claims
        .into_iter()
        .map(|(key, message)| (PyBytes::new(py, &key), PyBytes::new(py, &message)))
        .collect()
}

#[pymethods]
impl PyAggregate {
    #[classmethod]
    #[pyo3(
        signature = (data, xmss_claims = Vec::new(), sphincs_claims = Vec::new(), leanpcs_statements = Vec::new()),
        text_signature = "(data, xmss_claims=(), sphincs_claims=(), leanpcs_statements=())"
    )]
    fn from_bytes(
        _cls: &Bound<'_, PyType>,
        py: Python<'_>,
        data: &[u8],
        xmss_claims: Vec<Claim>,
        sphincs_claims: Vec<Claim>,
        leanpcs_statements: Vec<PyBackedBytes>,
    ) -> PyResult<Self> {
        let (xmss_claims, sphincs_claims) = claim_lists(&xmss_claims, &sphincs_claims)?;
        let leanpcs_statements = leanpcs_statement_list(&leanpcs_statements)?;
        Ok(Self {
            inner: native(py, || {
                lean_pq::Aggregate::from_bytes(
                    data,
                    &xmss_claims,
                    &sphincs_claims,
                    &leanpcs_statements,
                )
            })?
            .map_err(api_error)?,
        })
    }

    fn to_bytes<'py>(&self, py: Python<'py>) -> Bound<'py, PyBytes> {
        PyBytes::new(py, &self.inner.to_bytes())
    }

    #[getter]
    fn xmss_claims<'py>(&self, py: Python<'py>) -> Vec<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        claims(
            py,
            self.inner
                .xmss_claims()
                .into_iter()
                .map(|(key, message)| (key.to_bytes(), message)),
        )
    }

    #[getter]
    fn sphincs_claims<'py>(
        &self,
        py: Python<'py>,
    ) -> Vec<(Bound<'py, PyBytes>, Bound<'py, PyBytes>)> {
        claims(
            py,
            self.inner
                .sphincs_claims()
                .into_iter()
                .map(|(key, message)| (key.to_bytes(), message)),
        )
    }

    #[getter]
    fn leanpcs_statements<'py>(&self, py: Python<'py>) -> Vec<Bound<'py, PyBytes>> {
        self.inner
            .leanpcs_statements()
            .iter()
            .map(|statement| PyBytes::new(py, statement))
            .collect()
    }
}

/// When `on`, lower peak memory, slower proving. Off by default.
#[pyfunction]
fn set_low_memory(on: bool) {
    lean_pq::set_low_memory(on);
}

/// Prepares `bytes` of memory so that the next aggregation runs faster. The memory stays until 12
/// seconds after that aggregation ends. Call `setup` first to choose the thread count. Does nothing
/// on Windows.
#[pyfunction]
fn warm_memory(py: Python<'_>, bytes: &Bound<'_, PyInt>) -> PyResult<()> {
    let bytes = bytes.extract::<usize>().map_err(|_| {
        PyValueError::new_err(format!("bytes must be a non-negative integer, got {bytes}"))
    })?;
    native(py, || lean_pq::warm_memory(bytes))?.map_err(api_error)
}

#[pyfunction]
#[pyo3(signature = (threads = None), text_signature = "(threads=0)")]
fn setup(py: Python<'_>, threads: Option<&Bound<'_, PyInt>>) -> PyResult<()> {
    let threads = match threads {
        None => 0,
        Some(threads) => threads.extract::<usize>().map_err(|_| {
            PyValueError::new_err(format!(
                "threads must be from 0 to the machine's parallelism, got {threads}"
            ))
        })?,
    };
    native(py, || lean_pq::setup(threads))?.map_err(api_error)
}

#[pyfunction]
fn xmss_verify(
    py: Python<'_>,
    public_key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> PyResult<()> {
    let public_key = xmss_public_key(public_key)?;
    let message = self::message(message)?;
    let signature = xmss_signature(signature)?;
    native(py, || public_key.verify(&message, &signature))?.map_err(api_error)
}

#[pyfunction]
fn sphincs_verify(
    py: Python<'_>,
    public_key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> PyResult<()> {
    let public_key = sphincs_public_key(public_key)?;
    let message = self::message(message)?;
    let signature = sphincs_signature(signature)?;
    native(py, || public_key.verify(&message, &signature))?.map_err(api_error)
}

#[pyfunction]
fn vrf_verify(py: Python<'_>, root: &[u8], slot: u64, proof: &[u8]) -> PyResult<()> {
    let root = fixed(root, "root")?;
    let proof: [u8; vrf::PROOF_LEN] = fixed(proof, "proof")?;
    let (values, _) = proof.as_chunks::<{ vrf::VALUE_LEN }>();
    let proof: vrf::Proof = values.try_into().expect("a proof is 32 values");
    native(py, || vrf::verify(&root, slot, &proof))?.map_err(api_error)
}

/// Claim lists, as `Aggregate::from_bytes` and `aggregate_only` take them.
type Claims = (
    Vec<(xmss::PublicKey, Message)>,
    Vec<(sphincs::PublicKey, Message)>,
);

fn claim_lists(xmss_claims: &[Claim], sphincs_claims: &[Claim]) -> PyResult<Claims> {
    let xmss_claims = xmss_claims
        .iter()
        .map(|(public_key, message)| Ok((xmss_public_key(public_key)?, self::message(message)?)))
        .collect::<PyResult<Vec<_>>>()?;
    let sphincs_claims = sphincs_claims
        .iter()
        .map(|(public_key, message)| Ok((sphincs_public_key(public_key)?, self::message(message)?)))
        .collect::<PyResult<Vec<_>>>()?;
    Ok((xmss_claims, sphincs_claims))
}

#[pyfunction]
#[pyo3(
    signature = (children = Vec::new(), xmss = Vec::new(), sphincs = Vec::new(), xmss_claims = None, sphincs_claims = None, leanpcs_opening_proofs = Vec::new(), leanpcs_statements = None, leanpcs_merge = None),
    text_signature = "(children=(), xmss=(), sphincs=(), xmss_claims=None, sphincs_claims=None, leanpcs_opening_proofs=(), leanpcs_statements=None, leanpcs_merge=None)"
)]
#[allow(clippy::too_many_arguments)]
fn aggregate(
    py: Python<'_>,
    children: Vec<Bound<'_, PyAggregate>>,
    xmss: Vec<SignedMessage>,
    sphincs: Vec<SignedMessage>,
    xmss_claims: Option<Vec<Claim>>,
    sphincs_claims: Option<Vec<Claim>>,
    leanpcs_opening_proofs: Vec<(PyBackedBytes, PyBackedBytes)>,
    leanpcs_statements: Option<Vec<PyBackedBytes>>,
    leanpcs_merge: Option<(Vec<PyBackedBytes>, Vec<PyBackedBytes>)>,
) -> PyResult<PyAggregate> {
    let children = children
        .iter()
        .map(|child| &child.get().inner)
        .collect::<Vec<_>>();
    let xmss = xmss
        .iter()
        .map(|(public_key, message, signature)| {
            Ok((
                xmss_public_key(public_key)?,
                self::message(message)?,
                xmss_signature(signature)?,
            ))
        })
        .collect::<PyResult<Vec<_>>>()?;
    let sphincs = sphincs
        .iter()
        .map(|(public_key, message, signature)| {
            Ok((
                sphincs_public_key(public_key)?,
                self::message(message)?,
                sphincs_signature(signature)?,
            ))
        })
        .collect::<PyResult<Vec<_>>>()?;
    let leanpcs_opening_proofs = leanpcs_opening_proofs
        .iter()
        .map(|(claim, opening_proof)| Ok((leanpcs_claim(claim)?, opening_proof.to_vec())))
        .collect::<PyResult<Vec<_>>>()?;
    let merge = leanpcs_merge
        .map(|(first, second)| {
            Ok::<_, PyErr>((leanpcs_hash_list(&first)?, leanpcs_hash_list(&second)?))
        })
        .transpose()?;
    let merge = merge
        .as_ref()
        .map(|(first, second)| (first.as_slice(), second.as_slice()));
    // Any of these lists asks for exactly those claims and statements; an omitted one means none.
    let only = if xmss_claims.is_none() && sphincs_claims.is_none() && leanpcs_statements.is_none()
    {
        None
    } else {
        let (xmss_claims, sphincs_claims) = claim_lists(
            &xmss_claims.unwrap_or_default(),
            &sphincs_claims.unwrap_or_default(),
        )?;
        let leanpcs_statements = leanpcs_statement_list(&leanpcs_statements.unwrap_or_default())?;
        Some((xmss_claims, sphincs_claims, leanpcs_statements))
    };
    native(py, || match &only {
        None => lean_pq::aggregate(&children, &xmss, &sphincs, &leanpcs_opening_proofs, merge),
        Some((xmss_claims, sphincs_claims, leanpcs_statements)) => lean_pq::aggregate_only(
            &children,
            &xmss,
            &sphincs,
            xmss_claims,
            sphincs_claims,
            &leanpcs_opening_proofs,
            merge,
            leanpcs_statements,
        ),
    })?
    .map(|inner| PyAggregate { inner })
    .map_err(api_error)
}

/// The crate's version in PEP 440, as the distribution has it: `0.24.0-beta.1` is `0.24.0b1`.
fn pep440_version(version: &str) -> String {
    let Some((release, pre)) = version.split_once('-') else {
        return version.to_owned();
    };
    let (stage, number) = pre.split_once('.').unwrap_or((pre, "0"));
    let stage = match stage {
        "alpha" => "a",
        "beta" => "b",
        other => other,
    };
    format!("{release}{stage}{number}")
}

#[pymodule]
fn py_lean_pq(py: Python<'_>, module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add("__version__", pep440_version(env!("CARGO_PKG_VERSION")))?;
    module.add("PROTOCOL_VERSION", lean_pq::PROTOCOL_VERSION)?;
    module.add("LEANPCS_MIN_VARIABLES", leanpcs::MIN_VARIABLES)?;
    module.add("LEANPCS_MAX_VARIABLES", leanpcs::MAX_VARIABLES)?;
    module.add(
        "LEANPCS_MAX_CLAIMS_PER_STATEMENT",
        leanpcs::MAX_CLAIMS_PER_STATEMENT,
    )?;
    module.add("LEANPCS_MAX_RAW_CLAIMS", leanpcs::MAX_RAW_CLAIMS)?;
    module.add("LEANPCS_ELEMENT_LEN", leanpcs::ELEMENT_LEN)?;
    module.add("LEANPCS_COMMITMENT_LEN", leanpcs::COMMITMENT_LEN)?;
    module.add("LEANPCS_STATEMENT_LEN", leanpcs::STATEMENT_LEN)?;
    module.add("LeanPqError", py.get_type::<LeanPqError>())?;
    module.add_class::<PyXmssSecretKey>()?;
    module.add_class::<PySphincsSecretKey>()?;
    module.add_class::<PyVrfKey>()?;
    module.add_class::<PyAggregate>()?;
    module.add_class::<PyLeanpcsCommitted>()?;
    module.add_function(wrap_pyfunction!(setup, module)?)?;
    module.add_function(wrap_pyfunction!(set_low_memory, module)?)?;
    module.add_function(wrap_pyfunction!(warm_memory, module)?)?;
    module.add_function(wrap_pyfunction!(xmss_verify, module)?)?;
    module.add_function(wrap_pyfunction!(sphincs_verify, module)?)?;
    module.add_function(wrap_pyfunction!(vrf_verify, module)?)?;
    module.add_function(wrap_pyfunction!(aggregate, module)?)?;
    module.add_function(wrap_pyfunction!(leanpcs_commit, module)?)?;
    module.add_function(wrap_pyfunction!(leanpcs_verify, module)?)?;
    module.add_function(wrap_pyfunction!(leanpcs_statement, module)?)?;
    module.add_function(wrap_pyfunction!(leanpcs_claim_hash, module)?)?;
    module.add_function(wrap_pyfunction!(leanpcs_statement_of_hashes, module)?)?;
    Ok(())
}

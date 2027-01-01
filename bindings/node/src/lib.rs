use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{mpsc, Arc};
use std::thread;

use lean_pq::{da, leanpcs, sphincs, vrf, xmss, Message};
use napi::bindgen_prelude::{
    AsyncTask, BigUint64Array, Buffer, Either, Error, Object, Result, Status, Task,
};
use napi::{Env, JsDeferred};
use napi_derive::napi;

lean_pq::__cpu_baseline_check!();

/// libuv calls `Task::compute` through a C callback, which Rust cannot unwind across.
fn native_work<T>(work: impl FnOnce() -> Result<T>) -> Result<T> {
    catch_unwind(AssertUnwindSafe(work)).map_err(|panic| {
        let reason = panic
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| panic.downcast_ref::<&str>().copied())
            .unwrap_or("");
        Error::new(
            Status::GenericFailure,
            format!("lean-pq panicked: {reason}"),
        )
    })?
}

/// Runs `task` on a thread of its own and returns its promise, which rejects if the thread does
/// not start.
///
/// Proving holds a thread for seconds, and building a VRF key over a range for up to minutes, while
/// `AsyncTask`'s threads are libuv's pool, which Node's file, DNS and crypto work share.
fn on_own_thread<T: Task + 'static>(env: &Env, mut task: T) -> Result<Object<'_>> {
    let (deferred, promise) = env.create_deferred()?;
    // A spawn that fails drops its closure: the thread receives the deferred once it runs, so
    // that the deferred is still here to reject.
    let (sender, receiver) = mpsc::channel::<JsDeferred<_, _>>();
    let spawned = thread::Builder::new().spawn(move || {
        let Ok(deferred) = receiver.recv() else {
            return;
        };
        match native_work(|| task.compute()) {
            Ok(output) => deferred.resolve(move |env| task.resolve(env, output)),
            Err(error) => deferred.reject(error),
        }
    });
    match spawned {
        // The thread keeps the receiver until it holds the deferred.
        Ok(_) => _ = sender.send(deferred),
        Err(error) => deferred.reject(Error::new(
            Status::GenericFailure,
            format!("lean-pq cannot start a thread: {error}"),
        )),
    }
    Ok(promise)
}

fn api_error(error: lean_pq::Error) -> Error {
    Error::new(Status::GenericFailure, error.to_string())
}

fn invalid_arg(reason: String) -> Error {
    Error::new(Status::InvalidArg, reason)
}

fn array<const N: usize>(bytes: &[u8], what: &str) -> Result<[u8; N]> {
    bytes
        .try_into()
        .map_err(|_| invalid_arg(format!("{what} must be {N} bytes, got {}", bytes.len())))
}

fn to_message(bytes: &[u8]) -> Result<Message> {
    array(bytes, "message")
}

/// JavaScript numbers are doubles; reject anything that is not exactly a `u32` rather than
/// let it wrap or truncate into a different leaf index.
fn uint32(value: f64, what: &str) -> Result<u32> {
    if value.fract() == 0.0 && (0.0..=f64::from(u32::MAX)).contains(&value) {
        Ok(value as u32)
    } else {
        Err(invalid_arg(format!(
            "{what} must be an integer in [0, {}], got {value}",
            u32::MAX
        )))
    }
}

/// Slots are `u64` in Rust; a JavaScript number is exact only up to `2^53 - 1`.
fn uint53(value: f64, what: &str) -> Result<u64> {
    const MAX: f64 = 9_007_199_254_740_991.0;
    if value.fract() == 0.0 && (0.0..=MAX).contains(&value) {
        Ok(value as u64)
    } else {
        Err(invalid_arg(format!(
            "{what} must be an integer in [0, {MAX}], got {value}"
        )))
    }
}

/// A `(public key, message)` pair an aggregate proves.
#[napi(object)]
pub struct Claim {
    pub public_key: Buffer,
    pub message: Buffer,
}

struct RawClaim {
    public_key: Vec<u8>,
    message: Vec<u8>,
}

impl From<Claim> for RawClaim {
    fn from(claim: Claim) -> Self {
        Self {
            public_key: claim.public_key.to_vec(),
            message: claim.message.to_vec(),
        }
    }
}

/// A raw signature to aggregate.
#[napi(object)]
pub struct SignedMessage {
    pub public_key: Buffer,
    pub message: Buffer,
    pub signature: Buffer,
}

struct RawSignedMessage {
    public_key: Vec<u8>,
    message: Vec<u8>,
    signature: Vec<u8>,
}

impl From<SignedMessage> for RawSignedMessage {
    fn from(entry: SignedMessage) -> Self {
        Self {
            public_key: entry.public_key.to_vec(),
            message: entry.message.to_vec(),
            signature: entry.signature.to_vec(),
        }
    }
}

/// A leanPCS claim and the opening proof that proves it.
#[napi(object)]
pub struct LeanpcsOpenedClaim {
    pub claim: Buffer,
    pub opening_proof: Buffer,
}

struct RawLeanpcsOpenedClaim {
    claim: Vec<u8>,
    opening_proof: Vec<u8>,
}

impl From<LeanpcsOpenedClaim> for RawLeanpcsOpenedClaim {
    fn from(entry: LeanpcsOpenedClaim) -> Self {
        Self {
            claim: entry.claim.to_vec(),
            opening_proof: entry.opening_proof.to_vec(),
        }
    }
}

fn leanpcs_claim(bytes: &[u8]) -> Result<leanpcs::Claim> {
    leanpcs::Claim::from_bytes(bytes).map_err(api_error)
}

fn statement_list(statements: &[Vec<u8>]) -> Result<Vec<leanpcs::Statement>> {
    statements
        .iter()
        .map(|statement| array(statement, "statement"))
        .collect()
}

#[napi]
pub struct XmssSecretKey {
    inner: Arc<xmss::SecretKey>,
}

#[napi]
impl XmssSecretKey {
    /// SECRET KEY MATERIAL: the seed.
    #[napi]
    pub fn to_bytes(&self) -> Buffer {
        self.inner.to_bytes().to_vec().into()
    }

    /// The key's cache, without any secret: its ERC-8519 header and range, then the lowest level of its tree it stores.
    #[napi]
    pub fn cache_to_bytes(&self) -> Buffer {
        self.inner.cache_to_bytes().into()
    }

    #[napi(getter)]
    pub fn public_key(&self) -> Buffer {
        self.inner.public_key().to_bytes().to_vec().into()
    }

    /// The first leaf index the key signs at: always 0.
    #[napi(getter)]
    pub fn first_leaf_index(&self) -> u32 {
        *self.inner.leaf_indices().start()
    }

    /// The last leaf index the key signs at: `2^b - 1`.
    #[napi(getter)]
    pub fn last_leaf_index(&self) -> u32 {
        *self.inner.leaf_indices().end()
    }

    #[napi(ts_return_type = "Promise<Buffer>")]
    pub fn sign(&self, message: Buffer, leaf_index: f64) -> AsyncTask<XmssSignTask> {
        AsyncTask::new(XmssSignTask {
            key: self.inner.clone(),
            message: message.to_vec(),
            leaf_index,
        })
    }
}

#[napi]
pub struct SphincsSecretKey {
    inner: Arc<sphincs::SecretKey>,
}

#[napi]
impl SphincsSecretKey {
    /// SECRET KEY MATERIAL: the seed.
    #[napi]
    pub fn to_bytes(&self) -> Buffer {
        self.inner.to_bytes().to_vec().into()
    }

    #[napi(getter)]
    pub fn public_key(&self) -> Buffer {
        self.inner.public_key().to_bytes().to_vec().into()
    }

    #[napi(ts_return_type = "Promise<Buffer>")]
    pub fn sign(&self, message: Buffer) -> AsyncTask<SphincsSignTask> {
        AsyncTask::new(SphincsSignTask {
            key: self.inner.clone(),
            message: message.to_vec(),
        })
    }
}

#[napi]
pub struct VrfKey {
    inner: Arc<vrf::Key>,
}

#[napi]
impl VrfKey {
    #[napi]
    pub fn root(&self) -> Buffer {
        self.inner.root().to_vec().into()
    }

    /// Encodes the key's cache: its ERC-8519 header, range and cached layer, no secret.
    #[napi]
    pub fn cache_to_bytes(&self) -> Buffer {
        self.inner.cache_to_bytes().into()
    }

    #[napi]
    pub fn proof(&self, slot: f64) -> Result<Buffer> {
        let proof = self.inner.proof(uint32(slot, "slot")?).map_err(api_error)?;
        Ok(proof.as_flattened().to_vec().into())
    }
}

#[napi]
pub struct Aggregate {
    inner: Arc<lean_pq::Aggregate>,
}

#[napi]
impl Aggregate {
    #[napi]
    pub fn to_bytes(&self) -> Buffer {
        self.inner.to_bytes().into()
    }

    #[napi(getter)]
    pub fn xmss_claims(&self) -> Vec<Claim> {
        self.inner
            .xmss_claims()
            .into_iter()
            .map(|(key, message)| Claim {
                public_key: key.to_bytes().to_vec().into(),
                message: message.to_vec().into(),
            })
            .collect()
    }

    #[napi(getter)]
    pub fn sphincs_claims(&self) -> Vec<Claim> {
        self.inner
            .sphincs_claims()
            .into_iter()
            .map(|(key, message)| Claim {
                public_key: key.to_bytes().to_vec().into(),
                message: message.to_vec().into(),
            })
            .collect()
    }

    #[napi(getter)]
    pub fn leanpcs_statements(&self) -> Vec<Buffer> {
        self.inner
            .leanpcs_statements()
            .into_iter()
            .map(|statement| statement.to_vec().into())
            .collect()
    }

    #[napi(getter)]
    pub fn da_commitment(&self) -> Option<Buffer> {
        self.inner
            .da_commitment()
            .map(|commitment| commitment.to_vec().into())
    }
}

#[napi]
pub struct BlobMatrix {
    inner: da::BlobMatrix,
}

#[napi]
impl BlobMatrix {
    #[napi]
    pub fn commitment(&self) -> Buffer {
        self.inner.commitment().to_vec().into()
    }
}

pub struct BlobMatrixTask {
    blobs: Vec<Vec<u8>>,
}

impl Task for BlobMatrixTask {
    type Output = da::BlobMatrix;
    type JsValue = BlobMatrix;

    fn compute(&mut self) -> Result<Self::Output> {
        da::BlobMatrix::build(&std::mem::take(&mut self.blobs)).map_err(api_error)
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(BlobMatrix { inner: output })
    }
}

#[napi]
pub struct LeanpcsCommitted {
    inner: Arc<leanpcs::Committed>,
}

#[napi]
impl LeanpcsCommitted {
    #[napi]
    pub fn commitment(&self) -> Buffer {
        self.inner.commitment().to_vec().into()
    }

    #[napi(ts_return_type = "Promise<LeanpcsOpenedClaim>")]
    pub fn open<'env>(&self, env: &'env Env, point: Buffer) -> Result<Object<'env>> {
        on_own_thread(
            env,
            LeanpcsOpenTask {
                committed: self.inner.clone(),
                point: point.to_vec(),
            },
        )
    }
}

pub struct LeanpcsCommitTask {
    words: Vec<u64>,
}

impl Task for LeanpcsCommitTask {
    type Output = leanpcs::Committed;
    type JsValue = LeanpcsCommitted;

    fn compute(&mut self) -> Result<Self::Output> {
        leanpcs::commit(std::mem::take(&mut self.words)).map_err(api_error)
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(LeanpcsCommitted {
            inner: Arc::new(output),
        })
    }
}

pub struct LeanpcsOpenTask {
    committed: Arc<leanpcs::Committed>,
    point: Vec<u8>,
}

impl Task for LeanpcsOpenTask {
    type Output = (leanpcs::Claim, Vec<u8>);
    type JsValue = LeanpcsOpenedClaim;

    fn compute(&mut self) -> Result<Self::Output> {
        self.committed.open(&self.point).map_err(api_error)
    }

    fn resolve(&mut self, _: Env, (claim, opening_proof): Self::Output) -> Result<Self::JsValue> {
        Ok(LeanpcsOpenedClaim {
            claim: claim.to_bytes().into(),
            opening_proof: opening_proof.into(),
        })
    }
}

pub enum XmssKeySource {
    Random,
    Seed(Vec<u8>),
    Pruned {
        seed: Vec<u8>,
        b: f64,
    },
    Bytes(Vec<u8>),
    Cache {
        seed: Vec<u8>,
        public_key: Vec<u8>,
        cache: Vec<u8>,
    },
}

pub struct XmssKeyTask {
    source: XmssKeySource,
}

/// A promise of a leanXMSS key: libuv's, or `on_own_thread`'s.
type XmssKeyPromise<'env> = Either<AsyncTask<XmssKeyTask>, Object<'env>>;

impl Task for XmssKeyTask {
    type Output = xmss::SecretKey;
    type JsValue = XmssSecretKey;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| match &self.source {
            XmssKeySource::Random => Ok(xmss::SecretKey::generate()),
            XmssKeySource::Seed(seed) => Ok(xmss::SecretKey::from_seed(array(seed, "seed")?)),
            XmssKeySource::Pruned { seed, b } => {
                xmss::SecretKey::pruned(array(seed, "seed")?, uint32(*b, "b")?).map_err(api_error)
            }
            XmssKeySource::Bytes(bytes) => xmss::SecretKey::from_bytes(bytes).map_err(api_error),
            XmssKeySource::Cache {
                seed,
                public_key,
                cache,
            } => {
                let public_key = xmss::PublicKey::from_bytes(public_key).map_err(api_error)?;
                xmss::SecretKey::from_cache_bytes(array(seed, "seed")?, &public_key, cache)
                    .map_err(api_error)
            }
        })
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(XmssSecretKey {
            inner: Arc::new(output),
        })
    }
}

pub struct XmssSignTask {
    key: Arc<xmss::SecretKey>,
    message: Vec<u8>,
    leaf_index: f64,
}

impl Task for XmssSignTask {
    type Output = Vec<u8>;
    type JsValue = Buffer;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let message = to_message(&self.message)?;
            let leaf_index = uint32(self.leaf_index, "leaf index")?;
            let signature = self.key.sign(&message, leaf_index).map_err(api_error)?;
            Ok(signature.to_bytes().to_vec())
        })
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output.into())
    }
}

pub enum SphincsKeySource {
    Random,
    Seed(Vec<u8>),
    Bytes(Vec<u8>),
}

pub struct SphincsKeyTask {
    source: SphincsKeySource,
}

impl Task for SphincsKeyTask {
    type Output = sphincs::SecretKey;
    type JsValue = SphincsSecretKey;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| match &self.source {
            SphincsKeySource::Random => Ok(sphincs::SecretKey::generate()),
            SphincsKeySource::Seed(seed) => Ok(sphincs::SecretKey::from_seed(array(seed, "seed")?)),
            SphincsKeySource::Bytes(bytes) => {
                sphincs::SecretKey::from_bytes(bytes).map_err(api_error)
            }
        })
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(SphincsSecretKey {
            inner: Arc::new(output),
        })
    }
}

pub struct SphincsSignTask {
    key: Arc<sphincs::SecretKey>,
    message: Vec<u8>,
}

impl Task for SphincsSignTask {
    type Output = Vec<u8>;
    type JsValue = Buffer;

    fn compute(&mut self) -> Result<Self::Output> {
        native_work(|| {
            let signature = self.key.sign(&to_message(&self.message)?);
            Ok(signature.to_bytes().to_vec())
        })
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output.into())
    }
}

pub enum VrfKeySource {
    Whole,
    Range { first: f64, last: f64 },
    Cache { cache: Vec<u8>, root: Vec<u8> },
}

pub struct VrfKeyTask {
    seed: Vec<u8>,
    source: VrfKeySource,
}

impl Task for VrfKeyTask {
    type Output = vrf::Key;
    type JsValue = VrfKey;

    fn compute(&mut self) -> Result<Self::Output> {
        let seed = array(&self.seed, "seed")?;
        match &self.source {
            VrfKeySource::Whole => Ok(vrf::Key::new(seed)),
            VrfKeySource::Range { first, last } => {
                let slots = uint32(*first, "first")?..=uint32(*last, "last")?;
                vrf::Key::pruned(seed, slots).map_err(api_error)
            }
            VrfKeySource::Cache { cache, root } => {
                let root = array(root, "root")?;
                native_work(|| vrf::Key::from_cache_bytes(seed, &root, cache).map_err(api_error))
            }
        }
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(VrfKey {
            inner: Arc::new(output),
        })
    }
}

pub struct SetupTask {
    threads: f64,
}

impl Task for SetupTask {
    type Output = ();
    type JsValue = ();

    fn compute(&mut self) -> Result<Self::Output> {
        lean_pq::setup(uint32(self.threads, "threads")? as usize).map_err(api_error)
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output)
    }
}

pub struct WarmMemoryTask {
    bytes: f64,
}

impl Task for WarmMemoryTask {
    type Output = ();
    type JsValue = ();

    fn compute(&mut self) -> Result<Self::Output> {
        let bytes = uint53(self.bytes, "bytes")? as usize;
        lean_pq::warm_memory(bytes).map_err(api_error)
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(output)
    }
}

pub struct AggregateFromBytesTask {
    data: Vec<u8>,
    xmss: Vec<RawClaim>,
    sphincs: Vec<RawClaim>,
    leanpcs_statements: Vec<Vec<u8>>,
    da_commitment: Option<Vec<u8>>,
}

impl Task for AggregateFromBytesTask {
    type Output = lean_pq::Aggregate;
    type JsValue = Aggregate;

    fn compute(&mut self) -> Result<Self::Output> {
        let (xmss, sphincs) = claim_lists(&self.xmss, &self.sphincs)?;
        let leanpcs_statements = statement_list(&self.leanpcs_statements)?;
        let da_commitment = expected_da_commitment(self.da_commitment.as_deref())?;
        lean_pq::Aggregate::from_bytes(
            &self.data,
            &xmss,
            &sphincs,
            &leanpcs_statements,
            da_commitment.as_ref(),
        )
        .map_err(api_error)
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(Aggregate {
            inner: Arc::new(output),
        })
    }
}

fn expected_da_commitment(bytes: Option<&[u8]>) -> Result<Option<da::Commitment>> {
    bytes.map(|bytes| array(bytes, "DA commitment")).transpose()
}

/// Claim lists, as `Aggregate::from_bytes` and `aggregate_only` take them.
type Claims = (
    Vec<(xmss::PublicKey, Message)>,
    Vec<(sphincs::PublicKey, Message)>,
);

fn claim_lists(xmss: &[RawClaim], sphincs: &[RawClaim]) -> Result<Claims> {
    let xmss = xmss
        .iter()
        .map(|claim| {
            Ok((
                xmss::PublicKey::from_bytes(&claim.public_key).map_err(api_error)?,
                to_message(&claim.message)?,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    let sphincs = sphincs
        .iter()
        .map(|claim| {
            Ok((
                sphincs::PublicKey::from_bytes(&claim.public_key).map_err(api_error)?,
                to_message(&claim.message)?,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok((xmss, sphincs))
}

pub struct AggregateTask {
    children: Vec<Arc<lean_pq::Aggregate>>,
    xmss: Vec<RawSignedMessage>,
    sphincs: Vec<RawSignedMessage>,
    leanpcs_opening_proofs: Vec<RawLeanpcsOpenedClaim>,
    blobs: Option<da::BlobMatrix>,
    /// The claims to prove, all covered ones if `None`.
    only: Option<Only>,
    log_inv_rate: u32,
}

/// The claims, leanPCS statements and DA commitment of `aggregate`'s `only`.
struct Only {
    xmss: Vec<RawClaim>,
    sphincs: Vec<RawClaim>,
    leanpcs_statements: Vec<Vec<u8>>,
    da_commitment: Option<Vec<u8>>,
}

impl Task for AggregateTask {
    type Output = lean_pq::Aggregate;
    type JsValue = Aggregate;

    fn compute(&mut self) -> Result<Self::Output> {
        let xmss = self
            .xmss
            .iter()
            .map(|entry| {
                Ok((
                    xmss::PublicKey::from_bytes(&entry.public_key).map_err(api_error)?,
                    to_message(&entry.message)?,
                    xmss::Signature::from_bytes(&entry.signature).map_err(api_error)?,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let sphincs = self
            .sphincs
            .iter()
            .map(|entry| {
                Ok((
                    sphincs::PublicKey::from_bytes(&entry.public_key).map_err(api_error)?,
                    to_message(&entry.message)?,
                    sphincs::Signature::from_bytes(&entry.signature).map_err(api_error)?,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let leanpcs_opening_proofs = std::mem::take(&mut self.leanpcs_opening_proofs)
            .into_iter()
            .map(|entry| Ok((leanpcs_claim(&entry.claim)?, entry.opening_proof)))
            .collect::<Result<Vec<_>>>()?;
        let children = self.children.iter().map(Arc::as_ref).collect::<Vec<_>>();
        match &self.only {
            None => lean_pq::aggregate(
                &children,
                &xmss,
                &sphincs,
                &leanpcs_opening_proofs,
                self.blobs.as_ref(),
                self.log_inv_rate as usize,
            ),
            Some(only) => {
                let (xmss_claims, sphincs_claims) = claim_lists(&only.xmss, &only.sphincs)?;
                let leanpcs_statements = statement_list(&only.leanpcs_statements)?;
                let da_commitment = expected_da_commitment(only.da_commitment.as_deref())?;
                lean_pq::aggregate_only(
                    &children,
                    &xmss,
                    &sphincs,
                    &xmss_claims,
                    &sphincs_claims,
                    &leanpcs_opening_proofs,
                    &leanpcs_statements,
                    self.blobs.as_ref(),
                    da_commitment.as_ref(),
                    self.log_inv_rate as usize,
                )
            }
        }
        .map_err(api_error)
    }

    fn resolve(&mut self, _: Env, output: Self::Output) -> Result<Self::JsValue> {
        Ok(Aggregate {
            inner: Arc::new(output),
        })
    }
}

/// Proofs and signatures are compatible only between builds with the same protocol version.
#[napi]
pub const PROTOCOL_VERSION: u32 = lean_pq::PROTOCOL_VERSION;

/// The smallest `logInvRate`.
#[napi]
pub const MIN_LOG_INV_RATE: u32 = lean_pq::MIN_LOG_INV_RATE as u32;

/// The largest `logInvRate`.
#[napi]
pub const MAX_LOG_INV_RATE: u32 = lean_pq::MAX_LOG_INV_RATE as u32;

/// The fewest variables of a leanPCS committed polynomial: at least `2^16` words.
#[napi]
pub const LEANPCS_MIN_VARIABLES: u32 = leanpcs::MIN_VARIABLES as u32;

/// The most variables of a leanPCS committed polynomial: at most `2^32` words.
#[napi]
pub const LEANPCS_MAX_VARIABLES: u32 = leanpcs::MAX_VARIABLES as u32;

/// The most claims in a leanPCS statement.
#[napi]
pub const LEANPCS_MAX_CLAIMS_PER_STATEMENT: u32 = leanpcs::MAX_CLAIMS_PER_STATEMENT as u32;

/// Byte length of a leanPCS element: a coordinate of a point, a value.
#[napi]
pub const LEANPCS_ELEMENT_LEN: u32 = leanpcs::ELEMENT_LEN as u32;

/// Byte length of a leanPCS commitment.
#[napi]
pub const LEANPCS_COMMITMENT_LEN: u32 = leanpcs::COMMITMENT_LEN as u32;

/// Byte length of a leanPCS statement.
#[napi]
pub const LEANPCS_STATEMENT_LEN: u32 = leanpcs::STATEMENT_LEN as u32;

/// Byte length of a blob.
#[napi]
pub const BLOB_LEN: u32 = da::BLOB_LEN as u32;

/// The most blobs in a `BlobMatrix`.
#[napi]
pub const MAX_BLOBS: u32 = da::MAX_BLOBS as u32;

/// Byte length of a DA commitment.
#[napi]
pub const DA_COMMITMENT_LEN: u32 = da::COMMITMENT_LEN as u32;

/// When `on`, lower peak memory, slower proving. Off by default.
#[napi]
pub fn set_low_memory(on: bool) {
    lean_pq::set_low_memory(on);
}

/// Prepares `bytes` of memory so that the next aggregation runs faster. The memory stays until 12
/// seconds after that aggregation ends. Call `setup` first to choose the thread count. Does nothing
/// on Windows.
#[napi(ts_return_type = "Promise<void>")]
pub fn warm_memory(env: &Env, bytes: f64) -> Result<Object<'_>> {
    on_own_thread(env, WarmMemoryTask { bytes })
}

#[napi(ts_return_type = "Promise<void>")]
pub fn setup(env: &Env, threads: Option<f64>) -> Result<Object<'_>> {
    on_own_thread(
        env,
        SetupTask {
            threads: threads.unwrap_or(0.0),
        },
    )
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn generate_xmss_secret_key(env: &Env) -> Result<XmssKeyPromise<'_>> {
    xmss_key(env, XmssKeySource::Random)
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn xmss_secret_key_from_seed(env: &Env, seed: Buffer) -> Result<XmssKeyPromise<'_>> {
    xmss_key(env, XmssKeySource::Seed(seed.to_vec()))
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn xmss_secret_key_from_seed_pruned(
    env: &Env,
    seed: Buffer,
    b: f64,
) -> Result<XmssKeyPromise<'_>> {
    let seed = seed.to_vec();
    xmss_key(env, XmssKeySource::Pruned { seed, b })
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn xmss_secret_key_from_bytes(env: &Env, data: Buffer) -> Result<XmssKeyPromise<'_>> {
    xmss_key(env, XmssKeySource::Bytes(data.to_vec()))
}

#[napi(ts_return_type = "Promise<XmssSecretKey>")]
pub fn xmss_secret_key_from_cache_bytes(
    env: &Env,
    seed: Buffer,
    public_key: Buffer,
    cache: Buffer,
) -> Result<XmssKeyPromise<'_>> {
    let source = XmssKeySource::Cache {
        seed: seed.to_vec(),
        public_key: public_key.to_vec(),
        cache: cache.to_vec(),
    };
    xmss_key(env, source)
}

/// A key from `source`: on a thread of its own to build a tree from its seed, which hashes every
/// one-time key of the range, and on libuv's pool otherwise, as for a cache or a seed of the wrong
/// length.
fn xmss_key(env: &Env, source: XmssKeySource) -> Result<XmssKeyPromise<'_>> {
    let builds_tree = match &source {
        XmssKeySource::Random => true,
        XmssKeySource::Seed(seed)
        | XmssKeySource::Bytes(seed)
        | XmssKeySource::Pruned { seed, .. } => seed.len() == xmss::SEED_LEN,
        XmssKeySource::Cache { .. } => false,
    };
    let task = XmssKeyTask { source };
    if builds_tree {
        on_own_thread(env, task).map(Either::B)
    } else {
        Ok(Either::A(AsyncTask::new(task)))
    }
}

#[napi(catch_unwind)]
pub fn xmss_verify(public_key: Buffer, message: Buffer, signature: Buffer) -> Result<()> {
    let public_key = xmss::PublicKey::from_bytes(&public_key).map_err(api_error)?;
    let signature = xmss::Signature::from_bytes(&signature).map_err(api_error)?;
    public_key
        .verify(&to_message(&message)?, &signature)
        .map_err(api_error)
}

#[napi(ts_return_type = "Promise<SphincsSecretKey>")]
pub fn generate_sphincs_secret_key() -> AsyncTask<SphincsKeyTask> {
    AsyncTask::new(SphincsKeyTask {
        source: SphincsKeySource::Random,
    })
}

#[napi(ts_return_type = "Promise<SphincsSecretKey>")]
pub fn sphincs_secret_key_from_seed(seed: Buffer) -> AsyncTask<SphincsKeyTask> {
    AsyncTask::new(SphincsKeyTask {
        source: SphincsKeySource::Seed(seed.to_vec()),
    })
}

#[napi(ts_return_type = "Promise<SphincsSecretKey>")]
pub fn sphincs_secret_key_from_bytes(data: Buffer) -> AsyncTask<SphincsKeyTask> {
    AsyncTask::new(SphincsKeyTask {
        source: SphincsKeySource::Bytes(data.to_vec()),
    })
}

#[napi(catch_unwind)]
pub fn sphincs_verify(public_key: Buffer, message: Buffer, signature: Buffer) -> Result<()> {
    let public_key = sphincs::PublicKey::from_bytes(&public_key).map_err(api_error)?;
    let signature = sphincs::Signature::from_bytes(&signature).map_err(api_error)?;
    public_key
        .verify(&to_message(&message)?, &signature)
        .map_err(api_error)
}

#[napi(ts_return_type = "Promise<VrfKey>")]
pub fn vrf_key_from_seed(env: &Env, seed: Buffer) -> Result<Object<'_>> {
    on_own_thread(
        env,
        VrfKeyTask {
            seed: seed.to_vec(),
            source: VrfKeySource::Whole,
        },
    )
}

#[napi(ts_return_type = "Promise<VrfKey>")]
pub fn vrf_key_from_seed_pruned(
    env: &Env,
    seed: Buffer,
    first: f64,
    last: f64,
) -> Result<Object<'_>> {
    on_own_thread(
        env,
        VrfKeyTask {
            seed: seed.to_vec(),
            source: VrfKeySource::Range { first, last },
        },
    )
}

#[napi(ts_return_type = "Promise<VrfKey>")]
pub fn vrf_key_from_cache_bytes(
    seed: Buffer,
    root: Buffer,
    cache: Buffer,
) -> AsyncTask<VrfKeyTask> {
    AsyncTask::new(VrfKeyTask {
        seed: seed.to_vec(),
        source: VrfKeySource::Cache {
            cache: cache.to_vec(),
            root: root.to_vec(),
        },
    })
}

#[napi(catch_unwind)]
pub fn vrf_verify(root: Buffer, slot: f64, proof: Buffer) -> Result<()> {
    let root = array(&root, "root")?;
    let slot = uint53(slot, "slot")?;
    let proof: &[u8; vrf::PROOF_LEN] = proof.as_ref().try_into().map_err(|_| {
        invalid_arg(format!(
            "proof must be {} bytes, got {}",
            vrf::PROOF_LEN,
            proof.len()
        ))
    })?;
    let (values, _) = proof.as_chunks::<{ vrf::VALUE_LEN }>();
    let proof: vrf::Proof = values.try_into().expect("a proof is 32 values");
    vrf::verify(&root, slot, &proof).map_err(api_error)
}

#[napi(ts_return_type = "Promise<LeanpcsCommitted>")]
pub fn leanpcs_commit(env: &Env, words: BigUint64Array) -> Result<Object<'_>> {
    on_own_thread(
        env,
        LeanpcsCommitTask {
            words: words.to_vec(),
        },
    )
}

#[napi(catch_unwind)]
pub fn leanpcs_verify(claim: Buffer, opening_proof: Buffer) -> Result<()> {
    leanpcs_claim(&claim)?
        .verify(&opening_proof)
        .map_err(api_error)
}

#[napi(catch_unwind)]
pub fn leanpcs_statement(claims: Vec<Buffer>) -> Result<Buffer> {
    let claims = claims
        .iter()
        .map(|claim| leanpcs_claim(claim))
        .collect::<Result<Vec<_>>>()?;
    let statement = leanpcs::statement(&claims).map_err(api_error)?;
    Ok(statement.to_vec().into())
}

#[napi(ts_return_type = "Promise<BlobMatrix>")]
pub fn blob_matrix(env: &Env, blobs: Vec<Buffer>) -> Result<Object<'_>> {
    on_own_thread(
        env,
        BlobMatrixTask {
            blobs: blobs.iter().map(|blob| blob.to_vec()).collect(),
        },
    )
}

#[napi(ts_return_type = "Promise<Aggregate>")]
pub fn aggregate_from_bytes(
    env: &Env,
    data: Buffer,
    xmss: Vec<Claim>,
    sphincs: Vec<Claim>,
    leanpcs_statements: Option<Vec<Buffer>>,
    da_commitment: Option<Buffer>,
) -> Result<Object<'_>> {
    let leanpcs_statements = leanpcs_statements.unwrap_or_default();
    on_own_thread(
        env,
        AggregateFromBytesTask {
            data: data.to_vec(),
            xmss: xmss.into_iter().map(RawClaim::from).collect(),
            sphincs: sphincs.into_iter().map(RawClaim::from).collect(),
            leanpcs_statements: leanpcs_statements
                .iter()
                .map(|bytes| bytes.to_vec())
                .collect(),
            da_commitment: da_commitment.map(|bytes| bytes.to_vec()),
        },
    )
}

// Each argument is one of the JavaScript function's, in its order.
#[allow(clippy::too_many_arguments)]
#[napi(ts_return_type = "Promise<Aggregate>")]
pub fn aggregate<'env>(
    env: &'env Env,
    children: Vec<&Aggregate>,
    xmss: Vec<SignedMessage>,
    sphincs: Vec<SignedMessage>,
    log_inv_rate: f64,
    only_xmss: Option<Vec<Claim>>,
    only_sphincs: Option<Vec<Claim>>,
    leanpcs_opening_proofs: Option<Vec<LeanpcsOpenedClaim>>,
    only_leanpcs_statements: Option<Vec<Buffer>>,
    blobs: Option<&BlobMatrix>,
    only_da_commitment: Option<Buffer>,
) -> Result<Object<'env>> {
    let raw = |claims: Option<Vec<Claim>>| {
        claims
            .unwrap_or_default()
            .into_iter()
            .map(RawClaim::from)
            .collect()
    };
    let only = (only_xmss.is_some()
        || only_sphincs.is_some()
        || only_leanpcs_statements.is_some()
        || only_da_commitment.is_some())
    .then(|| Only {
        xmss: raw(only_xmss),
        sphincs: raw(only_sphincs),
        leanpcs_statements: only_leanpcs_statements
            .unwrap_or_default()
            .iter()
            .map(|bytes| bytes.to_vec())
            .collect(),
        da_commitment: only_da_commitment.map(|bytes| bytes.to_vec()),
    });
    on_own_thread(
        env,
        AggregateTask {
            children: children.iter().map(|child| child.inner.clone()).collect(),
            xmss: xmss.into_iter().map(RawSignedMessage::from).collect(),
            sphincs: sphincs.into_iter().map(RawSignedMessage::from).collect(),
            leanpcs_opening_proofs: leanpcs_opening_proofs
                .unwrap_or_default()
                .into_iter()
                .map(RawLeanpcsOpenedClaim::from)
                .collect(),
            blobs: blobs.map(|matrix| matrix.inner.clone()),
            only,
            log_inv_rate: uint32(log_inv_rate, "logInvRate")?,
        },
    )
}

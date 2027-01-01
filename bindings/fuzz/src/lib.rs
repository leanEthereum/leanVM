//! What the targets share: the reader of a fuzz input, buffers between guard pages, the checks every `lpq_*` call
//! passes, and honest fixtures (signatures, a leanPCS opening, aggregates) proved once and cached on disk.
//!
//! A finding panics with its severity first (`[critical]`, `[high]`, `[medium]`, `[low]`), as `crates/fuzz` ranks
//! them, which libFuzzer records as a crash.

use lean_pq_native::*;
use std::mem::MaybeUninit;
use std::path::PathBuf;
use std::sync::OnceLock;

/// The bytes a case reads its choices from, then `0xff`, which takes the honest side of every [`Input::chance`].
pub struct Input<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Input<'a> {
    pub fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }
    pub fn is_empty(&self) -> bool {
        self.pos >= self.data.len()
    }
    pub fn byte(&mut self) -> u8 {
        let b = self.data.get(self.pos).copied().unwrap_or(0xff);
        self.pos += 1;
        b
    }
    pub fn u16(&mut self) -> u16 {
        u16::from_le_bytes([self.byte(), self.byte()])
    }
    pub fn u32(&mut self) -> u32 {
        u32::from_le_bytes([self.byte(), self.byte(), self.byte(), self.byte()])
    }
    pub fn u64(&mut self) -> u64 {
        u64::from(self.u32()) | u64::from(self.u32()) << 32
    }
    /// A value below `n`, which is not 0.
    pub fn below(&mut self, n: usize) -> usize {
        (if n <= 256 {
            usize::from(self.byte())
        } else {
            self.u32() as usize
        }) % n
    }
    pub fn chance(&mut self, in_256: u8) -> bool {
        self.byte() < in_256
    }
    pub fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.byte()).collect()
    }
    /// One of `values`.
    pub fn pick<T: Copy>(&mut self, values: &[T]) -> T {
        values[self.below(values.len())]
    }
}

/// Panics with a finding.
pub fn finding(severity: &str, what: impl std::fmt::Display) -> ! {
    panic!("[{severity}] {what}")
}

/// The message `lpq_last_error` holds on this thread.
pub fn last_error() -> String {
    let mut out = out_buffer();
    // SAFETY: `out` is writable and aligned.
    let rc = unsafe { lpq_last_error(&mut out) };
    if rc != 0 {
        finding("medium", format!("lpq_last_error returned {rc}"));
    }
    String::from_utf8(unsafe { take(out) })
        .unwrap_or_else(|_| finding("low", "lpq_last_error is not UTF-8"))
}

/// Checks a call's code and its error message, which it returns: 0 leaves none, 1 leaves one, and 2 (a caught panic)
/// is a finding. Reading the message clears it (`lpq_last_error` succeeds).
pub fn check(rc: i32, call: &str) -> String {
    let error = last_error();
    match rc {
        0 if error.is_empty() => {}
        0 => finding(
            "low",
            format!("{call} succeeded with an error message: {error}"),
        ),
        1 if !error.is_empty() => {}
        1 => finding("low", format!("{call} failed without an error message")),
        2 => finding("medium", format!("{call} panicked: {error}")),
        _ => finding("medium", format!("{call} returned {rc}: {error}")),
    }
    error
}

/// An output buffer the callee must overwrite: it starts as garbage.
pub fn out_buffer() -> LpqBuffer {
    // SAFETY: any bytes are a valid `LpqBuffer` (a pointer and a length), and the callee only writes it.
    let mut out = MaybeUninit::<LpqBuffer>::uninit();
    unsafe {
        std::ptr::write_bytes(out.as_mut_ptr().cast::<u8>(), 0xA5, size_of::<LpqBuffer>());
        out.assume_init()
    }
}

/// The bytes of a buffer the library returned, which this frees.
///
/// # Safety
/// `buffer` came from the library and was not freed.
pub unsafe fn take(buffer: LpqBuffer) -> Vec<u8> {
    if buffer.len != 0 && buffer.data.is_null() {
        finding(
            "medium",
            format!("a returned buffer of {} bytes is null", buffer.len),
        );
    }
    let bytes = if buffer.len == 0 {
        Vec::new()
    } else {
        std::slice::from_raw_parts(buffer.data, buffer.len).to_vec()
    };
    lpq_buffer_free(buffer.data, buffer.len);
    bytes
}

const PAGE: usize = 4096;

/// Bytes on read-only pages between two inaccessible ones, flush against the upper guard or, with `at_start`, the
/// lower: a read past either end, or any write, faults. An empty one points at the lower guard page itself.
pub struct Guarded {
    map: *mut u8,
    map_len: usize,
    pub ptr: *const u8,
    pub len: usize,
}

impl Guarded {
    pub fn new(data: &[u8], at_start: bool) -> Self {
        let pages = data.len().div_ceil(PAGE).max(1);
        let map_len = (pages + 2) * PAGE;
        // SAFETY: an anonymous private mapping, then protections on whole pages inside it.
        unsafe {
            let map = libc::mmap(
                std::ptr::null_mut(),
                map_len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANONYMOUS,
                -1,
                0,
            );
            assert!(map != libc::MAP_FAILED, "mmap of {map_len} bytes");
            let map = map.cast::<u8>();
            let body = map.add(PAGE);
            let ptr = if data.is_empty() {
                map
            } else if at_start {
                body
            } else {
                body.add(pages * PAGE - data.len())
            };
            if !data.is_empty() {
                std::ptr::copy_nonoverlapping(data.as_ptr(), ptr, data.len());
            }
            assert_eq!(libc::mprotect(map.cast(), PAGE, libc::PROT_NONE), 0);
            assert_eq!(
                libc::mprotect(body.cast(), pages * PAGE, libc::PROT_READ),
                0
            );
            assert_eq!(
                libc::mprotect(body.add(pages * PAGE).cast(), PAGE, libc::PROT_NONE),
                0
            );
            Self {
                map,
                map_len,
                ptr,
                len: data.len(),
            }
        }
    }
}

impl Drop for Guarded {
    fn drop(&mut self) {
        // SAFETY: the mapping `new` made.
        unsafe { libc::munmap(self.map.cast(), self.map_len) };
    }
}

/// An input argument: guarded bytes, or a null pointer with a length.
pub struct Arg {
    _guarded: Option<Guarded>,
    pub ptr: *const u8,
    pub len: usize,
}

impl Arg {
    pub fn of(data: &[u8], at_start: bool) -> Self {
        let guarded = Guarded::new(data, at_start);
        Self {
            ptr: guarded.ptr,
            len: guarded.len,
            _guarded: Some(guarded),
        }
    }
    pub fn null(len: usize) -> Self {
        Self {
            _guarded: None,
            ptr: std::ptr::null(),
            len,
        }
    }
    /// `data` guarded, or, one time in 16, a null pointer with its length.
    pub fn draw(input: &mut Input, data: &[u8]) -> Self {
        if input.chance(16) {
            Self::null(data.len())
        } else {
            Self::of(data, input.chance(128))
        }
    }
    /// Whether the library must refuse it as null.
    pub fn is_null_with_bytes(&self) -> bool {
        self.ptr.is_null() && self.len != 0
    }
}

/// A leanXMSS or leanSPHINCS signature with its public key and message.
#[derive(Clone)]
pub struct Signed {
    pub public_key: [u8; 40],
    pub message: [u8; 40],
    pub signature: Vec<u8>,
}

/// An honest aggregate: its bytes and what it proves, each list sorted.
#[derive(Clone)]
pub struct Honest {
    pub bytes: Vec<u8>,
    pub xmss: Vec<[u8; 80]>,
    pub sphincs: Vec<[u8; 80]>,
    pub statements: Vec<[u8; 40]>,
    pub da: Option<[u8; 40]>,
}

pub struct Fixtures {
    pub xmss_seed: [u8; 32],
    pub xmss_b: u32,
    pub xmss: Vec<Signed>,
    pub sphincs_seed: [u8; 32],
    pub sphincs: Vec<Signed>,
    /// A leanPCS claim at 16 variables and its opening proof.
    pub leanpcs: (Vec<u8>, Vec<u8>),
    pub blob: Vec<u8>,
    /// A leaf with two leanXMSS and one leanSPHINCS signatures, the leanPCS opening and the blob, then a node over it
    /// with one more leanXMSS signature.
    pub aggregates: Vec<Honest>,
}

/// The prover's thread count in this process, set once: `LPQ_ABI_FUZZ_THREADS`, 1 by default.
pub fn threads() -> usize {
    static THREADS: OnceLock<usize> = OnceLock::new();
    *THREADS.get_or_init(|| {
        let threads = std::env::var("LPQ_ABI_FUZZ_THREADS")
            .ok()
            .and_then(|t| t.parse().ok())
            .unwrap_or(1);
        let rc = lpq_setup(threads);
        assert_eq!(rc, 0, "lpq_setup({threads}): {}", last_error());
        threads
    })
}

/// A deterministic stream of bytes: SplitMix64.
pub fn pseudo_random(seed: u64, len: usize) -> Vec<u8> {
    let mut state = seed;
    let mut out = Vec::with_capacity(len + 8);
    while out.len() < len {
        state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        out.extend_from_slice(&(z ^ (z >> 31)).to_le_bytes());
    }
    out.truncate(len);
    out
}

fn arr<const N: usize>(bytes: &[u8]) -> [u8; N] {
    bytes.try_into().expect("fixture length")
}

/// The fixtures, read from `LPQ_ABI_FUZZ_CACHE` (`abi-fuzz-cache` by default) or built and written there. Building
/// proves two aggregates: run one process first with `LPQ_ABI_FUZZ_THREADS` set to build them on more threads.
pub fn fixtures() -> &'static Fixtures {
    static FIXTURES: OnceLock<Fixtures> = OnceLock::new();
    FIXTURES.get_or_init(|| {
        threads();
        let dir = PathBuf::from(
            std::env::var("LPQ_ABI_FUZZ_CACHE").unwrap_or_else(|_| "abi-fuzz-cache".into()),
        );
        let path = dir.join(format!("fixtures-v{}.bin", lpq_protocol_version()));
        if let Ok(bytes) = std::fs::read(&path) {
            if let Some(fixtures) = decode(&bytes) {
                return fixtures;
            }
        }
        let fixtures = build();
        std::fs::create_dir_all(&dir).expect("the cache directory");
        let tmp = dir.join(format!("fixtures.{}.tmp", std::process::id()));
        std::fs::write(&tmp, encode(&fixtures)).expect("write the fixtures");
        std::fs::rename(&tmp, &path).expect("move the fixtures");
        fixtures
    })
}

fn build() -> Fixtures {
    use lean_pq::{da, leanpcs, sphincs, xmss};
    let xmss_seed = arr(&pseudo_random(1, 32));
    let xmss_b = 3;
    let key = xmss::SecretKey::pruned(xmss_seed, xmss_b).expect("a pruned key");
    let xmss: Vec<Signed> = (0..4u32)
        .map(|leaf| {
            let message = arr(&pseudo_random(100 + u64::from(leaf), 40));
            let signature = key.sign(&message, leaf).expect("sign").to_bytes().to_vec();
            Signed {
                public_key: key.public_key().to_bytes(),
                message,
                signature,
            }
        })
        .collect();
    let sphincs_seed = arr(&pseudo_random(2, 32));
    let key = sphincs::SecretKey::from_seed(sphincs_seed);
    let sphincs: Vec<Signed> = (0..2u64)
        .map(|i| {
            let message = arr(&pseudo_random(200 + i, 40));
            let signature = key.sign(&message).to_bytes().to_vec();
            Signed {
                public_key: key.public_key().to_bytes(),
                message,
                signature,
            }
        })
        .collect();
    let words: Vec<u64> = pseudo_random(3, 8 << 16)
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(arr(c)))
        .collect();
    let committed = leanpcs::commit(words).expect("commit");
    let (claim, opening_proof) = committed.open(&pseudo_random(4, 24 * 16)).expect("open");
    let blob = pseudo_random(5, da::BLOB_LEN);
    let matrix = da::BlobMatrix::build(&[&blob]).expect("a blob matrix");
    let raw = |signed: &[Signed]| -> Vec<(xmss::PublicKey, [u8; 40], xmss::Signature)> {
        signed
            .iter()
            .map(|s| {
                (
                    xmss::PublicKey::from_bytes(&s.public_key).unwrap(),
                    s.message,
                    xmss::Signature::from_bytes(&s.signature).unwrap(),
                )
            })
            .collect()
    };
    let sphincs_raw: Vec<_> = sphincs[..1]
        .iter()
        .map(|s| {
            (
                sphincs::PublicKey::from_bytes(&s.public_key).unwrap(),
                s.message,
                sphincs::Signature::from_bytes(&s.signature).unwrap(),
            )
        })
        .collect();
    let leaf = lean_pq::aggregate(
        &[],
        &raw(&xmss[..2]),
        &sphincs_raw,
        &[(claim.clone(), opening_proof.clone())],
        Some(&matrix),
        2,
    )
    .expect("the leaf aggregates");
    let node = lean_pq::aggregate(&[&leaf], &raw(&xmss[2..3]), &[], &[], None, 1)
        .expect("the node aggregates");
    let honest = |aggregate: &lean_pq::Aggregate| {
        let claims = |list: Vec<([u8; 40], [u8; 40])>| -> Vec<[u8; 80]> {
            list.into_iter()
                .map(|(k, m)| arr(&[k, m].concat()))
                .collect()
        };
        Honest {
            bytes: aggregate.to_bytes(),
            xmss: claims(
                aggregate
                    .xmss_claims()
                    .into_iter()
                    .map(|(k, m)| (k.to_bytes(), m))
                    .collect(),
            ),
            sphincs: claims(
                aggregate
                    .sphincs_claims()
                    .into_iter()
                    .map(|(k, m)| (k.to_bytes(), m))
                    .collect(),
            ),
            statements: aggregate.leanpcs_statements(),
            da: aggregate.da_commitment(),
        }
    };
    Fixtures {
        xmss_seed,
        xmss_b,
        xmss,
        sphincs_seed,
        sphincs,
        leanpcs: (claim.to_bytes(), opening_proof),
        blob,
        aggregates: vec![honest(&leaf), honest(&node)],
    }
}

fn put(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(bytes);
}

fn encode(f: &Fixtures) -> Vec<u8> {
    let mut out = Vec::new();
    put(&mut out, &f.xmss_seed);
    put(&mut out, &f.xmss_b.to_le_bytes());
    put(&mut out, &f.sphincs_seed);
    for list in [&f.xmss, &f.sphincs] {
        put(&mut out, &(list.len() as u64).to_le_bytes());
        for s in list {
            put(&mut out, &s.public_key);
            put(&mut out, &s.message);
            put(&mut out, &s.signature);
        }
    }
    put(&mut out, &f.leanpcs.0);
    put(&mut out, &f.leanpcs.1);
    put(&mut out, &f.blob);
    put(&mut out, &(f.aggregates.len() as u64).to_le_bytes());
    for a in &f.aggregates {
        put(&mut out, &a.bytes);
        put(&mut out, &a.xmss.concat());
        put(&mut out, &a.sphincs.concat());
        put(&mut out, &a.statements.concat());
        put(&mut out, a.da.as_ref().map_or(&[][..], |d| &d[..]));
    }
    out
}

fn decode(mut bytes: &[u8]) -> Option<Fixtures> {
    let mut get = || -> Option<Vec<u8>> {
        let (len, rest) = bytes.split_first_chunk::<8>()?;
        let (item, rest) =
            rest.split_at_checked(usize::try_from(u64::from_le_bytes(*len)).ok()?)?;
        bytes = rest;
        Some(item.to_vec())
    };
    let count = |v: Vec<u8>| usize::try_from(u64::from_le_bytes(v.try_into().ok()?)).ok();
    let xmss_seed = get()?.try_into().ok()?;
    let xmss_b = u32::from_le_bytes(get()?.try_into().ok()?);
    let sphincs_seed = get()?.try_into().ok()?;
    let mut lists = Vec::new();
    for _ in 0..2 {
        let n = count(get()?)?;
        let mut list = Vec::new();
        for _ in 0..n {
            list.push(Signed {
                public_key: get()?.try_into().ok()?,
                message: get()?.try_into().ok()?,
                signature: get()?,
            });
        }
        lists.push(list);
    }
    let leanpcs = (get()?, get()?);
    let blob = get()?;
    let n = count(get()?)?;
    let mut aggregates = Vec::new();
    for _ in 0..n {
        let bytes = get()?;
        let records = |v: Vec<u8>| v.chunks_exact(80).map(arr).collect::<Vec<[u8; 80]>>();
        let xmss = records(get()?);
        let sphincs = records(get()?);
        let statements = get()?.chunks_exact(40).map(arr).collect();
        let da = get()?;
        let da = if da.is_empty() {
            None
        } else {
            Some(da.try_into().ok()?)
        };
        aggregates.push(Honest {
            bytes,
            xmss,
            sphincs,
            statements,
            da,
        });
    }
    let sphincs = lists.pop()?;
    let xmss = lists.pop()?;
    Some(Fixtures {
        xmss_seed,
        xmss_b,
        xmss,
        sphincs_seed,
        sphincs,
        leanpcs,
        blob,
        aggregates,
    })
}

/// Edits `bytes` as the input says: bit flips, byte writes, a truncation, an extension, a splice from `other`.
pub fn mutate(input: &mut Input, bytes: &mut Vec<u8>, other: &[u8]) {
    for _ in 0..=input.below(3) {
        match input.below(8) {
            0..=2 if !bytes.is_empty() => {
                let at = input.below(bytes.len());
                bytes[at] ^= 1 << input.below(8);
            }
            3 if !bytes.is_empty() => {
                let at = input.below(bytes.len());
                bytes[at] = input.byte();
            }
            4 if !bytes.is_empty() => {
                // Near the front: headers and lengths.
                let at = input.below(bytes.len().min(64));
                bytes[at] = input.pick(&[0, 1, 0x7f, 0x80, 0xff]);
            }
            5 => {
                let keep = input.below(bytes.len() + 1);
                bytes.truncate(keep);
            }
            6 => {
                let extra = input.below(64) + 1;
                bytes.extend(input.bytes(extra));
            }
            _ if !other.is_empty() && !bytes.is_empty() => {
                let at = input.below(bytes.len());
                let from = input.below(other.len());
                let len = (input.below(64) + 1)
                    .min(bytes.len() - at)
                    .min(other.len() - from);
                bytes[at..at + len].copy_from_slice(&other[from..from + len]);
            }
            _ => {}
        }
    }
}

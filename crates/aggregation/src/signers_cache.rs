//! Deterministic benchmark and test signers, generated on the given prover's pool and cached in memory and on disk,
//! one file per scheme and message id, each signer stored as its public key then its signature.
//!
//! Loaded signers are verified, so a change to the scheme regenerates them from the first that no longer verifies; a
//! change that leaves them valid bumps `VERSION`.

use std::collections::BTreeMap;
use std::collections::hash_map::DefaultHasher;
use std::fs;
use std::hash::{Hash, Hasher};
use std::io::{Read, Write};
use std::ops::Range;
use std::path::PathBuf;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use dispatch::TieredProver;
use isa::{pretty_f64, pretty_integer};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_xmss::*;
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};

/// A cached leanXMSS signer, as the aggregation API takes it: the key, the message it signed, the signature.
pub type LeanXmssSigner = (LeanXmssPublicKey, Message, LeanXmssSignature);

/// A cached leanSPHINCS signer, one key each, with the message it signed.
pub type LeanSphincsSigner = (LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature);

/// Bumped by a change to the signers that leaves the cached ones valid.
pub const VERSION: u32 = 10;

/// `b` of every cached leanXMSS key: one leaf index per message id.
const PRUNING: u32 = 4;

/// Message ids are below this.
const MESSAGE_IDS: u32 = 1 << PRUNING;

/// The leaf index at which signer `k` signs the message of `message_id`: one of its key's for each message id, and
/// not that of the next `MESSAGE_IDS - 1` signers.
fn leaf_index_of(k: usize, message_id: u32) -> LeafIndex {
    (k as u32 + message_id) % MESSAGE_IDS
}

/// The message [`get_signers`] signs.
pub fn message() -> Message {
    std::array::from_fn(|i| (i * 5 + 1) as u8)
}

/// The message of cache `message_id`: distinct per id, and exactly [`message`] at 0.
pub(crate) fn message_for(message_id: u32) -> Message {
    let mut msg = message();
    for (byte, delta) in msg.iter_mut().zip(message_id.to_le_bytes()) {
        *byte ^= delta;
    }
    msg
}

/// Signer `k`'s key, pruned at [`PRUNING`]: the full key is too slow to generate. Generated on the calling thread, a
/// task of the prover's pool.
fn signer_key(k: usize) -> eth_xmss_vrf::xmss::SecretKey {
    let mut seed = [10; 32];
    seed[..8].copy_from_slice(&(k as u64).to_le_bytes());
    let one_thread = eth_xmss_vrf::KeygenOptions::new().with_threads(std::num::NonZeroUsize::MIN);
    eth_xmss_vrf::xmss::SecretKey::from_seed_with_options(&seed, PRUNING, one_thread).expect("a pruning up to 32")
}

/// Signer `k`'s public key.
fn signer_public_key(key: &eth_xmss_vrf::xmss::SecretKey) -> LeanXmssPublicKey {
    LeanXmssPublicKey::from_bytes(&key.public_key().to_bytes())
}

/// The first `n` cached signers of [`message`], generated if not cached.
pub fn get_signers(n: usize) -> Vec<LeanXmssSigner> {
    get_signers_for(n, 0)
}

/// The first `n` cached signers of cache `message_id`, each with a key of its own, which signs the cache's message at
/// leaf index [`leaf_index_of`]: one cache file per message id, the keys the same across them.
pub(crate) fn get_signers_for(n: usize, message_id: u32) -> Vec<LeanXmssSigner> {
    static POOLS: Mutex<BTreeMap<u32, Vec<LeanXmssSigner>>> = Mutex::new(BTreeMap::new());
    assert!(
        message_id < MESSAGE_IDS,
        "message id {message_id} is not below {MESSAGE_IDS}"
    );
    let message = message_for(message_id);
    cached(
        POOLS.lock().unwrap().entry(message_id).or_default(),
        n,
        // Key 0's public key, so that a new key derivation starts a new file.
        || cache_path("lean_xmss", (signer_public_key(&signer_key(0)).to_bytes(), message_id)),
        PUB_KEY_SIZE + SIG_SIZE,
        |earlier, record| {
            let (pk, sig) = record.split_at(PUB_KEY_SIZE);
            let pk = LeanXmssPublicKey::from_bytes(pk.try_into().unwrap());
            let sig = LeanXmssSignature::from_bytes(sig.try_into().unwrap());
            let valid = sig.leaf_index() == leaf_index_of(earlier.len(), message_id) && verify(&pk, &message, &sig);
            valid.then_some((pk, message, sig))
        },
        |(pk, _, sig)| [&pk.to_bytes()[..], &sig.to_bytes()].concat(),
        |range| {
            progress("leanXMSS signatures", range, |index| {
                let sk = signer_key(index);
                let signature = sk
                    .sign(&message, leaf_index_of(index, message_id))
                    .expect("a leaf index of the key");
                (
                    signer_public_key(&sk),
                    message,
                    LeanXmssSignature::from_bytes(&signature.to_bytes()),
                )
            })
        },
    )
}

/// Signer `index`'s own message, distinct from every other's and from the leanXMSS ones, so a test that mixed them
/// up would fail rather than pass.
fn lean_sphincs_message(index: usize) -> lean_sphincs::Message {
    let mut msg = [0xC5; lean_sphincs::MESSAGE_LEN];
    msg[..8].copy_from_slice(&(index as u64).to_le_bytes());
    msg
}

fn lean_sphincs_signer(index: usize) -> LeanSphincsSigner {
    let secret_key: lean_sphincs::SecretKey = StdRng::seed_from_u64(0x5F1A_C500 ^ index as u64).random();
    let key = lean_sphincs::LeanSphincsExpandedSecretKey::new(&secret_key);
    let message = lean_sphincs_message(index);
    (key.public_key(), message, key.sign(&message))
}

/// The first `n` cached leanSPHINCS signers, generated if not cached.
pub fn get_lean_sphincs_signers(n: usize) -> Vec<LeanSphincsSigner> {
    static POOL: Mutex<Vec<LeanSphincsSigner>> = Mutex::new(Vec::new());
    cached(
        &mut POOL.lock().unwrap(),
        n,
        // Signer 0, so that a change to the scheme starts a new file.
        || {
            let (pk, _, sig) = lean_sphincs_signer(0);
            cache_path("lean_sphincs", (pk.to_bytes(), sig.to_bytes()))
        },
        lean_sphincs::PUB_KEY_SIZE + lean_sphincs::SIG_SIZE,
        |earlier, record| {
            let (pk, sig) = record.split_at(lean_sphincs::PUB_KEY_SIZE);
            let pk = LeanSphincsPublicKey::from_bytes(pk.try_into().unwrap());
            let sig = LeanSphincsSignature::from_bytes(sig.try_into().unwrap());
            let message = lean_sphincs_message(earlier.len());
            lean_sphincs::verify(&pk, &message, &sig).then_some((pk, message, sig))
        },
        |(pk, _, sig)| [&pk.to_bytes()[..], &sig.to_bytes()].concat(),
        |range| progress("leanSPHINCS signatures", range, lean_sphincs_signer),
    )
}

/// `f` over `range` on the prover's pool, with a progress line naming `what`.
fn progress<T: Send>(what: &str, range: Range<usize>, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let (total, started, done) = (range.len(), Instant::now(), AtomicUsize::new(0));
    let generated = TieredProver::map_collect(total, |k| {
        let generated = f(range.start + k);
        let done = done.fetch_add(1, Ordering::Relaxed) + 1;
        print!(
            "\r  generating {what}: {}/{}",
            pretty_integer(done),
            pretty_integer(total)
        );
        let _ = std::io::stdout().flush();
        generated
    });
    println!(
        "\r  generated {} {what} in {} s                              ",
        pretty_integer(total),
        pretty_f64(started.elapsed().as_secs_f64())
    );
    generated
}

fn cache_path(scheme: &str, fingerprint: impl Hash) -> PathBuf {
    let mut hasher = DefaultHasher::new();
    (VERSION, fingerprint).hash(&mut hasher);
    let name = format!(
        "../../target/signers-cache/{scheme}_signers_{:016x}.bin",
        hasher.finish()
    );
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(name)
}

/// The first `n` signers of `pool`, extended first from the file at `path`, at most `n` records of `record` bytes that
/// `load` reads (given the signers before it, rejecting a stale one and all after it), then by `generate` on the
/// indices still missing, the file then written anew with `save`.
fn cached<S: Clone>(
    pool: &mut Vec<S>,
    n: usize,
    path: impl FnOnce() -> PathBuf,
    record: usize,
    load: impl Fn(&[S], &[u8]) -> Option<S>,
    save: impl Fn(&S) -> Vec<u8>,
    generate: impl FnOnce(Range<usize>) -> Vec<S>,
) -> Vec<S> {
    if pool.len() < n {
        let path = path();
        let mut disk = Vec::new();
        let mut bytes = Vec::new();
        if let Ok(file) = fs::File::open(&path) {
            // Only the signers asked for: the file can hold far more.
            let _ = file.take((n * record) as u64).read_to_end(&mut bytes);
        }
        for bytes in bytes.chunks_exact(record) {
            let Some(signer) = load(&disk, bytes) else {
                eprintln!(
                    "warning: signers cache {} is stale at signer {}; regenerating from there",
                    path.display(),
                    disk.len()
                );
                break;
            };
            disk.push(signer);
        }
        if disk.len() > pool.len() {
            *pool = disk;
        }
        if pool.len() < n {
            pool.extend(generate(pool.len()..n));
            let bytes: Vec<u8> = pool.iter().flat_map(save).collect();
            if let Err(error) = fs::create_dir_all(path.parent().unwrap()).and_then(|()| fs::write(&path, bytes)) {
                eprintln!("warning: could not write signers cache {}: {error}", path.display());
            }
        }
    }
    pool[..n].to_vec()
}

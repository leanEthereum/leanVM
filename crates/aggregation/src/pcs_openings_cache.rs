//! Deterministic leanPCS openings for tests, one of each size, cached on disk: an opening of the largest sizes takes
//! much time and memory to prove.
//!
//! The openings are in the directory `PCS_OPENINGS_CACHE` names, `target/pcs-openings-cache` if the variable is not
//! set. The file `n<n>.bin` holds the tag `VERSION` as four little-endian bytes, the claim's `90 + 24 n` bytes
//! ([`PcsClaim::encode`]), then the proof, to the end of the file.
//!
//! A loaded opening is verified, so a change to leanPCS that rejects it regenerates it. A change to the openings that
//! leaves them valid bumps `VERSION`.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, PoisonError};

use lean_pcs_verifier::{LOG_INV_RATE, MAX_VARIABLES, MIN_VARIABLES, PcsClaim, config, verify};
use primitives::field::{F64, F192};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use verifier::E;

/// The tag of a cache file.
const VERSION: u32 = 1;

/// The words and the point of the opening of `2^n` words are drawn from [`StdRng`] seeded with `SEED + n`.
const SEED: u64 = 0x1EA2_9C50_0000_0000;

/// An opening of `2^n` words and its claim, loaded from the cache, or proved and cached.
///
/// The words are `2^n` words of a generator seeded from `n`, in order, and the point is the next `n` elements of `E`,
/// each of three words, its coefficient of `1` first.
///
/// Proving dispatches on the prover's thread pool: do not call this from a task of the pool.
///
/// # Panics
///
/// If `n` is not from [`MIN_VARIABLES`] to [`MAX_VARIABLES`].
pub fn pcs_opening(n: usize) -> (PcsClaim, Vec<u8>) {
    let dir = std::env::var_os("PCS_OPENINGS_CACHE").map_or_else(
        || Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/pcs-openings-cache"),
        PathBuf::from,
    );
    cached(&dir, n)
}

/// [`pcs_opening`] in the directory `dir`.
fn cached(dir: &Path, n: usize) -> (PcsClaim, Vec<u8>) {
    assert!(
        config(n, LOG_INV_RATE).is_some(),
        "n is from {MIN_VARIABLES} to {MAX_VARIABLES}"
    );
    // One proof at a time in this process, for its memory.
    static LOCK: Mutex<()> = Mutex::new(());
    let _lock = LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let path = dir.join(format!("n{n}.bin"));
    if let Ok(bytes) = fs::read(&path) {
        if let Some(opening) = load(&bytes, n) {
            return opening;
        }
        eprintln!("warning: the opening in {} is stale, proving anew", path.display());
    }
    let (claim, proof) = prove(n);
    let bytes = [&VERSION.to_le_bytes()[..], &claim.encode(), &proof].concat();
    // A rename, so that another process reads a whole file or none.
    let temporary = dir.join(format!("n{n}.bin.{}.tmp", std::process::id()));
    let written = fs::create_dir_all(dir)
        .and_then(|()| fs::write(&temporary, bytes))
        .and_then(|()| fs::rename(&temporary, &path));
    if let Err(error) = written {
        let _ = fs::remove_file(&temporary);
        eprintln!("warning: could not write {}: {error}", path.display());
    }
    (claim, proof)
}

/// The claim and the proof of a cache file, if the file is of this version and holds an opening of `2^n` words that
/// verifies.
fn load(bytes: &[u8], n: usize) -> Option<(PcsClaim, Vec<u8>)> {
    let (claim, proof) = bytes
        .strip_prefix(&VERSION.to_le_bytes())?
        .split_at_checked(90 + 24 * n)?;
    let claim = PcsClaim::decode(claim)?;
    (claim.n() == n && verify(&claim, proof)).then(|| (claim, proof.to_vec()))
}

fn prove(n: usize) -> (PcsClaim, Vec<u8>) {
    let mut rng = StdRng::seed_from_u64(SEED + n as u64);
    let words = (0..1usize << n).map(|_| F64(rng.random())).collect();
    let point: Vec<E> = (0..n)
        .map(|_| E::from(F192::new(rng.random(), rng.random(), rng.random())))
        .collect();
    lean_pcs_prover::open(lean_pcs_prover::commit(words), &point)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A first call writes the file of the doc's format, a second reads it, and a changed or truncated file is proved
    /// anew, to the same opening.
    #[test]
    fn an_opening_of_2_16_words_is_cached() {
        let dir = std::env::temp_dir().join(format!("pcs-openings-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let opening = cached(&dir, 16);
        let (claim, proof) = &opening;
        assert_eq!(claim.n(), 16);
        assert!(verify(claim, proof));
        let path = dir.join("n16.bin");
        let file = fs::read(&path).expect("the cache file");
        assert_eq!(file, [&1u32.to_le_bytes()[..], &claim.encode(), proof].concat());
        assert_eq!(cached(&dir, 16), opening);

        let mut changed = file.clone();
        *changed.last_mut().unwrap() ^= 1;
        for bad in [&changed[..], &file[..100]] {
            assert!(load(bad, 16).is_none());
            fs::write(&path, bad).unwrap();
            assert_eq!(cached(&dir, 16), opening);
            assert_eq!(fs::read(&path).unwrap(), file);
        }
        fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    #[ignore = "proves up to 2^32 words, which takes tens of GB of memory and much time"]
    fn an_opening_of_every_size_verifies() {
        for n in MIN_VARIABLES..=MAX_VARIABLES {
            let (claim, proof) = pcs_opening(n);
            assert_eq!(claim.n(), n);
            assert!(verify(&claim, &proof), "n = {n}");
            println!("n = {n}: a proof of {} bytes", proof.len());
        }
    }
}

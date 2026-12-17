//! leanSPHINCS signing on a Metal GPU with today's secrets against `kdf6`, six secrets per SHAKE256 call: validated
//! against `lean_sphincs`, then timed. See README.md.

// Elsewhere it only says it needs a Metal GPU.
#![cfg_attr(not(target_os = "macos"), allow(dead_code, unused_imports))]

#[cfg(target_os = "macos")]
mod gpu;

use lean_sphincs::internals::*;
use lean_sphincs::{
    KEPT_HEIGHT, LeanSphincsPublicKey, LeanSphincsSignature, MESSAGE_LEN, Message, SIG_SIZE, SecretKey, verify,
};

/// The secret derivation of one-time keys and FORS trees.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Kdf {
    /// One SHAKE256 call per key or tree, read to all its secrets.
    Today,
    /// Calls of six secrets, call `j` under word3 `base + 6 j`, read to `6 n` bytes (the last to `4 n`).
    Kdf6,
}

impl Kdf {
    const BOTH: [Kdf; 2] = [Kdf::Today, Kdf::Kdf6];

    fn name(self) -> &'static str {
        match self {
            Kdf::Today => "today",
            Kdf::Kdf6 => "kdf6",
        }
    }
}

/// `PK.seed | SK.prf` from the seed, as `lean_sphincs` derives them.
pub fn key_values(sk_seed: &SecretKey) -> (PkSeed, [u8; 32]) {
    let mut prefix = [0u8; N];
    prefix[..11].copy_from_slice(b"leanSPHINCS");
    prefix[N - 1] = KEPT_HEIGHT as u8;
    let mut out = [0; N + 32];
    keccak256::shake256(
        &[&prefix, &adrs(0, 0, keccak256::ADRS_KEYS, 0, 0, 0), sk_seed],
        &mut out,
    );
    (*out.first_chunk().unwrap(), *out[N..].first_chunk().unwrap())
}

/// The secrets of a key or tree by the README's formula for `kdf`, with the one-call SHAKE256: `adrs(w3)` the address
/// of word3 `w3`, `base` its first secret's word3.
fn derive(kdf: Kdf, pk: &PkSeed, seed: &SecretKey, adrs: impl Fn(u32) -> Adrs, base: u32, out: &mut [Digest]) {
    match kdf {
        Kdf::Today => keccak256::shake256(&[pk, &adrs(base), seed], out.as_flattened_mut()),
        Kdf::Kdf6 => {
            for (j, six) in out.chunks_mut(6).enumerate() {
                keccak256::shake256(&[pk, &adrs(base + 6 * j as u32), seed], six.as_flattened_mut());
            }
        }
    }
}

/// A key's top tree as `TopTree::build` builds it, its one-time keys' secrets by `kdf`: the kept subtree's levels,
/// the surrogates above it, the root.
pub struct Top {
    levels: Vec<Vec<Digest>>,
    surrogates: [Digest; LAYER_HEIGHTS[LAYERS - 1] - KEPT_HEIGHT],
    pub root: Digest,
}

impl Top {
    fn build(kdf: Kdf, pk: &PkSeed, seed: &SecretKey) -> Self {
        let top = OtsKey::of_index(LAYERS - 1, 0);
        let leaves = (0..1u32 << KEPT_HEIGHT).map(|leaf| {
            let key = OtsKey { leaf, ..top };
            let mut s = [[0u8; N]; V];
            derive(kdf, pk, seed, |w3| key.adrs(ADRS_WOTS_PRF, 0, w3), 0, &mut s);
            wots_pk(
                pk,
                &key,
                &core::array::from_fn(|i| chain(pk, &key, i, 0, CHAIN_LEN - 1, s[i])),
            )
        });
        let mut levels = vec![leaves.collect::<Vec<_>>()];
        for z in 1..=KEPT_HEIGHT {
            let pairs = levels[z - 1].as_chunks::<2>().0.iter().enumerate();
            levels.push(pairs.map(|(i, pair)| tree_node(pk, &top, z, i as u32, pair)).collect());
        }
        let mut surrogates = [[0; N]; LAYER_HEIGHTS[LAYERS - 1] - KEPT_HEIGHT];
        keccak256::shake256(
            &[pk, &top.adrs(ADRS_SURROGATE, 0, 0), seed],
            surrogates.as_flattened_mut(),
        );
        let root = (KEPT_HEIGHT + 1..)
            .zip(&surrogates)
            .fold(levels[KEPT_HEIGHT][0], |root, (z, s)| {
                tree_node(pk, &top, z, 0, &[root, *s])
            });
        Self {
            levels,
            surrogates,
            root,
        }
    }

    /// The path from kept leaf `leaf` up: the kept levels' siblings, then the surrogates.
    pub fn path(&self, leaf: u32) -> [Digest; LAYER_HEIGHTS[LAYERS - 1]] {
        let mut path = [[0; N]; LAYER_HEIGHTS[LAYERS - 1]];
        for (z, node) in path[..KEPT_HEIGHT].iter_mut().enumerate() {
            *node = self.levels[z][(leaf as usize >> z) ^ 1];
        }
        path[KEPT_HEIGHT..].copy_from_slice(&self.surrogates);
        path
    }
}

/// A distinct message per `i`.
fn message(i: u64) -> Message {
    let mut m = [0xa5; MESSAGE_LEN];
    m[..8].copy_from_slice(&i.to_le_bytes());
    m
}

/// `median [min, p90]` of `v`.
fn stats(v: &[f64]) -> String {
    let mut v = v.to_vec();
    v.sort_by(f64::total_cmp);
    let at = |q: f64| v[((v.len() - 1) as f64 * q).round() as usize];
    format!("{:.3} [{:.3}, {:.3}]", at(0.5), v[0], at(0.9))
}

fn median(v: &[f64]) -> f64 {
    let mut v = v.to_vec();
    v.sort_by(f64::total_cmp);
    v[v.len() / 2]
}

/// Every signature of `sigs` (of `msgs`) verifies under `pk`, and single-byte corruptions do not.
fn check_verifies(pk: &[u8; 2 * N], msgs: &[Message], sigs: &[[u8; SIG_SIZE]], what: &str) {
    let pk = LeanSphincsPublicKey::from_bytes(pk);
    for (i, (m, sig)) in msgs.iter().zip(sigs).enumerate() {
        assert!(
            verify(&pk, m, &LeanSphincsSignature::from_bytes(sig)),
            "{what} signature {i} verifies"
        );
        for at in [5, N + 3, N + 17 * 220 - 1, SIG_SIZE - 1] {
            let mut bad = *sig;
            bad[at] ^= 1;
            assert!(
                !verify(&pk, m, &LeanSphincsSignature::from_bytes(&bad)),
                "{what} corruption at {at} fails"
            );
        }
    }
}

/// Every revealed secret of `sigs` (of `msgs`) from the README's formula for `kdf`, with the one-call SHAKE256: each
/// FORS secret and the FORS key its tree's formula secrets give, and each layer's one-time signature, each value its
/// formula secret walked to the digit the verifier reads, up to `root`.
fn check_formula(seed: &SecretKey, root: &Digest, msgs: &[Message], sigs: &[[u8; SIG_SIZE]], kdf: Kdf) {
    let (pk, _) = key_values(seed);
    let name = kdf.name();
    for (m, sig) in msgs.iter().zip(sigs) {
        let r: Digest = sig[..N].try_into().unwrap();
        let (idx, picked) = digest_fields(&keccak256::hash(&digest_input(&r, &pk, root, m)));
        let k0 = OtsKey::of_index(0, idx);
        let roots: [Digest; FORS_TREES] = core::array::from_fn(|c| {
            let mut secrets = vec![[0u8; N]; 1 << FORS_HEIGHT];
            let fors_prf = |w3| adrs(0, k0.tree, ADRS_FORS_PRF, k0.leaf, 0, w3);
            derive(kdf, &pk, seed, fors_prf, (c as u32) << FORS_HEIGHT, &mut secrets);
            let at = N + c * FORS_OPENING_SIZE;
            assert_eq!(sig[at..at + N], secrets[picked[c]], "{name}: revealed FORS secret");
            let mut level: Vec<Digest> = secrets
                .iter()
                .enumerate()
                .map(|(i, s)| fors_leaf(&pk, &k0, c, i as u32, s))
                .collect();
            for z in 1..=FORS_HEIGHT {
                let pairs = level.as_chunks::<2>().0.iter().enumerate();
                level = pairs
                    .map(|(i, pair)| fors_node(&pk, &k0, c, z, i as u32, pair))
                    .collect();
            }
            level[0]
        });
        let mut signed = fors_recover(&pk, &k0, &picked, sig_fors(&LeanSphincsSignature::from_bytes(sig)));
        assert_eq!(fors_pk(&pk, &k0, &roots), signed, "{name}: the FORS key");
        let mut at = N + FORS_TREES * FORS_OPENING_SIZE;
        for (layer, &height) in LAYER_HEIGHTS.iter().enumerate() {
            let key = OtsKey::of_index(layer, idx);
            let counter = u32::from_be_bytes(*sig[at..].first_chunk().unwrap());
            let values: [Digest; V] = core::array::from_fn(|i| *sig[at + 4 + N * i..].first_chunk().unwrap());
            let path: Vec<Digest> = (0..height)
                .map(|z| *sig[at + 4 + N * (V + z)..].first_chunk().unwrap())
                .collect();
            at += 4 + N * (V + height);
            let (x, leaf) = wots_leaf(&pk, &key, &signed, counter, &values).expect("a codeword");
            let mut secrets = [[0u8; N]; V];
            derive(kdf, &pk, seed, |w3| key.adrs(ADRS_WOTS_PRF, 0, w3), 0, &mut secrets);
            for i in 0..V {
                let walked = chain(&pk, &key, i, 0, x[i].into(), secrets[i]);
                assert_eq!(values[i], walked, "{name}: layer {layer} one-time value {i}");
            }
            signed = tree_fold(&pk, &key, leaf, &path);
        }
        assert_eq!(signed, *root, "{name}: the root");
    }
}

#[cfg(not(target_os = "macos"))]
fn main() {
    eprintln!("this benchmark needs a Metal GPU (macOS)");
}

#[cfg(target_os = "macos")]
fn main() {
    use std::time::Instant;

    let seed: SecretKey = core::array::from_fn(|i| (i * 7 + 1) as u8);
    let msgs: Vec<Message> = (0..20).map(|i| message(1 << 40 | i)).collect();
    let reference = lean_sphincs::LeanSphincsExpandedSecretKey::new(&seed);
    let (pk_seed, _) = key_values(&seed);
    let tops = Kdf::BOTH.map(|kdf| Top::build(kdf, &pk_seed, &seed));
    let pks: [[u8; 2 * N]; 2] = core::array::from_fn(|k| {
        let mut pk = [0; 2 * N];
        pk[..N].copy_from_slice(&pk_seed);
        pk[N..].copy_from_slice(&tops[k].root);
        pk
    });
    assert_eq!(
        pks[0],
        reference.public_key().to_bytes(),
        "today's top tree is lean_sphincs's"
    );
    let roots = tops.each_ref().map(|top| top.root);
    let gpu = gpu::GpuSigner::new(&seed, tops);
    println!("GPU {}", gpu.name());

    // Validation: today's signatures are lean_sphincs's; kdf6's verify; both carry their formula's secrets.
    for (i, m) in msgs.iter().enumerate() {
        assert_eq!(
            gpu.sign(Kdf::Today, m).0,
            reference.sign(m).to_bytes(),
            "today's signature {i} is lean_sphincs's"
        );
    }
    for (k, kdf) in Kdf::BOTH.into_iter().enumerate() {
        let sigs: Vec<_> = msgs.iter().map(|m| gpu.sign(kdf, m).0).collect();
        check_verifies(&pks[k], &msgs, &sigs, kdf.name());
        check_formula(&seed, &roots[k], &msgs, &sigs, kdf);
    }
    println!(
        "validation passed, {} messages: today's key and signatures = lean_sphincs's; kdf6's verify under its key, \
         corruptions fail; every revealed FORS secret and one-time value of both from the README's formula",
        msgs.len()
    );

    // Timing: the two derivations alternate sample by sample, the order flipping each time, after warm-up samples.
    let (n, warm) = (300, 100);
    let mut times = [[Vec::new(), Vec::new()], [Vec::new(), Vec::new()]];
    for i in 0..warm + n {
        for v in [i % 2, 1 - i % 2] {
            let m = message(1 << 20 | i as u64);
            let t = Instant::now();
            let (sig, gpu_s) = gpu.sign(Kdf::BOTH[v], &m);
            let wall = t.elapsed().as_secs_f64();
            assert!(verify(
                &LeanSphincsPublicKey::from_bytes(&pks[v]),
                &m,
                &LeanSphincsSignature::from_bytes(&sig)
            ));
            if i >= warm {
                times[0][v].push(wall * 1e3);
                times[1][v].push(gpu_s * 1e3);
            }
        }
    }
    println!("one signature, median [min, p90] of {n} each:");
    for (name, t) in [("wall ms", &times[0]), ("GPU ms", &times[1])] {
        println!(
            "  {name:8} today {}  kdf6 {}  {:+.1}%",
            stats(&t[0]),
            stats(&t[1]),
            100.0 * (median(&t[1]) / median(&t[0]) - 1.0)
        );
    }
}

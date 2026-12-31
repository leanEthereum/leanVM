//! leanXMSS: keys pruned at small `b` against the key and signatures the specification defines, built here: the public
//! key, and the signature at the first, the last or another leaf index, its randomizer the least admissible trial. Byte
//! forms and caches round-trip. A signature of another message, leaf index or key, or with chains opened at a digest
//! that is no codeword, is refused.

use super::reference::*;
use super::{all, honest, refuse};
use crate::{Ctx, Finding, Outcome, Source};
use lean_xmss::{LeanXmssExpandedSecretKey as Key, LeanXmssPublicKey, LeanXmssSignature, Message, sign, verify};

const V: usize = 80;
const TARGET_SUM: usize = 160;
const HEIGHT: u32 = 32;
const CONTEXT: &[u8] = b"leanXMSS:160-v1\0\0\0";

/// The key of `seed` pruned at `b`, as the specification derives it.
struct Spec {
    seed: [u8; 32],
    pp: Digest,
    sk_prf: [u8; 32],
    b: u32,
    leaves: Vec<Digest>,
}

impl Spec {
    fn new(seed: [u8; 32], b: u32) -> Self {
        let last = ((1u64 << b) - 1) as u32;
        let prefix = [&b"leanXMSS"[..], &[0; 8], &last.to_be_bytes()].concat();
        let keys = shake256(&[&prefix[..], &adrs(0, 0, KEYS, 0, 0, 0), &seed].concat(), 52);
        let (pp, sk_prf) = (keys[..20].try_into().unwrap(), keys[20..].try_into().unwrap());
        let mut spec = Self {
            seed,
            pp,
            sk_prf,
            b,
            leaves: Vec::new(),
        };
        spec.leaves = (0..=last)
            .map(|e| th(&pp, &adrs(0, 0, WOTS_PK, e, 0, 0), spec.open(e, &[3; V]).as_flattened()))
            .collect();
        spec
    }

    /// The chains of one-time key `e`, each at its digit of `x`.
    fn open(&self, e: u32, x: &[usize]) -> Vec<Digest> {
        let secrets = values(&[&self.pp, &adrs(0, 0, WOTS_PRF, e, 0, 0), &self.seed], V);
        let chains = secrets.into_iter().zip(x).enumerate();
        chains
            .map(|(i, (s, &d))| chain(&self.pp, 0, d, s, |j| adrs(0, 0, CHAIN, e, i as u32, j)))
            .collect()
    }

    /// The root, and the path of leaf `e`: the subtree's siblings, then a surrogate per level above it.
    fn root_and_path(&self, e: u32) -> (Digest, Vec<Digest>) {
        let tree = |z, j| adrs(0, 0, TREE, 0, z, j);
        let (mut root, mut path) = root_and_path(&self.pp, self.leaves.clone(), e as usize, tree);
        for z in self.b..HEIGHT {
            let surrogate = values(&[&self.pp, &adrs(0, 0, SURROGATE, 0, z, 1), &self.seed], 1)[0];
            root = th(&self.pp, &tree(z + 1, 0), &[root, surrogate].concat());
            path.push(surrogate);
        }
        (root, path)
    }

    fn digest(&self, r: &Digest, root: &Digest, e: u32, m: &Message) -> [u8; 32] {
        keccak256(&[r, &self.pp, root, &frame(CONTEXT), m, &e.to_be_bytes()])
    }

    /// The root, the signature of `m` at `e` as bytes, and the randomizer trials it took.
    fn sign(&self, m: &Message, e: u32) -> (Digest, Vec<u8>, u64) {
        let (root, path) = self.root_and_path(e);
        let first = keccak256(&[&self.sk_prf[..], &self.pp, &frame(CONTEXT), m, &e.to_be_bytes()]);
        let first = first[..20].try_into().unwrap();
        let (c, x) = (0..)
            .find_map(|c| {
                let x = digits(&self.digest(&plus(&first, c), &root, e, m), 2);
                (x.iter().sum::<usize>() == TARGET_SUM).then_some((c, x))
            })
            .unwrap();
        let chains = self.open(e, &x);
        let signature = [
            &e.to_be_bytes()[..],
            &plus(&first, c),
            chains.as_flattened(),
            path.as_flattened(),
        ];
        (root, signature.concat(), c + 1)
    }
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let b = if src.chance(1, 8) {
        src.range(9, 11)
    } else {
        src.below(9)
    } as u32;
    let seed = match src.below(4) {
        0 => [0; 32],
        1 => [0xff; 32],
        _ => src.array(),
    };
    let m: Message = src.bulk(40).try_into().unwrap();
    let last = ((1u64 << b) - 1) as u32;
    let e = match src.below(3) {
        0 => 0,
        1 => last,
        _ => src.below(last as usize + 1) as u32,
    };
    ctx.note(format!("b = {b}"));
    ctx.note(match e {
        0 => "the first leaf",
        _ if e == last => "the last leaf",
        _ => "a leaf",
    });
    let detail = || format!("seed {seed:02x?}, b = {b}, leaf {e}, message {m:02x?}");

    let key = honest("leanXMSS: pruned panics", || Key::pruned(&seed, b))?;
    let key = key.ok_or_else(|| Finding::high("leanXMSS: pruned refuses b <= 32", detail()))?;
    let (pk, signature) = (key.public_key(), honest("leanXMSS: sign panics", || sign(&key, &m, e))?);
    if !verify(&pk, &m, &signature) {
        return Err(Finding::high("leanXMSS: an honest signature is refused", detail()));
    }
    let spec = Spec::new(seed, b);
    let (root, want, trials) = spec.sign(&m, e);
    ctx.note(format!("randomizer trials 2^{}", trials.ilog2()));
    let cache = key.cache_to_bytes();
    let mut other = seed;
    other[src.below(32)] ^= 1 << src.below(8);
    let reloaded = Key::from_cache_bytes(&seed, &pk, &cache);
    all(
        &[
            ("pruned's public key", pk.to_bytes()[..] == [spec.pp, root].concat()),
            ("sign", signature.to_bytes()[..] == want),
            ("leaf_indices", key.leaf_indices() == (0..=last)),
            (
                "pruned past b = 32",
                Key::pruned(&seed, src.range(33, 255) as u32).is_none(),
            ),
            (
                "LeanXmssPublicKey::from_bytes",
                LeanXmssPublicKey::from_bytes(&pk.to_bytes()) == pk,
            ),
            (
                "LeanXmssSignature::from_bytes",
                LeanXmssSignature::from_bytes(&signature.to_bytes()) == signature,
            ),
            (
                "from_cache_bytes",
                reloaded.is_some_and(|k| {
                    k.public_key() == pk && k.leaf_indices() == key.leaf_indices() && sign(&k, &m, e) == signature
                }),
            ),
            (
                "from_cache_bytes of another seed",
                Key::from_cache_bytes(&other, &pk, &cache).is_none(),
            ),
        ],
        detail,
    )?;

    // A tampered cache does not load: its leaf indices name one `b`, and its nodes one root.
    let (mut bad, at) = (cache.clone(), src.below(cache.len()));
    match src.below(3) {
        0 => bad[at] ^= 1 << src.below(8),
        1 => bad.truncate(at),
        _ => bad.push(src.u8()),
    }
    if Key::from_cache_bytes(&seed, &pk, &bad).is_some() {
        return Err(Finding::high(
            "leanXMSS: from_cache_bytes loads a tampered cache",
            detail(),
        ));
    }

    // A forgery: the signature under another message, leaf index or key, or chains opened at a digest that is no
    // codeword, so that only the target-sum check refuses it.
    let (mut forged, mut pk2, mut m2) = (signature.to_bytes(), pk, m);
    let what = match src.below(4) {
        0 => {
            m2[src.below(40)] ^= 1 << src.below(8);
            "another message"
        }
        1 => {
            let e2 = if src.bool() { e ^ 1 << src.below(32) } else { src.u32() };
            forged[..4].copy_from_slice(&e2.to_be_bytes());
            "another leaf index"
        }
        2 => {
            let (seed2, b2) = if src.bool() {
                (other, b.min(5))
            } else {
                (seed, (b + src.range(1, 3) as u32) % 6)
            };
            pk2 = Key::pruned(&seed2, b2).unwrap().public_key();
            "another key"
        }
        _ => {
            let r: Digest = src.array();
            let x = digits(&spec.digest(&r, &root, e, &m), 2);
            let sum = x.iter().sum::<usize>();
            ctx.note(format!("a forgery at digit sum {}", sum.abs_diff(TARGET_SUM).min(3)));
            if sum == TARGET_SUM {
                return Ok(());
            }
            forged[4..24].copy_from_slice(&r);
            forged[24..24 + 20 * V].copy_from_slice(spec.open(e, &x).as_flattened());
            "a digest that is no codeword"
        }
    };
    let forged = LeanXmssSignature::from_bytes(&forged);
    let changed = (&forged, pk2, m2) != (&signature, pk, m);
    refuse(
        changed && verify(&pk2, &m2, &forged),
        &format!("leanXMSS: a signature of {what}"),
        detail,
    )
}

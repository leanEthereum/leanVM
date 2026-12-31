//! leanSPHINCS: keys and signatures against the ones the specification defines, built here: the public key, and the
//! signature, its randomizer the first kept one from `PRF_msg` on and each layer's counter the least admissible. Byte
//! forms round-trip. A signature of another message or key, or with a layer's chains opened at an encoding that is no
//! codeword, is refused.

use super::reference::*;
use super::{all, honest, refuse};
use crate::{Ctx, Finding, Outcome, Source};
use lean_sphincs::{LeanSphincsExpandedSecretKey as Key, LeanSphincsPublicKey, LeanSphincsSignature, Message, verify};
use std::cell::RefCell;
use std::rc::Rc;

const V: usize = 40;
const TARGET_SUM: usize = 375;
const HEIGHTS: [u32; 3] = [5, 5, 20];
const KEPT: u32 = 10;
const FORS_TREES: u32 = 17;
const FORS_HEIGHT: u32 = 10;
const CONTEXT: &[u8] = b"leanSPHINCS:160-v1";

/// A one-time key: its layer, tree and leaf.
type Ots = (u8, u64, u32);

/// The key of bottom leaf `idx` on `layer`.
fn ots(layer: usize, idx: u64) -> Ots {
    let e = idx >> HEIGHTS[..layer].iter().sum::<u32>();
    (
        layer as u8,
        e >> HEIGHTS[layer],
        (e & ((1 << HEIGHTS[layer]) - 1)) as u32,
    )
}

/// The key of `seed`, as the specification derives it: `PK.seed`, `SK.prf`, the top tree's kept leaves, the
/// surrogates and `PK.root`.
struct Spec {
    seed: [u8; 32],
    pk_seed: Digest,
    sk_prf: [u8; 32],
    kept: Vec<Digest>,
    surrogates: Vec<Digest>,
    root: Digest,
}

/// What a signature of the specification is made of, beside its bytes.
struct Signed {
    bytes: Vec<u8>,
    attempts: u64,
    counters: [u32; 3],
    /// Each layer's key and the value it signs.
    layers: Vec<(Ots, Digest)>,
}

impl Spec {
    fn new(seed: [u8; 32]) -> Self {
        let mut prefix = [0; 20];
        prefix[..11].copy_from_slice(b"leanSPHINCS");
        prefix[19] = KEPT as u8;
        let keys = shake256(&[&prefix[..], &adrs(0, 0, KEYS, 0, 0, 0), &seed].concat(), 52);
        let mut spec = Self {
            seed,
            pk_seed: keys[..20].try_into().unwrap(),
            sk_prf: keys[20..].try_into().unwrap(),
            kept: Vec::new(),
            surrogates: Vec::new(),
            root: [0; 20],
        };
        let top = (2, 0, 0);
        spec.kept = (0..1 << KEPT).map(|leaf| spec.leaf((2, 0, leaf))).collect();
        spec.surrogates = values(&[&spec.pk_seed, &spec.adrs(top, SURROGATE, 0, 0), &seed], 10);
        let (kept_root, _) = spec.tree(top, spec.kept.clone(), 0);
        spec.root = (KEPT + 1..).zip(&spec.surrogates).fold(kept_root, |root, (z, s)| {
            th(&spec.pk_seed, &spec.adrs(top, TREE, z, 0), &[root, *s].concat())
        });
        spec
    }

    /// `ADRSc(layer, tree, typ, leaf, word2, word3)`, but a tree node's, whose keypair word is zero.
    fn adrs(&self, (layer, tree, leaf): Ots, typ: u8, word2: u32, word3: u32) -> Vec<u8> {
        adrs(layer, tree, typ, if typ == TREE { 0 } else { leaf }, word2, word3)
    }

    /// The chains of one-time key `key`, each at its digit of `x`.
    fn open(&self, key: Ots, x: &[usize]) -> Vec<Digest> {
        let secrets = values(&[&self.pk_seed, &self.adrs(key, WOTS_PRF, 0, 0), &self.seed], V);
        let chains = secrets.into_iter().zip(x).enumerate();
        let step = |i, j| self.adrs(key, CHAIN, i as u32, j);
        chains
            .map(|(i, (s, &d))| chain(&self.pk_seed, 0, d, s, |j| step(i, j)))
            .collect()
    }

    fn leaf(&self, key: Ots) -> Digest {
        let ends = self.open(key, &[15; V]);
        th(&self.pk_seed, &self.adrs(key, WOTS_PK, 0, 0), ends.as_flattened())
    }

    /// The root over `leaves` of the tree holding `key`, and the path of `key`'s leaf.
    fn tree(&self, key: Ots, leaves: Vec<Digest>, leaf: u32) -> (Digest, Vec<Digest>) {
        root_and_path(&self.pk_seed, leaves, leaf as usize, |z, i| self.adrs(key, TREE, z, i))
    }

    /// The index and each FORS tree's leaf a digest names.
    fn fields(d: &[u8; 32]) -> (u64, Vec<usize>) {
        let bit = |p: u32| usize::from(d[p as usize / 8] >> (7 - p % 8) & 1);
        let leaves = (0..FORS_TREES)
            .map(|c| (0..FORS_HEIGHT).fold(0, |v, j| v << 1 | bit(FORS_HEIGHT * c + j)))
            .collect();
        let tree = u64::from(u32::from_be_bytes(d[22..26].try_into().unwrap()) & ((1 << 25) - 1));
        (tree << 5 | u64::from(d[26] & 31), leaves)
    }

    fn sign(&self, m: &Message) -> Signed {
        let p = &self.pk_seed;
        let first = keccak256(&[&self.sk_prf[..], p, &frame(CONTEXT), m])[..20]
            .try_into()
            .unwrap();
        let (r, attempts, idx, leaves) = (0..)
            .find_map(|c| {
                let r = plus(&first, c);
                let (idx, leaves) = Self::fields(&keccak256(&[&r[..], p, &self.root, &frame(CONTEXT), m]));
                (idx >> (HEIGHTS[0] + HEIGHTS[1] + KEPT) == 0).then_some((r, c + 1, idx, leaves))
            })
            .unwrap();
        let mut bytes = r.to_vec();
        let key = ots(0, idx);
        let roots: Vec<Digest> = (0..FORS_TREES)
            .zip(leaves)
            .map(|(c, s)| {
                let secrets = values(&[p, &self.adrs(key, FORS_PRF, 0, c << FORS_HEIGHT), &self.seed], 1024);
                let at = |z: u32, i: u32| self.adrs(key, FORS_TREE, z, c << (FORS_HEIGHT - z) | i);
                let hashed = (0..)
                    .zip(&secrets)
                    .map(|(i, secret)| th(p, &at(0, i), secret))
                    .collect();
                let (root, path) = root_and_path(p, hashed, s, at);
                bytes.extend([&secrets[s][..], path.as_flattened()].concat());
                root
            })
            .collect();
        let mut signed = th(p, &self.adrs(key, FORS_ROOTS, 0, 0), roots.as_flattened());
        let (mut counters, mut layers) = ([0; 3], Vec::new());
        for (layer, counter) in counters.iter_mut().enumerate() {
            let key = ots(layer, idx);
            let encoding = |c: u32| keccak256(&[p, &self.adrs(key, ENCODING, 0, 0)[..], &signed, &c.to_be_bytes()]);
            let x = (0..)
                .map(|c| digits(&encoding(c), 4))
                .position(|x| x.iter().sum::<usize>() == TARGET_SUM);
            *counter = x.unwrap() as u32;
            let x = digits(&encoding(*counter), 4);
            layers.push((key, signed));
            let (root, mut path) = match layer {
                2 => self.tree(key, self.kept.clone(), key.2),
                _ => self.tree(
                    key,
                    (0..32).map(|leaf| self.leaf((key.0, key.1, leaf))).collect(),
                    key.2,
                ),
            };
            if layer == 2 {
                path.extend(&self.surrogates);
            }
            bytes.extend(
                [
                    &counter.to_be_bytes()[..],
                    self.open(key, &x).as_flattened(),
                    path.as_flattened(),
                ]
                .concat(),
            );
            signed = root;
        }
        Signed {
            bytes,
            attempts,
            counters,
            layers,
        }
    }
}

/// A seed's key, and the specification's.
type Keys = Rc<(Key, Spec)>;

thread_local! {
    /// Keys by seed: a key hashes `2^10` one-time keys.
    static CACHE: RefCell<Vec<([u8; 32], Keys)>> = const { RefCell::new(Vec::new()) };
}

/// The key of `seed`, and whether it was just made.
fn key(seed: [u8; 32]) -> Result<(Keys, bool), Finding> {
    if let Some((_, key)) = CACHE.with_borrow(|keys| keys.iter().find(|(s, _)| *s == seed).cloned()) {
        return Ok((key, false));
    }
    let key = Rc::new((
        honest("leanSPHINCS: keygen panics", || Key::new(&seed))?,
        Spec::new(seed),
    ));
    CACHE.with_borrow_mut(|keys| {
        if keys.len() == 8 {
            keys.remove(0);
        }
        keys.push((seed, key.clone()));
    });
    Ok((key, true))
}

pub fn run(src: &mut Source, ctx: &Ctx) -> Outcome {
    let seed = match src.below(16) {
        0 => src.array(),
        k => [[0; 32], [0xff; 32], [9; 32], std::array::from_fn(|i| i as u8)][k % 4],
    };
    let m: Message = src.bulk(40).try_into().unwrap();
    let detail = || format!("seed {seed:02x?}, message {m:02x?}");
    let (keys, fresh) = key(seed)?;
    let (key, spec) = &*keys;
    let pk = key.public_key();
    let signature = honest("leanSPHINCS: sign panics", || key.sign(&m))?;
    if !verify(&pk, &m, &signature) {
        return Err(Finding::high("leanSPHINCS: an honest signature is refused", detail()));
    }
    let want = spec.sign(&m);
    ctx.note(format!("randomizer attempts 2^{}", want.attempts.ilog2()));
    for (layer, c) in want.counters.iter().enumerate() {
        ctx.note(format!("layer {layer} counter 2^{}", (c + 1).ilog2()));
    }
    let again = fresh || src.chance(1, 16);
    all(
        &[
            (
                "the public key",
                pk.to_bytes()[..] == [spec.pk_seed, spec.root].concat(),
            ),
            ("secret_key", *key.secret_key() == seed),
            ("sign", signature.to_bytes()[..] == want.bytes),
            ("key_gen", !again || lean_sphincs::key_gen(&seed) == pk),
            (
                "sign from the seed",
                !again || lean_sphincs::sign(&seed, &m) == signature,
            ),
            (
                "LeanSphincsPublicKey::from_bytes",
                LeanSphincsPublicKey::from_bytes(&pk.to_bytes()) == pk,
            ),
            (
                "LeanSphincsSignature::from_bytes",
                LeanSphincsSignature::from_bytes(&signature.to_bytes()) == signature,
            ),
        ],
        detail,
    )?;

    // A forgery: the signature under another message or key, or a layer's chains opened at an encoding that is no
    // codeword, so that only the target-sum check refuses it.
    let (mut forged, mut pk2, mut m2) = (signature.to_bytes(), pk, m);
    let what = match src.below(3) {
        0 => {
            m2[src.below(40)] ^= 1 << src.below(8);
            "another message"
        }
        1 => {
            pk2 = key_of_other(src, seed)?;
            "another key"
        }
        _ => {
            let layer = src.below(3);
            let (ots, signed) = want.layers[layer];
            let counter = src.u32();
            let encoding = keccak256(&[
                &spec.pk_seed,
                &spec.adrs(ots, ENCODING, 0, 0)[..],
                &signed,
                &counter.to_be_bytes(),
            ]);
            let x = digits(&encoding, 4);
            if x.iter().sum::<usize>() == TARGET_SUM {
                return Ok(());
            }
            let at = 20 + 17 * 220 + [0, 904, 1808][layer];
            forged[at..at + 4].copy_from_slice(&counter.to_be_bytes());
            forged[at + 4..at + 4 + 20 * V].copy_from_slice(spec.open(ots, &x).as_flattened());
            ctx.note(format!("a forgery at layer {layer}"));
            "an encoding that is no codeword"
        }
    };
    let forged = LeanSphincsSignature::from_bytes(&forged);
    let changed = (&forged, pk2, m2) != (&signature, pk, m);
    refuse(
        changed && verify(&pk2, &m2, &forged),
        &format!("leanSPHINCS: a signature of {what}"),
        detail,
    )
}

/// The public key of a cached seed other than `seed`, else of `seed` with one bit flipped.
fn key_of_other(src: &mut Source, seed: [u8; 32]) -> Result<LeanSphincsPublicKey, Finding> {
    let cached = CACHE.with_borrow(|keys| keys.iter().map(|(s, _)| *s).find(|s| *s != seed));
    match cached {
        Some(other) => Ok(key(other)?.0.0.public_key()),
        None => {
            let mut other = seed;
            other[src.below(32)] ^= 1;
            Ok(key(other)?.0.0.public_key())
        }
    }
}

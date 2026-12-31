//! The `schemes` group: leanXMSS, leanSPHINCS and leanVRF keys at small parameters, against keys and signatures built
//! here from the specifications' definitions. An honest signature refused, or one that differs from the
//! specification's, is High. A forgery accepted is Critical.

use crate::{Cost, Finding, Severity, Target};

mod sphincs;
mod vrf;
mod xmss;

pub static TARGETS: &[&Target] = &[
    &Target {
        name: "scheme-xmss",
        about: "leanXMSS keys pruned at small b and their signatures against the specification, caches, forgeries",
        cost: Cost::Cheap,
        run: xmss::run,
    },
    &Target {
        name: "scheme-sphincs",
        about: "leanSPHINCS signatures against the specification's verification and derivations, forgeries",
        cost: Cost::Cheap,
        run: sphincs::run,
    },
    &Target {
        name: "scheme-vrf",
        about: "leanVRF pruned keys against a tree built from doc/lean_vrf, their caches rebuilt, forgeries refused",
        cost: Cost::Cheap,
        run: vrf::run,
    },
];

/// High for the first function of `checks` that disagrees, with `detail`.
pub fn all(checks: &[(&str, bool)], detail: impl FnOnce() -> String) -> crate::Outcome {
    match checks.iter().find(|(_, ok)| !ok) {
        Some((function, _)) => Err(Finding::high(
            format!("{function} disagrees with its reference"),
            detail(),
        )),
        None => Ok(()),
    }
}

/// Critical if `accepted`: a forgery of `what` passed.
pub fn refuse(accepted: bool, what: &str, detail: impl FnOnce() -> String) -> crate::Outcome {
    match accepted {
        true => Err(Finding::critical(format!("{what} accepted"), detail())),
        false => Ok(()),
    }
}

/// `f`, an honest key generation or signature: a panic is High.
pub fn honest<T>(what: &str, f: impl FnOnce() -> T) -> Result<T, Finding> {
    crate::catch(f).map_err(|(message, location)| {
        Finding::panic(&message, &location)
            .in_context(what)
            .with_severity(Severity::High)
    })
}

/// Plain references from `sha3`, nothing shared with the code under test.
pub mod reference {
    pub type Digest = [u8; 20];

    // FIPS 205's address types, then the schemes' own.
    pub const CHAIN: u8 = 0;
    pub const WOTS_PK: u8 = 1;
    pub const TREE: u8 = 2;
    pub const FORS_TREE: u8 = 3;
    pub const FORS_ROOTS: u8 = 4;
    pub const WOTS_PRF: u8 = 5;
    pub const FORS_PRF: u8 = 6;
    pub const ENCODING: u8 = 7;
    pub const SURROGATE: u8 = 8;
    pub const KEYS: u8 = 9;

    /// Ethereum's Keccak-256 of `parts`, concatenated.
    pub fn keccak256(parts: &[&[u8]]) -> [u8; 32] {
        use sha3::Digest as _;
        sha3::Keccak256::digest(parts.concat()).into()
    }

    /// SHAKE256 read to `n` bytes.
    pub fn shake256(data: &[u8], n: usize) -> Vec<u8> {
        use sha3::digest::ExtendableOutput;
        let mut out = vec![0; n];
        sha3::Shake256::digest_xof(data, &mut out);
        out
    }

    pub fn shake40(data: &[u8]) -> [u8; 40] {
        shake256(data, 40).try_into().unwrap()
    }

    /// FIPS 205's compressed address: layer (1), tree (8), type (1), keypair, word 2, word 3 (4 each), big endian.
    pub fn adrs(layer: u8, tree: u64, typ: u8, keypair: u32, word2: u32, word3: u32) -> Vec<u8> {
        let words = [keypair, word2, word3].map(u32::to_be_bytes);
        [&[layer][..], &tree.to_be_bytes(), &[typ], words.as_flattened()].concat()
    }

    /// `Th(P, A, x)`: Keccak-256 of `P | A | x`, its first 20 bytes.
    pub fn th(p: &Digest, a: &[u8], x: &[u8]) -> Digest {
        keccak256(&[p, a, x])[..20].try_into().unwrap()
    }

    /// `n` 20-byte values from SHAKE256 of `parts`.
    pub fn values(parts: &[&[u8]], n: usize) -> Vec<Digest> {
        let out = shake256(&parts.concat(), 20 * n);
        out.chunks(20).map(|c| c.try_into().unwrap()).collect()
    }

    /// `steps` steps of a hash chain from position `from`, the step from `j` under `adrs(j)`.
    pub fn chain(p: &Digest, from: usize, steps: usize, value: Digest, adrs: impl Fn(u32) -> Vec<u8>) -> Digest {
        (from..from + steps).fold(value, |v, j| th(p, &adrs(j as u32), &v))
    }

    /// `R + c` modulo `2^160`, both big endian.
    pub fn plus(r: &Digest, c: u64) -> Digest {
        let mut out = *r;
        let mut carry = u128::from(c);
        for byte in out.iter_mut().rev() {
            carry += u128::from(*byte);
            *byte = carry as u8;
            carry >>= 8;
        }
        out
    }

    /// The pure framing of a context, `0 | len | context`.
    pub fn frame(context: &[u8]) -> Vec<u8> {
        [&[0, context.len() as u8][..], context].concat()
    }

    /// The digits of `bits` bits, most significant first, from the first 20 bytes.
    pub fn digits(digest: &[u8], bits: usize) -> Vec<usize> {
        let per = 8 / bits;
        (0..20 * per)
            .map(|i| usize::from(digest[i / per] >> (8 - bits * (i % per + 1))) & ((1 << bits) - 1))
            .collect()
    }

    /// A tree's root and the siblings on the path of `leaf`, from the leaf up, node `j` of height `z` hashed under
    /// `adrs(z, j)`.
    pub fn root_and_path(
        p: &Digest,
        mut level: Vec<Digest>,
        leaf: usize,
        adrs: impl Fn(u32, u32) -> Vec<u8>,
    ) -> (Digest, Vec<Digest>) {
        let mut path = Vec::new();
        for z in 1.. {
            if level.len() == 1 {
                break;
            }
            path.push(level[(leaf >> (z - 1)) ^ 1]);
            level = (0..level.len() / 2)
                .map(|j| th(p, &adrs(z, j as u32), &[level[2 * j], level[2 * j + 1]].concat()))
                .collect();
        }
        (level[0], path)
    }
}

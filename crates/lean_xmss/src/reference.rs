//! The reference implementation's own known answers, <https://github.com/ethereum/lean-xmss>, in
//! `tests/lean_xmss/reference.hex`: each line a name, a verdict, a leaf index, then a public key, a message and a
//! signature in hex, or `@base`, an earlier line, and each field's changed bytes as `offset:hex`. The reference's
//! signature has no leaf index: a case's signature here is its leaf index, little-endian, then those bytes.
//! Verification runs without std; signing, from the seeds `[9; 32]` and `[7; 32]` over their pruned ranges, needs it.

use super::*;

struct Case {
    name: String,
    accept: bool,
    leaf_index: LeafIndex,
    fields: [Vec<u8>; 3],
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

fn cases() -> Vec<Case> {
    let mut cases: Vec<Case> = Vec::new();
    for line in include_str!("../tests/lean_xmss/reference.hex")
        .lines()
        .filter(|l| !l.starts_with('#'))
    {
        let p: Vec<&str> = line.split(' ').collect();
        let fields = match p[3].strip_prefix('@') {
            None => [unhex(p[3]), unhex(p[4]), unhex(p[5])],
            Some(base) => {
                let mut fields = cases.iter().find(|c| c.name == base).unwrap().fields.clone();
                for (field, patch) in fields.iter_mut().zip(&p[4..]).filter(|(_, patch)| **patch != "-") {
                    for run in patch.split(',') {
                        let (offset, hex) = run.split_once(':').unwrap();
                        let offset = usize::from_str_radix(offset, 16).unwrap();
                        field[offset..offset + hex.len() / 2].copy_from_slice(&unhex(hex));
                    }
                }
                fields
            }
        };
        cases.push(Case {
            name: p[0].into(),
            accept: p[1] == "accept",
            leaf_index: p[2].parse().unwrap(),
            fields,
        });
    }
    cases
}

fn parts(c: &Case) -> (LeanXmssPublicKey, Message, LeanXmssSignature) {
    let [pk, m, sig] = &c.fields;
    (
        LeanXmssPublicKey::from_bytes(&pk[..].try_into().unwrap()),
        m[..].try_into().unwrap(),
        LeanXmssSignature::from_bytes(&[&c.leaf_index.to_le_bytes()[..], sig].concat().try_into().unwrap()),
    )
}

/// `verify` gives the reference's verdict on each case: the accepted ones, a second randomizer, and the rejected
/// ones (a digit sum one below or above the target, a root with one bit flipped). The bytes round trip.
#[test]
fn reference_verdicts() {
    let cases = cases();
    assert_eq!((cases.len(), cases.iter().filter(|c| c.accept).count()), (32, 5));
    for c in &cases {
        let (pk, message, signature) = parts(c);
        assert_eq!(verify(&pk, &message, &signature), c.accept, "{}", c.name);
        assert_eq!(pk.to_bytes()[..], c.fields[0][..], "{}", c.name);
        let bytes = signature.to_bytes();
        assert_eq!(bytes[..LEAF_INDEX_SIZE], c.leaf_index.to_le_bytes(), "{}", c.name);
        assert_eq!(bytes[LEAF_INDEX_SIZE..], c.fields[2][..], "{}", c.name);
    }
}

/// Pruned keys over the first and the last 1024 leaf indices have the reference's public keys and signatures, at
/// leaf indices 0 and 677, and at `2^32 - 1` and 4294966617.
#[cfg(feature = "std")]
#[test]
fn reference_keys_and_signatures() {
    let cases = cases();
    for (seed, range, names) in [
        ([9; SECRET_KEY_LEN], 0..=1023, ["python_key0_0", "python_key0_1"]),
        (
            [7; SECRET_KEY_LEN],
            LeafIndex::MAX - 1023..=LeafIndex::MAX,
            ["python_key1_2", "python_key1_3"],
        ),
    ] {
        let sk = LeanXmssExpandedSecretKey::pruned(&seed, range).unwrap();
        for name in names {
            let (pk, message, reference) = parts(cases.iter().find(|c| c.name == name).unwrap());
            assert_eq!(sk.public_key(), pk, "{name}");
            assert_eq!(
                sign(&sk, &message, reference.leaf_index).to_bytes()[..],
                reference.to_bytes()[..],
                "{name}"
            );
        }
    }
}

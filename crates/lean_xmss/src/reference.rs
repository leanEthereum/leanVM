//! The reference implementation's own known answers, <https://github.com/ethereum/lean-xmss>, in
//! `tests/lean_xmss/reference.hex`: each line a name, a verdict, then a public key, a message and a signature in hex,
//! or `@base`, an earlier line, and each field's changed bytes as `offset:hex`.

use super::*;

struct Case {
    name: String,
    accept: bool,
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
        let fields = match p[2].strip_prefix('@') {
            None => [unhex(p[2]), unhex(p[3]), unhex(p[4])],
            Some(base) => {
                let mut fields = cases.iter().find(|c| c.name == base).unwrap().fields.clone();
                for (field, patch) in fields.iter_mut().zip(&p[3..]).filter(|(_, patch)| **patch != "-") {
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
        LeanXmssSignature::from_bytes(&sig[..].try_into().unwrap()),
    )
}

/// `verify` gives the reference's verdict on each case: the accepted ones, a second randomizer, and the rejected
/// ones (a digit sum one below or above the target, a root with one bit flipped). The bytes round trip.
#[test]
fn reference_verdicts() {
    let cases = cases();
    assert_eq!((cases.len(), cases.iter().filter(|c| c.accept).count()), (33, 6));
    for c in &cases {
        let (pk, message, signature) = parts(c);
        assert_eq!(verify(&pk, &message, &signature), c.accept, "{}", c.name);
        assert_eq!(pk.to_bytes()[..], c.fields[0][..], "{}", c.name);
        assert_eq!(signature.to_bytes()[..], c.fields[2][..], "{}", c.name);
    }
}

/// Seed `[9; 32]` at `b = 10` gives the reference's public key and signatures through `eth-xmss-vrf`, the signer
/// leanVM uses.
#[test]
fn reference_keys_and_signatures() {
    let cases = cases();
    let sk = eth_xmss_vrf::xmss::SecretKey::from_seed(&[9; 32], 10).unwrap();
    for name in ["python_key0_0", "python_key0_1"] {
        let (pk, message, reference) = parts(cases.iter().find(|c| c.name == name).unwrap());
        assert_eq!(sk.public_key().to_bytes(), pk.to_bytes(), "{name}");
        let signature = sk.sign(&message, reference.leaf_index).unwrap();
        assert_eq!(signature.to_bytes()[..], reference.to_bytes()[..], "{name}");
    }
}

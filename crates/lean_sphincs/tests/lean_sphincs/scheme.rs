use lean_sphincs::internals::*;
use lean_sphincs::*;

fn seed(x: u8) -> SecretKey {
    std::array::from_fn(|i| x.wrapping_mul(31).wrapping_add(i as u8))
}

#[test]
fn signatures_verify_and_tampered_ones_do_not() {
    let sk = seed(3);
    let pk = key_gen(&sk);
    // The seed is SK.seed, and PK.seed | SK.prf = SHAKE256(KEYS_PREFIX | ADRSc(KEYS) | SK.seed).
    let mut keys = [0u8; N + 32];
    keccak256::shake256(
        &[&KEYS_PREFIX, &keccak256::adrs(0, 0, ADRS_KEYS, 0, 0, 0), &sk],
        &mut keys,
    );
    assert_eq!(lean_sphincs::internals::pk_seed(&pk)[..], keys[..N]);
    let message: Message = std::array::from_fn(|i| (3 + i) as u8);
    let signature = sign(&sk, &message);
    assert!(verify(&pk, &message, &signature));
    assert_eq!(LeanSphincsSignature::from_bytes(&signature.to_bytes()), signature);

    let mut other = message;
    other[0] ^= 1;
    assert!(!verify(&pk, &other, &signature));
    let mut bytes = pk.to_bytes();
    bytes[0] ^= 1;
    let key = LeanSphincsPublicKey::from_bytes(&bytes);
    assert!(!verify(&key, &message, &signature));
    // Every value of the signature is bound: a flipped bit in any of them, or in
    // a counter, is refused.
    let bytes = signature.to_bytes();
    let mut values = (0..N + FORS_TREES * FORS_OPENING_SIZE).step_by(N).collect::<Vec<_>>();
    let mut at = N + FORS_TREES * FORS_OPENING_SIZE;
    for height in LAYER_HEIGHTS {
        values.extend((at..at + COUNTER_LEN).chain((at + COUNTER_LEN..at + layer_sig_size(height)).step_by(N)));
        at += layer_sig_size(height);
    }
    for at in values {
        let mut bad = bytes;
        bad[at] ^= 1;
        let bad = LeanSphincsSignature::from_bytes(&bad);
        assert!(!verify(&pk, &message, &bad), "byte {at}");
    }
}

/// A known answer, byte for byte: the key whose `SK.seed` is `S[i] = 37 i + 11`
/// and its signature of `m[i] = 7 i + 3`.
#[test]
fn known_answer() {
    let mut lines = include_str!("known_answer.hex").lines();
    let mut unhex = || {
        let s = lines.next().unwrap();
        (0..s.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
            .collect::<Vec<_>>()
    };
    let (pk_bytes, sig_bytes) = (unhex(), unhex());
    let sk: SecretKey = std::array::from_fn(|i| (37 * i + 11) as u8);
    let pk = key_gen(&sk);
    let message: Message = std::array::from_fn(|i| (7 * i + 3) as u8);
    assert_eq!(pk.to_bytes()[..], pk_bytes[..]);
    let signature = sign(&sk, &message);
    assert_eq!(signature.to_bytes()[..], sig_bytes[..]);
    let mut keys = [0u8; N + 32];
    keccak256::shake256(
        &[&KEYS_PREFIX, &keccak256::adrs(0, 0, ADRS_KEYS, 0, 0, 0), &sk],
        &mut keys,
    );
    let sk_prf = &keys[N..];
    let randomizer = |context: &[u8]| {
        keccak256::Hasher::new()
            .update(sk_prf)
            .update(&pk_bytes[..N])
            .update(&[0, context.len() as u8])
            .update(context)
            .update(&message)
            .finalize()
    };
    assert_eq!(randomizer(&CONTEXT)[..N], sig_bytes[..N]);
    let mut bad_ctx = CONTEXT;
    bad_ctx[0] ^= 1;
    assert_ne!(randomizer(&bad_ctx)[..N], sig_bytes[..N]);
    assert!(verify(&pk, &message, &signature));
}

#[test]
#[ignore]
fn write_known_answer() {
    use std::fmt::Write;
    let sk: SecretKey = std::array::from_fn(|i| (37 * i + 11) as u8);
    let pk = key_gen(&sk);
    let message: Message = std::array::from_fn(|i| (7 * i + 3) as u8);
    let signature = sign(&sk, &message);
    assert!(verify(&pk, &message, &signature));
    let hex = |bytes: &[u8]| {
        bytes.iter().fold(String::new(), |mut s, b| {
            write!(s, "{b:02x}").unwrap();
            s
        })
    };
    let dir = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/lean_sphincs/");
    std::fs::write(
        format!("{dir}known_answer.hex"),
        format!("{}\n{}\n", hex(&pk.to_bytes()), hex(&signature.to_bytes())),
    )
    .unwrap();
}

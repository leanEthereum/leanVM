//! Round-trip, prove, verify, and negative tests for the Clean circuit IR (`LCIR1` / `LCWT1`).

use lean_circuit::clean::{
    CleanError, FIXED_DA_LCIR, RECURSION_TABLES_LCTB, SPHINCS_4_LCIR, XMSS_16_LCIR, decode_blueprints, decode_circuit,
    decode_witness, encode_blueprints, encode_circuit, encode_witness, fixed_da_circuit, recursion_blueprints,
    sphincs_4_circuit, xmss_16_circuit,
};
use lean_circuit::programs::da::FixedDaCircuit;
use lean_circuit::programs::sphincs::SphincsCircuit;
use lean_circuit::programs::xmss::XmssCircuit;
use lean_circuit::{CircuitWitness, check, prove};
use verifier::K;
use verifier::circuit::{
    CallOutput, Channels, Circuit, Expr, KeccakChannels, KeccakSpec, Structure, TableBuilder, gpow, keccak_call,
    keccak_component, verify_circuit,
};

fn sample_circuit_and_witness() -> (Circuit, CircuitWitness, [u8; 32]) {
    let mut channels = Channels::default();
    let public_channel = channels.fresh();
    let wire_channel = channels.fresh();
    let keccak_channels = KeccakChannels::new(&mut channels);

    let rows = 4u64;
    let mut mul_tb = TableBuilder::new("clean_mul", rows);
    let bits = mul_tb.log_height();
    let idx = mul_tb.structure("idx", Structure::gpow_index(0, 1, bits));
    let a = mul_tb.committed("a");
    let b = mul_tb.committed("b");
    let c = mul_tb.committed("c");
    mul_tb.constrain(&(&a * &b + c.clone()));
    mul_tb.push("prod", vec![Expr::constant(wire_channel), idx, c.clone()]);
    let mul_table = mul_tb.build();

    let mut hash_tb = TableBuilder::new("clean_hash", 1);
    let req = hash_tb.structure("req", Structure::constant(gpow(1)));
    let vals: [Expr; 4] = hash_tb.committed_array("v");
    let out: [Expr; 16] = hash_tb.committed_array("out");
    for (i, v) in vals.iter().enumerate() {
        hash_tb.pull(
            "read_prod",
            vec![Expr::constant(wire_channel), Expr::constant(gpow(i as u64)), v.clone()],
        );
    }
    let input: [Expr; 25] = std::array::from_fn(|i| match i {
        0..=3 => vals[i].clone(),
        4 => Expr::constant(K(0x01)),
        16 => Expr::constant(K(0x8000_0000_0000_0000)),
        _ => Expr::zero(),
    });
    keccak_call(
        &mut hash_tb,
        &keccak_channels,
        "hash_prods",
        &req,
        &input,
        &CallOutput::Wide(Box::new(out.clone())),
        None,
    );
    hash_tb.pull(
        "public",
        vec![
            Expr::constant(public_channel),
            out[0].clone(),
            out[1].clone(),
            out[2].clone(),
            out[3].clone(),
        ],
    );
    let hash_table = hash_tb.build();

    let keccak_table = keccak_component(&keccak_channels, 1);
    let circuit = Circuit {
        name: "clean_roundtrip_toy".into(),
        tables: vec![mul_table, hash_table, keccak_table],
        keccak: KeccakSpec {
            table: 2,
            channels: keccak_channels,
        },
        public_channel,
    };

    let mut witness = CircuitWitness::zeros(&circuit);
    let pairs = [(3u64, 5u64), (7, 11), (13, 17), (19, 23)];
    let mut prods = [0u64; 4];
    for (row, &(x, y)) in pairs.iter().enumerate() {
        let z = (K(x) * K(y)).0;
        prods[row] = z;
        witness.tables[0].set(row, &a, x);
        witness.tables[0].set(row, &b, y);
        witness.tables[0].set(row, &c, z);
    }
    let mut k_in = [0u64; 25];
    k_in[..4].copy_from_slice(&prods);
    k_in[4] = 0x01;
    k_in[16] = 0x8000_0000_0000_0000;
    let k_out = witness.keccak(gpow(1).0, k_in, true, false);
    for i in 0..4 {
        witness.tables[1].set(0, &vals[i], prods[i]);
    }
    for i in 0..16 {
        witness.tables[1].set(0, &out[i], k_out[i]);
    }
    witness.finish_keccak(&circuit);

    let mut public_input = [0u8; 32];
    for i in 0..4 {
        public_input[i * 8..(i + 1) * 8].copy_from_slice(&k_out[i].to_le_bytes());
    }

    (circuit, witness, public_input)
}

#[test]
fn lcir_roundtrip_prove_and_verify() {
    let (circuit, witness, public_input) = sample_circuit_and_witness();
    let circuit_bytes = encode_circuit(&circuit).expect("encode circuit");
    let decoded_circuit = decode_circuit(&circuit_bytes).expect("decode circuit");
    assert_eq!(decoded_circuit, circuit);
    assert_eq!(decoded_circuit.fiat_shamir_iv(), circuit.fiat_shamir_iv());

    let witness_bytes = encode_witness(&circuit, &witness, &public_input).expect("encode witness");
    let (decoded_witness, decoded_pi) = decode_witness(&decoded_circuit, &witness_bytes).expect("decode witness");
    assert_eq!(decoded_pi, public_input);

    check(&decoded_circuit, &decoded_witness, &decoded_pi).expect("witness checks");
    let (proof, _) = prove(&decoded_circuit, &decoded_witness, &decoded_pi, 1).expect("proves");
    verify_circuit(&decoded_circuit, &decoded_pi, &proof).expect("verifies");
}

#[test]
fn lcir_rejects_bad_magic_and_trailing_bytes() {
    let (circuit, witness, public_input) = sample_circuit_and_witness();
    let mut circuit_bytes = encode_circuit(&circuit).unwrap();
    let mut bad_magic = circuit_bytes.clone();
    bad_magic[0] = b'X';
    assert_eq!(decode_circuit(&bad_magic), Err(CleanError::BadMagic));

    circuit_bytes.push(0);
    assert_eq!(decode_circuit(&circuit_bytes), Err(CleanError::TrailingBytes(1)));

    let mut witness_bytes = encode_witness(&circuit, &witness, &public_input).unwrap();
    witness_bytes.pop();
    assert_eq!(
        decode_witness(&circuit, &witness_bytes).unwrap_err(),
        CleanError::UnexpectedEof
    );
}

#[test]
fn lean_clean_exports_prove_and_verify() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let exe = manifest_dir.join("clean/.lake/build/bin/clean_circuit");
    if !exe.exists() {
        return;
    }
    let tmp = std::env::temp_dir().join(format!("lean_circuit_clean_{}", std::process::id()));
    std::fs::create_dir_all(&tmp).unwrap();

    for target in ["toy", "xmss-chain"] {
        let lcir_path = tmp.join(format!("{target}.lcir"));
        let lcwt_path = tmp.join(format!("{target}.lcwt"));
        let status = std::process::Command::new(&exe)
            .args(["export", target])
            .arg(&lcir_path)
            .arg(&lcwt_path)
            .status()
            .expect("run clean_circuit");
        assert!(status.success(), "clean_circuit export {target} failed");

        let lcir = std::fs::read(&lcir_path).unwrap();
        let lcwt = std::fs::read(&lcwt_path).unwrap();
        let circuit = decode_circuit(&lcir).expect("decode Clean circuit");
        let (witness, pi) = decode_witness(&circuit, &lcwt).expect("decode Clean witness");

        check(&circuit, &witness, &pi).expect("Clean witness checks");
        let (proof, _) = prove(&circuit, &witness, &pi, 1).expect("Clean circuit proves");
        verify_circuit(&circuit, &pi, &proof).expect("Clean circuit verifies");

        // Negative: tampered public input fails verification.
        let mut bad_pi = pi;
        bad_pi[0] ^= 1;
        assert!(verify_circuit(&circuit, &bad_pi, &proof).is_err());

        // Negative: tampered committed cell fails witness check.
        let mut bad_witness = witness.clone();
        bad_witness.tables[0].columns[1][0] ^= 1;
        assert!(check(&circuit, &bad_witness, &pi).is_err());
    }

    let _ = std::fs::remove_dir_all(&tmp);
}

#[test]
fn clean_artifacts_match_circuits_and_fresh_export() {
    // 1. Leaf circuits decoded from Lean 4 Clean artifacts match exact Fiat-Shamir IVs.
    let xmss = XmssCircuit::new(16);
    assert_eq!(
        xmss_16_circuit().fiat_shamir_iv(),
        xmss.circuit.fiat_shamir_iv(),
        "Clean xmss_16.lcir IV mismatch"
    );
    let sphincs = SphincsCircuit::new(4);
    assert_eq!(
        sphincs_4_circuit().fiat_shamir_iv(),
        sphincs.circuit.fiat_shamir_iv(),
        "Clean sphincs_4.lcir IV mismatch"
    );
    let da = FixedDaCircuit::new();
    assert_eq!(
        fixed_da_circuit().fiat_shamir_iv(),
        da.circuit.fiat_shamir_iv(),
        "Clean fixed_da.lcir IV mismatch"
    );

    // 2. Recursion table blueprints round-trip through LCTB1 and contain all expected tables.
    let bundle = recursion_blueprints();
    assert_eq!(bundle.tables.len(), 53);
    assert_eq!(decode_blueprints(&encode_blueprints(bundle)).unwrap(), *bundle);
    assert!(bundle.get("claim block").is_some());
    assert!(bundle.get("mul").is_some());
    assert!(bundle.get("grind_gated").is_some());
    assert!(bundle.get("cap_dup").is_some());
    assert!(bundle.get("stream_bridge").is_some());
    assert!(bundle.get("bits 8").is_some());

    // 3. When the Lean `clean_circuit` executable is present, verify committed artifacts are up to date.
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let exe = manifest_dir.join("clean/.lake/build/bin/clean_circuit");
    if exe.exists() {
        let tmp = std::env::temp_dir().join(format!("lean_circuit_sync_{}", std::process::id()));
        let status = std::process::Command::new(&exe)
            .args(["export-all"])
            .arg(&tmp)
            .status()
            .expect("run clean_circuit export-all");
        assert!(status.success(), "clean_circuit export-all failed");
        assert_eq!(std::fs::read(tmp.join("xmss_16.lcir")).unwrap(), XMSS_16_LCIR);
        assert_eq!(std::fs::read(tmp.join("sphincs_4.lcir")).unwrap(), SPHINCS_4_LCIR);
        assert_eq!(std::fs::read(tmp.join("fixed_da.lcir")).unwrap(), FIXED_DA_LCIR);
        assert_eq!(
            std::fs::read(tmp.join("recursion_tables.lctb")).unwrap(),
            RECURSION_TABLES_LCTB
        );
        let _ = std::fs::remove_dir_all(&tmp);
    }
}

#[test]
fn lctb_rejects_oom_bombs_and_malformed_inputs() {
    use lean_circuit::clean::BLUEPRINT_MAGIC;

    // Bad magic.
    assert_eq!(decode_blueprints(b"BADMAGIC\0\0\0\0"), Err(CleanError::BadMagic));

    // OOM bomb: u32::MAX table count in 12 bytes must return UnexpectedEof without allocating.
    let mut oom_tables = BLUEPRINT_MAGIC.to_vec();
    oom_tables.extend_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(decode_blueprints(&oom_tables), Err(CleanError::UnexpectedEof));

    // OOM bomb: valid 1 table header with u32::MAX constraints.
    let mut oom_constraints = BLUEPRINT_MAGIC.to_vec();
    oom_constraints.extend_from_slice(&1u32.to_le_bytes());
    oom_constraints.extend_from_slice(&1u32.to_le_bytes()); // name len
    oom_constraints.push(b'a'); // name
    oom_constraints.extend_from_slice(&1u32.to_le_bytes()); // width
    oom_constraints.extend_from_slice(&u32::MAX.to_le_bytes()); // n_constraints
    oom_constraints.extend_from_slice(&[0u8; 16]);
    assert_eq!(decode_blueprints(&oom_constraints), Err(CleanError::UnexpectedEof));

    // OOM bomb: valid 1 table with 0 constraints and u32::MAX flushes.
    let mut oom_flushes = BLUEPRINT_MAGIC.to_vec();
    oom_flushes.extend_from_slice(&1u32.to_le_bytes());
    oom_flushes.extend_from_slice(&1u32.to_le_bytes());
    oom_flushes.push(b'a');
    oom_flushes.extend_from_slice(&1u32.to_le_bytes());
    oom_flushes.extend_from_slice(&0u32.to_le_bytes()); // 0 constraints
    oom_flushes.extend_from_slice(&u32::MAX.to_le_bytes()); // n_flushes
    oom_flushes.extend_from_slice(&[0u8; 16]);
    assert_eq!(decode_blueprints(&oom_flushes), Err(CleanError::UnexpectedEof));

    // Trailing byte on valid LCTB1 rejected.
    let mut with_trailing = RECURSION_TABLES_LCTB.to_vec();
    with_trailing.push(0x42);
    assert_eq!(decode_blueprints(&with_trailing), Err(CleanError::TrailingBytes(1)));
}

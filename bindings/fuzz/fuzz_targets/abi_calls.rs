//! Sequences of `lpq_*` calls with adversarial arguments, as the header allows them: wrong lengths, null pointers
//! with and without a length, counts whose byte length overflows, inputs between guard pages, unaligned word and
//! handle arrays, aliased outputs, handles used from several threads. Every call must return 0 or 1 with a matching
//! error message, never panic or fault; outputs have their documented lengths; what a call makes round-trips and
//! verifies; and the checks the header promises hold (a cache that is not the key's is refused, a commitment opens
//! once, `lpq_setup` refuses another thread count, arguments out of range fail, and in a forked child the prover's
//! calls fail while verifying works).
//!
//! Never a full leanXMSS or VRF key (2^32 leaves), and an aggregation only when an argument makes it fail first.
#![no_main]

use lean_pq_abi_fuzz::*;
use lean_pq_native::*;
use libfuzzer_sys::fuzz_target;
use std::ptr::null_mut;

const XMSS_SIG: usize = 2264;
const SPHINCS_SIG: usize = 6772;

#[derive(Default)]
struct State {
    xmss: Vec<(*mut XmssSecretKeyHandle, u32)>,
    sphincs: Vec<*mut SphincsSecretKeyHandle>,
    aggregates: Vec<*mut AggregateHandle>,
    blobs: Vec<*mut BlobMatrixHandle>,
    /// A key, its range, its seed.
    vrf: Vec<(*mut VrfKeyHandle, u32, u32, Vec<u8>)>,
    /// A commitment, its variables, whether it opened.
    leanpcs: Vec<(*mut LeanpcsCommittedHandle, usize, bool)>,
    /// What calls returned, to splice into later arguments.
    pool: Vec<Vec<u8>>,
}

impl Drop for State {
    fn drop(&mut self) {
        // SAFETY: each handle a call returned, destroyed once.
        unsafe {
            self.xmss
                .iter()
                .for_each(|h| lpq_xmss_secret_key_destroy(h.0));
            self.sphincs
                .iter()
                .for_each(|&h| lpq_sphincs_secret_key_destroy(h));
            self.aggregates
                .iter()
                .for_each(|&h| lpq_aggregate_destroy(h));
            self.blobs.iter().for_each(|&h| lpq_blob_matrix_destroy(h));
            self.vrf.iter().for_each(|h| lpq_vrf_key_destroy(h.0));
            self.leanpcs
                .iter()
                .for_each(|h| lpq_leanpcs_committed_destroy(h.0));
        }
    }
}

/// A handle of `list`, or, one time in 16 or when there is none, null: the call must refuse it.
fn handle<T: Clone>(input: &mut Input, list: &[T], null: T) -> (T, bool) {
    if list.is_empty() || input.chance(16) {
        (null, true)
    } else {
        (list[input.below(list.len())].clone(), false)
    }
}

/// A length near `expected`: usually it, else off by one, empty or small.
fn near(input: &mut Input, expected: usize) -> usize {
    match input.below(16) {
        0 => expected.saturating_sub(1),
        1 => expected + 1,
        2 => 0,
        3 => input.below(100),
        _ => expected,
    }
}

/// Bytes of a length near `expected` ([`near`]): from the pool, a fixture or the input.
fn bytes(input: &mut Input, state: &State, expected: usize, fixture: &[u8]) -> Vec<u8> {
    let len = near(input, expected);
    let mut out = match input.below(4) {
        0 if !state.pool.is_empty() => state.pool[input.below(state.pool.len())].clone(),
        1 => input.bytes(len.min(256)),
        _ => fixture.to_vec(),
    };
    out.resize(len, 0);
    if input.chance(32) {
        let other = fixture.to_vec();
        mutate(input, &mut out, &other);
        out.resize(len, 0);
    }
    out
}

/// Calls `f` with a buffer to fill, checks it, and returns its bytes if it succeeded.
fn read(input: &mut Input, call: &str, f: impl FnOnce(*mut LpqBuffer) -> i32) -> Option<Vec<u8>> {
    let mut out = out_buffer();
    let null = input.chance(12);
    let rc = f(if null { null_mut() } else { &mut out });
    let error = check(rc, call);
    if null && rc == 0 {
        finding("medium", format!("{call} succeeded with a null output"));
    }
    let _ = error;
    // SAFETY: a buffer the call wrote.
    (rc == 0).then(|| unsafe { take(out) })
}

fn expect(call: &str, rc_ok: bool, should: bool, error: &str) {
    if rc_ok != should {
        let verdict = if rc_ok { "accepts" } else { "refuses" };
        finding(
            "medium",
            format!("{call} {verdict} a call it should not: {error}"),
        );
    }
}

fn length(call: &str, got: &[u8], want: usize) {
    if got.len() != want {
        finding(
            "medium",
            format!("{call} returned {} bytes, not {want}", got.len()),
        );
    }
}

/// A list of byte strings, each after its 4-byte little-endian length, with now and then a length past the end.
fn prefixed(input: &mut Input, items: &[Vec<u8>]) -> (Vec<u8>, bool) {
    let mut out = Vec::new();
    let mut broken = false;
    for item in items {
        let mut len = item.len() as u32;
        if input.chance(8) {
            len = input.pick(&[len + 1, u32::MAX, len.saturating_sub(1), 0x8000_0000]);
            broken = true;
        }
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(item);
    }
    if input.chance(8) {
        let extra = input.below(4) + 1;
        out.extend(input.bytes(extra));
        broken = true;
    }
    (out, broken)
}

unsafe fn op(input: &mut Input, state: &mut State) {
    let f = fixtures();
    match input.below(26) {
        0 => {
            let threads = input.pick(&[0, 1, 2, threads(), threads() + 1, 4096, usize::MAX]);
            let rc = lpq_setup(threads);
            let error = check(rc, "lpq_setup");
            expect("lpq_setup", rc == 0, threads == self::threads(), &error);
        }
        1 => {
            let bytes = input.pick(&[
                0,
                1,
                4096,
                isize::MAX as usize,
                isize::MAX as usize + 1,
                usize::MAX,
                1 << 62,
            ]);
            let rc = lpq_warm_memory(bytes);
            let error = check(rc, "lpq_warm_memory");
            expect("lpq_warm_memory", rc == 0, bytes <= 4096, &error);
        }
        2 => {
            let seed = bytes(input, state, 32, &f.xmss_seed);
            let b = input.pick(&[0, 1, 2, f.xmss_b, 33, u32::MAX]);
            let arg = Arg::draw(input, &seed);
            let mut out = null_mut();
            let null_out = input.chance(8);
            let rc = lpq_xmss_secret_key_from_seed_pruned(
                arg.ptr,
                arg.len,
                b,
                if null_out { null_mut() } else { &mut out },
            );
            let error = check(rc, "lpq_xmss_secret_key_from_seed_pruned");
            expect(
                "lpq_xmss_secret_key_from_seed_pruned",
                rc == 0,
                seed.len() == 32 && !arg.is_null_with_bytes() && b <= 32 && !null_out,
                &error,
            );
            if rc == 0 {
                state.xmss.push((out, b));
            }
        }
        3 => {
            // From a key's cache, edited or not: only the key's own cache loads.
            let (key, null) = handle(input, &state.xmss, (null_mut(), 0));
            let Some(cache) = read(input, "lpq_xmss_secret_key_cache_to_bytes", |o| {
                lpq_xmss_secret_key_cache_to_bytes(key.0, o)
            }) else {
                return;
            };
            let _ = null;
            let seed = read(input, "lpq_xmss_secret_key_to_bytes", |o| {
                lpq_xmss_secret_key_to_bytes(key.0, o)
            });
            let public_key = read(input, "lpq_xmss_secret_key_public_key", |o| {
                lpq_xmss_secret_key_public_key(key.0, o)
            });
            let (Some(seed), Some(public_key)) = (seed, public_key) else {
                return;
            };
            length("lpq_xmss_secret_key_to_bytes", &seed, 32);
            length("lpq_xmss_secret_key_public_key", &public_key, 40);
            let (mut edited, mut pk) = (cache.clone(), public_key.clone());
            if input.chance(160) {
                mutate(input, &mut edited, &cache);
            }
            if input.chance(32) {
                mutate(input, &mut pk, &public_key);
            }
            let args = (
                Arg::draw(input, &seed),
                Arg::draw(input, &pk),
                Arg::draw(input, &edited),
            );
            let mut out = null_mut();
            let rc = lpq_xmss_secret_key_from_cache_bytes(
                args.0.ptr, args.0.len, args.1.ptr, args.1.len, args.2.ptr, args.2.len, &mut out,
            );
            let error = check(rc, "lpq_xmss_secret_key_from_cache_bytes");
            let nulls = [&args.0, &args.1, &args.2]
                .iter()
                .any(|a| a.is_null_with_bytes());
            let honest = edited == cache && pk == public_key && !nulls;
            if rc == 0 && !honest {
                finding(
                    "high",
                    "lpq_xmss_secret_key_from_cache_bytes loads bytes that are not the key's cache",
                );
            }
            expect(
                "lpq_xmss_secret_key_from_cache_bytes",
                rc == 0,
                honest,
                &error,
            );
            if rc == 0 {
                state.xmss.push((out, key.1));
            }
        }
        4 => {
            let (key, null) = handle(input, &state.xmss, (null_mut(), 0));
            let aliased = input.chance(64);
            let (mut first, mut last) = (0xA5A5_A5A5u32, 0xA5A5_A5A5u32);
            let last_ptr: *mut u32 = if aliased { &mut first } else { &mut last };
            let null_out = input.chance(8);
            let rc = lpq_xmss_secret_key_leaf_indices(
                key.0,
                if null_out { null_mut() } else { &mut first },
                last_ptr,
            );
            let error = check(rc, "lpq_xmss_secret_key_leaf_indices");
            expect(
                "lpq_xmss_secret_key_leaf_indices",
                rc == 0,
                !null && !null_out,
                &error,
            );
            if rc == 0 {
                let want_last = (1u64 << key.1) - 1;
                let got_last = if aliased { first } else { last };
                if u64::from(got_last) != want_last || (!aliased && first != 0) {
                    finding(
                        "medium",
                        format!("leaf indices [{first}, {got_last}] for b = {}", key.1),
                    );
                }
            }
        }
        5 => {
            let (key, null) = handle(input, &state.xmss, (null_mut(), 0));
            let message = bytes(input, state, 40, &f.xmss[0].message);
            let leaf = if input.chance(200) && key.1 < 32 {
                input.u32() % (1 << key.1)
            } else {
                input.u32()
            };
            let arg = Arg::draw(input, &message);
            let signed = read(input, "lpq_xmss_secret_key_sign", |o| {
                lpq_xmss_secret_key_sign(key.0, arg.ptr, arg.len, leaf, o)
            });
            if let Some(signature) = signed {
                if null
                    || message.len() != 40
                    || arg.is_null_with_bytes()
                    || u64::from(leaf) >> key.1 != 0
                {
                    finding("medium", format!("lpq_xmss_secret_key_sign signs at leaf {leaf} of b = {} a {}-byte message", key.1, message.len()));
                }
                length("lpq_xmss_secret_key_sign", &signature, XMSS_SIG);
                if signature[..4] != leaf.to_be_bytes() {
                    finding(
                        "medium",
                        "a leanXMSS signature does not start with its leaf index",
                    );
                }
                let public_key = read(
                    &mut Input::new(&[0xff]),
                    "lpq_xmss_secret_key_public_key",
                    |o| lpq_xmss_secret_key_public_key(key.0, o),
                )
                .unwrap();
                let rc = lpq_xmss_verify(
                    public_key.as_ptr(),
                    40,
                    message.as_ptr(),
                    40,
                    signature.as_ptr(),
                    XMSS_SIG,
                );
                if check(rc, "lpq_xmss_verify") != "" || rc != 0 {
                    finding(
                        "high",
                        "a leanXMSS signature the library made does not verify",
                    );
                }
                state.pool.push(signature);
            }
        }
        6 | 7 => {
            // Either scheme's verify, with adversarial pointers and lengths.
            let sphincs = input.chance(128);
            let signed = if sphincs {
                &f.sphincs[input.below(f.sphincs.len())]
            } else {
                &f.xmss[input.below(f.xmss.len())]
            };
            let sig_len = if sphincs { SPHINCS_SIG } else { XMSS_SIG };
            let pk = bytes(input, state, 40, &signed.public_key);
            let msg = bytes(input, state, 40, &signed.message);
            let sig = bytes(input, state, sig_len, &signed.signature);
            let args = (
                Arg::draw(input, &pk),
                Arg::draw(input, &msg),
                Arg::draw(input, &sig),
            );
            let rc = if sphincs {
                lpq_sphincs_verify(
                    args.0.ptr, args.0.len, args.1.ptr, args.1.len, args.2.ptr, args.2.len,
                )
            } else {
                lpq_xmss_verify(
                    args.0.ptr, args.0.len, args.1.ptr, args.1.len, args.2.ptr, args.2.len,
                )
            };
            let error = check(rc, "lpq_*_verify");
            let honest = pk == signed.public_key
                && msg == signed.message
                && sig == signed.signature
                && ![&args.0, &args.1, &args.2]
                    .iter()
                    .any(|a| a.is_null_with_bytes());
            if rc == 0 && !honest {
                finding(
                    "critical",
                    format!("a signature verifies for edited inputs (sphincs {sphincs})"),
                );
            }
            expect("lpq_*_verify", rc == 0, honest, &error);
        }
        8 => {
            let seed = bytes(input, state, 32, &f.sphincs_seed);
            let arg = Arg::draw(input, &seed);
            let mut out = null_mut();
            let from_bytes = input.chance(128);
            let rc = if from_bytes {
                lpq_sphincs_secret_key_from_bytes(arg.ptr, arg.len, &mut out)
            } else {
                lpq_sphincs_secret_key_from_seed(arg.ptr, arg.len, &mut out)
            };
            let error = check(rc, "lpq_sphincs_secret_key_from_*");
            expect(
                "lpq_sphincs_secret_key_from_*",
                rc == 0,
                seed.len() == 32 && !arg.is_null_with_bytes(),
                &error,
            );
            if rc == 0 {
                state.sphincs.push(out);
                let bytes = read(
                    &mut Input::new(&[0xff]),
                    "lpq_sphincs_secret_key_to_bytes",
                    |o| lpq_sphincs_secret_key_to_bytes(out, o),
                )
                .unwrap();
                if bytes != seed {
                    finding("medium", "a leanSPHINCS key does not encode as its seed");
                }
            }
        }
        9 => {
            let (key, null) = handle(input, &state.sphincs, null_mut());
            let public_key = read(input, "lpq_sphincs_secret_key_public_key", |o| {
                lpq_sphincs_secret_key_public_key(key, o)
            });
            if null && public_key.is_some() {
                finding(
                    "medium",
                    "lpq_sphincs_secret_key_public_key reads a null handle",
                );
            }
            if let Some(pk) = &public_key {
                length("lpq_sphincs_secret_key_public_key", pk, 40);
            }
            // Signing takes long: rarely.
            if input.chance(24) {
                let message = bytes(input, state, 40, &f.sphincs[0].message);
                let arg = Arg::draw(input, &message);
                if let Some(signature) = read(input, "lpq_sphincs_secret_key_sign", |o| {
                    lpq_sphincs_secret_key_sign(key, arg.ptr, arg.len, o)
                }) {
                    length("lpq_sphincs_secret_key_sign", &signature, SPHINCS_SIG);
                    // The read above may have had a null output.
                    let pk = read(
                        &mut Input::new(&[0xff]),
                        "lpq_sphincs_secret_key_public_key",
                        |o| lpq_sphincs_secret_key_public_key(key, o),
                    )
                    .unwrap_or_else(|| finding("medium", "a key signs but has no public key"));
                    let rc = lpq_sphincs_verify(
                        pk.as_ptr(),
                        40,
                        message.as_ptr(),
                        message.len(),
                        signature.as_ptr(),
                        SPHINCS_SIG,
                    );
                    check(rc, "lpq_sphincs_verify");
                    if rc != 0 {
                        finding(
                            "high",
                            "a leanSPHINCS signature the library made does not verify",
                        );
                    }
                    state.pool.push(signature);
                }
            }
        }
        10 => {
            let seed = bytes(input, state, 32, &pseudo_random(9, 32));
            let any = input.u32();
            let first = input.pick(&[0, 1, 1023, 1024, u32::MAX - 3, u32::MAX, any]);
            let last = first.wrapping_add(input.pick(&[0, 1, 5, 63, u32::MAX]));
            if last >= first && last - first > 64 {
                return;
            }
            let arg = Arg::draw(input, &seed);
            let mut out = null_mut();
            let rc = lpq_vrf_key_from_seed_pruned(arg.ptr, arg.len, first, last, &mut out);
            let error = check(rc, "lpq_vrf_key_from_seed_pruned");
            expect(
                "lpq_vrf_key_from_seed_pruned",
                rc == 0,
                seed.len() == 32 && !arg.is_null_with_bytes() && first <= last,
                &error,
            );
            if rc == 0 {
                state.vrf.push((out, first, last, seed));
            }
        }
        11 => {
            let (key, null) = handle(input, &state.vrf, (null_mut(), 0, 0, Vec::new()));
            let slot = match input.below(4) {
                0 => key.1.wrapping_sub(1),
                1 => key.2.wrapping_add(1),
                _ => key
                    .1
                    .wrapping_add(input.u32() % (key.2.wrapping_sub(key.1).wrapping_add(1)).max(1)),
            };
            let Some(root) = read(input, "lpq_vrf_key_root", |o| lpq_vrf_key_root(key.0, o)) else {
                return;
            };
            length("lpq_vrf_key_root", &root, 40);
            let proof = read(input, "lpq_vrf_key_proof", |o| {
                lpq_vrf_key_proof(key.0, slot, o)
            });
            let in_range = !null && (key.1..=key.2).contains(&slot);
            let Some(mut proof) = proof else { return };
            if !in_range {
                finding(
                    "medium",
                    format!(
                        "lpq_vrf_key_proof proves slot {slot} outside [{}, {}]",
                        key.1, key.2
                    ),
                );
            }
            length("lpq_vrf_key_proof", &proof, 1320);
            let mut verify_slot = u64::from(slot);
            let honest = !input.chance(96);
            if !honest {
                match input.below(3) {
                    0 => verify_slot += input.pick(&[1u64, 1 << 32, u64::MAX - u64::from(slot)]),
                    _ => {
                        let other = proof.clone();
                        mutate(input, &mut proof, &other);
                    }
                }
            }
            let (r, p) = (Arg::draw(input, &root), Arg::draw(input, &proof));
            let rc = lpq_vrf_verify(r.ptr, r.len, verify_slot, p.ptr, p.len);
            let error = check(rc, "lpq_vrf_verify");
            let same = verify_slot == u64::from(slot)
                && proof.len() == 1320
                && !r.is_null_with_bytes()
                && !p.is_null_with_bytes();
            let original = read(&mut Input::new(&[0xff]), "lpq_vrf_key_proof", |o| {
                lpq_vrf_key_proof(key.0, slot, o)
            })
            .unwrap();
            let want = same && proof == original;
            if rc == 0 && !want {
                finding(
                    "critical",
                    format!("a VRF proof verifies at slot {verify_slot} edited"),
                );
            }
            expect("lpq_vrf_verify", rc == 0, want, &error);
            // The cache rebuilds the key, and only the key's cache does.
            if let Some(cache) = read(input, "lpq_vrf_key_cache_to_bytes", |o| {
                lpq_vrf_key_cache_to_bytes(key.0, o)
            }) {
                let mut edited = cache.clone();
                if input.chance(128) {
                    mutate(input, &mut edited, &cache);
                }
                let seed = key.3.clone();
                let mut out = null_mut();
                let (s, r, c) = (
                    Arg::draw(input, &seed),
                    Arg::draw(input, &root),
                    Arg::draw(input, &edited),
                );
                let rc = lpq_vrf_key_from_cache_bytes(
                    s.ptr, s.len, r.ptr, r.len, c.ptr, c.len, &mut out,
                );
                check(rc, "lpq_vrf_key_from_cache_bytes");
                if rc == 0 {
                    // Whatever loaded must prove under the root.
                    let slot = read(&mut Input::new(&[0xff]), "lpq_vrf_key_proof", |o| {
                        lpq_vrf_key_proof(out, key.1, o)
                    });
                    match slot {
                        Some(p) if lpq_vrf_verify(root.as_ptr(), 40, u64::from(key.1), p.as_ptr(), p.len()) != 0 => {
                            finding("high", "a VRF key loaded from an edited cache proves a slot that does not verify")
                        }
                        _ => {}
                    }
                    let _ = last_error();
                    state.vrf.push((out, key.1, key.2, seed));
                }
            }
        }
        12 | 13 => {
            let h = &f.aggregates[input.below(f.aggregates.len())];
            let mut proof = h.bytes.clone();
            if input.chance(64) {
                let other = proof.clone();
                mutate(input, &mut proof, &other);
            }
            let xmss = h.xmss.concat();
            let sphincs = h.sphincs.concat();
            let statements = h.statements.concat();
            let da = h.da.map_or_else(Vec::new, |d| d.to_vec());
            // A count whose bytes overflow, or does not match the buffer: only the former is the caller's to send.
            let (mut xc, mut sc, mut lc) = (h.xmss.len(), h.sphincs.len(), h.statements.len());
            let overflow = input.chance(24);
            if overflow {
                match input.below(3) {
                    0 => xc = usize::MAX / 80 + 1,
                    1 => sc = usize::MAX / 40,
                    _ => lc = usize::MAX / 40 + 1,
                }
            }
            let args = (
                Arg::draw(input, &proof),
                Arg::of(&xmss, input.chance(128)),
                Arg::of(&sphincs, true),
                Arg::of(&statements, false),
                Arg::draw(input, &da),
            );
            let mut out = null_mut();
            let null_out = input.chance(8);
            let rc = lpq_aggregate_from_bytes(
                args.0.ptr,
                args.0.len,
                args.1.ptr,
                xc,
                args.2.ptr,
                sc,
                args.3.ptr,
                lc,
                args.4.ptr,
                args.4.len,
                if null_out { null_mut() } else { &mut out },
            );
            let error = check(rc, "lpq_aggregate_from_bytes");
            let want = !overflow
                && !null_out
                && proof == h.bytes
                && !args.0.is_null_with_bytes()
                && !args.4.is_null_with_bytes();
            expect("lpq_aggregate_from_bytes", rc == 0, want, &error);
            if rc == 0 {
                state.aggregates.push(out);
            }
        }
        14 => {
            let (aggregate, null) = handle(input, &state.aggregates, null_mut());
            type Getter = unsafe extern "C" fn(*mut AggregateHandle, *mut LpqBuffer) -> i32;
            let getters: [(Getter, &str, usize); 5] = [
                (lpq_aggregate_to_bytes, "lpq_aggregate_to_bytes", 1),
                (lpq_aggregate_xmss_claims, "lpq_aggregate_xmss_claims", 80),
                (
                    lpq_aggregate_sphincs_claims,
                    "lpq_aggregate_sphincs_claims",
                    80,
                ),
                (
                    lpq_aggregate_leanpcs_statements,
                    "lpq_aggregate_leanpcs_statements",
                    40,
                ),
                (
                    lpq_aggregate_da_commitment,
                    "lpq_aggregate_da_commitment",
                    40,
                ),
            ];
            let (getter, name, record) = getters[input.below(5)];
            let got = read(input, name, |o| getter(aggregate, o));
            if null && got.is_some() {
                finding("medium", format!("{name} reads a null handle"));
            }
            if let Some(got) = got {
                if got.len() % record != 0
                    || (record == 40 && name.ends_with("commitment") && got.len() > 40)
                {
                    finding("medium", format!("{name} returned {} bytes", got.len()));
                }
                let records: Vec<_> = got.chunks(record).collect();
                if record > 1 && !records.windows(2).all(|w| w[0] < w[1]) {
                    finding("medium", format!("{name} is not strictly sorted"));
                }
                state.pool.push(got);
            }
        }
        15 | 16 => {
            // An aggregation an argument makes fail before it proves.
            let h = &f.aggregates[input.below(f.aggregates.len())];
            let mut xmss: Vec<u8> = f.xmss[..input.below(3)]
                .iter()
                .flat_map(|s| [&s.public_key[..], &s.message, &s.signature].concat())
                .collect();
            let sphincs: Vec<u8> = f.sphincs[..input.below(2)]
                .iter()
                .flat_map(|s| [&s.public_key[..], &s.message, &s.signature].concat())
                .collect();
            let (mut rate, mut child_count) = (input.pick(&[1, 2, 3, 4]), input.below(3));
            let children: Vec<*mut AggregateHandle> = (0..40)
                .map(|i| {
                    state
                        .aggregates
                        .get(i % state.aggregates.len().max(1))
                        .copied()
                        .unwrap_or(null_mut())
                })
                .collect();
            let mut leanpcs = vec![f.leanpcs.0.clone(), f.leanpcs.1.clone()];
            let blob = if input.chance(32) && !state.blobs.is_empty() {
                state.blobs[0]
            } else {
                null_mut()
            };
            let mut children_ptr: *const *mut AggregateHandle = children.as_ptr();
            let mut with_leanpcs = input.chance(200);
            match input.below(6) {
                0 => {
                    rate = input.pick(&[0, 5, u32::MAX]);
                }
                1 => {
                    child_count = input.pick(&[33, 1000, usize::MAX]);
                }
                2 => {
                    children_ptr = std::ptr::null();
                    child_count = child_count.max(1);
                }
                3 if !xmss.is_empty() => {
                    let at = 80 + input.below(XMSS_SIG);
                    xmss[at] ^= 1 << input.below(8);
                }
                4 => {
                    let keep = input.below(leanpcs[1].len());
                    leanpcs[1].truncate(keep);
                    with_leanpcs = true;
                }
                _ => {
                    leanpcs[0][0] = 2;
                    with_leanpcs = true;
                }
            }
            let _ = h;
            // Each arm above makes the call fail before it proves.
            let (list, _) = prefixed(input, &if with_leanpcs { leanpcs } else { Vec::new() });
            // An unaligned copy of the handle array.
            let mut raw = vec![0u8; 8 * 41 + 1];
            let children_arg = if children_ptr.is_null() {
                std::ptr::null()
            } else {
                std::ptr::copy_nonoverlapping(
                    children.as_ptr().cast::<u8>(),
                    raw.as_mut_ptr().add(1),
                    8 * 40,
                );
                raw.as_ptr().add(1).cast::<*mut AggregateHandle>()
            };
            let (x, s, l) = (
                Arg::of(&xmss, true),
                Arg::of(&sphincs, false),
                Arg::draw(input, &list),
            );
            let mut out = null_mut();
            let only = input.chance(64);
            let rc = if only {
                let claims = h.xmss.concat();
                let c = Arg::of(&claims, true);
                lpq_aggregate_create_only(
                    children_arg,
                    child_count,
                    x.ptr,
                    xmss.len() / 2344,
                    s.ptr,
                    sphincs.len() / 6852,
                    c.ptr,
                    h.xmss.len(),
                    std::ptr::null(),
                    0,
                    l.ptr,
                    l.len,
                    std::ptr::null(),
                    0,
                    blob,
                    std::ptr::null(),
                    0,
                    rate,
                    &mut out,
                )
            } else {
                lpq_aggregate_create(
                    children_arg,
                    child_count,
                    x.ptr,
                    xmss.len() / 2344,
                    s.ptr,
                    sphincs.len() / 6852,
                    l.ptr,
                    l.len,
                    blob,
                    rate,
                    &mut out,
                )
            };
            let error = check(rc, "lpq_aggregate_create");
            if rc == 0 {
                state.aggregates.push(out);
                finding("medium", format!("lpq_aggregate_create accepts a call with a wrong argument (rate {rate}, {child_count} children)"));
            }
            let _ = error;
        }
        17 => {
            let count = input.pick(&[0, 1, 2, 33, usize::MAX, usize::MAX / 131072 + 1]);
            let blobs = if count == 1 || count == 2 {
                [&f.blob[..], &pseudo_random(7, 131072)].concat()[..count * 131072].to_vec()
            } else {
                Vec::new()
            };
            let arg = if count <= 2 {
                Arg::of(&blobs, input.chance(128))
            } else {
                Arg::of(&f.blob, true)
            };
            let mut out = null_mut();
            let rc = lpq_blob_matrix_create(arg.ptr, count, &mut out);
            let error = check(rc, "lpq_blob_matrix_create");
            expect(
                "lpq_blob_matrix_create",
                rc == 0,
                count == 1 || count == 2,
                &error,
            );
            if rc == 0 {
                let commitment = read(
                    &mut Input::new(&[0xff]),
                    "lpq_blob_matrix_commitment",
                    |o| lpq_blob_matrix_commitment(out, o),
                )
                .unwrap();
                length("lpq_blob_matrix_commitment", &commitment, 40);
                if count == 1
                    && Some(commitment.as_slice()) != f.aggregates[0].da.as_ref().map(|d| &d[..])
                {
                    finding(
                        "high",
                        "one blob commits other than the aggregate over it carries",
                    );
                }
                state.blobs.push(out);
            }
        }
        18 => {
            let (blobs, null) = handle(input, &state.blobs, null_mut());
            let got = read(input, "lpq_blob_matrix_commitment", |o| {
                lpq_blob_matrix_commitment(blobs, o)
            });
            if null && got.is_some() {
                finding("medium", "lpq_blob_matrix_commitment reads a null handle");
            }
        }
        19 => {
            // Commit: counts off a power of two or out of range fail before reading; 2^16 words commits, unaligned.
            if state.leanpcs.len() >= 2 {
                return;
            }
            let count = input.pick(&[
                0,
                1,
                1 << 15,
                (1 << 16) + 1,
                1 << 16,
                1 << 33,
                usize::MAX,
                3 << 16,
            ]);
            let words = pseudo_random(u64::from(input.byte()), 8 << 16);
            let arg = Arg::of(&words, input.chance(128));
            let unaligned = input.chance(128) && count == 1 << 16;
            let copy;
            let ptr = if input.chance(16) {
                std::ptr::null()
            } else if unaligned {
                copy = [&[0u8][..], &words].concat();
                copy.as_ptr().add(1)
            } else {
                arg.ptr
            };
            let mut out = null_mut();
            let rc = lpq_leanpcs_commit(ptr.cast(), count, &mut out);
            let error = check(rc, "lpq_leanpcs_commit");
            expect(
                "lpq_leanpcs_commit",
                rc == 0,
                count == 1 << 16 && !ptr.is_null(),
                &error,
            );
            if rc == 0 {
                state.leanpcs.push((out, 16, false));
            }
        }
        20 => {
            // Open: a wrong point leaves it to open; a second open fails; the result verifies, an edit does not.
            let (index, null) = if state.leanpcs.is_empty() || input.chance(16) {
                (usize::MAX, true)
            } else {
                (input.below(state.leanpcs.len()), false)
            };
            let (handle, n, opened) = if null {
                (null_mut(), 16, false)
            } else {
                state.leanpcs[index]
            };
            let len = near(input, 24 * n);
            let point = pseudo_random(u64::from(input.byte()), len);
            let arg = Arg::draw(input, &point);
            let (mut claim, mut proof) = (out_buffer(), out_buffer());
            let aliased = input.chance(16);
            let null_out = input.chance(8);
            let proof_ptr: *mut LpqBuffer = if aliased { &mut claim } else { &mut proof };
            let rc = lpq_leanpcs_committed_open(
                handle,
                arg.ptr,
                arg.len,
                if null_out { null_mut() } else { &mut claim },
                proof_ptr,
            );
            let error = check(rc, "lpq_leanpcs_committed_open");
            let want =
                !null && !opened && !null_out && point.len() == 24 * n && !arg.is_null_with_bytes();
            expect("lpq_leanpcs_committed_open", rc == 0, want, &error);
            if rc != 0 {
                return;
            }
            state.leanpcs[index].2 = true;
            if aliased {
                // The claim's buffer is overwritten by the proof's: the header does not forbid the alias.
                take(claim);
                return;
            }
            let (claim, proof) = (take(claim), take(proof));
            length("lpq_leanpcs_committed_open", &claim, 66 + 24 * n);
            if claim[42..42 + 24 * n] != point[..] {
                finding("high", "an opened claim is not at the point given");
            }
            let mut edited = claim.clone();
            let edit = input.chance(64);
            if edit {
                let at = 2 + input.below(edited.len() - 2);
                edited[at] ^= 1 << input.below(8);
            }
            let rc = lpq_leanpcs_verify(edited.as_ptr(), edited.len(), proof.as_ptr(), proof.len());
            let error = check(rc, "lpq_leanpcs_verify");
            expect("lpq_leanpcs_verify", rc == 0, !edit, &error);
            state.pool.push(claim);
            state.pool.push(proof);
        }
        21 => {
            // Verify and statement on edited claims and lists.
            let (mut claim, mut proof) = f.leanpcs.clone();
            let (c0, p0) = (claim.clone(), proof.clone());
            match input.below(3) {
                0 => mutate(input, &mut claim, &c0),
                1 => mutate(input, &mut proof, &p0),
                _ => {}
            }
            let (c, p) = (Arg::draw(input, &claim), Arg::draw(input, &proof));
            let rc = lpq_leanpcs_verify(c.ptr, c.len, p.ptr, p.len);
            let error = check(rc, "lpq_leanpcs_verify");
            let honest =
                claim == c0 && proof == p0 && !c.is_null_with_bytes() && !p.is_null_with_bytes();
            if rc == 0 && !honest {
                finding(
                    "critical",
                    format!(
                        "an edited leanPCS opening verifies (claim edited {})",
                        claim != c0
                    ),
                );
            }
            expect("lpq_leanpcs_verify", rc == 0, honest, &error);
            let count = input.pick(&[0, 1, 2, 64, 65]);
            let mut claims = vec![f.leanpcs.0.clone(); count];
            let bad_claim = count > 0 && input.chance(32);
            if bad_claim {
                let at = input.below(count);
                claims[at][input.pick(&[0, 1])] = input.pick(&[0, 2, 15, 33, 255]);
            }
            let (list, broken) = prefixed(input, &claims);
            let arg = Arg::draw(input, &list);
            let statement = read(input, "lpq_leanpcs_statement", |o| {
                lpq_leanpcs_statement(arg.ptr, arg.len, o)
            });
            let want =
                (1..=64).contains(&count) && !broken && !bad_claim && !arg.is_null_with_bytes();
            if statement.is_some() && !want {
                finding("medium", format!("lpq_leanpcs_statement accepts {count} claims, broken {broken}, bad {bad_claim}"));
            }
            if let Some(statement) = statement {
                length("lpq_leanpcs_statement", &statement, 40);
                if count == 1
                    && !f.aggregates[0]
                        .statements
                        .iter()
                        .any(|s| s[..] == statement[..])
                {
                    finding("high", "the statement of one claim is not the one the aggregate over its opening proves");
                }
            }
        }
        22 => {
            // Several threads on the same handles: reads, verifies, one open that exactly one thread wins.
            let committed = state.leanpcs.iter().position(|h| !h.2);
            // Handles cross threads as addresses: the header lets a commitment be used from several.
            let committed_handle = committed.map(|i| state.leanpcs[i].0 as usize);
            let aggregate = state.aggregates.first().map(|&h| h as usize);
            let threads = 2 + input.below(3);
            let wins = std::sync::atomic::AtomicUsize::new(0);
            std::thread::scope(|scope| {
                for t in 0..threads {
                    let wins = &wins;
                    scope.spawn(move || {
                        let signed = &f.xmss[t % f.xmss.len()];
                        let rc = lpq_xmss_verify(
                            signed.public_key.as_ptr(),
                            40,
                            signed.message.as_ptr(),
                            40,
                            signed.signature.as_ptr(),
                            XMSS_SIG,
                        );
                        if check(rc, "lpq_xmss_verify") != "" || rc != 0 {
                            finding(
                                "high",
                                "an honest leanXMSS signature fails to verify under threads",
                            );
                        }
                        if let Some(aggregate) = aggregate {
                            let mut out = out_buffer();
                            let rc =
                                lpq_aggregate_to_bytes(aggregate as *mut AggregateHandle, &mut out);
                            check(rc, "lpq_aggregate_to_bytes");
                            take(out);
                        }
                        if let Some(handle) = committed_handle {
                            let point = pseudo_random(t as u64, 24 * 16);
                            let (mut claim, mut proof) = (out_buffer(), out_buffer());
                            let rc = lpq_leanpcs_committed_open(
                                handle as *mut LeanpcsCommittedHandle,
                                point.as_ptr(),
                                point.len(),
                                &mut claim,
                                &mut proof,
                            );
                            let error = check(rc, "lpq_leanpcs_committed_open");
                            if rc == 0 {
                                wins.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                                let (claim, proof) = (take(claim), take(proof));
                                if lpq_leanpcs_verify(
                                    claim.as_ptr(),
                                    claim.len(),
                                    proof.as_ptr(),
                                    proof.len(),
                                ) != 0
                                {
                                    finding(
                                        "high",
                                        "an opening made under threads does not verify",
                                    );
                                }
                                let _ = last_error();
                            } else if !error.contains("already opened") {
                                finding(
                                    "medium",
                                    format!(
                                        "a concurrent open fails otherwise than as opened: {error}"
                                    ),
                                );
                            }
                        }
                    });
                }
            });
            if let Some(i) = committed {
                state.leanpcs[i].2 = true;
                let wins = wins.into_inner();
                if wins != 1 {
                    finding(
                        "high",
                        format!("{wins} concurrent opens of one commitment succeed"),
                    );
                }
            }
        }
        23 => {
            // In a forked child the prover's calls fail, as the header says, and verifying still works; none hangs.
            let h = &f.aggregates[0];
            let signed = &f.xmss[0];
            let words = pseudo_random(8, 8 << 16);
            let pid = libc::fork();
            if pid == 0 {
                let mut code = 0;
                let mut out = null_mut();
                if lpq_leanpcs_commit(words.as_ptr().cast(), 1 << 16, &mut out) != 1 {
                    code |= 1;
                }
                if lpq_setup(threads()) != 1 {
                    code |= 2;
                }
                if lpq_warm_memory(4096) != 1 {
                    code |= 4;
                }
                let (x, s, l) = (h.xmss.concat(), h.sphincs.concat(), h.statements.concat());
                let da = h.da.map_or_else(Vec::new, |d| d.to_vec());
                let mut aggregate = null_mut();
                let rc = lpq_aggregate_from_bytes(
                    h.bytes.as_ptr(),
                    h.bytes.len(),
                    x.as_ptr(),
                    h.xmss.len(),
                    s.as_ptr(),
                    h.sphincs.len(),
                    l.as_ptr(),
                    h.statements.len(),
                    da.as_ptr(),
                    da.len(),
                    &mut aggregate,
                );
                if rc != 0 {
                    code |= 8;
                }
                if lpq_xmss_verify(
                    signed.public_key.as_ptr(),
                    40,
                    signed.message.as_ptr(),
                    40,
                    signed.signature.as_ptr(),
                    XMSS_SIG,
                ) != 0
                {
                    code |= 16;
                }
                if let Some(&(committed, n, false)) = state.leanpcs.first() {
                    let point = vec![0u8; 24 * n];
                    let (mut claim, mut proof) = (out_buffer(), out_buffer());
                    if lpq_leanpcs_committed_open(
                        committed,
                        point.as_ptr(),
                        point.len(),
                        &mut claim,
                        &mut proof,
                    ) != 1
                    {
                        code |= 32;
                    }
                }
                libc::_exit(code);
            }
            assert!(pid > 0, "fork");
            let start = std::time::Instant::now();
            let mut status = 0;
            while libc::waitpid(pid, &mut status, libc::WNOHANG) == 0 {
                if start.elapsed() > std::time::Duration::from_secs(60) {
                    // The child's stacks, if gdb is on PATH.
                    let _ = std::process::Command::new("gdb")
                        .args([
                            "-p",
                            &pid.to_string(),
                            "-batch",
                            "-ex",
                            "thread apply all bt",
                        ])
                        .stdin(std::process::Stdio::null())
                        .status();
                    libc::kill(pid, libc::SIGKILL);
                    libc::waitpid(pid, &mut status, 0);
                    finding("medium", "a call hangs in a forked child");
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
            }
            if !libc::WIFEXITED(status) || libc::WEXITSTATUS(status) != 0 {
                finding("medium", format!("a forked child: wait status {status:#x} (exit bits: 1 commit, 2 setup, 4 warm, 8 verify an aggregate, 16 verify a signature, 32 open)"));
            }
        }
        24 => {
            // A small stack, as a musl thread's (128 KiB) or smaller: the verifiers fit, with the header's budgets.
            let stack = input.pick(&[48 << 10, 64 << 10, 128 << 10]);
            let sphincs = &f.sphincs[0];
            let xmss = &f.xmss[0];
            let h = &f.aggregates[0];
            std::thread::Builder::new()
                .stack_size(stack)
                .spawn(move || {
                    let rc = lpq_sphincs_verify(
                        sphincs.public_key.as_ptr(),
                        40,
                        sphincs.message.as_ptr(),
                        40,
                        sphincs.signature.as_ptr(),
                        SPHINCS_SIG,
                    );
                    let rc = rc
                        | lpq_xmss_verify(
                            xmss.public_key.as_ptr(),
                            40,
                            xmss.message.as_ptr(),
                            40,
                            xmss.signature.as_ptr(),
                            XMSS_SIG,
                        );
                    let (claim, proof) = &f.leanpcs;
                    let rc = rc
                        | lpq_leanpcs_verify(
                            claim.as_ptr(),
                            claim.len(),
                            proof.as_ptr(),
                            proof.len(),
                        );
                    let (x, s, l) = (h.xmss.concat(), h.sphincs.concat(), h.statements.concat());
                    let da = h.da.map_or_else(Vec::new, |d| d.to_vec());
                    let mut aggregate = null_mut();
                    let rc = rc
                        | lpq_aggregate_from_bytes(
                            h.bytes.as_ptr(),
                            h.bytes.len(),
                            x.as_ptr(),
                            h.xmss.len(),
                            s.as_ptr(),
                            h.sphincs.len(),
                            l.as_ptr(),
                            h.statements.len(),
                            da.as_ptr(),
                            da.len(),
                            &mut aggregate,
                        );
                    if rc != 0 {
                        finding(
                            "high",
                            format!(
                                "an honest verification fails on a {stack}-byte stack: {}",
                                last_error()
                            ),
                        );
                    }
                    lpq_aggregate_destroy(aggregate);
                })
                .expect("a thread")
                .join()
                .unwrap_or_else(|_| {
                    finding(
                        "high",
                        format!("a verification panics on a {stack}-byte stack"),
                    )
                });
        }
        _ => {
            // Frees and destroys of nothing, and the version.
            lpq_buffer_free(null_mut(), 0);
            lpq_buffer_free(null_mut(), input.below(100));
            lpq_xmss_secret_key_destroy(null_mut());
            lpq_sphincs_secret_key_destroy(null_mut());
            lpq_aggregate_destroy(null_mut());
            lpq_blob_matrix_destroy(null_mut());
            lpq_vrf_key_destroy(null_mut());
            lpq_leanpcs_committed_destroy(null_mut());
            lpq_set_low_memory(i32::from(input.byte() & 1));
            lpq_abi_9();
            let _ = lpq_protocol_version();
            let _ = read(input, "lpq_last_error", |o| lpq_last_error(o));
        }
    }
}

fuzz_target!(|data: &[u8]| {
    fixtures();
    let mut input = Input::new(data);
    let mut state = State::default();
    for _ in 0..16 {
        if input.is_empty() {
            break;
        }
        // SAFETY: every call passes what the header allows.
        unsafe { op(&mut input, &mut state) };
    }
});

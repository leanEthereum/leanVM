//! Programs that compiled to something other than what they say, or crashed the
//! compiler. Each is now rejected with a diagnostic, or compiled as written.

use crate::common::compile;
use lean_vm_core::cpu::execute;
use primitives::field::{F64, F128, g_pow};
use zkdsl_compiler::parse;

#[test]
fn ambiguous_programs_are_rejected_when_parsed() {
    let main = "\n\ndef main():\n    r = f(3)\n    return\n";
    for (src, want) in [
        // Read as `log(2x) < 8`, where Python reads `2·log x < 8`.
        (
            "def main():\n    x = GEN ** 5\n    assert log(x) * 2 < 8\n    return\n".to_string(),
            "put the whole operand inside `log(…)`",
        ),
        (
            "def main():\n    r = match(log(GEN) * GEN, range(0, 2), lambda i: i)\n    return\n".into(),
            "put the whole operand inside `log(…)`",
        ),
        // The constant was substituted into the parameter, so every arm was `f(2)`.
        (
            "K = 2\n\ndef f(a):\n    return a\n\ndef main():\n    r = match(log(GEN), range(0, 2), lambda K: f(K))\n    return\n"
                .into(),
            "lambda parameter",
        ),
        // Expanded one arm per integer until memory ran out.
        (
            "def main():\n    r = match(log(GEN), range(0, 65537), lambda j: j)\n    return\n".into(),
            "at most 65536 arms",
        ),
        // Substitution ran past these rebindings, so `return k` returned 3.
        (
            format!("def f(k: Const):\n    if const(k == 3):\n        k = 9\n    return k{main}"),
            "Const parameter",
        ),
        (
            format!("def f(k: Const):\n    for j in unroll(0, 1):\n        k = 9\n    return k{main}"),
            "Const parameter",
        ),
        (
            "def main():\n    for i in unroll(0, 1):\n        if const(i == 0):\n            i = 7\n        print(i)\n    return\n"
                .into(),
            "`unroll` counter",
        ),
        // Truncated to a 4-cell buffer whose bound check still allowed 2^32 + 4.
        (
            "def main():\n    b = HeapBuf(4294967300)\n    return\n".into(),
            "does not fit in u32",
        ),
        // Sliced backwards and panicked.
        ("def f)(:\n    return\n".into(), "needs `)` after `(`"),
        // Substituted into every `GEN ** k`.
        ("GEN = 3\n\ndef main():\n    return\n".into(), "builtin"),
        // Fell back to the field reading, `2^128 - 1 XOR 1`.
        (
            "X = 340282366920938463463374607431768211455 + 1\n\ndef main():\n    return\n".into(),
            "overflows",
        ),
    ] {
        let err = parse(&src).err().unwrap_or_else(|| panic!("accepted:\n{src}"));
        assert!(err.contains(want), "`{err}` does not say `{want}`, for:\n{src}");
    }
}

#[test]
fn ill_formed_calls_are_rejected_when_lowered() {
    for (src, want) in [
        // `main` halts the machine, so the call ended the run with a success.
        (
            "def f():\n    main()\n    return\n\ndef main():\n    f()\n    return\n",
            "`main` is the entry point",
        ),
        // Read the third cell through a two-cell parameter.
        (
            "@inline\ndef f(s: StackBuf(2)):\n    return s[0]\n\ndef main():\n    t = StackBuf(3)\n    t[0] = 1\n    r = f(t)\n    return\n",
            "is a StackBuf(2), got a StackBuf(3)",
        ),
        // Built every copy before lowering any, with no bound on the count.
        (
            "def main():\n    x = 1\n    for i in unroll(0, 1048577):\n        x = x + 1\n    return\n",
            "at most 1048576 copies",
        ),
        // Collected one word per integer, and the failed allocation aborted the process.
        (
            "def main():\n    out = StackBuf(13)\n    keccak_cells([0 for k in unroll(0, 1048577)], out)\n    return\n",
            "at most 1048576 words",
        ),
        (
            "def main():\n    b = StackBuf(41)\n    hint_decompose_bits_exponent(b, GEN, 41)\n    return\n",
            "at most 40 bits",
        ),
        // A start past `u32` became a runtime field value: `2^32` read as `GEN ** 32`, so the digits of `n >> 32`.
        (
            "def main():\n    d = StackBuf(2)\n    hint_decompose_digits_exponent(d, GEN ** 5, 8, 2, 4, 4294967296)\n    return\n",
            "does not fit in u32",
        ),
        // `at + count` wrapped to 1, and the windows were written below the buffer.
        (
            "def main():\n    b = StackBuf(1)\n    hint_windows_exponent(b, GEN, 0, 1, 2, 4294967295)\n    return\n",
            "its StackBuf destination has 1",
        ),
        // `cap=` absorbs with no padding, and ignored `pad_tail=1`.
        (
            "def main():\n    s = StackBuf(13)\n    keccak([0, 0], [0, 0], s)\n    t = StackBuf(4)\n    o = StackBuf(13)\n    keccak([0, 0], [0, 0], o, tail=t, cap=s, pad_tail=1)\n    return\n",
            "takes no len=, pad_tail= or padded=",
        ),
        // `padded=1` says the padding's first byte is in the message's last cell, so `len` cannot end a cell.
        (
            "def main():\n    o = StackBuf(2)\n    keccak([0, 0], [0, 0], o, len=48, padded=1)\n    return\n",
            "keccak padded= is 0, or 1 with len= inside a cell",
        ),
        // `pad_tail=1` already puts the padding's first byte after the message.
        (
            "def main():\n    k = StackBuf(5)\n    o = StackBuf(2)\n    keccak([0, 0], [0, 0], o, tail=k[1:5], len=80, pad_tail=1, padded=1)\n    return\n",
            "and no pad_tail=",
        ),
        // A window starts at an even byte below 16, in a 2-cell or a 13-cell `out`.
        (
            "def main():\n    o = StackBuf(2)\n    keccak([1, 2], [3, 4], o, window=3)\n    return\n",
            "keccak window= is an even compile-time integer below 16",
        ),
        (
            "def main():\n    o = StackBuf(1)\n    keccak_cells([1, 2], o, window=2)\n    return\n",
            "a keccak window= is written to a 2-cell run (one value) or a 13-cell run (six)",
        ),
        // The padding byte follows a window's 18 bytes in its 32: a window, at byte 12 at most, and `pad=` is a flag.
        (
            "def main():\n    o = StackBuf(2)\n    keccak([1, 2], [3, 4], o, pad=1)\n    return\n",
            "keccak pad=1 takes a window= at byte 12 at most",
        ),
        (
            "def main():\n    o = StackBuf(13)\n    keccak_cells([1, 2], o, window=14, pad=1)\n    return\n",
            "keccak pad=1 takes a window= at byte 12 at most",
        ),
        (
            "def main():\n    o = StackBuf(2)\n    keccak_place([1, 2], o, window=2, pad=2)\n    return\n",
            "keccak pad=1 takes a window= at byte 12 at most",
        ),
        // Place mode reads one state and writes a window.
        (
            "def main():\n    o = StackBuf(2)\n    keccak_place([1, 2], o)\n    return\n",
            "keccak_place takes window=",
        ),
        (
            "def main():\n    o = StackBuf(2)\n    keccak_place([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], o, window=0)\n    return\n",
            "keccak_place reads at most 13 cells, got 14",
        ),
        // The Keccak builtins write their `out` and return nothing.
        (
            "def main():\n    o = StackBuf(2)\n    x = keccak_place([1, 2], o, window=0)\n    return\n",
            "keccak_place is a statement",
        ),
        (
            "def main():\n    o = StackBuf(2)\n    a, b = match(log(GEN), range(0, 2), lambda j: keccak_place([1, 2], o, window=0))\n    return\n",
            "keccak_place is a statement",
        ),
    ] {
        let ast = parse(src).unwrap();
        let Err(err) = std::panic::catch_unwind(|| compile(&ast)) else {
            panic!("accepted:\n{src}");
        };
        let msg = err.downcast_ref::<String>().map(String::as_str).unwrap_or("");
        assert!(msg.contains(want), "`{msg}` does not say `{want}`, for:\n{src}");
    }
}

#[test]
fn programs_compile_as_written() {
    let runs = |src: &str, witness: &[(&str, F128)]| {
        let witness: Vec<_> = witness
            .iter()
            .map(|&(name, v)| (name.to_string(), vec![vec![v]]))
            .collect();
        execute(&compile(&parse(src).unwrap()), &witness, [F128::ZERO; 2])
            .unwrap_or_else(|e| panic!("{e:?}, for:\n{src}"));
    };
    // Integers past `u32` were compared as field elements, `2^33 XOR 2^33 = 0`.
    runs(
        "def main():\n    if const(8589934592 + 8589934592 == 17179869184):\n        x = 1\n    else:\n        assert GEN == 1\n    return\n",
        &[],
    );
    // The stream name was substituted too, so the run read stream `8`.
    runs(
        "SEED = 8\n\ndef main():\n    s = StackBuf(1)\n    hint_witness(s, \"SEED\")\n    assert s[0] == 8\n    return\n",
        &[("SEED", F128::from(F64(8)))],
    );
    // Identical builtin arms were taken for a fused dispatch to a function named after the builtin.
    runs(
        "def main():\n    r = match(log(GEN), range(0, 2), lambda j: const(36893488147419103233))\n    assert r == 36893488147419103233\n    return\n",
        &[],
    );
    // A call in a runtime bound ran twice, popping the stream twice.
    runs(
        "def stop():\n    s = hint_witness(\"stop\")\n    assert log(s) < 8\n    return s\n\ndef main():\n    for i in mul_range(1, stop()):\n        x = i\n    return\n",
        &[("stop", g_pow(3).into())],
    );
    // A `HeapBuf` after a branch whose first arm emits nothing was allocated on that arm's exit jump, which a run
    // taking another arm skips: its pointer stayed unwritten. An `if` with an empty fall-through arm, a `match` whose
    // arm 0 is an inline call returning its target, and a chain whose head's arms are only its chain jumps.
    runs(
        "def main():\n    x = hint_witness(\"x\")\n    if x != GEN:\n        y = x * x\n    b = HeapBuf(2)\n    b[1] = 5\n    return\n",
        &[("x", g_pow(2).into())],
    );
    let main = "def main():\n    x = hint_witness(\"x\")\n    s = StackBuf(1)\n    s[0] = 3\n";
    let after = "    b = HeapBuf(2)\n    b[1] = 5\n    return\n";
    runs(
        &format!(
            "@inline\ndef f(z, i: Const):\n    if const(i == 1):\n        w = z * z\n    return z\n\n{main}    s[0] = match(log(x), range(0, 2), lambda i: f(s[0], i))\n{after}"
        ),
        &[("x", g_pow(1).into())],
    );
    runs(
        &format!(
            "@inline\ndef f(z, i: Const, k: Const):\n    if const(k == 1):\n        w = z * z\n    return z\n\n{main}    for k in unroll(0, 2):\n        s[0] = match(log(x), range(0, 2), lambda i: f(s[0], i, k))\n{after}"
        ),
        &[("x", g_pow(0).into())],
    );
    // A `HeapBuf` moved before the statement holding the first call went ahead of one queued just before that
    // statement, so the program was rejected.
    for e in [0, 1] {
        runs(
            "def sq(x):\n    return x * x\n\ndef main():\n    a = hint_witness(\"a\")\n    early = HeapBuf(2)\n    if a == GEN:\n        y = sq(a)\n    late = HeapBuf(2)\n    late[1] = 5\n    early[1] = 5\n    return\n",
            &[("a", g_pow(e).into())],
        );
    }
    // A builtin call as a store's value was looked up as a function.
    compile(
        &parse("def main():\n    bits = StackBuf(4)\n    out = StackBuf(1)\n    out[0] = hint_log2_ceil(bits, 4, 0)\n    return\n")
            .unwrap(),
    );
}

/// A `return` nested in `main` was ignored, the code after it running anyway.
#[test]
#[should_panic(expected = "`return` in `main` is allowed only as its last statement")]
fn nested_return_in_main_is_rejected() {
    let src = "def main():\n    x = 1\n    if x == 1:\n        return\n    assert x == 2\n    return\n";
    let _ = compile(&parse(src).expect("parse"));
}

/// `main`'s `return` evaluated nothing, so `return check(x)` dropped the call and the assertion in it, which Python
/// makes.
#[test]
fn valued_return_in_main_is_rejected() {
    let check = "def check(v):\n    assert v == 1\n    return v\n\n";
    for src in [
        format!("{check}def main():\n    x = hint_witness(\"x\")\n    return check(x)\n"),
        "def main():\n    x = hint_witness(\"x\")\n    return 1 / (x + 2)\n".to_string(),
        "def main():\n    return 0\n".to_string(),
    ] {
        let ast = parse(&src).expect("parse");
        let Err(err) = std::panic::catch_unwind(|| compile(&ast)) else {
            panic!("compiled: {src:?}");
        };
        let msg = err.downcast_ref::<String>().map(String::as_str).unwrap_or("");
        assert!(msg.contains("`return` in `main` takes no value"), "{msg}, for {src:?}");
    }
    compile(
        &parse(&format!(
            "{check}def main():\n    x = hint_witness(\"x\")\n    y = check(x)\n    return\n"
        ))
        .unwrap(),
    );
}

/// The copy-removal pass (`opt.rs`) across branches and dispatch arms: an honest program runs, and one whose assert
/// fails does not. Arms of a `match` share their frame cells, and a branch's join cell has one writer per path.
#[test]
fn copy_removal_keeps_every_path() {
    let run = |src: &str| execute(&compile(&parse(src).unwrap()), &[], [F128::ZERO; 2]);
    let honest = [
        // `x[0]` is 1 on one path only, so `x[0] * w` is no copy of `w`.
        "def f(c, y, w, v):\n    x = StackBuf(1)\n    if c == 0:\n        x[0] = 1\n    else:\n        x[0] = y\n    z = x[0] * w\n    assert z == v\n    return 0\n\ndef main():\n    r = f(GEN, GEN ** 3, GEN ** 5, GEN ** 8)\n    return\n",
        // Arm 0's temporary is retargeted; arm 1 reuses its cell for an unrelated value.
        "def f(x, c, a, b):\n    r = match(log(c), range(0, 2), lambda i: g(x, a, b, i))\n    return r\n\n@inline\ndef g(x, a, b, i: Const):\n    if const(i == 0):\n        t = a * b\n        assert t == x\n        y = 0\n    else:\n        u = a + b\n        y = u * u\n    return y\n\ndef main():\n    r = f(GEN ** 2, GEN, GEN ** 3, GEN ** 4)\n    return\n",
        // The assert on `v`, an argument, runs on one path only: retargeting `t` into `v` must not move it.
        "def f(a, v, c):\n    t = a * a\n    if c == 0:\n        assert t == v\n    return 0\n\ndef main():\n    r = f(GEN, GEN ** 5, GEN)\n    return\n",
        // Each arm jumps through the same cells to its own join, where `t` is still read.
        "def f(c, a, b, p):\n    r = match(log(c), range(0, 2), lambda i: g(a, b, p, i))\n    return r\n\n@inline\ndef g(a, b, p, i: Const):\n    if const(i == 0):\n        t = a * b\n        s = StackBuf(1)\n        s[0] = t\n        if p == 0:\n            print(a)\n        else:\n            print(b)\n        y = t * s[0]\n    else:\n        t2 = a + b\n        s2 = StackBuf(1)\n        s2[0] = t2\n        if p == 0:\n            print(b)\n        else:\n            print(a)\n        y = p * b\n    return y\n\ndef main():\n    r = f(GEN ** 0, GEN ** 3, GEN ** 4, GEN)\n    assert r == GEN ** 14\n    return\n",
    ];
    for src in honest {
        run(src).unwrap_or_else(|e| panic!("{e:?}, for:\n{src}"));
    }
    // `v` is written before the branch and only asserted after it: the assert must survive.
    let failing = "def f(a, b):\n    v = a * b\n    if a == GEN:\n        return 0\n    assert a + b == v\n    return v\n\ndef main():\n    r = f(GEN ** 2, GEN ** 3)\n    return\n";
    assert!(run(failing).is_err(), "an assert that fails was compiled away");
}

/// `x ** 0` never evaluated `x`, dropping the assertion in `one()`.
#[test]
fn zero_power_evaluates_its_base() {
    let src = "def one():\n    x = hint_witness(\"x\")\n    assert x == 1\n    return x\n\ndef main():\n    y = one() ** 0\n    return\n";
    let run = |x: u64| {
        execute(
            &compile(&parse(src).unwrap()),
            &[("x".into(), vec![vec![F128::from(F64(x))]])],
            [F128::ZERO; 2],
        )
    };
    run(1).unwrap();
    assert!(run(2).is_err());
}

/// A fused `match` evaluated the shared arguments before its selector, so the selector's `HeapBuf` was allocated after
/// the arguments'. Arm `i` returns its argument times `g^(10 i)`, so the relation also pins the arm that ran. The
/// second `match` has distinct arms and does not fuse: both lowerings must agree.
#[test]
fn fused_match_evaluates_its_selector_first() {
    let head = "@inline\ndef sel(saved):\n    first = HeapBuf(1)\n    saved[1] = first\n    return GEN\n\n@inline\ndef arg():\n    second = HeapBuf(1)\n    return second\n\ndef f(p, i: Const):\n    return p * GEN ** (10 * i)\n\ndef main():\n    saved = HeapBuf(1)\n";
    for arms in [
        "range(0, 2), lambda i: f(arg(), i)",
        "range(0, 1), lambda i: f(arg(), i), range(1, 2), lambda i: f(arg() * 1, i)",
    ] {
        let src =
            format!("{head}    r = match(log(sel(saved)), {arms})\n    assert r == saved[1] * GEN ** 11\n    return\n");
        execute(&compile(&parse(&src).unwrap()), &[], [F128::ZERO; 2]).unwrap_or_else(|e| panic!("{e:?}, for:\n{src}"));
    }
}

/// Python ends a line at a lone carriage return, restarts the indentation after a form feed and reads an identifier
/// NFKC-normalized, so a program spelled with any of them compiled to something other than what Python, and an
/// editor, show: the `assert` after a comment ended by `\r` was dropped as part of the comment, the `assert` after a
/// form feed ran only in the `if` above it, and `𝐱` was a second name beside `x`. A tab is one column to the parser
/// and four or eight to an editor, so an `if` body indented by spaces under tab-indented lines showed outside the `if`.
/// All are rejected.
#[test]
fn source_python_reads_otherwise_is_rejected() {
    for (src, want) in [
        (
            "def main():\n    x = hint_witness(\"x\")  # note\r    assert x == 1\n    return\n",
            "control character '\\r'",
        ),
        (
            "def main():\r\n    x = hint_witness(\"x\")  # note\r    assert x == 1\r\n    return\r\n",
            "control character '\\r'",
        ),
        (
            "def main():\n    x = hint_witness(\"x\")\n    p = GEN ** 0\n    if x == 1:\n        p[1] = 7\n   \x0c    assert x == 2\n    return\n",
            "control character '\\u{c}'",
        ),
        (
            "def main():\n    x = hint_witness(\"x\")\n\x0b   assert x == 1\n    return\n",
            "control character '\\u{b}'",
        ),
        (
            "def main():\n    x = hint_witness(\"x\")\n    assert x == 1  # \0\n    return\n",
            "control character '\\0'",
        ),
        (
            "def main():\n    x = hint_witness(\"x\")\n    \u{1d431} = 5\n    p = GEN ** 0\n    p[1] = x\n    return\n",
            "non-ASCII",
        ),
        (
            "def main():\n    \u{ff58} = hint_witness(\"x\")\n    return\n",
            "non-ASCII",
        ),
        (
            "def main():\n    x = hint_witness(\"x\")\n    print(\"#\", \u{1d431})\n    return\n",
            "non-ASCII",
        ),
        (
            "def main():\n\tx = hint_witness(\"x\")\n\tif x == 1:\n        p = GEN ** 0\n        p[1] = 7\n\tassert x == 2\n\treturn\n",
            "a tab in the indentation",
        ),
    ] {
        let err = parse(src).err().unwrap_or_else(|| panic!("accepted: {src:?}"));
        assert!(err.contains(want), "`{err}` does not say `{want}`, for: {src:?}");
    }
    // `\r\n` line ends, tabs past the indentation, and non-ASCII text in a comment or a string literal stay accepted.
    parse("def main():\r\n    x =\thint_witness(\"x\")  # r\u{e9}sum\u{e9}\r\n\t# a tab-indented comment\r\n    print(\"\u{e9}\", x)\r\n    return\r\n")
        .unwrap();
}

/// `GEN` always reads the generator, so a binding of that name was never read where Python reads it from then on:
/// `GEN = x` then `assert GEN == 2` compiled as `assert g == 2`, true whatever `x` is.
#[test]
fn binding_named_gen_is_rejected() {
    let main = "def main():\n    x = hint_witness(\"x\")\n";
    for src in [
        format!("{main}    GEN = x\n    assert GEN == 2\n    return\n"),
        format!("def check(GEN):\n    assert GEN == 2\n    return\n\n{main}    check(x)\n    return\n"),
        format!("{main}    for GEN in unroll(0, 2):\n        assert x != GEN\n    return\n"),
        format!("{main}    r = match(log(x), range(0, 2), lambda GEN: GEN)\n    return\n"),
        format!("{main}    out = StackBuf(2)\n    keccak_cells([GEN for GEN in unroll(0, 2)], out)\n    return\n"),
        format!("{main}    GEN, y = f(x)\n    return\n"),
    ] {
        let err = parse(&src).err().unwrap_or_else(|| panic!("accepted: {src:?}"));
        assert!(
            err.contains("`GEN` is the generator") || err.contains("comprehension"),
            "{err}, for {src:?}"
        );
    }
    parse(&format!(
        "{main}    gen = x\n    GEN_X = x\n    assert gen == GEN_X\n    return\n"
    ))
    .unwrap();
}

/// A `def` named like a top-level constant left both live, where Python's `def` rebinds the name: a call `f(x)` ran
/// the function while a value `f` read the constant, so `assert y == f` compiled as `assert y == 3`.
#[test]
fn def_named_like_a_constant_is_rejected() {
    let main = "def main():\n    x = hint_witness(\"x\")\n";
    for src in [
        format!("f = 3\n\ndef f(a):\n    return a\n\n{main}    y = f(x)\n    assert y == f\n    return\n"),
        format!("A = [3]\n\ndef A(a):\n    return a\n\n{main}    y = A(x)\n    assert y == A[0]\n    return\n"),
        format!("def f[T](a):\n    return a\n\n{main}    return\n"),
    ] {
        let err = parse(&src).err().unwrap_or_else(|| panic!("accepted: {src:?}"));
        assert!(
            err.contains("reserved") || err.contains("plain identifier"),
            "{err}, for {src:?}"
        );
    }
    parse(&format!(
        "N = 3\n\ndef fN(a):\n    return a * N\n\n{main}    y = fN(x)\n    return\n"
    ))
    .unwrap();
}

/// Python and the parser found a string literal's end in different places, so what one read as a comment the other
/// read as code: the `assert` after `"x\"` and `"""x"`, or the parameter rebinding behind `'''`, compiled where Python
/// reads string text, or nothing compiled for the `check(x)` that Python's f-string runs.
#[test]
fn string_syntax_python_reads_otherwise_is_rejected() {
    let main = "def main():\n    x = hint_witness(\"x\")\n";
    for src in [
        format!("{main}    y = hint_witness(\"y\\\")  # \"); assert x == 1\n    return\n"),
        format!("{main}    print(\"x\\\", x)  # \"); assert x == 1\n    return\n"),
        format!("{main}    y = hint_witness(\"\"\"y\")  # \"\"\"); assert x == 1\n    return\n"),
        format!("{main}    print(\"x\"f\"{{check(x)}}\", x)\n    return\n"),
        format!("{main}    y = hint_witness(\"y\" f\"{{check(x)}}\")\n    return\n"),
        format!("{main}    print(\"a\"\"b\", x)\n    return\n"),
        format!(
            "def check(v) -> \"\"\":\n    v = 1  # \"\"\":\n    assert v == 1\n    return\n\n{main}    check(x)\n    return\n"
        ),
        format!(
            "def check(v) -> ''':\n    v = 1  # ''':\n    assert v == 1\n    return\n\n{main}    check(x)\n    return\n"
        ),
    ] {
        let err = parse(&src).err().unwrap_or_else(|| panic!("accepted: {src:?}"));
        assert!(err.contains("Python"), "{err}, for {src:?}");
    }
    // Quotes, `#` and backslashes in a comment, and `#` and `'` inside a string literal, are as Python reads them.
    parse(&format!(
        "{main}    print(\"x # it's\", x)  # a \"quote\", a 'quote', a \\ and \"\"\"\n    return\n"
    ))
    .unwrap();
}

//! `KECCAK` blocks a layout must place in one window: a `StackBuf` parameter at a fixed offset, a frame an `addr()`
//! fixes, overlapping slices of one buffer. The compiler binds a block no layout fits to a fresh run, and each program
//! checks the hash against one computed from a freely laid out block.

use crate::common::compile;
use lean_vm_core::cpu::{Fault, execute};
use primitives::field::F192;
use zkdsl_compiler::parse;

fn run(src: &str) -> Result<(), Fault> {
    let program = compile(&parse(src).expect("parse"));
    execute(&program, &[], [F192::ZERO; 2]).map(|_| ()).map_err(|e| e.fault)
}

/// `tail=` and `state=` read from parameters after `k` cells of others, at every offset modulo the window.
#[test]
fn parameter_inputs() {
    for k in 1..=16 {
        let src = format!(
            "\
def h(p: StackBuf({k}), t: StackBuf(4), st: StackBuf(13)):
    a = StackBuf(2)
    keccak([p[0], p[0]], [p[0], p[0]], a, tail=t)
    b = StackBuf(2)
    keccak_cells([p[0]], b, state=st)
    return a[0] + b[1]

def main():
    p = StackBuf({k})
    for i in unroll(0, {k}):
        p[i] = const(i + 1)
    t = StackBuf(4)
    for i in unroll(0, 4):
        t[i] = const(i + 7)
    st = StackBuf(13)
    keccak_cells([1, 2, 3, 4], st, final=0)
    a = StackBuf(2)
    keccak([p[0], p[0]], [p[0], p[0]], a, tail=t)
    b = StackBuf(2)
    keccak_cells([p[0]], b, state=st)
    x = h(p, t, st)
    assert x == a[0] + b[1]
    return
"
        );
        assert_eq!(run(&src), Ok(()), "k = {k}");
    }
}

/// Outputs into parameters after `k` cells of others, a digest and a whole state: the hashes check the caller's
/// cells, and a wrong cell in either fails.
#[test]
fn parameter_outputs() {
    for k in 1..=16 {
        for wrong in ["", "d", "s"] {
            let fill = |name: &str, n: usize| {
                if name == wrong {
                    format!("    for i in unroll(0, {n}):\n        {name}[i] = 0\n")
                } else {
                    match n {
                        2 => format!("    keccak([5, 6], [7, 8], {name})\n"),
                        _ => format!("    keccak_cells([5, 6, 7, 8], {name}, final=0)\n"),
                    }
                }
            };
            let src = format!(
                "\
def check(p: StackBuf({k}), d: StackBuf(2), s: StackBuf(13)):
    keccak([p[0], 6], [7, 8], d)
    keccak_cells([p[0], 6, 7, 8], s, final=0)
    return

def main():
    p = StackBuf({k})
    for i in unroll(0, {k}):
        p[i] = 5
    d = StackBuf(2)
{}    s = StackBuf(13)
{}    check(p, d, s)
    return
",
                fill("d", 2),
                fill("s", 13),
            );
            let result = run(&src);
            if wrong.is_empty() {
                assert_eq!(result, Ok(()), "k = {k}");
            } else {
                assert!(
                    matches!(result, Err(Fault::Conflict { .. })),
                    "k = {k}, {wrong}: {result:?}"
                );
            }
        }
    }
}

/// A frame an `addr()` fixes, with a tail and a state output after `n` cells, at every offset modulo the window.
#[test]
fn fixed_frame() {
    for n in 1..=17 {
        let src = format!(
            "\
def fixed(x):
    pad = StackBuf({n})
    for k in unroll(0, {n}):
        pad[k] = x
    a = StackBuf(4)
    for k in unroll(0, 4):
        a[k] = x
    q = addr(pad)
    assert q[1] == x
    z = StackBuf(13)
    for k in unroll(0, 13):
        z[k] = 0
    h = StackBuf(13)
    keccak([x, x], [x, x], h, tail=a, state=z)
    return h[0] + h[12]

def free(x):
    a = StackBuf(4)
    for k in unroll(0, 4):
        a[k] = x
    z = StackBuf(13)
    for k in unroll(0, 13):
        z[k] = 0
    h = StackBuf(13)
    keccak([x, x], [x, x], h, tail=a, state=z)
    return h[0] + h[12]

def main():
    y = fixed(5)
    assert y == free(5)
    return
"
        );
        assert_eq!(run(&src), Ok(()), "n = {n}");
    }
}

/// A frame an `addr()` fixes, with several blocks after `n` cells (tails, states, two- and thirteen-cell outputs), at
/// every offset modulo the window: the lowering lays each run out in one, and the compiler panics on a block still
/// across a window.
#[test]
fn fixed_frame_with_several_blocks() {
    let body = "    a = StackBuf(4)
    for k in unroll(0, 4):
        a[k] = x
    z = StackBuf(13)
    for k in unroll(0, 13):
        z[k] = 0
    h = StackBuf(13)
    keccak([x, x], [x, x], h, tail=a, state=z)
    d = StackBuf(2)
    keccak([h[0], x], [x, h[1]], d, tail=a)
    e = StackBuf(2)
    keccak_cells([d[0]], e, state=h)
    f = StackBuf(2)
    keccak([e[0], e[1]], [d[1], x], f, tail=a)
    return e[0] + h[12] + f[1]
";
    for n in 1..=17 {
        let src = format!(
            "\
def fixed(x):
    pad = StackBuf({n})
    for k in unroll(0, {n}):
        pad[k] = x
    q = addr(pad)
    assert q[1] == x
{body}
def free(x):
{body}
def main():
    y = fixed(5)
    assert y == free(5)
    return
"
        );
        assert_eq!(run(&src), Ok(()), "n = {n}");
    }
}

/// Tails sliding one cell at a time over one buffer: no offset puts them all in windows.
#[test]
fn sliding_tails() {
    let mut src = String::from(
        "\
def free(a, b, c, d):
    t = StackBuf(4)
    t[0] = a
    t[1] = b
    t[2] = c
    t[3] = d
    h = StackBuf(2)
    keccak([1, 2], [3, 4], h, tail=t)
    return h[0]

def main():
    m = StackBuf(17)
    for i in unroll(0, 17):
        m[i] = const(i + 1)
",
    );
    for i in 0..14 {
        src += &format!(
            "    h{i} = StackBuf(2)\n    keccak([1, 2], [3, 4], h{i}, tail=m[{i}:{i} + 4])\n    \
             assert h{i}[0] == free(m[{i}], m[{i} + 1], m[{i} + 2], m[{i} + 3])\n"
        );
    }
    src += "    return\n";
    assert_eq!(run(&src), Ok(()));
}

/// A value slot read from a parameter after `k` cells of others, at every offset modulo the window.
#[test]
fn parameter_value_slots() {
    for k in 1..=16 {
        let src = format!(
            "\
def h(p: StackBuf({k}), v: StackBuf(2)):
    d = StackBuf(2)
    keccak_row([p[0], 0, 0, 0, 0, 0, 0, 0, 0], d, x0=v, val=1, out_two=1)
    return d[0]

def main():
    p = StackBuf({k})
    for i in unroll(0, {k}):
        p[i] = const(i + 1)
    v = StackBuf(2)
    v[0] = 7
    v[1] = 9
    d = StackBuf(2)
    keccak_row([p[0], 0, 0, 0, 0, 0, 0, 0, 0], d, x0=v, val=1, out_two=1)
    assert h(p, v) == d[0]
    return
"
        );
        assert_eq!(run(&src), Ok(()), "k = {k}");
    }
}

/// A placed write into a parameter after `k` cells of others, its two cells already holding the value's bytes and
/// others: at every offset modulo the window, the cells' other bytes survive the copy to a fresh run, and a wrong value
/// byte fails.
#[test]
fn placed_outputs_into_parameters() {
    for k in 1..=16 {
        for wrong in [false, true] {
            let src = format!(
                "\
def h(p: StackBuf({k}), out: StackBuf(2)):
    keccak_row([p[0], 0, 0, 0, 0, 0, 0, 0, 0], out, out_two=1, place=4)
    return

def main():
    p = StackBuf({k})
    for i in unroll(0, {k}):
        p[i] = const(i + 1)
    d = StackBuf(2)
    keccak_row([p[0], 0, 0, 0, 0, 0, 0, 0, 0], d, out_two=1, place=4)
    out = StackBuf(2)
    out[0] = d[0] + {}
    out[1] = d[1]
    h(p, out)
    return
",
                if wrong { "1 * GEN ** 40" } else { "0" }
            );
            let result = run(&src);
            match wrong {
                false => assert_eq!(result, Ok(()), "k = {k}"),
                true => assert!(matches!(result, Err(Fault::Conflict { .. })), "k = {k}: {result:?}"),
            }
        }
    }
}

/// A placed write into an unwritten parameter after `k` cells of others, which the caller reads afterwards: at every
/// offset modulo the window the relaid write reaches the caller's cells, and a run of each layout proves.
#[test]
fn placed_outputs_into_unwritten_parameters() {
    let src = |k: usize| {
        format!(
            "\
def h(p: StackBuf({k}), out: StackBuf(2)):
    keccak_row([p[0], 0, 0, 0, 0, 0, 0, 0, 0], out, out_two=1, place=4)
    return

def main():
    p = StackBuf({k})
    for i in unroll(0, {k}):
        p[i] = const(i + 1)
    d = StackBuf(2)
    keccak_row([p[0], 0, 0, 0, 0, 0, 0, 0, 0], d, out_two=1, place=4)
    out = StackBuf(2)
    h(p, out)
    assert out[0] == d[0]
    assert out[1] == d[1]
    return
"
        )
    };
    for k in 1..=16 {
        assert_eq!(run(&src(k)), Ok(()), "k = {k}");
    }
    for k in [1, 15] {
        crate::common::prove_and_verify(&src(k), &[], [F192::ZERO; 2]);
    }
}

/// Slices of one long buffer in a frame an `addr()` fixes, a tail and a placed output after `n` cells: at every offset
/// modulo the window some cross one and are copied, through the frame pointer the function then writes first.
#[test]
fn fixed_frame_long_buffer() {
    for n in 1..=17 {
        let src = format!(
            "\
def fixed(x):
    pad = StackBuf(1)
    pad[0] = x
    q = addr(pad)
    assert q[1] == x
    m = StackBuf({n} + 6)
    for k in unroll(0, {n} + 4):
        m[k] = x + const(k)
    d = StackBuf(2)
    keccak([x, x], [x, x], d, tail=m[{n}:{n} + 4])
    keccak_row([d[0], 0, 0, 0, 0, 0, 0, 0, 0], m[{n} + 4:{n} + 6], out_two=1, place=4)
    return d[1] + m[{n} + 4] + m[{n} + 5]

def free(x):
    t = StackBuf(4)
    for k in unroll(0, 4):
        t[k] = x + const({n} + k)
    d = StackBuf(2)
    keccak([x, x], [x, x], d, tail=t)
    e = StackBuf(2)
    keccak_row([d[0], 0, 0, 0, 0, 0, 0, 0, 0], e, out_two=1, place=4)
    return d[1] + e[0] + e[1]

def main():
    y = fixed(5)
    assert y == free(5)
    return
"
        );
        assert_eq!(run(&src), Ok(()), "n = {n}");
    }
}

/// Placed outputs sliding over one buffer of a loop frame, one an arm of a `match`: each arm writing across a window
/// copies through the loop frame's own pointer, into a fresh run those arms share. Every arm runs in some frame.
#[test]
fn placed_outputs_in_arms_of_a_loop_frame() {
    let src = "\
@inline
def arm(m, v: Const):
    keccak_row([const(v + 1), 0, 0, 0, 0, 0, 0, 0, 0], m[v:v + 2], out_two=1, place=4)
    d = StackBuf(2)
    keccak_row([const(v + 1), 0, 0, 0, 0, 0, 0, 0, 0], d, out_two=1, place=4)
    assert m[v] == d[0]
    assert m[v + 1] == d[1]
    return d[0]

def main():
    for i in mul_range(1, GEN ** 33):
        m = StackBuf(34)
        y = match(log(i), range(0, 33), lambda v: arm(m, v))
    return
";
    assert_eq!(run(src), Ok(()));
    crate::common::prove_and_verify(src, &[], [F192::ZERO; 2]);
}

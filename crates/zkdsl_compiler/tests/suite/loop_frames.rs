use crate::common::{compile, prove_and_verify};
use lean_vm_core::cpu::execute;
use primitives::field::{F64, F192, g_pow};
use verifier::layout::{OP_DEREF, OP_MUL};
use zkdsl_compiler::parse;

#[test]
fn loop_frames_preserve_escaped_cells_and_nested_allocations() {
    parallel::init();
    let source = r#"
def make_heap(x):
    h = HeapBuf(2)
    h[1] = x
    h[GEN] = x * x
    return h

def run(stop):
    saved = HeapBuf(GEN ** 12)
    heaps = HeapBuf(GEN ** 12)
    nested = HeapBuf(GEN ** 36)
    sums = HeapBuf(GEN ** 13)
    sums[GEN ** 2] = 0
    for x in mul_range(GEN ** 2, stop):
        pair = [x, x * x]
        saved[x] = addr(pair)
        heaps[x] = make_heap(x)
        for y in mul_range(1, GEN ** 3):
            local = [x, y]
            nested[x ** 3 * y] = addr(local)
        sums[x * GEN] = sums[x] + x
    for x in mul_range(GEN ** 2, stop):
        p = saved[x]
        h = heaps[x]
        assert p[1] == x
        assert p[GEN] == x * x
        assert h[1] == x
        assert h[GEN] == x * x
        for y in mul_range(1, GEN ** 3):
            q = nested[x ** 3 * y]
            assert q[1] == x
            assert q[GEN] == y
    return sums[stop]

def main():
    public = 1
    result = run(public[GEN])
    assert result == public[1]
    return
"#;
    let program = compile(&parse(source).unwrap());
    for end in [2, 3, 9] {
        let sum = (2..end).map(g_pow).sum::<F64>();
        let public = [F192::from(sum), F192::from(g_pow(end))];
        assert!(execute(&program, &[], public).unwrap().unconstrained_reads.is_empty());
        if end == 9 {
            prove_and_verify(source, &[], public);
        }
    }
}

#[test]
fn early_return_does_not_reserve_the_unused_range() {
    let source = r#"
def main():
    out = HeapBuf(1)
    for x in mul_range(1, GEN ** 4294967296):
        if x == 1:
            out[1] = 7
            return
    public = 1
    assert public[1] == out[1]
    return
"#;
    let program = compile(&parse(source).unwrap());
    let execution = execute(&program, &[], [F192::from(F64(7)), F192::ZERO]).unwrap();
    assert!(execution.unconstrained_reads.is_empty());
}

#[test]
fn runtime_frame_count_uses_the_distance_from_the_start() {
    let source = r#"
def main():
    public = 1
    out = HeapBuf(2)
    for x in mul_range(GEN ** 65535, public[GEN]):
        if x == GEN ** 65535:
            out[1] = x
        else:
            out[GEN] = x
    assert out[GEN] == public[1]
    return
"#;
    let program = compile(&parse(source).unwrap());
    assert!(
        execute(&program, &[], [g_pow(65536).into(), g_pow(65537).into()])
            .unwrap()
            .unconstrained_reads
            .is_empty()
    );
}

#[test]
fn rebound_counter_keeps_incremental_frames() {
    parallel::init();
    let source = r#"
def bump(x):
    if x == 1:
        return GEN ** 5
    if x == GEN ** 6:
        return 1
    return x

def main():
    public = 1
    seen = HeapBuf(7)
    for x in mul_range(1, STOP):
        seen[x] = x
        x = bump(x)
    assert seen[GEN ** 6] == GEN ** 6
    assert seen[GEN] == GEN
    return
"#;
    let public = [F192::ZERO, g_pow(2).into()];
    for bound in ["GEN ** 2", "public[GEN]"] {
        let source = source.replace("STOP", bound);
        let program = compile(&parse(&source).unwrap());
        assert!(execute(&program, &[], public).unwrap().unconstrained_reads.is_empty());
        prove_and_verify(&source, &[], public);
    }
}

/// A loop body whose frame an `addr()` fixes still stores its tail call's copies through the next frame's pointer: one
/// more value the body captures costs a `DEREF` an iteration, and no `MUL`.
#[test]
fn a_fixed_frame_loop_stores_its_copies() {
    let per_iteration = |captured: &str| {
        let rows = |iterations: usize| {
            let source = format!(
                r#"
def run(a, b):
    out = HeapBuf(GEN ** 4)
    for x in mul_range(1, GEN ** {iterations}):
        pair = StackBuf(2)
        pair[0] = x
        pair[1] = {captured}
        p = addr(pair)
        out[x] = p[GEN]
    return out[1]

def main():
    public = 1
    public[1] = run(public[1], public[GEN])
    return
"#
            );
            execute(&compile(&parse(&source).unwrap()), &[], [F192::ONE, F192::ZERO])
                .unwrap()
                .rows()
        };
        let (long, short) = (rows(3), rows(2));
        long.iter()
            .zip(short)
            .map(|(long, short)| long - short)
            .collect::<Vec<_>>()
    };
    let (one, two) = (per_iteration("a * x"), per_iteration("(a + b) * x"));
    assert_eq!((two[OP_MUL], two[OP_DEREF]), (one[OP_MUL], one[OP_DEREF] + 1));
}

/// The program names a loop whose iterations all run to the self-call, at its helper's entry with its frame's size and,
/// if a constant, its count: a constant loop from `GEN` and a runtime one, not one whose body may return.
#[test]
fn compiled_loops_name_their_helpers() {
    let source = r#"
def early(stop):
    for x in mul_range(1, stop):
        if x == GEN:
            return
    return

def main():
    public = 1
    sums = HeapBuf(GEN ** 5)
    sums[GEN] = 0
    for x in mul_range(GEN, GEN ** 4):
        sums[x * GEN] = sums[x] + x
    for x in mul_range(1, public[1]):
        assert x != 0
    early(public[1])
    return
"#;
    let program = zkdsl_compiler::compile(&parse(source).unwrap());
    let helpers: Vec<(&str, u32)> = (program.fn_ranges.iter())
        .filter(|(name, ..)| name.starts_with("__loop"))
        .map(|(name, entry, _)| (name.as_str(), *entry))
        .collect();
    let named = |l: &isa::Loop| {
        helpers
            .iter()
            .find(|&&(_, entry)| entry == l.entry)
            .map(|&(name, _)| name)
    };
    let loops: Vec<_> = program.loops.iter().map(|l| (named(l), l.count, l.frame > 0)).collect();
    assert_eq!(
        loops,
        [
            (Some("__loop0_main"), Some(3), true),
            (Some("__loop1_main"), None, true)
        ],
        "{helpers:?}"
    );
}

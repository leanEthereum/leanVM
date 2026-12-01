//! The fixes of the Rust compiler the Lean one replaces (`crates/zkdsl_compiler/tests/suite/{miscompiles,layout}.rs`
//! at leanVM `a60d88cadb`), on their programs as the Lean compiler compiles them (`tests/fixes/*.py`,
//! `tests/compiled/<name>.txt`, written by `lake exe guest-backend export programs`): each runs, or fails, on the Rust
//! executor. The programs the Lean compiler refuses are checked there (`LeanVMTests.Programs.FixesRun`).

use crate::common::compiled;
use isa::RHint;
use lean_vm_core::cpu::execute;
use primitives::field::{F64, F128, g_pow};

/// One entry of the stream `name`.
fn stream(name: &str, value: F128) -> Vec<(String, Vec<Vec<F128>>)> {
    vec![(name.to_string(), vec![vec![value]])]
}

/// A fused `match` runs its selector before its shared arguments, as an unfused one runs it before the arm that makes
/// them: the selector allocates `first`, the argument `second`, and arm `i` returns `second · g^(10 i)`, so
/// `r = saved[1] · g^11` holds in that order only. Run in the other order, the relation fails.
#[test]
fn fused_match_evaluates_its_selector_first() {
    for name in ["fused_match_selector_first", "match_selector_first"] {
        execute(&compiled(name), &[], [F128::ZERO; 2]).unwrap_or_else(|e| panic!("{name}: {e}"));
    }
    assert!(execute(&compiled("fused_match_arguments_first"), &[], [F128::ZERO; 2]).is_err());
}

/// A `HeapBuf` after a branch whose first block emits nothing (an `if`'s empty first block, a `match` arm writing its
/// target into itself, a chain whose head's arms are only its jumps) is reserved on every path; one after a statement
/// holding a call in a branch, before it and after the `HeapBuf` allocated before that statement.
#[test]
fn a_heap_buf_is_reserved_on_every_path() {
    for (name, x, e) in [
        ("heap_buf_after_empty_block", "x", 2),
        ("heap_buf_after_empty_arm", "x", 1),
        ("heap_buf_after_chain", "x", 0),
        ("heap_buf_after_call_in_branch", "a", 0),
        ("heap_buf_after_call_in_branch", "a", 1),
    ] {
        execute(&compiled(name), &stream(x, g_pow(e).into()), [F128::ZERO; 2])
            .unwrap_or_else(|err| panic!("{name} at g^{e}: {err}"));
    }
}

/// A `HeapBuf` allocated after a call is reserved before the callee's frame, right after the caller's own
/// (`formal/lean_vm/LeanVM/Core/Memory/Alloc.lean`).
#[test]
fn heap_buf_after_a_call_precedes_the_callee_frame() {
    let program = compiled("heap_buf_after_a_call");
    let x = F128::from(F64(3));
    let execution = execute(&program, &[], [x, x * x]).unwrap();
    assert_eq!(execution.mem.word(program.main_frame as usize), x * x);
}

/// Where a `HeapBuf` stays, or moves to, when its function's first call is in a branch: one no run allocates after a
/// call stays (before the call in its arm, in the other arm); one after a chain of `match`es whose arms hold the
/// first call moves before the chain; a size every arm of a branch writes, or a hint, is known there.
#[test]
fn heap_buf_around_a_call_in_a_branch() {
    for k in 0..5 {
        let program = compiled(&format!("heap_buf_around_a_call_{k}"));
        for (a, s) in [(1, 1), (3, 2)] {
            execute(&program, &[], [F128::from(F64(a)), F128::from(F64(s))])
                .unwrap_or_else(|e| panic!("body {k} at ({a}, {s}): {e}"));
        }
    }
}

/// The reservations of `f`, in code order, keep the order of the memory model: its `HeapBuf`s as its body allocates
/// them, then its callee's frame, whether the call is at depth 0 or in a branch.
#[test]
fn heap_bufs_keep_their_order_before_the_callee_frame() {
    for k in 0..2 {
        let program = compiled(&format!("heap_bufs_keep_their_order_{k}"));
        let &(_, entry, len) = program.fn_ranges.iter().find(|(name, ..)| name == "f").unwrap();
        let sizes: Vec<u32> = (entry..entry + len)
            .flat_map(|pc| program.hints.get(&pc).into_iter().flatten())
            .filter_map(|h| match *h {
                RHint::Alloc { size, .. } => Some(size),
                _ => None,
            })
            .collect();
        assert!(
            matches!(sizes[..], [11, 13, frame] if frame != 11 && frame != 13),
            "{sizes:?} in body {k}"
        );
        for a in [1, 3] {
            execute(&program, &[], [F128::from(F64(a)), F128::ONE]).unwrap_or_else(|e| panic!("body {k} at {a}: {e}"));
        }
    }
}

/// The back end's merging of cells across branches and `match` arms, on the programs of the Rust compiler's copy removal
/// (`opt.rs`): an honest program runs, and one whose assertion fails does not.
#[test]
fn copy_merging_keeps_every_path() {
    for name in [
        "copy_one_path",
        "copy_arm_temporary",
        "copy_assert_one_path",
        "copy_join",
    ] {
        execute(&compiled(name), &[], [F128::ZERO; 2]).unwrap_or_else(|e| panic!("{name}: {e}"));
    }
    assert!(
        execute(&compiled("copy_failing_assert"), &[], [F128::ZERO; 2]).is_err(),
        "an assertion that fails was compiled away"
    );
}

/// A named `Const` argument past `u32` is passed at full width: `echo(2^64 + 1)` writes the word `(1, 1)`.
#[test]
fn a_const_argument_keeps_its_full_width() {
    execute(&compiled("const_full_width"), &[], [F128::new(1, 1), F128::ZERO]).unwrap();
}

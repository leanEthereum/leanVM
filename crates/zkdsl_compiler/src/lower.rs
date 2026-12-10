//! Lowering: each function AST is compiled to a sequence of intermediate
//! [`LOp`] instructions (fp-relative offsets, backpatched jump targets).
//!
//! This file holds the walk itself, control flow, instruction emission, and
//! [`Scope`]. The rest is split by the question it answers, because each of the
//! four has an invariant worth stating once rather than rediscovering:
//!
//! - [`mod@eval`] asks what an expression is worth before anything runs. Every
//!   function there takes `&self` and emits nothing, which is what lets a caller
//!   ask without paying for the answer.
//! - [`mod@mem`] asks which cell a name means, and what writing to it costs.
//!   Every index is bounds-checked, in every position, and every store emits: the
//!   machine's write-once memory is what separates an assertion from a definition.
//! - [`mod@call`] is the call boundary. Caller and callee must agree on the
//!   arity, because they place the return area from their own idea of it.
//! - [`mod@builtins`] is the precompile and the hints: the two places a value
//!   arrives without an instruction computing it.
//!
//! [`Scope`] is what a name means HERE, and it reverts at a branch join, so a
//! cell whose `SET` sits inside a branch is never trusted outside it.

use super::*;

mod builtins;
mod call;
mod eval;
mod hoist;
mod mem;
use eval::{Known, field_pow, small_gpow};

/// A value equal to `pointer(base)·g^exp`, or the pure constant `g^exp` when
/// `base` is `None`. Heap-address arithmetic (`ptr·gᵏ`, and constant g-power
/// cursors such as a tweak-table index) is tracked symbolically so a later
/// access folds the whole offset into `DEREF`'s `β` immediate rather than
/// emitting a `SET`+`MUL` per step. A cursor read only as an index thus costs
/// nothing; one used as a value is materialized on demand ([`FnLower::materialize`]).
#[derive(Clone, Copy)]
struct GAddr {
    base: Option<Off>,
    exp: u128,
    /// For a pointer minted by `addr(sb)`, the frame run it names, as
    /// `(first cell, length)`. `base` is then the shared `fp` cell and `exp` the
    /// absolute frame offset, so the run cannot be recovered from those two
    /// alone: carrying it here is what lets [`FnLower::check_heap_bound`] hold a
    /// frame pointer to the same bound a `HeapBuf` pointer gets. `None` for a
    /// heap pointer (bounded through `heap_sizes`) and for a pure g-power.
    run: Option<(Off, u32)>,
}

/// The fixed prefix of every frame: the caller's return pc and frame pointer,
/// then the arguments, then the flattened return area (a `StackBuf(n)` return
/// occupies `n` consecutive cells). One place derives every offset in it, so a
/// caller writing into a callee's frame and the callee reading its own cannot
/// drift apart, and `2 + n_args + n_ret_cells` is not spelled out at each site.
struct Abi;

impl Abi {
    /// Where the caller leaves the return pc and the return frame pointer.
    const RET_PC: Off = 0;
    const RET_FP: Off = 1;
    /// Argument `i`, after the two return slots and the preceding arguments.
    fn arg(shapes: impl Iterator<Item = Shape>, i: usize) -> Off {
        Self::fit(2 + Self::width(shapes.take(i)))
    }
    /// Total width of the argument area.
    fn arg_cells(shapes: impl Iterator<Item = Shape>) -> u32 {
        Self::fit(Self::width(shapes))
    }
    /// Return cell `i` of a callee whose arguments occupy `arg_cells` cells.
    fn ret(arg_cells: u32, i: u32) -> Off {
        Self::fit(2 + u64::from(arg_cells) + u64::from(i))
    }
    /// The cells `shapes` occupy, summed where a `StackBuf(n)` of up to `2^32 - 1` cells cannot overflow it.
    fn width(shapes: impl Iterator<Item = Shape>) -> u64 {
        shapes.map(|s| u64::from(s.cells())).sum()
    }
    /// A call-area offset or width as an [`Off`], refusing one that does not fit rather than wrapping it into a
    /// small offset that aliases another cell. `Off::MAX` is refused too, so a caller may add one.
    fn fit(cells: u64) -> Off {
        match Off::try_from(cells) {
            Ok(off) if off < Off::MAX => off,
            _ => panic!("a call's arguments and returns outgrow 2^32 frame cells"),
        }
    }
    /// One past the last cell the CALLER touches, so the first local cell.
    fn end(arg_cells: u32, n_ret_cells: u32) -> Off {
        Self::ret(arg_cells, n_ret_cells)
    }
}

/// Cap on a `β`-folded exponent, inclusive: the operand g-power table is sized to
/// the largest immediate, so beyond this a huge constant index falls back to a
/// materialized pointer instead of inflating that table. The one cap: every site
/// that folds an exponent into `β` measures it against this.
const FOLD_MAX: u128 = 1 << 16;

/// Cap on an `unroll`'s copies, far above the guest's.
const MAX_UNROLL_COPIES: u32 = 1 << 20;

/// The two pure operations worth interning. Both are commutative, so operands
/// are stored sorted.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum PureOp {
    Xor,
    Mul,
}

/// What a name is bound to. The kinds are mutually exclusive: a name has exactly
/// one of them, which is why they are one enum and not four maps.
#[derive(Clone, Copy)]
enum Binding {
    Scalar(Off),
    Stack(Off, u32),
    Gaddr(GAddr),
    FConst(F128),
}

/// What one name means: its value binding, plus an OPTIONAL compile-time integer
/// reading of the same expression. The two genuinely coexist (`x = 2` names the
/// field element 2 AND the index 2, while `n = len(A) - 1` has no g-power reading
/// at all), so `int` rides beside `val` rather than being another variant. One
/// entry per name is what makes a rebind atomic.
#[derive(Clone, Copy)]
struct Bound {
    val: Binding,
    int: Option<u128>,
}

/// Everything a runtime branch may not have executed: the name bindings, plus the
/// lazily materialized cells whose `SET` sits wherever it was first needed.
/// [`FnLower::scoped`] restores one of these at the join, so a cell written on one
/// path is never trusted on another.
#[derive(Clone, Default)]
struct Scope {
    names: HashMap<String, Bound>,
    /// The cell holding this function's own `fp`, materialized lazily
    /// ([`FnLower::self_fp`]): local (`if`/`else`) jumps reload the frame
    /// pointer on the taken branch.
    self_fp_off: Option<Off>,
    /// Results of pure operations: `(op, sorted operands)` → the cell holding it.
    ///
    /// Reverting at a branch join (with `const_cells`, below) is the whole
    /// invalidation: a cached cell must dominate every later use, and nothing
    /// clears this at a label target. That is sound only because every backward
    /// edge crosses a function boundary (a loop body is its own `Func` with a
    /// fresh `Scope`) and every `patch_local` target is a forward jump, so a
    /// cached cell's defining instruction always precedes its reuse. A new
    /// backward edge, or a `patch_local` that jumps backwards, would need this
    /// cleared at the target.
    pure_cells: HashMap<(PureOp, Off, Off), Off>,
    /// Dominating memory equalities. Reads reuse the frame cell; stores still
    /// emit their equality checks. Branch joins restore this with the scope.
    load_cells: HashMap<(Off, u32), Off>,
    /// Every lazily-`SET` constant cell: field value (as bits) → the frame cell
    /// holding it. Cells are write-once and read-many, so one `SET` serves every
    /// use in scope. A `SET` first emitted inside a branch must not be named from
    /// outside it, where the other path leaves the cell unwritten and therefore
    /// prover-chosen, which is why this reverts at a join with the bindings.
    const_cells: HashMap<F128, Off>,
    /// Materialized shifted pointers: base cell → `(exp, cell holding base·g^exp)`.
    /// A later `base·g^k` multiplies the nearest one up by a constant already set,
    /// so an unrolled walk `p·g, p·g^2, …` pays one `SET` of `g` rather than one per step.
    mat_cells: HashMap<Off, Vec<(u128, Off)>>,
    /// Five consecutive frame cells holding `[pad, 0, 0, 0, 0]`, `pad` the padding's
    /// first byte at the start of a cell: every constant `tail`, zero `cap` and constant
    /// value slot a `keccak` block needs is a window of it. Emitted lazily at the first dominating
    /// fresh hash in this control-flow scope.
    keccak_pad: Option<Off>,
}

impl Scope {
    fn bound(&self, n: &str) -> Option<Bound> {
        self.names.get(n).copied()
    }
    fn stack(&self, n: &str) -> Option<(Off, u32)> {
        match self.bound(n)?.val {
            Binding::Stack(base, size) => Some((base, size)),
            _ => None,
        }
    }
    /// The compile-time integer reading of `n`, when it has one.
    fn int(&self, n: &str) -> Option<u128> {
        self.bound(n)?.int
    }
    /// Attach the integer reading to the binding just made for `n`.
    fn set_int(&mut self, n: &str, k: u128) {
        if let Some(b) = self.names.get_mut(n) {
            b.int = Some(k);
        }
    }
}

struct FnLower<'a> {
    scope: Scope,
    next: Off,
    /// Physical width of this function's argument area, which is not its
    /// parameter COUNT once a parameter can be a run of cells.
    arg_cells: u32,
    /// Source-level return shapes for this function. Their physical cell widths
    /// determine the reserved return area immediately after the arguments.
    return_shapes: &'a [Shape],
    is_main: bool,
    code: Vec<LInstr>,
    /// Declared size of each `HeapBuf`, keyed by its pointer cell. Shifted
    /// aliases resolve to the same base cell through their gaddr, so a
    /// compile-time index checks against the ORIGINAL buffer's bound.
    heap_sizes: HashMap<Off, u128>,
    /// Source line of the statement being lowered, for diagnostics and for the
    /// pc-to-line table. Zero for a synthesized statement with no source.
    cur_line: u32,
    /// Hints queued to attach to the next emitted instruction.
    pending: Vec<Hint>,
    /// Where the frame and `HeapBuf` reservations sit, by pointer cell, and what
    /// moving one needs to know ([`Self::hoist_heap_bufs`]).
    reservations: HashMap<Off, hoist::Site>,
    /// The name the statement being lowered binds, for a `HeapBuf`'s diagnostics.
    let_name: Option<String>,
    /// The arms holding the code being emitted, outermost first: each a branch (an `if` or a `match`, numbered in
    /// order) and which of its arms. Empty, "depth `0`", at a statement's top level, outside every branch's body.
    /// An arm's exit jump is the arm's: only the runs that took it run it.
    path: Vec<(u32, u32)>,
    /// The path of each instruction emitted.
    code_path: Vec<Vec<(u32, u32)>>,
    /// The number of arms of each branch, an `if`'s two (one may be empty).
    branches: Vec<u32>,
    /// Where the statement being lowered at depth `0` starts, or the chain of `match`es it ends: its first
    /// instruction, past the hints queued before it, which that instruction carries first.
    stmt_start: (usize, usize),
    /// The index of each `return` jump.
    returns: Vec<usize>,
    /// The copies into the next loop frame, their targets offsets past this frame's end until it is laid out.
    next_frame_copies: Vec<usize>,
    /// The `match` the one being lowered enters directly, its arms ending in the next
    /// one's dispatch rather than a join ([`Self::lower_match_dispatch`]).
    chain_next: Option<ChainNext>,
    /// Set for a `match` an earlier one's arms dispatch into: its table, and the join
    /// its chain's last `match` exits to, set where the chain starts.
    chain_in: Option<ChainIn>,
    /// Active `@inline` expansion stack. Nested inline helpers are allowed,
    /// but direct or indirect recursion would otherwise recurse forever in
    /// the compiler.
    inline_calls: Vec<String>,
    /// Set by [`lower_func`] just before lowering a statement that sits in tail
    /// position; consumed by the next [`Self::stmt`] call, so nested lowering
    /// never inherits it.
    tail_call: bool,
    /// The captures a loop helper's body bound in its own scope ([`Self::settle_loop_captures`]).
    rebound: Vec<String>,
    /// `DBG_LOOPS` lines, printed for the pass [`lower_func`] keeps.
    dbg_loops: Vec<String>,
    /// An `addr()` names a frame cell by its offset, so the frame keeps its layout.
    addr_taken: bool,
    /// Generated loops that can reserve their complete run of frames.
    loop_bounds: &'a mut HashMap<String, (u64, Option<u64>)>,
    queue: &'a mut Vec<Func>,
    /// Loops lowered so far in this function: the next helper is `__loop{loop_ctr}_{fn_name}`.
    loop_ctr: usize,
    /// Function name for diagnostics and generated-loop handling.
    fn_name: &'a str,
    params: &'a [Param],
    /// The program's function definitions by name, for `Const`-parameter
    /// specialization at call sites ([`Self::specialize`]).
    defs: &'a HashMap<&'a str, &'a Func>,
    /// Top-level constant arrays, resolved at compile time: `NAME[i]` yields the
    /// element (a field value or an index), `len(NAME)` its length.
    const_arrays: &'a HashMap<&'a str, &'a [F128]>,
    /// Every `match` dispatches through a slot of these.
    tables: &'a mut JumpTables,
}

/// The next `match` of a chain: its scrutinee cell and arm count.
struct ChainNext {
    xo: Off,
    n: usize,
}

/// What a chained `match` inherits: its reserved table, and its chain's join cell and the
/// index of the `SET` that writes it.
struct ChainIn {
    first: usize,
    join: Off,
    jset: usize,
}

impl FnLower<'_> {
    /// Abort with a diagnostic naming the source line being lowered. Every
    /// deliberate user-facing error goes through here; a bare `assert!` left in
    /// the file is an internal invariant, i.e. a compiler bug rather than a
    /// program one, and deliberately does NOT get a line.
    fn fail(&self, msg: impl std::fmt::Display) -> ! {
        // The line alone is not the site when the function being lowered is one
        // the author never wrote: `hash_pair__L1` exists because of a `Const`
        // call site, `__loop3_f` because of a `for` header, and an `@inline` body
        // is lowered through the CALLER, so its statements report the caller's
        // line. Naming the function, and the inline chain when there is one, is
        // what turns "line 19" back into somewhere to look.
        let site = match (self.cur_line, self.fn_name) {
            (0, "main") => String::new(),
            (0, f) => format!("in {f}: "),
            (n, "main") => format!("line {n}: "),
            (n, f) => format!("line {n} in {f}: "),
        };
        match self.inline_calls.as_slice() {
            [] => panic!("{site}{msg}"),
            chain => panic!("{site}{msg} (inlined through {})", chain.join(" -> ")),
        }
    }

    fn fresh(&mut self) -> Off {
        self.alloc_stack(1)
    }

    fn emit(&mut self, op: LOp) {
        let hints = std::mem::take(&mut self.pending);
        self.code_path.push(self.path.clone());
        self.code.push(LInstr {
            op,
            line: self.cur_line,
            hints,
        });
    }

    fn set(&mut self, o: Off, k: KVal) {
        self.emit(LOp::Set { o, k });
    }

    fn set_const(&mut self, o: Off, v: F128) {
        self.set(o, KVal::Const(v));
    }

    fn deref(&mut self, o1: Off, o2: u32, o3: Off, mode: DerefMode) {
        self.emit(LOp::Deref { o1, o2, o3, mode });
        if mode == DerefMode::Cell {
            self.scope.load_cells.entry((o1, o2)).or_insert(o3);
        }
    }

    /// A no-op instruction to hang a pending hint on, so it fires exactly here
    /// instead of drifting onto whatever is emitted next (which may sit past a
    /// branch join, or on a path this hint does not belong to).
    fn anchor(&mut self) {
        let o = self.fresh();
        self.set_const(o, F128::ZERO);
    }

    /// A top-level constant name is reserved (`zkDSL.md` §Global constants). A
    /// scalar one enforces that by construction, its value being substituted
    /// textually so a shadowing binding becomes a literal and fails loudly. A
    /// constant ARRAY is carried to lowering instead and resolved without
    /// consulting the scope, so a colliding local would have its
    /// compile-time-indexed reads folded to baked literals, including reads of a
    /// `hint_witness` destination whose asserts would then run on the constant.
    /// Reject the collision rather than pick a winner.
    fn check_not_reserved(&self, name: &str) {
        if self.const_arrays.contains_key(name) {
            self.fail(format!(
                "`{name}` is a top-level constant array, so the name is reserved: rename the local \
             or parameter (zkDSL.md §Global constants)"
            ))
        };
    }

    /// Replace the binding, clearing its previous compile-time integer reading.
    fn rebind(&mut self, name: &str, b: Binding) {
        self.check_not_reserved(name);
        self.scope.names.insert(name.to_string(), Bound { val: b, int: None });
    }

    /// Bind each of `names` to the join cell holding its value, after a `match`
    /// dispatch: whichever arm ran wrote them, so they are plain scalars now.
    fn bind_targets(&mut self, binds: &[(&str, Off)]) {
        for (name, cell) in binds {
            self.rebind(name, Binding::Scalar(*cell));
        }
    }

    /// The cell holding `a op b`, computed only if this scope has not already.
    ///
    /// **Route an operation here only when no later write to its result cell
    /// could be the assertion.** A fresh cell is not sufficient: `assert a != b`
    /// mints one for `x·inv` and writes it again with `SET p = 1`, and THAT write
    /// is the assertion, so sharing the cell would let the next `assert a != b`
    /// skip its `MUL` and assert nothing. A second writer is fine where the value
    /// is already pinned, as in `q = x ** k / w`, whose division writes into the
    /// cell the squaring chain already determined.
    ///
    /// So these stay out: the cell an `assert a == b` multiplies into, a constant
    /// bound's `g^{k-1}` a range check multiplies into, `assert a != b`'s product, a
    /// division's back-solve, and `expr_into`'s caller-chosen destination. A runtime
    /// bound's `n·g^{-1}` may come from here: its first `MUL` pins it before any range
    /// check writes into it.
    fn pure(&mut self, op: PureOp, a: Off, b: Off) -> Off {
        // `x·1` is `x`.
        if op == PureOp::Mul
            && let Some(&one) = self.scope.const_cells.get(&F128::ONE)
            && (a == one || b == one)
        {
            return if a == one { b } else { a };
        }
        let key = (op, a.min(b), a.max(b));
        if let Some(&o) = self.scope.pure_cells.get(&key) {
            return o;
        }
        let o = self.fresh();
        match op {
            PureOp::Xor => self.emit(LOp::Xor { a, b, c: o }),
            PureOp::Mul => self.emit(LOp::Mul { a, b, c: o }),
        }
        self.scope.pure_cells.insert(key, o);
        o
    }

    /// The frame cell `arr[idx]` names, bounds-checked, or `None` when `arr` is
    /// not a `StackBuf` and the caller should take its heap path.
    ///
    /// Emits nothing, so each caller keeps its own evaluation order. In
    /// `hb[sb[0]] = f(sb, …)`, the address may read a cell the value writes.
    /// The heap bound lives where the address is formed ([`Self::heap_addr`]).
    fn frame_cell(&self, arr: &Expr, idx: &Expr) -> Option<Off> {
        let (base, size) = self.stack_of(arr)?;
        let k = self.const_index(idx);
        if k >= size {
            self.fail(format!("index {k} out of bounds (StackBuf size {size})"))
        };
        Some(base + k)
    }

    /// A frame cell holding `1` (always-taken `JUMP` condition).
    fn one(&mut self) -> Off {
        self.const_cell(F128::ONE)
    }

    /// A frame cell holding `v`, shared by every dominated use in the current
    /// scope: the one cache for every lazily-`SET` constant.
    ///
    /// The `SET` is emitted where the cell is allocated, before anything can name
    /// it, which is what makes every later write a write-once equality against a
    /// bytecode constant rather than a chance to choose the value. It reverts at
    /// a branch join with the rest of [`Scope`], since a `SET` first emitted
    /// inside a branch must not be named outside it, where the other path leaves
    /// the cell unwritten and so prover-chosen. Several call sites hoist
    /// [`Self::one`] above a branch on purpose; the revert is what makes that an
    /// optimization rather than the thing holding the invariant up.
    fn const_cell(&mut self, v: F128) -> Off {
        if let Some(&o) = self.scope.const_cells.get(&v) {
            return o;
        }
        let o = self.fresh();
        self.set_const(o, v);
        self.scope.const_cells.insert(v, o);
        o
    }

    /// A frame cell holding `0`, set lazily once (or a zero of the `keccak` padding
    /// run, when that came first): the condition of `assert_in_k`'s untaken jump.
    fn zero(&mut self) -> Off {
        self.const_cell(F128::ZERO)
    }

    /// Terminate `main`: jump to the halt sentinel `g^{B-1}` with `fp = g^0`, the
    /// final state the machine halts in (§sec:state). The cell holding `1` doubles
    /// as the (nonzero) jump condition and the new frame pointer `g^0`; the dest
    /// cell holds `g^{B-1}` (doc §sec:e2e, final state).
    fn halt(&mut self) {
        let one = self.one();
        let dest = self.fresh();
        self.set(dest, KVal::EndSentinel);
        self.emit(LOp::Jump {
            oc: one,
            od: dest,
            of: one,
        });
    }

    /// Cell `off` of the next loop frame `= src`, `one` holding 1.
    fn copy_next_frame(&mut self, src: Off, one: Off, off: Off) {
        self.next_frame_copies.push(self.code.len());
        self.emit(LOp::Copy { src, one, dst: off });
    }

    /// `dst = src` (no MOV: multiply by `1`).
    fn copy(&mut self, src: Off, dst: Off) {
        let one = self.one();
        self.emit(LOp::Copy { src, one, dst });
    }

    /// A frame cell holding this function's own `fp` (the g-power element),
    /// materialized lazily once: a taken `JUMP` reloads the frame pointer
    /// from a cell, so local (`if`/`else`) jumps must name it. The ISA has no
    /// fp-read, so a `DEREF`-fp writes it through a hinted address, that of the cell
    /// itself, and a `DEREF`-cell reads it back through the same address into the cell,
    /// which pins the cell to `fp` whatever address the hint gave. In `main`, `fp = g^0 = 1`,
    /// which is the [`Self::one`] cell.
    fn self_fp(&mut self) -> Off {
        if self.is_main {
            return self.one();
        }
        if let Some(o) = self.scope.self_fp_off {
            return o;
        }
        let q = self.fresh();
        let o = self.fresh();
        // `q` holds the address of `o`.
        self.pending
            .push(Hint::Resolved(RHint::CellAddress { ptr: q, cell: o }));
        self.deref(q, 0, 0, DerefMode::Fp); // m[m[fp·g^q]] := fp
        self.deref(q, 0, o, DerefMode::Cell); // m[fp·g^o] = m[m[fp·g^q]]
        self.scope.self_fp_off = Some(o);
        o
    }

    /// Backpatch a [`KVal::Local`] `SET` (emitted with a placeholder) to name
    /// the instruction at index `target` of this function's code.
    fn patch_local(&mut self, set_idx: usize, target: usize) {
        match &mut self.code[set_idx].op {
            LOp::Set { k: KVal::Local(t), .. } => *t = target as u32,
            other => unreachable!("patch_local on {other:?}"),
        }
    }

    /// Run `f` with branch-local scope: bindings AND the lazily cached cells
    /// (`one`, `self_fp`, range-check bounds, the `keccak` padding run) revert
    /// afterwards, since a cell whose `SET` sits inside a conditionally-executed
    /// region must not be trusted outside it.
    fn scoped(&mut self, arm: (u32, u32), f: impl FnOnce(&mut Self)) {
        let saved_scope = self.scope.clone();
        self.path.push(arm);
        f(self);
        // A hint pending at the end of a branch (e.g. a trailing
        // `hint_witness`) must not attach to whatever instruction follows the
        // join, which would fire it unconditionally.
        if !self.pending.is_empty() {
            self.anchor();
        }
        self.path.pop();
        self.scope = saved_scope;
    }

    /// Number a new branch of `arms` arms, for [`Self::scoped`].
    fn new_branch(&mut self, arms: usize) -> u32 {
        self.branches.push(arms as u32);
        (self.branches.len() - 1) as u32
    }

    /// Lower a branch body with branch-local scope ([`Self::scoped`]).
    fn branch(&mut self, arm: (u32, u32), body: &[Stmt]) {
        self.scoped(arm, |s| {
            for st in body {
                s.stmt(st);
            }
        });
    }

    /// The cell each multi-return target names, and the names still to bind.
    ///
    /// A plain name takes a fresh cell. A `StackBuf` element uses its existing
    /// cell, so [`Self::call_into`] returns directly into the destination.
    fn ret_targets<'a>(&mut self, targets: &'a [Expr]) -> (Vec<Off>, Vec<(&'a str, Off)>) {
        let mut cells = Vec::with_capacity(targets.len());
        let mut binds = Vec::new();
        for t in targets {
            match t {
                // Only a frame cell can be a return slot. Rejecting here rather
                // than after forming the address keeps a pointer `MUL` out of the
                // program and reports the actual problem: routing a heap target
                // through the heap path lectured about g-powers instead, and told a
                // scalar it was a HeapBuf.
                Expr::Index(arr, idx) => {
                    self.check_bound(arr);
                    match self.frame_cell(arr, idx) {
                        Some(c) => cells.push(c),
                        None => self.fail(
                            "a `match` or tuple-call target must be a name or a StackBuf element, not a heap \
                         cell: bind a name and store it",
                        ),
                    }
                }
                Expr::Var(n) => {
                    let c = self.fresh();
                    cells.push(c);
                    binds.push((n.as_str(), c));
                }
                other => self.fail(format!(
                    "a `match` or tuple-call target must be a name or a StackBuf element, got `{other:?}`"
                )),
            }
        }
        (cells, binds)
    }

    /// `targets = match(log(x), …)`: a dispatched call when every arm calls one
    /// function with the same runtime args, else [`Self::lower_match_dispatch`],
    /// arm `j` evaluating the lambda body at `i = j` into cells every arm shares.
    /// Write-once makes that sound, exactly one arm running, and
    /// [`Self::ret_targets`] says which cells those are.
    fn lower_match(&mut self, targets: &[Expr], x: &Expr, arms: &[Expr]) {
        for arm in arms {
            if let Expr::Call(f, _) = arm
                && self
                    .defs
                    .get(f.as_str())
                    .is_some_and(|d| !d.inline && d.return_shapes.iter().any(|s| matches!(s, Shape::StackBuf(_))))
            {
                self.fail("a normal function's StackBuf return cannot cross a match join; bind it with `let`");
            }
        }
        // Calls with identical runtime args share one callee frame, dispatched
        // through a table of the callees' entries. Const args select specializations;
        // see `lower_dispatched_call` for the shared argument/return layout checks.
        // `@inline` arms instead expand into this frame, below.
        // A builtin arm (`hint_log2_ceil(…)`) has no entry to dispatch to.
        if arms
            .iter()
            .all(|a| matches!(a, Expr::Call(f, _) if self.defs.get(f.as_str()).is_some_and(|d| !d.inline)))
        {
            let specialized: Vec<(String, Vec<&Expr>)> = arms
                .iter()
                .map(|a| {
                    let Expr::Call(f, cargs) = a else { unreachable!() };
                    self.specialize(f, cargs)
                })
                .collect();
            let rt0 = &specialized[0].1;
            if specialized.iter().all(|(_, rt)| rt == rt0) {
                let callees: Vec<String> = specialized.iter().map(|(c, _)| c.clone()).collect();
                self.lower_dispatched_call(targets, x, &callees, rt0);
                return;
            }
            // Not uniform: fall through (the specializations queued above are
            // re-requested idempotently by `call_into`).
        }
        // A chained match is entered from the previous one's arms: nothing may be emitted
        // above its arms, where no path would run it. The chain's state is set aside while
        // the scrutinee and targets lower, so no match nested in them takes it.
        let (chain_next, chain_in) = (self.chain_next.take(), self.chain_in.take());
        let entered = chain_in.is_some();
        let before = self.code.len();
        let xo = if entered { 0 } else { self.expr(x) };
        let (rcells, binds) = self.ret_targets(targets);
        // `@inline` arms expand here, and those are mostly hash walks: when one hashes, the `keccak`
        // padding run and a two-to-one hash's closing lane are set once above the dispatch, where
        // they dominate every arm, not again in each.
        if !entered && self.all_inline(arms) && {
            let mut calls = Vec::new();
            arms.iter().for_each(|a| expr_calls(a, &mut calls));
            self.hashes_in_place(&calls, 0)
        } {
            self.keccak_pad_run();
            self.const_cell(crate::lower::builtins::two_to_one_close());
        }
        assert!(
            !entered || self.code.len() == before,
            "a chained match emitted code above its arms"
        );
        (self.chain_next, self.chain_in) = (chain_next, chain_in);
        let branch = self.new_branch(arms.len());
        self.lower_match_dispatch(xo, arms.len(), branch, |s, j| {
            s.scoped((branch, j as u32), |s| {
                if let [rcell] = rcells.as_slice() {
                    s.expr_into(&arms[j], *rcell);
                } else {
                    let Expr::Call(f, cargs) = &arms[j] else {
                        s.fail(format!(
                            "a multi-target match arm must be a function call, got `{:?}`",
                            arms[j]
                        ));
                    };
                    s.call_into(f, cargs, &rcells);
                }
            });
        });
        self.bind_targets(&binds);
    }

    /// The frame cell `e` names, if reading it emits nothing and names nothing `targets`
    /// rebinds: a scalar variable, or a `StackBuf` cell at a compile-time index. Only such a
    /// scrutinee can chain, the previous match's arms reading it with no code of its own.
    fn free_cell(&self, e: &Expr, targets: &[Expr]) -> Option<Off> {
        let mut names = Vec::new();
        crate::ast::free_vars_expr(e, &mut names);
        if names
            .iter()
            .any(|n| targets.iter().any(|t| matches!(t, Expr::Var(v) if v == n)))
        {
            return None;
        }
        match e {
            Expr::Var(n) => match self.scope.bound(n)?.val {
                Binding::Scalar(o) => Some(o),
                _ => None,
            },
            Expr::Index(b, i) => {
                let (Expr::Var(n), Some(k)) = (&**b, self.try_const_index(i)) else {
                    return None;
                };
                let (base, len) = self.scope.stack(n)?;
                (k < len).then_some(base + k)
            }
            _ => None,
        }
    }

    /// Whether every arm is an `@inline` call: a `match` that lowers through
    /// [`Self::lower_match_dispatch`] into the dispatching frame.
    /// Whether lowering the calls `calls` in this frame hashes: one is a `keccak` builtin, or an `@inline` function
    /// whose body's calls do, `depth` inlinings down. A plain call and a `mul_range` body run in frames of their own.
    fn hashes_in_place(&self, calls: &[&str], depth: u32) -> bool {
        calls.iter().any(|&f| {
            matches!(f, "keccak" | "keccak_cells" | "keccak_row")
                || self.defs.get(f).is_some_and(|d| {
                    let mut inner = Vec::new();
                    stmt_calls(&d.body, &mut inner);
                    // An inline cycle fails later, with its own error.
                    d.inline && depth < MAX_INLINE_DEPTH && self.hashes_in_place(&inner, depth + 1)
                })
        })
    }

    fn all_inline(&self, arms: &[Expr]) -> bool {
        arms.iter()
            .all(|a| matches!(a, Expr::Call(f, _) if self.defs.get(f.as_str()).is_some_and(|d| d.inline)))
    }

    /// Jump through slot `x` of the table at `first` ([`JumpTables`]): one `DEREF`
    /// of the slot, then a `JUMP` to what it holds, with frame `of`.
    pub(super) fn table_jump(&mut self, xo: Off, first: usize, one: Off, of: Off) {
        let entry = self.fresh();
        self.table_jump_via(entry, xo, first, one, of);
    }

    /// [`Self::table_jump`] through the given `entry` cell.
    fn table_jump_via(&mut self, entry: Off, xo: Off, first: usize, one: Off, of: Off) {
        self.emit(LOp::Slot {
            x: xo,
            first: first as u32,
            dst: entry,
        });
        self.emit(LOp::Jump { oc: one, od: entry, of });
    }

    /// The dispatch every `match` lowers through: read slot `x` of the match's jump
    /// table and jump there ([`Self::table_jump`]). Every non-final arm exits to the
    /// join or, chained ([`ChainNext`]), every arm ends in the next match's dispatch.
    /// `body` lowers arm `j`, with its own branch-local scope.
    ///
    /// One arm runs, so the arms allocate their locals over the same cells.
    fn lower_match_dispatch(&mut self, xo: Off, n: usize, branch: u32, mut body: impl FnMut(&mut Self, usize)) {
        let next = self.chain_next.take();
        let entered = self.chain_in.take();
        let before = self.code.len();
        // Hoisted on purpose: these SETs must dominate the join.
        let sfp = self.self_fp();
        let one = self.one();
        // A chain sets one join, its last match's, where it starts.
        let (join, jset) = match &entered {
            Some(ci) => (ci.join, ci.jset),
            None => {
                let join = self.fresh();
                let jset = self.code.len();
                self.set(join, KVal::Local(0)); // patched: the join
                (join, jset)
            }
        };
        let name = self.fn_name.to_string();
        let first = match &entered {
            // An earlier match's arms already dispatched into this table.
            Some(ci) => ci.first,
            None => {
                let first = self.tables.slots.len();
                self.tables.slots.extend((0..n).map(|_| KVal::At(name.clone(), 0)));
                self.table_jump(xo, first, one, sfp);
                first
            }
        };
        assert!(
            entered.is_none() || self.code.len() == before,
            "a chained match emitted code above its arms"
        );
        let next_first = next.as_ref().map(|nx| {
            let first = self.tables.slots.len();
            self.tables.slots.extend((0..nx.n).map(|_| KVal::At(name.clone(), 0)));
            first
        });
        // The arm blocks, each exiting to the join (the last falls through), or into the
        // next match's dispatch, every arm through one entry cell (one arm runs, so it is
        // written once).
        let next_entry = next.as_ref().map(|_| self.fresh());
        let arms_base = self.next;
        let mut arms_end = arms_base;
        for j in 0..n {
            self.next = arms_base;
            self.tables.slots[first + j] = KVal::At(name.clone(), self.code.len() as u32);
            body(self, j);
            // The arm's exit is the arm's, as in `lower_if`.
            self.path.push((branch, j as u32));
            if let (Some(nx), Some(nf), Some(entry)) = (&next, next_first, next_entry) {
                self.table_jump_via(entry, nx.xo, nf, one, sfp);
            } else if j + 1 != n {
                self.emit(LOp::Jump {
                    oc: one,
                    od: join,
                    of: sfp,
                });
            }
            self.path.pop();
            arms_end = arms_end.max(self.next);
            // The next arm may reuse these cells for something other than a `HeapBuf`.
            self.heap_sizes.retain(|&o, _| o < arms_base);
        }
        self.next = arms_end;
        match next_first {
            Some(first) => self.chain_in = Some(ChainIn { first, join, jset }),
            None => self.patch_local(jset, self.code.len()),
        }
    }

    /// Lower `if` / `else`, arranging the blocks so the nonzero `XOR` result jumps to the correct arm.
    fn lower_if(&mut self, eq: bool, lhs: &Expr, rhs: &Expr, then: &[Stmt], els: &[Stmt], force_const: bool) {
        // A folded condition emits no test and no jump, so the taken arm is
        // straight-line code and its bindings persist, unlike a runtime branch's.
        //
        // The fold reads INTEGERS while the runtime lowering below tests a field
        // XOR, and the two disagree whenever a side's readings do. Neither can
        // simply win, so an ambiguous condition is REJECTED and `const(...)` is
        // how the author names the regime (`zkDSL.md`, "`if const(...)`").
        let (a, b) = (self.eval(lhs), self.eval(rhs));
        if let (Some(ai), Some(bi)) = (a.int, b.int) {
            // Checked per SIDE, not by comparing the two verdicts. If each side's
            // own readings agree then integer equality and field equality say the
            // same thing, so a side that disagrees with ITSELF is the whole of the
            // ambiguity. Comparing verdicts instead needs a field reading for both
            // sides, and `try_field_const` has no arm for `-`, `//` or `%`, so
            // `n == 3 - 1` slipped through and folded on the integer reading while
            // `n == 2`, the same condition, was rejected.
            if !force_const {
                for (e, known) in [(lhs, a), (rhs, b)] {
                    if let Some((n, f)) = known.diverging_readings() {
                        self.fail(format!(
                            "`{e:?}` reads as the integer {n} where a condition folds, and as the field \
                             element {:#x}:{:#x} where a value is wanted, so this branch would be decided \
                             by one reading and its body run under the other. Write `if const(...)` to \
                             decide it with integer arithmetic, or spell the operand so the two agree.",
                            f.c1, f.c0
                        ))
                    }
                }
            }
            for st in if (ai == bi) == eq { then } else { els } {
                self.stmt(st);
            }
            return;
        }
        // `const(...)` also decides a condition only the field can read (`GEN ** 3`),
        // which has no integer reading to be ambiguous against. A plain `if` must
        // NOT: folding it would rescope the arm, whose bindings then outlive it.
        if force_const {
            if let (Some(fa), Some(fb)) = (a.field, b.field) {
                for st in if (fa == fb) == eq { then } else { els } {
                    self.stmt(st);
                }
                return;
            }
            self.fail("`if const(...)` asks for a compile-time decision, but this condition is not one: both sides must be compile-time constants")
        }
        // `x != 0` needs no XOR: the cell itself is the JUMP's nonzero test.
        let x = if self.try_lit(rhs) == Some(0) {
            self.expr(lhs)
        } else if self.try_lit(lhs) == Some(0) {
            self.expr(rhs)
        } else {
            let (la, lb) = (self.expr(lhs), self.expr(rhs));
            // x = lhs + rhs: nonzero ⇔ !=
            self.pure(PureOp::Xor, la, lb)
        };
        // Hoisted on purpose: these SETs must dominate the join.
        let sfp = self.self_fp();
        let one = self.one();
        let (a_block, b_block) = if eq { (then, els) } else { (els, then) };
        let bdest = self.fresh();
        let bset = self.code.len();
        self.set(bdest, KVal::Local(0)); // patched: start of B
        self.emit(LOp::Jump {
            oc: x,
            od: bdest,
            of: sfp,
        });
        let branch = self.new_branch(2);
        self.branch((branch, 0), a_block);
        if b_block.is_empty() {
            self.patch_local(bset, self.code.len());
        } else {
            // The jump over B is A's: at depth `0` it would be, with A empty, the jump `hoist_past_first_branch`
            // puts reservations on, which B's runs skip.
            self.path.push((branch, 0));
            let edest = self.fresh();
            let eset = self.code.len();
            self.set(edest, KVal::Local(0)); // patched: the join
            self.emit(LOp::Jump {
                oc: one,
                od: edest,
                of: sfp,
            });
            self.path.pop();
            self.patch_local(bset, self.code.len());
            self.branch((branch, 1), b_block);
            self.patch_local(eset, self.code.len());
        }
    }

    /// `assert a != b`: `XOR` for `x = a + b`, a hinted `inv = x⁻¹`, then
    /// `MUL p = x·inv` and `SET p = 1`, the write-once conflict being the
    /// assertion (as for `assert a == b`). Sound because `x = 0` forces `p = 0`
    /// whatever the hint, and `p` cannot then be `1`.
    /// A compile-time-equal pair is a hard compile error.
    fn lower_assert_ne(&mut self, a: &Expr, b: &Expr) {
        // Compile-time literals (e.g. after `Const`-arg substitution): a
        // trivially-true pair emits nothing, an equal pair is a hard error.
        // Restricted to plain literals so a field value is never confused with a
        // g-power index (unlike stack-index folding).
        if let (Expr::Lit(x), Expr::Lit(y)) = (a, b) {
            if x == y {
                self.fail(format!("assert a != b: sides are the compile-time-equal literal {x}"))
            };
            return;
        }
        let (la, lb) = (self.expr(a), self.expr(b));
        // x = a + b: nonzero ⇔ a != b
        let x = self.pure(PureOp::Xor, la, lb);
        let inv = self.fresh();
        self.pending.push(Hint::Resolved(RHint::Inverse { value: x, dst: inv }));
        let p = self.fresh();
        self.emit(LOp::Mul { a: x, b: inv, c: p });
        self.set_const(p, F128::ONE);
    }

    /// The frame cell holding `g^{k-1}`, the range-check product target, shared
    /// by every check of that bound.
    ///
    /// An ordinary [`Self::const_cell`], so it is shared with any plain use of
    /// the same constant: at `k = 1` the target is `g^0 = 1`, the very cell
    /// [`Self::one`] hands out, which in `main` is also `self_fp`. Sound, since
    /// the `SET` precedes every use and each later write is the write-once
    /// equality, but a second WRITER on any of those paths would land on all.
    fn bound_cell(&mut self, k: u64) -> Off {
        self.const_cell(F64::G.pow((k - 1) as u128).into())
    }

    /// `assert log x < log GEN ** k`: the 3-cycle range check in the exponent
    /// (`doc/leanvm/body/09-isa-programming.tex` §sec:prog-range-checks). With
    /// `x = g^e`:
    ///
    /// 1. `DEREF` through `x`, so the bus proves `x = g^e` with `e < 2^h`;
    /// 2. `MUL x·y` into the write-once cell holding `g^{k-1}`. The complement
    ///    `y = g^{k-1-e}` needs no hint, the result cell being already written,
    ///    so the runner back-solves the one unknown operand;
    /// 3. `DEREF` through `y`, proving `y = g^f` with `f < 2^h`.
    ///
    /// Then `e + f ≡ k-1 (mod 2^64-1)` with `e, f < 2^h ≤ 2^30`, and a negative
    /// `k-1-e` wraps to `≈ 2^64 ≫ 2^h`, so `e ≤ k-1` for ANY announced memory size.
    /// The check is complete at the memory an honest prover announces, which holds
    /// every cell the run touches, the complement included. Both `DEREF` destinations
    /// are unconstrained touches, back-filled at the end of execution unless a cached
    /// read needs their value sooner. Only the ADDRESS matters to the range check itself.
    ///
    /// A [`LtBound::Runtime`] bound reaches the same gadget through one extra
    /// `MUL` for `g^{k-1} = Y·g^{-1}`, still back-solved rather than hinted; a small
    /// `k` is then the program's to show.
    fn lower_assert_lt(&mut self, e: &Expr, bound: &LtBound) {
        let kcell = match bound {
            LtBound::Const(k) => {
                if *k < 1 {
                    self.fail("range-check bound GEN ** 0 names the empty set")
                };
                if *k > 1 << verifier::MAX_LOG_MEMORY {
                    self.fail(format!(
                        "range-check bound GEN ** {k} exceeds 2^{} (the largest memory size)",
                        verifier::MAX_LOG_MEMORY
                    ))
                };
                self.bound_cell(*k)
            }
            LtBound::Runtime(b) => {
                // A bound that folds only after substitution (`GEN ** i` inside an
                // `unroll`) reaches here rather than the arm above, and would then
                // skip its cap. Reject it: the author wrote a compile-time bound and
                // should get the compile-time treatment.
                if self.try_field_const(b).is_some() {
                    self.fail(
                        "a compile-time range-check bound must be written as `log GEN ** k` or an \
                     integer, so that its cap applies",
                    )
                };
                // A bound `c·g^j` with `j ≥ 1` has `c·g^{j-1}` as its target, at no `g^{-1}`.
                if let Some(
                    ga @ GAddr {
                        base: Some(_),
                        exp: 1..,
                        run: None,
                    },
                ) = self.gaddr_of(b)
                {
                    let kcell = self.materialize(GAddr { exp: ga.exp - 1, ..ga });
                    return self.range_check(e, kcell);
                }
                let bcell = self.expr(b);
                let inv = self.const_cell(F128::from(F64::G.inv()));
                // Interned: the MUL that first writes `Y·g^{-1}` pins it, so every later
                // check of the same bound in its scope multiplies into that cell.
                self.pure(PureOp::Mul, bcell, inv)
            }
        };
        self.range_check(e, kcell);
    }

    /// The three instructions of [`Self::lower_assert_lt`] against the cell holding `g^{k-1}`.
    fn range_check(&mut self, e: &Expr, kcell: Off) {
        let x = self.expr(e);
        let y = self.fresh(); // the complement g^{k-1-e}, back-solved by the MUL
        let t1 = self.fresh(); // DEREF targets: unconstrained touch cells
        let t2 = self.fresh();
        self.deref(x, 0, t1, DerefMode::Cell);
        self.emit(LOp::Solve { x: y, b: x, c: kcell });
        self.deref(y, 0, t2, DerefMode::Cell);
    }

    /// A read of a name nothing binds.
    ///
    /// A `for` body that ASSIGNS to an enclosing name reads it before it binds
    /// it, and the capture set drops every name the body binds, so the read
    /// arrives with nothing behind it. That is the loop-carry limitation rather
    /// than a typo: the tail-recursive helper threads its captures IN, never
    /// out, so an accumulator cannot come back.
    fn unbound(&self, v: &str) -> ! {
        if self.fn_name.starts_with("__loop") {
            self.fail(format!(
                "unbound variable `{v}` in a `for` loop body. If `{v}` names a value from \
                 outside the loop that this body also assigns to, the loop cannot carry it: \
                 the helper threads its captures in, not out. Assign to a new name inside \
                 the body, or carry state through a `HeapBuf`."
            ))
        }
        self.fail(format!("unbound variable `{v}`"))
    }

    fn expr(&mut self, e: &Expr) -> Off {
        // A wholly compile-time expression, whatever its shape, is one pooled
        // `SET` ([`Self::const_cell`]): folded here once rather than arm by arm.
        if let Some(v) = self.try_field_const(e) {
            return self.const_cell(v);
        }
        match e {
            Expr::Lit(_) | Expr::Gen | Expr::GPow(_) => unreachable!("a literal folds above"),
            // Not folded above, so its exponent is not a compile-time integer,
            // which `gpow_exp` reports.
            Expr::GenPow(e) => {
                let k = self.gpow_exp(e);
                self.const_cell(F64::G.pow(k).into())
            }
            Expr::Pow(b, e) => self.pow_expr(b, e),
            Expr::Var(v) => match self.scope.bound(v).map(|b| b.val) {
                Some(Binding::Stack(..)) => {
                    self.fail(format!("StackBuf `{v}` used as a scalar; index it (`{v}[k]`) or pass it to keccak"));
                }
                Some(Binding::Gaddr(ga)) => self.materialize(ga),
                Some(Binding::Scalar(o)) => o,
                _ => self.unbound(v),
            },
            Expr::Add(a, b) => {
                if let Some(x) = self.add_identity(a, b) {
                    return self.expr(x);
                }
                let (la, lb) = (self.expr(a), self.expr(b));
                self.pure(PureOp::Xor, la, lb)
            }
            Expr::Mul(a, b) => {
                if let Some(x) = self.mul_identity(a, b) {
                    return self.expr(x);
                }
                // `x·g^k` takes the shifted-pointer path, which can step from a `x·g^j`
                // already in a cell instead of setting `g^k` afresh.
                if let Some(ga @ GAddr { base: Some(_), .. }) = self.gaddr_of(e) {
                    return self.materialize(ga);
                }
                let (la, lb) = (self.expr(a), self.expr(b));
                self.pure(PureOp::Mul, la, lb)
            }
            Expr::FieldDiv(a, b) => {
                // q = a / b via the MUL write-once back-solve: emit `a = q * b`
                // with the quotient `q` the unset operand. Witness-gen fills
                // q = a·b⁻¹, and the MUL constraint pins q·b == a (so b == 0 is
                // rejected unless a == 0). One MUL, no hint. The dividend cell
                // `a` must already be written, which `self.expr(a)` guarantees.
                let (la, lb) = (self.expr(a), self.expr(b));
                let q = self.fresh();
                self.emit(LOp::Solve { x: q, b: lb, c: la });
                q
            }
            // Folded above when it is what it claims to be, so reaching here means
            // it is not: name that, rather than reporting an unknown function.
            Expr::Call(f, args) if f == "const" => {
                if args.len() != 1 {
                    self.fail(format!("const(...) takes one expression, got {}", args.len()))
                };
                self.fail(format!(
                    "const(...) asks for a compile-time integer, and `{:?}` is not one",
                    args[0]
                ))
            }
            Expr::Call(f, args) if f == "addr" => {
                let ga = self.stack_addr(args);
                self.materialize(ga)
            }
            Expr::Call(f, args) if f == "hint_log2_ceil" => {
                // Computed advice: the prover fills g^log2_ceil (base-2 ceil-log) of the value in
                // `bits` (a `nbits`-bit buffer), floored at `floor`. Returned
                // UNCONSTRAINED, so the caller (log2_ceil) re-verifies it. Same
                // "prover computes, circuit checks" pattern as `/`.
                if args.len() != 3 {
                    self.fail(format!(
                        "hint_log2_ceil takes three arguments, `(bits, nbits, floor)`, got {}",
                        args.len()
                    ))
                }
                let nbits = self.const_index(&args[1]);
                if nbits > 128 {
                    self.fail(format!("hint_log2_ceil reads at most 128 bits, got {nbits}"))
                }
                let floor = self.const_index(&args[2]);
                let bits = self.bits_dest(&args[0], nbits, "hint_log2_ceil");
                let dst = self.fresh();
                self.pending.push(Hint::Resolved(RHint::Log2Ceil {
                    bits,
                    dst,
                    nbits,
                    floor,
                }));
                dst
            }
            Expr::Call(f, args) => {
                let b = self.call(f, args, 1)[0];
                self.binding_cell(b)
            }
            Expr::HeapBuf(n) => {
                let arr = self.fresh();
                self.heap_sizes.insert(arr, u128::from(*n));
                // Allocate before the next instruction reads the pointer.
                self.reserve(Hint::AllocBuffer { ptr: arr, size: *n });
                arr
            }
            Expr::HeapBufDyn(e) => {
                // Evaluate the size first (its cell must be written when the
                // alloc hint fires), then allocate before the pointer is read.
                let name = self.let_name.clone();
                let size = self.expr(e);
                self.let_name = name;
                let arr = self.fresh();
                self.reserve(Hint::AllocBufferDyn { ptr: arr, size });
                arr
            }
            Expr::StackBuf(_) => self.fail("StackBuf(n) must be bound to a name: `x = StackBuf(n)`"),
            Expr::Str(s) => self.fail(format!("no keyword takes a string literal: `\"{s}\"`")),
            // A frame cell IS the answer; a heap cell needs a `DEREF` to read.
            Expr::Index(arr, idx) => {
                if let Some(c) = self.frame_cell(arr, idx) {
                    return c;
                }
                let (ptr, o2) = self.heap_addr(arr, idx);
                if let Some(&cell) = self.scope.load_cells.get(&(ptr, o2)) {
                    return cell;
                }
                let dst = self.fresh();
                self.deref(ptr, o2, dst, DerefMode::Cell);
                dst
            }
            Expr::Sub(..) | Expr::Div(..) | Expr::Mod(..) => {
                self.fail(format!(
                    "`-`, `//`, `%` are compile-time only (field subtraction is `+`); use them in an index, a bound, or a `Const` argument, got `{e:?}`"
                ))
            }
            Expr::Slice(..) => self.fail("a slice is not a scalar; it is only a keccak operand"),
            Expr::ListLit(..) => self.fail("a list literal must be bound to a name: `x = [a, b]`"),
            Expr::ListComp(..) => self.fail("a list comprehension is only a keccak_cells argument"),
        }
    }

    /// `base ** e` (non-`GEN` base, compile-time exponent `e`): a fully-constant
    /// base folds to one `SET`; a runtime base is raised by square-and-multiply.
    fn pow_expr(&mut self, b: &Expr, e: &Expr) -> Off {
        let k = self.try_const_index(e).unwrap_or_else(|| match self.eval(e).int {
            Some(n) => self.fail(format!("`**` exponent {n} does not fit in 32 bits")),
            None => self.fail(format!("`**` exponent must be a compile-time integer, got `{e:?}`")),
        });
        // Fully constant: evaluate in the field and emit a single `SET`.
        if let Some(bc) = self.try_field_const(b) {
            return self.const_cell(field_pow(bc, k));
        }
        if k == 0 {
            // The base still runs: a call in it may assert or pop a witness.
            self.expr(b);
            return self.const_cell(F128::ONE);
        }
        // Runtime base: square-and-multiply over the compile-time exponent bits.
        let base = self.expr(b);
        let hi = k.ilog2(); // top set bit (k >= 1)
        let mut acc = base;
        for bit in (0..hi).rev() {
            acc = self.pure(PureOp::Mul, acc, acc);
            if (k >> bit) & 1 == 1 {
                acc = self.pure(PureOp::Mul, acc, base);
            }
        }
        acc
    }

    /// Evaluate `e` into `dst`, writing constants, arithmetic, heap reads and call results directly.
    /// Writing an existing cell enforces equality under write-once memory.
    fn expr_into(&mut self, e: &Expr, dst: Off) {
        // A wholly compile-time expression (a literal, a constant-array element,
        // constant arithmetic) is one `SET` into `dst`, not a heap read.
        if let Some(v) = self.try_field_const(e) {
            self.set_const(dst, v);
            return;
        }
        match e {
            // Heap read straight into dst (a stack read falls through to the copy).
            // Through the same resolver as every other index, so the frame/heap
            // split is written once: a heap read `DEREF`s straight into `dst`, and a
            // frame read is the cell, copied.
            Expr::Index(arr, idx) => match self.frame_cell(arr, idx) {
                Some(c) => self.copy(c, dst),
                None => {
                    let (ptr, o2) = self.heap_addr(arr, idx);
                    // A DEREF links two unwritten sides; a MUL copy would read the
                    // source, writing zero to it.
                    self.deref(ptr, o2, dst, DerefMode::Cell);
                }
            },
            Expr::Pow(b, e) => {
                let v = self.pow_expr(b, e);
                self.copy(v, dst);
            }
            Expr::Add(a, b) => {
                if let Some(x) = self.add_identity(a, b) {
                    self.expr_into(x, dst);
                } else {
                    // Not `pure`: `dst` is the caller's, so it may be written
                    // again and the second write be the assertion. See its doc.
                    let (la, lb) = (self.expr(a), self.expr(b));
                    self.emit(LOp::Xor { a: la, b: lb, c: dst });
                }
            }
            Expr::Mul(a, b) => {
                if let Some(x) = self.mul_identity(a, b) {
                    self.expr_into(x, dst);
                } else {
                    let (la, lb) = (self.expr(a), self.expr(b));
                    self.emit(LOp::Mul { a: la, b: lb, c: dst });
                }
            }
            // A call writes its single return value straight into `dst` (an
            // aliased inline return materializes, then copies into `dst`).
            Expr::Call(f, args) if self.defs.contains_key(f.as_str()) => self.call_into(f, args, &[dst]),
            _ => {
                let v = self.expr(e);
                self.copy(v, dst);
            }
        }
    }

    /// What `name = e` binds `name` to, `known` being `e`'s reading
    /// ([`Self::eval`]): an alias or a constant takes no instruction, a user call
    /// binds as its returns do, and anything else is the cell `e` lowers into.
    fn let_binding(&mut self, e: &Expr, known: Known) -> Binding {
        if let Some(b) = self.alias_of(e) {
            b
        } else if let Some(c) = known.field {
            Binding::FConst(c)
        } else if let Some(k) = known.int {
            // Integer-only fold (`//`, `-`, `%` of constants): a compile-time value
            // too, and as a scalar it is the field element with those 128 bits.
            Binding::FConst(crate::field::word(k))
        } else if let Expr::Call(f, args) = e
            && self.defs.contains_key(f.as_str())
        {
            self.call(f, args, 1)[0]
        } else {
            Binding::Scalar(self.expr(e))
        }
    }

    /// What `e` aliases with no instruction: a `StackBuf` name's run, or a
    /// symbolic g-address (a constant g-power or a shifted pointer).
    fn alias_of(&self, e: &Expr) -> Option<Binding> {
        match self.stack_of(e) {
            Some((base, size)) => Some(Binding::Stack(base, size)),
            None => self.gaddr_of(e).map(Binding::Gaddr),
        }
    }

    /// The one cell holding a single value bound as `b`.
    fn binding_cell(&mut self, b: Binding) -> Off {
        match b {
            Binding::Scalar(o) => o,
            Binding::Gaddr(ga) => self.materialize(ga),
            Binding::FConst(c) => self.const_cell(c),
            Binding::Stack(base, 1) => base,
            Binding::Stack(..) => {
                self.fail("a multi-cell StackBuf return needs a `let` binding, not a match join or an expression use")
            }
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        // A chained `match`, entered from the arms of the one before, starts where its chain does.
        if self.path.is_empty() && self.chain_in.is_none() {
            self.stmt_start = (self.code.len(), self.pending.len());
        }
        let tail = std::mem::take(&mut self.tail_call);
        // Every diagnostic raised while lowering this statement, and every
        // instruction it emits, is attributed to this line.
        self.cur_line = s.line;
        self.let_name = match &s.kind {
            StmtKind::Let(name, _) => Some(name.clone()),
            _ => None,
        };
        match &s.kind {
            StmtKind::Let(name, e) => match e {
                // `x = StackBuf(n)`: bind a run of `n` consecutive frame cells.
                Expr::StackBuf(n) => {
                    let base = self.alloc_stack(*n);
                    self.rebind(name, Binding::Stack(base, *n));
                }
                // `x = [a, b, …]`: an initialized StackBuf. Allocate the run and
                // write each element in place, through the ordinary stack-store
                // path. Elements are lowered before `name` rebinds, so they may
                // read its old binding (`fs = [fs[1], fs[0]]`).
                Expr::ListLit(es) => {
                    let base = self.alloc_stack(es.len() as u32);
                    for (k, el) in es.iter().enumerate() {
                        self.expr_into(el, base + k as u32);
                    }
                    self.rebind(name, Binding::Stack(base, es.len() as u32));
                }
                // `p = addr(sb)` binds the address itself, so the offset folds
                // into every later access; in any other position `expr` has to
                // materialize it into a cell instead.
                Expr::Call(f, cargs) if f == "addr" => {
                    let ga = self.stack_addr(cargs);
                    self.rebind(name, Binding::Gaddr(ga));
                }
                _ => {
                    // NOTE: `name`'s old binding stays visible while the RHS is
                    // lowered (the MD-chain idiom `cvb = obs(cvb, x)` reads it).
                    // A compile-time integer binding (a literal, or an expression
                    // that folds: `FOLDBASE[lvl] + j`, `n // 2`, `len(A) - 1`) is
                    // usable as a compile-time index / bound / exponent, and that
                    // role survives the value binding chosen below.
                    let known = self.eval(e);
                    let b = self.let_binding(e, known);
                    self.rebind(name, b);
                    // The integer reading of the SAME expression, if it has one,
                    // rides alongside whichever value binding was chosen above.
                    // It is attached after, because a rebind clears it, and the
                    // RHS above still had to see `name`'s old reading.
                    if let Some(k) = known.int {
                        self.scope.set_int(name, k);
                    }
                }
            },
            StmtKind::LetTuple(names, f, args) => {
                for (n, b) in names.iter().zip(self.call(f, args, names.len())) {
                    self.rebind(n, b);
                }
            }
            // `a * 1` into `b`'s own cell: the double write IS the assertion, and no
            // cell is burned. A MUL rather than `a + b` into the zero cell, since the
            // recursion guest fills the XOR table first. Not through `pure`: the
            // write must happen.
            StmtKind::AssertEq(a, b) => {
                let (la, lb) = (self.expr(a), self.expr(b));
                self.copy(la, lb);
            }
            StmtKind::AssertNe(a, b) => self.lower_assert_ne(a, b),
            StmtKind::AssertLt(e, bound) => self.lower_assert_lt(e, bound),
            StmtKind::HintWitness { dest, name } => self.lower_hint_witness(dest, name),
            // One hinted value into one fresh cell, bound to `name`. The run form
            // names its destination's physical cells, and a scalar's cell is never
            // a store target at all, being reachable only through a name.
            StmtKind::LetHintWitness { name, stream } => {
                let dst = self.fresh();
                self.pending.push(Hint::Resolved(RHint::WitnessStack {
                    name: stream.clone(),
                    base: dst,
                    len: 1,
                }));
                self.rebind(name, Binding::Scalar(dst));
            }
            StmtKind::Print { label, value } => {
                // Prover-side debug print: evaluate the value into a cell, hang
                // a Print hint on a no-op anchor so it fires exactly here (and
                // only on this path), at witness generation. No constraints.
                let cell = self.expr(value);
                self.pending.push(Hint::Resolved(RHint::Print {
                    label: label.clone(),
                    cell,
                }));
                self.anchor();
            }
            StmtKind::If {
                eq,
                lhs,
                rhs,
                then,
                els,
                force_const,
            } => self.lower_if(*eq, lhs, rhs, then, els, *force_const),
            StmtKind::Match { targets, x, arms } => self.lower_match(targets, x, arms),
            StmtKind::Call(f, args) => {
                if !self.lower_builtin(f, args) {
                    // A call statement discards the callee's returns into cells nothing reads.
                    let n_ret = self.defs.get(f.as_str()).map_or(0, |d| d.return_shapes.len());
                    self.call(f, args, n_ret);
                }
            }
            StmtKind::Store(arr, idx, val) => {
                // A frame write places the value in the cell; a heap write is the
                // `DEREF` asserting `m[arr·idx] == val` (write-once). The VALUE is
                // lowered first on the heap path, since the address may read a cell
                // the value writes (`hb[sb[0]] = f(sb, …)`), and Python's own
                // evaluation order for `a[i] = v` is the same.
                if let Some(c) = self.frame_cell(arr, idx) {
                    self.expr_into(val, c);
                } else {
                    let v = self.expr(val);
                    let (ptr, o2) = self.heap_addr(arr, idx);
                    self.deref(ptr, o2, v, DerefMode::Cell);
                }
            }
            StmtKind::Return(es) => self.lower_return(es),
            StmtKind::CallIfNe(lhs, rhs, callee, args) => {
                if callee == self.fn_name {
                    self.settle_loop_captures(args);
                }
                // A conditional call: the frame setup runs either way, and the
                // `JUMP`'s nonzero test decides whether the callee is entered,
                // so the not-taken path continues straight after it. In tail
                // position the callee inherits THIS frame's `retpc`/`retfp`, so
                // a `mul_range` loop builds no unwind chain: only the final
                // iteration returns, straight to the loop's original caller.
                let (la, lb) = (self.expr(lhs), self.expr(rhs));
                // x = lhs + rhs; x != 0 ⇔ lhs != rhs
                let x = self.pure(PureOp::Xor, la, lb);
                self.lower_call(callee, args, Some(x), &[], tail);
            }
            StmtKind::For { var, lo, hi, body } => self.lower_for(var, *lo, hi, body),
            // Compile-time unrolling: emit the body per integer, the counter
            // substituted as its literal. Every copy executes (this is
            // straight-line code, not a branch), so bindings simply rebind (a
            // fresh binding per iteration) and lazy caches persist.
            StmtKind::Unroll { var, lo, hi, body } => {
                let bound = |s: &Self, e: &Expr| {
                    s.try_const_index(e).unwrap_or_else(|| {
                        self.fail(format!("unroll bounds must be compile-time integers, got `{e:?}`"))
                    })
                };
                let (lo, hi) = (bound(self, lo), bound(self, hi));
                if lo > hi {
                    self.fail(format!("unroll(a, b) needs a <= b, got ({lo}, {hi})"))
                };
                if hi - lo > MAX_UNROLL_COPIES {
                    self.fail(format!(
                        "unroll expands to at most {MAX_UNROLL_COPIES} copies, got {}",
                        hi - lo
                    ))
                }
                let stmts: Vec<Stmt> = (lo..hi)
                    .flat_map(|j| subst_stmts(body, var, &Expr::Lit(j as u128)))
                    .collect();
                for (i, s) in stmts.iter().enumerate() {
                    // Back-to-back dispatches chain: each arm of one enters the next.
                    if let (StmtKind::Match { targets, arms, .. }, Some(next)) = (&s.kind, stmts.get(i + 1))
                        && let StmtKind::Match { x: nx, arms: narms, .. } = &next.kind
                        && self.all_inline(arms)
                        && self.all_inline(narms)
                        && let Some(xo) = self.free_cell(nx, targets)
                    {
                        self.chain_next = Some(ChainNext { xo, n: narms.len() });
                    }
                    self.stmt(s);
                }
            }
        }
    }

    /// Before a loop helper's self-call, which passes each capture on by name: bind every capture back to the
    /// parameter it arrived in, and note in `rebound` each one the body had bound in the helper's own scope.
    ///
    /// [`free_vars_stmt`] takes an `if` for a runtime one, whose bindings stay in their arm, unless it is
    /// `const(...)` or two literals as written, so it captures a name that an `if` folding only at lowering (an
    /// `unroll` counter substituted, a name bound to an integer) binds for the rest of the body. Passed on, the new
    /// value would reach the next iteration and never the code after the loop. Such a name is the body's own:
    /// [`lower_func`] lowers the helper again with it unbound, which is how a body is lowered when
    /// [`free_vars_stmt`] sees the binding. A binding in a runtime arm has reverted by here, and an `@inline`
    /// callee's names are its own.
    fn settle_loop_captures(&mut self, args: &[Expr]) {
        let params = self.params;
        for (i, (p, arg)) in params.iter().zip(args).enumerate() {
            // The counter is passed on advanced, not by its name.
            if !matches!(arg, Expr::Var(name) if *name == p.name) {
                continue;
            }
            let arrived = param_binding(params, i);
            let kept = match (arrived, self.scope.bound(&p.name).map(|b| b.val)) {
                (Binding::Scalar(a), Some(Binding::Scalar(b))) => a == b,
                (Binding::Stack(a, n), Some(Binding::Stack(b, m))) => (a, n) == (b, m),
                _ => false,
            };
            if !kept {
                self.rebound.push(p.name.clone());
                self.scope.names.insert(
                    p.name.clone(),
                    Bound {
                        val: arrived,
                        int: None,
                    },
                );
            }
        }
    }

    /// `for i in mul_range(GEN**lo, GEN**hi)` → a single tail-recursive helper, with the
    /// exit test folded into the recursion's condition (no separate branch, no
    /// is-zero gadget):
    /// ```text
    /// loop(i):
    ///     <body>
    ///     j = i·g
    ///     if j != g^hi: loop(j)   // JUMP's nonzero test on (j − g^hi)
    ///     return
    /// caller: if lo != hi: loop(g^lo)   // resolved at compile time
    /// ```
    /// Free variables of the body that are bound in the enclosing scope are
    /// captured by value as extra helper parameters (e.g. a `HeapBuf` pointer
    /// threaded through the loop).
    fn lower_for(&mut self, var: &str, lo: u64, hi: &ForBound, body: &[Stmt]) {
        let id = self.loop_ctr;
        self.loop_ctr += 1;
        let loop_name = format!("__loop{id}_{}", self.fn_name);
        let mut shadowed = std::collections::HashSet::new();
        binds_anywhere(body, false, &mut shadowed);
        // Returns and counter rebinding can change the number of iterations.
        if !contains_return(body) && !shadowed.contains(var) {
            self.loop_bounds.insert(
                loop_name.clone(),
                (
                    lo,
                    match hi {
                        ForBound::Const(end) => Some(*end),
                        ForBound::Runtime(_) => None,
                    },
                ),
            );
        }
        if std::env::var("DBG_LOOPS").is_ok() {
            let bound = match hi {
                ForBound::Const(h) => format!("g^{lo}..g^{h}"),
                ForBound::Runtime(e) => format!("g^{lo}..{e:?}"),
            };
            self.dbg_loops.push(format!(
                "DBG_LOOPS {loop_name} in {} for {var} in {bound}",
                self.fn_name
            ));
        }
        // A runtime stop bound is evaluated once here and threaded through the
        // helper as an extra leading parameter (the exit test compares the
        // advanced counter against it each iteration).
        let bound_var = format!("{loop_name}__bound");
        let (exit, entry_bound): (Expr, Expr) = match hi {
            ForBound::Const(hi) => (Expr::GPow(*hi as u128), Expr::GPow(*hi as u128)),
            ForBound::Runtime(e) => (Expr::Var(bound_var.clone()), e.clone()),
        };

        // Determine captures: referenced − locally-bound − the counter, kept if
        // they exist in the enclosing scope (deterministic order).
        let mut referenced = Vec::new();
        let mut bound = std::collections::HashSet::new();
        bound.insert(var);
        for s in body {
            free_vars_stmt(s, false, &mut referenced, &mut bound);
        }
        // The same, leaving out the blocks literals say never run: a binding in
        // one hides nothing, so a name the body reads where it runs, and binds
        // only where it does not, is the enclosing one and is captured too.
        let mut live_refs = Vec::new();
        let mut live_bound = std::collections::HashSet::new();
        live_bound.insert(var);
        for s in body {
            free_vars_stmt(s, true, &mut live_refs, &mut live_bound);
        }
        let live_refs: std::collections::HashSet<&str> = live_refs.into_iter().collect();
        let reads_outer = |r: &str| live_refs.contains(r) && !live_bound.contains(r);
        // Everything the body binds ANYWHERE, branch-local or not. `bound` above
        // is scoped, which is what makes the capture set right; this flat one
        // only answers "does the body have an `r` of its own?", which is what the
        // StackBuf capture below needs: a body that merely SHADOWS an enclosing
        // `StackBuf` never touches it, so capturing it copies cells for nothing.
        // `own` is the same of the blocks that can run.
        let mut own = std::collections::HashSet::new();
        binds_anywhere(body, true, &mut own);
        let mut captures = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for r in &referenced {
            if bound.contains(r) && !reads_outer(r) {
                continue;
            }
            // A StackBuf is a run of cells: the helper takes it as a `StackBuf(n)`
            // parameter, which each iteration's self-call copies on, cell by cell.
            if let Some((_, len)) = self.scope.stack(r)
                && (!shadowed.contains(r) || (reads_outer(r) && !own.contains(r)))
            {
                if seen.insert(*r) {
                    captures.push(((*r).to_string(), Shape::StackBuf(len)));
                }
                continue;
            }
            // A compile-time field constant is capturable too: the body becomes
            // its own function, so the constant is not in scope there, and the
            // helper takes it as a parameter that the call site materializes
            // with one `SET`. Dropping it made `c = 5` followed by a loop that
            // reads `c` fail as "unbound variable", which named neither the
            // cause nor a fix.
            if matches!(
                self.scope.bound(r).map(|b| b.val),
                Some(Binding::Scalar(_) | Binding::Gaddr(_) | Binding::FConst(_))
            ) && seen.insert(*r)
            {
                captures.push(((*r).to_string(), Shape::Scalar));
            }
        }

        // The helper takes the counter, the runtime bound (if any), then the
        // captures. `cap_args` builds an argument list (a leading expression,
        // the bound, then the captures by name).
        let runtime = matches!(hi, ForBound::Runtime(_));
        let mut params = vec![(var.to_string(), Shape::Scalar)];
        if runtime {
            params.push((bound_var.clone(), Shape::Scalar));
        }
        params.extend(captures.iter().cloned());
        let cap_args = |first: Expr, bound: Expr| {
            let mut a = vec![first];
            if runtime {
                a.push(bound);
            }
            a.extend(captures.iter().map(|(c, _)| Expr::Var(c.clone())));
            a
        };

        // loop(i, [bound,] caps): run the body, advance to j = i·g, and
        // tail-recurse while j != stop. The exit test is the recursive call's
        // own condition (`JUMP`'s nonzero check on j − stop): no is-zero
        // gadget, no inverse hint, and no extra call beyond the one a loop
        // iteration already makes.
        let next_var = format!("{loop_name}__next");
        let next = Expr::Mul(Arc::new(Expr::Var(var.to_string())), Arc::new(Expr::Gen));
        let mut loop_body: Vec<Stmt> = body.to_vec();
        // The counter advance and the self-call belong to the `for` header.
        let at = |kind| Stmt::new(self.cur_line, kind);
        loop_body.push(at(StmtKind::Let(next_var.clone(), next)));
        loop_body.push(at(StmtKind::CallIfNe(
            Expr::Var(next_var.clone()),
            exit,
            loop_name.clone(),
            cap_args(Expr::Var(next_var), Expr::Var(bound_var)),
        )));
        loop_body.push(at(StmtKind::Return(vec![])));
        self.queue.push(Func {
            name: loop_name.clone(),
            params: params
                .into_iter()
                .map(|(name, shape)| Param {
                    name,
                    kind: ParamKind::Runtime(shape),
                })
                .collect(),
            return_shapes: vec![],
            body: loop_body,
            inline: false,
        });

        // Enter the loop iff it runs at least once: compile-time for constant
        // bounds (an empty range compiles to nothing), a conditional call on
        // `g^lo != stop` for runtime ones.
        match hi {
            ForBound::Const(hi) => {
                if lo != *hi {
                    self.call(
                        &loop_name,
                        &cap_args(Expr::GPow(lo as u128), Expr::GPow(*hi as u128)),
                        0,
                    );
                }
            }
            ForBound::Runtime(_) => {
                // The entry test and the first call's argument both read the bound,
                // so one with a call or an allocation in it is bound once first.
                let entry_bound = if calls_or_allocates(&entry_bound) {
                    let name = format!("{loop_name}__entry");
                    self.stmt(&Stmt::new(self.cur_line, StmtKind::Let(name.clone(), entry_bound)));
                    Expr::Var(name)
                } else {
                    entry_bound
                };
                let stmt = Stmt::new(
                    self.cur_line,
                    StmtKind::CallIfNe(
                        Expr::GPow(lo as u128),
                        entry_bound.clone(),
                        loop_name,
                        cap_args(Expr::GPow(lo as u128), entry_bound),
                    ),
                );
                self.stmt(&stmt);
            }
        }
    }
}

/// How deep [`FnLower::hashes_in_place`] follows `@inline` calls, far past any program's nesting: deeper is a cycle.
const MAX_INLINE_DEPTH: u32 = 64;

/// The names `e` calls, builtins included.
fn expr_calls<'e>(e: &'e Expr, out: &mut Vec<&'e str>) {
    match e {
        Expr::Call(f, args) => {
            out.push(f);
            args.iter().for_each(|a| expr_calls(a, out));
        }
        Expr::Add(a, b)
        | Expr::Mul(a, b)
        | Expr::Sub(a, b)
        | Expr::Div(a, b)
        | Expr::FieldDiv(a, b)
        | Expr::Mod(a, b)
        | Expr::Index(a, b)
        | Expr::Pow(a, b) => [a, b].into_iter().for_each(|x| expr_calls(x, out)),
        Expr::Slice(a, lo, hi) | Expr::ListComp(a, _, lo, hi) => {
            [a, lo, hi].into_iter().for_each(|x| expr_calls(x, out))
        }
        Expr::GenPow(x) | Expr::HeapBufDyn(x) => expr_calls(x, out),
        Expr::ListLit(xs) => xs.iter().for_each(|x| expr_calls(x, out)),
        Expr::Lit(_)
        | Expr::Gen
        | Expr::GPow(_)
        | Expr::Var(_)
        | Expr::Str(_)
        | Expr::HeapBuf(_)
        | Expr::StackBuf(_) => {}
    }
}

/// The names `body` calls in its own frame, builtins included: a `mul_range` body's are its helper's.
fn stmt_calls<'e>(body: &'e [Stmt], out: &mut Vec<&'e str>) {
    for stmt in body {
        let exprs: Vec<&Expr> = match &stmt.kind {
            StmtKind::Let(_, e) | StmtKind::HintWitness { dest: e, .. } | StmtKind::Print { value: e, .. } => vec![e],
            StmtKind::Call(f, args) | StmtKind::LetTuple(_, f, args) => {
                out.push(f);
                args.iter().collect()
            }
            StmtKind::AssertEq(a, b) | StmtKind::AssertNe(a, b) => vec![a, b],
            StmtKind::AssertLt(e, LtBound::Runtime(b)) => vec![e, b],
            StmtKind::AssertLt(e, LtBound::Const(_)) => vec![e],
            StmtKind::If {
                lhs, rhs, then, els, ..
            } => {
                stmt_calls(then, out);
                stmt_calls(els, out);
                vec![lhs, rhs]
            }
            StmtKind::Match { targets, x, arms } => targets.iter().chain([x]).chain(arms).collect(),
            StmtKind::Store(a, b, c) => vec![a, b, c],
            StmtKind::For {
                hi: ForBound::Runtime(e),
                ..
            } => vec![e],
            StmtKind::Unroll { lo, hi, body, .. } => {
                stmt_calls(body, out);
                vec![lo, hi]
            }
            StmtKind::Return(es) => es.iter().collect(),
            StmtKind::CallIfNe(a, b, _, args) => [a, b].into_iter().chain(args).collect(),
            StmtKind::For { .. } | StmtKind::LetHintWitness { .. } => Vec::new(),
        };
        exprs.into_iter().for_each(|e| expr_calls(e, out));
    }
}

fn contains_return(body: &[Stmt]) -> bool {
    body.iter().any(|stmt| match &stmt.kind {
        StmtKind::Return(_) => true,
        StmtKind::If { then, els, .. } => contains_return(then) || contains_return(els),
        StmtKind::For { body, .. } | StmtKind::Unroll { body, .. } => contains_return(body),
        _ => false,
    })
}

/// Whether evaluating `e` calls a function or allocates, so that evaluating it
/// twice is not the same as reading one evaluation twice.
fn calls_or_allocates(e: &Expr) -> bool {
    match e {
        Expr::Call(..)
        | Expr::HeapBuf(_)
        | Expr::HeapBufDyn(_)
        | Expr::StackBuf(_)
        | Expr::ListLit(_)
        | Expr::ListComp(..) => true,
        Expr::Add(a, b)
        | Expr::Mul(a, b)
        | Expr::Sub(a, b)
        | Expr::Div(a, b)
        | Expr::FieldDiv(a, b)
        | Expr::Mod(a, b)
        | Expr::Index(a, b)
        | Expr::Pow(a, b) => calls_or_allocates(a) || calls_or_allocates(b),
        Expr::Slice(a, lo, hi) => calls_or_allocates(a) || calls_or_allocates(lo) || calls_or_allocates(hi),
        Expr::GenPow(x) => calls_or_allocates(x),
        Expr::Lit(_) | Expr::Gen | Expr::GPow(_) | Expr::Var(_) | Expr::Str(_) => false,
    }
}

/// The literal `k` when `hi` is syntactically `lo + k` (either operand order):
/// the shape of a runtime slice, whose bounds cannot be evaluated at compile
/// time.
fn plus_k(lo: &Expr, hi: &Expr) -> Option<u128> {
    match hi {
        Expr::Add(a, b) => match (a.as_ref(), b.as_ref()) {
            (Expr::Lit(k), other) | (other, Expr::Lit(k)) if other == lo => Some(*k),
            _ => None,
        },
        _ => None,
    }
}

/// Lower one function to its instruction list and frame size.
/// Whether a `return` of this function occurs in `stmts`: nested `if` and `unroll` bodies included, a
/// `mul_range` body not, since it becomes a helper function whose `return` leaves the loop.
fn has_return(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match &s.kind {
        StmtKind::Return(_) => true,
        StmtKind::If { then, els, .. } => has_return(then) || has_return(els),
        StmtKind::Unroll { body, .. } => has_return(body),
        _ => false,
    })
}

/// What parameter `i` is bound to on entry: the cell the caller wrote, or for a `StackBuf(n)` the run of them,
/// exactly as a local `StackBuf(n)` binds one it allocated.
fn param_binding(params: &[Param], i: usize) -> Binding {
    let off = Abi::arg(params.iter().map(Param::shape), i);
    match params[i].shape() {
        Shape::StackBuf(n) => Binding::Stack(off, n),
        Shape::Scalar => Binding::Scalar(off),
    }
}

pub(crate) fn lower_func(
    f: &Func,
    queue: &mut Vec<Func>,
    defs: &HashMap<&str, &Func>,
    const_arrays: &HashMap<&str, &[F128]>,
    loop_bounds: &mut HashMap<String, (u64, Option<u64>)>,
    tables: &mut JumpTables,
) -> Lowered {
    // The captures of a loop helper that are its body's own names ([`FnLower::settle_loop_captures`]): each pass
    // that finds one lowers the helper again with it unbound, its cell still passed along and never read.
    let mut own: Vec<String> = Vec::new();
    loop {
        let (queued, slots) = (queue.len(), tables.slots.len());
        let mut names: HashMap<String, Bound> = HashMap::new();
        for (i, p) in f.params.iter().enumerate() {
            assert!(
                !const_arrays.contains_key(p.name.as_str()),
                "`{}`: parameter `{}` collides with a top-level constant array, whose name is \
                 reserved (zkDSL.md §Global constants)",
                f.name,
                p.name
            );
            if !own.contains(&p.name) {
                let val = param_binding(&f.params, i);
                names.insert(p.name.clone(), Bound { val, int: None });
            }
        }
        // Reserve [0,1] retpc/retfp, params, then the flattened return area, then
        // locals. A StackBuf(n) return occupies n consecutive physical slots.
        let n_ret_cells = Abi::fit(Abi::width(f.return_shapes.iter().copied()));
        let arg_cells = Abi::arg_cells(f.param_shapes());
        let abi_end = Abi::end(arg_cells, n_ret_cells);
        // Loop callers write the callee's own fp just past its arguments. That
        // equality is tied to the JUMP target, so the loop can use it directly.
        let loop_frame = loop_bounds.contains_key(&f.name);
        let mut lowerer = FnLower {
            scope: Scope {
                self_fp_off: loop_frame.then_some(abi_end),
                names,
                ..Default::default()
            },
            next: abi_end + u32::from(loop_frame),
            arg_cells,
            return_shapes: &f.return_shapes,
            is_main: f.name == "main",
            fn_name: &f.name,
            params: &f.params,
            tail_call: false,
            rebound: Vec::new(),
            dbg_loops: Vec::new(),
            addr_taken: false,
            code: Vec::new(),
            cur_line: 0,
            heap_sizes: HashMap::new(),

            pending: Vec::new(),
            reservations: HashMap::new(),
            let_name: None,
            path: Vec::new(),
            code_path: Vec::new(),
            branches: Vec::new(),
            stmt_start: (0, 0),
            returns: Vec::new(),
            next_frame_copies: Vec::new(),
            chain_next: None,
            chain_in: None,
            inline_calls: Vec::new(),
            loop_bounds: &mut *loop_bounds,
            queue: &mut *queue,
            loop_ctr: 0,
            defs,
            const_arrays,
            tables: &mut *tables,
        };
        if f.name == "main" {
            // `main` halts at its end, so a `return` anywhere else would read as an early exit that does not happen.
            for (i, s) in f.body.iter().enumerate() {
                let trailing = i + 1 == f.body.len() && matches!(s.kind, StmtKind::Return(_));
                assert!(
                    trailing || !has_return(std::slice::from_ref(s)),
                    "line {}: `return` in `main` is allowed only as its last statement",
                    s.line
                );
                // `main` has no caller, so its `return` evaluates nothing (`lower_return`): `return check(x)` dropped
                // the call, and the assertions in it, where Python makes it.
                assert!(
                    !matches!(&s.kind, StmtKind::Return(es) if !es.is_empty()),
                    "line {}: `return` in `main` takes no value: `main` has no caller, so the value would never \
                     be computed. Bind it first, or call it as a statement",
                    s.line
                );
            }
        }
        for (i, s) in f.body.iter().enumerate() {
            // Tail position: a conditional call whose only successor is a bare
            // `return`, in a function that returns nothing. The `mul_range` helper
            // ends exactly like this, so its self-call stops building an unwind
            // chain.
            lowerer.tail_call = !lowerer.is_main
                && f.return_shapes.is_empty()
                && matches!(s.kind, StmtKind::CallIfNe(..))
                && matches!(f.body.get(i + 1).map(|n| &n.kind), Some(StmtKind::Return(r)) if r.is_empty());
            lowerer.stmt(s);
        }
        if lowerer.is_main {
            lowerer.halt(); // main terminates in the final state (sentinel pc, main's frame), not by falling off
        } else if !matches!(f.body.last().map(|s| &s.kind), Some(StmtKind::Return(_))) {
            // A function must never fall off its end into whatever code the
            // layout placed next: append the implicit bare return.
            let last = f.body.last().map_or(0, |s| s.line);
            lowerer.stmt(&Stmt::new(last, StmtKind::Return(vec![])));
        }
        // A next-frame copy's target, now past this frame's end.
        for &i in &lowerer.next_frame_copies {
            if let LOp::Copy { dst, .. } = &mut lowerer.code[i].op {
                *dst = lowerer.next.checked_add(*dst).expect("frame offset overflow");
            }
        }
        let hoisted = lowerer.hoist_heap_bufs();
        if hoisted.is_ok() {
            lowerer.hoist_past_first_branch();
        }
        let (rebound, dbg_loops, code, frame_size) = (lowerer.rebound, lowerer.dbg_loops, lowerer.code, lowerer.next);
        let settled = own.len();
        for name in rebound {
            if !own.contains(&name) {
                own.push(name);
            }
        }
        if own.len() == settled {
            if let Err(e) = hoisted {
                panic!("{e}");
            }
            dbg_loops.iter().for_each(|line| eprintln!("{line}"));
            return Lowered {
                name: f.name.clone(),
                code,
                frame_size,
                keep: abi_end + u32::from(loop_frame),
                rets: Abi::ret(arg_cells, 0)..abi_end,
                fixed: lowerer.addr_taken,
            };
        }
        // The pass is abandoned, so everything it left for later goes with it: the helpers and specializations
        // it queued, their reserved frames and its jump tables (its loop numbers are its own).
        for left in queue.drain(queued..) {
            loop_bounds.remove(&left.name);
        }
        tables.slots.truncate(slots);
        tables.shared.retain(|_, first| *first < slots);
    }
}

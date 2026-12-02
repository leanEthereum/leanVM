module

public import X86.Auto.PoolFam
public import X86.Auto.Leaf
public import X86.Sym.Copy
public import X86.Cfg.Sim2HeapLib
public meta import Lean.Elab.Command
public meta import X86.Sym

/-!
# A `map_collect` wrapper, once for all

`map_collect(n, f)` (`crates/stable_prover/parallel/src/lib.rs`) compiles, for every element type and closure, to
the same shape: an overflow test (`es n` against Rust's `isize` bound: a trap leaf, unreachable below `nlim`), the
zero test (on `n`, or on the byte size `es n`), the buffer's allocation (`malloc(es n)` or `__rust_alloc(es n, aln)`,
a null-check trap), the closure (`cb` bytes copied from the caller's RDX to the frame, or the word RDX itself, `cp`)
with the buffer's pointer after it (`cb = 0`: the pointer alone), `dispatch(n, call, &data)`, the header written.
`MCW` is one wrapper's code: its frame, its allocator, the dangling pointer `al`, and the templates `auto_cuts`
infers (back from the allocator `cA`, back from `dispatch` `cD`, the `n = 0` path `cZ`); `MCW.ok` decides every leaf
of the four walks by its kind of stop (`walkAll`), so an instance is its skeleton, `decide +kernel` of
`W.ok es cb task` (the family's element size, closure bytes and task: code facts only), and its `SlotsFam`
(`PoolFam.lean`).

`MCW.spec` proves `Spec (Host.addrOf k) Pw (MCPostL …)` from `MCPre`, the family's obligations `Q.Ok`, the
allocator's contract and `dispatch`'s (`DispSpecX D X`, `X` given at the call: `MCW.specI` on one thread, from `Amb`).
-/

namespace X86.Auto

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.DispatchKit X86.Pilot.MallocKit
open X86.End (dispatchLabel stackWin)

open Lean Elab Command in
/-- Adds `name : List (SBool × Bool)`, the conditions of the one stuck leaf of the walk `v` (an untrusted oracle: the
wrapper's decision `MCW.ok` checks the leaf's conditions are these). -/
public meta def addTrapConds (name : Name) (v : Option (List Leaf)) : CommandElabM Unit := do
  let declName := (← getCurrNamespace) ++ name
  let some lv := v | throwError "trap_conds {declName}: the walk fails"
  let conds := match lv.filter (fun lf => match lf.stop with | .stuck _ => true | _ => false) with
    | [lf] => lf.conds
    | _ => []
  liftCoreM <| withExporting <| addAndCompile (.defnDecl {
    name := declName, levelParams := [], type := toTypeExpr (List (SBool × Bool)), value := toExpr conds,
    hints := .abbrev, safety := .safe })

/-- `trap_conds name := t`, `t` a walk: the conditions of its one stuck leaf as the definition `name`. -/
syntax (name := trapConds) "trap_conds " ident " := " term : command

macro_rules
  | `(trap_conds $n := $t) =>
    `(#eval show Lean.Elab.Command.CommandElabM Unit from X86.Auto.addTrapConds $(Lean.quote n.getId) ($t))

@[expose] public section

/-! ## The overflow test's trap

A wrapper's size check (`Layout::array`) is a conditional jump to `ud2`: a stuck leaf of the entry's walk, whose
conditions `ov_tac` refutes from a bound on `n` (the conditions' shifts, products and comparisons of `n` become linear
arithmetic over `n.toNat`). -/

theorem ov_low8_merge (x y : BitVec 64) : low .W8 (x.replaceLow (low .W8 y)) = low .W8 y := Gf2.low8_replaceLow _ _

/-- `h : (cond).eval env = b` and a bound on `env.vars 4` (`n`) make a contradiction: the evaluation unfolded to
bit-vector facts about `n`, the `if`s split, `bv_omega`. -/
macro "ov_tac" env:ident h:ident : tactic => `(tactic| (
  simp only [SBool.eval, Sym.eval, ap_add, ap_mul, cmp_eq, cmp_ult] at $h:ident
  try simp only [BinOp.apply, CmpOp.apply, low_W64, ext_W64, ov_low8_merge, shiftCount, shiftMask, Width.bits]
    at $h:ident
  try simp only [low, ext, Width.bits, BitVec.msb_eq_decide] at $h:ident
  generalize (Env.vars $env 4) = n at *
  try simp at $h:ident
  all_goals (try split at $h:ident)
  all_goals (try split at $h:ident)
  all_goals (try simp_all)
  all_goals bv_omega))

/-! ## Walks decided leaf by leaf -/

/-- A call leaf returns where the cut's walks return. -/
def callRetOk (A : Cut2H) : Stop → Bool
  | .call _ i => i == A.ret
  | _ => true

/-- **Every leaf of the walk from `A` passes `f`** (and returns where `A`'s calls do). -/
def walkAll (code : List Directive) (jumps : List (Nat × Nat)) (stops : List Nat) (A : Cut2H) (f : Leaf → Bool) :
    Bool :=
  match run code jumps stops A.i A.toCut2.S with
  | some lv => lv.all fun lf => callRetOk A lf.stop && f lf
  | none => false

/-- A condition among a leaf's. -/
theorem condsOk_mem [Labels] {env : Env} {cs : List (SBool × Bool)} (h : CondsOk env cs) {c : SBool} {b : Bool}
    (hm : cs.contains (c, b) = true) : c.eval env = b :=
  mem_of_allOf h (List.contains_iff_mem.mp hm)

section
variable [XHostV] {k : Nat} {m0 : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

theorem callRetOk_ok {s : Stop} (h : callRetOk A s = true) : s.RetOk (A.envAt k g st.data) k := by
  cases s with
  | call l i =>
    simp only [callRetOk, beq_iff_eq] at h
    subst h
    rfl
  | _ => trivial

/-- **A walk whose leaves pass a decided check**, each passing leaf continued (the FS base kept). -/
theorem At2H.walkAll (hx : ExtFs) {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}
    (hp : Placed code k) (hA : At2H k m0 fsz O A P g st) {f : Leaf → Bool} (hw : walkAll code jt cuts A f = true)
    {R : MachineState → Prop}
    (cont : ∀ lf, f lf = true → ∀ st', lf.Holds (A.envAt k g st.data) k st' →
      st'.data.regs.fsBase = st.data.regs.fsBase → Eventually (stepX) R st') : Eventually (stepX) R st := by
  unfold X86.Auto.walkAll at hw
  split at hw
  · rename_i lv hr
    have hall := List.all_eq_true.mp hw
    exact At2H.walkFs hx hp hA hr (allOf_of_forall fun lf hl => callRetOk_ok (Bool.and_eq_true _ _ ▸ hall lf hl).1)
      (allOf_of_forall fun lf hl => cont lf (Bool.and_eq_true _ _ ▸ hall lf hl).2)
  · cases hw

end

/-! ## The wrapper's code -/

/-- **A `map_collect` wrapper's code**: the function, its stops, its frame `fsz`, the entry's call return `ret0`,
its allocator (`__rust_alloc(size, 8)` when `rust`, else `malloc`), the dangling pointer `al` (`n = 0`), the inferred
templates back from the allocator, back from `dispatch`, at the `n = 0` path. -/
structure MCW where
  code : List Directive
  jumps : List (Nat × Nat)
  stops : List Nat
  fsz : Nat
  ret0 : Nat
  alloc : Label
  rust : Bool
  al : Nat
  cA : Cut2H
  cD : Cut2H
  cZ : Cut2H
  /-- The code tests `n = 0` (else `n > 0` is the caller's, `MCPre.npos`, and `cZ` is unused). -/
  zt : Bool := true
  /-- The closure is the word RDX itself (`cb = 8`), not `cb` bytes copied from its target. -/
  cp : Bool := false
  /-- The zero test is on the byte size `es n`, not on `n`. -/
  zs : Bool := false
  /-- `__rust_alloc`'s alignment argument (`posix_memalign`'s when `pm`). -/
  aln : Nat := 8
  /-- The allocator is `posix_memalign(&cell, aln, size)`: the block's pointer is written to the frame's word at `pmo`
  (a result in memory, ghost 19), EAX (ghost 20) must be zero, else the code traps. -/
  pm : Bool := false
  /-- The frame offset of `posix_memalign`'s cell (the lowest frame word above the return address's slot). -/
  pmo : Nat := 8
  /-- The overflow test's bound: the code traps unless `es n < nb`. -/
  nb : Nat := 2 ^ 64
  /-- `nb ≤ es nlim` (when `trap` is set): `es n < nb` gives `n < nlim`. -/
  nlim : Nat := 0
  /-- The overflow test's trap leaf's conditions (none: no overflow test). -/
  trap : List (SBool × Bool) := []
  /-- The trap leaf is unreachable below `nlim`. -/
  trapRef : ∀ [Labels] (env : Env), (env.vars 4).toNat < nlim → ¬ CondsOk env trap := by
    intro _ env h; exact absurd h (by omega)

namespace MCW

/-- `__rust_alloc`'s label. -/
def rustAllocL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- The entry's regions after the frame: the header, the caller's closure. -/
def rest (cb : Nat) (cp : Bool := false) : List (Nat × Nat) :=
  (5, 24) :: (if cb = 0 ∨ cp = true then [] else [(3, cb)])
/-- The entry. -/
def cE (W : MCW) (cb : Nat) : Cut2H := { toCut2 := Cut2.entry W.fsz (rest cb W.cp) [] [] W.ret0 }
/-- The buffer given back to the outer bytes (`.heapDrop`). -/
def cB (W : MCW) : Cut2H := { W.cA with heap := [], hregs := [] }
/-- `n` (18), the entry's RSI. -/
def named : List (Nat × Sym) := [(18, .var 4)]
/-- The buffer (19), `es n` bytes. -/
def blk (es : Nat) : Sym × Sym := (.var 19, .bin .mul .W64 (.var 18) (.lit es))
/-- `t = 0` as the binary tests it. -/
def zC (t : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 t t) (.lit 0)
/-- A register's term, modulo affine forms. -/
def linReg (S : SState) (r : Reg64) (t : Sym) : Bool := match S.reg r with
  | some u => linEq u t
  | none => false

/-- The code calls `malloc` (neither `__rust_alloc` nor `posix_memalign`). -/
def mallocUsed (W : MCW) : Bool := !W.rust && !W.pm

/-- The allocation's results as ghosts: RAX the block (19), or EAX (20) and the block in the frame's cell (`pm`). -/
def res (W : MCW) : List (Reg64 × Nat) := [(.rax, if W.pm then 20 else 19)]
/-- The allocation's results in memory: `posix_memalign`'s cell. -/
def resM (W : MCW) : List (Nat × Nat × Nat) := if W.pm then [(0, W.pmo, 19)] else []
/-- The ranges the allocator writes besides the block: `posix_memalign`'s cell. -/
def clim (W : MCW) : List (Nat × Nat × Nat) := if W.pm then [(0, W.pmo, W.pmo + 8)] else []
/-- `testl %eax, %eax; jne` after the call: EAX (ghost 20) nonzero. -/
def eaxC : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.var 20) (.var 20)) (.lit 0))

variable (W : MCW) (es cb : Nat) (task : Label)

/-- The allocator's arguments at the call: `__rust_alloc(size, aln)` (the alignment when `rust`), `malloc(size)`, or
`posix_memalign(&cell, aln, size)`. -/
def argsOk (S : SState) : Bool :=
  if W.pm then S.reg .rdi == some (.ptr 0 W.pmo) && linReg S .rdx (.bin .mul .W64 (.var 4) (.lit es)) &&
    linReg S .rsi (.lit W.aln)
  else linReg S .rdi (.bin .mul .W64 (.var 4) (.lit es)) && (!W.rust || linReg S .rsi (.lit W.aln))

/-- The zero test among a leaf's conditions with the value `b`: `n = 0`, or on the byte size `es n` (`zs`). -/
def zcOk (es : Nat) (b : Bool) (cs : List (SBool × Bool)) : Bool :=
  if W.zs then cs.any fun c => c.2 == b && match c.1 with
    | .cmp .eq .W64 (.bin .and .W64 t t') (.lit 0) => t == t' && linEq t (.bin .mul .W64 (.var 4) (.lit es))
    | _ => false
  else cs.contains (zC (.var 4), b)

/-- **The entry's leaves**: to `cZ` (`n = 0`), or the allocator (`n > 0`, its size `es n`, `cA`'s result the
buffer), or the overflow test's trap. -/
def eLeaf (lf : Leaf) : Bool := (limOf lf.S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt (W.cE cb).toCut q.1)) &&
  match lf.stop with
  | .at i => W.zt && i == W.cZ.i && nextOkH named (W.cE cb) W.cZ lf.S && W.zcOk es true lf.conds &&
      W.cZ.hregs.isEmpty && linEq (sv (infer (solveσ named (W.cE cb).toCut W.cZ.toCut lf.S) []
        (W.cE cb).toCut W.cZ.toCut (relinE (solveσ named (W.cE cb).toCut W.cZ.toCut lf.S) (W.cE cb).toCut
          W.cZ.toCut lf.S)) 18) (.var 4)
  | .call l i => l == W.alloc && i == W.cA.i && (!W.zt || W.zcOk es false lf.conds) &&
      callOk2H named W.res W.resM (W.cE cb) W.cA (relinE named (W.cE cb).toCut W.cA.toCut lf.S) (limOf lf.S)
        W.clim &&
      frameCall (W.cE cb).toCut (relinE named (W.cE cb).toCut W.cA.toCut lf.S) W.fsz &&
      W.argsOk es (relinE named (W.cE cb).toCut W.cA.toCut lf.S) && aliasVarOk W.cA &&
      linEq (sv (infer named (exOf W.res W.resM) (W.cE cb).toCut W.cA.toCut
        (relinE named (W.cE cb).toCut W.cA.toCut lf.S)) 18) (.var 4)
  | .stuck _ => !W.trap.isEmpty && lf.conds == W.trap
  | _ => false

/-- The closure written to the data: `cb` bytes copied from the caller's RDX's target, or the word RDX (`cp`). -/
def cloOk (cp : Bool) (cb : Nat) (mem : List Write) : Bool :=
  cb == 0 || (bif cp then linEq (loadSym mem 0 8 8) (.var 3) else copyOk mem 0 8 2 0 cb)

/-- **A leaf calling `dispatch`** from `A` (`cB` or `cZ`), back at `cD`: its arguments, the buffer's word `Gt` at
the data's end, the header's capacity `capt` and pointer `Gt`, the closure copied; or a trap after a null buffer
(`je` to it, or `jne` over it). -/
def dLeaf (A : Cut2H) (σ0 : List (Nat × Sym)) (Gt capt : Sym) (trap : Bool) (lf : Leaf) : Bool := match lf.stop with
  | .call l i => l == dispatchLabel && i == W.cD.i && callOkO σ0 W.fsz [] [] A W.cD lf.S [] &&
      (A.dirty ++ limOf lf.S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) &&
      lf.S.reg .rsi == some (.un .trunc .W32 (.label task)) && lf.S.reg .rdx == some (.ptr 0 8) &&
      lf.S.regions[0]? == some (W.fsz + 8) && lf.S.regions[1]? == some 24 && linReg lf.S .rdi (.var 18) &&
      linEq (loadSym lf.S.mem 0 (8 + cb) 8) Gt && linEq (loadSym lf.S.mem 1 0 8) capt &&
      linEq (loadSym lf.S.mem 1 8 8) Gt && cloOk W.cp cb lf.S.mem &&
      linEq (sv (infer σ0 (exOf [] []) A.toCut W.cD.toCut (relinE σ0 A.toCut W.cD.toCut lf.S)) 18) (.var 18)
  | .stuck _ => trap && (lf.conds.contains (zC (.var 19), true) || lf.conds.contains (.not (zC (.var 19)), false) ||
      (W.pm && lf.conds.contains (eaxC, true)))
  | _ => false

/-- **The return's leaves**: the header's capacity and pointer kept, its length `n`. -/
def rLeaf (lf : Leaf) : Bool := match lf.stop with
  | .ret a => retOkW W.fsz W.cD lf.S a [1] &&
      (limOf lf.S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt W.cD.toCut q.1)) &&
      lf.S.regions[1]? == some 24 && loadSym lf.S.mem 1 0 8 == .load 1 0 8 && loadSym lf.S.mem 1 8 8 == .load 1 8 8 &&
      linEq (loadSym lf.S.mem 1 16 8) (.var 18)
  | _ => false

/-- **The wrapper's code facts**, decided: the templates' regions and heap ranges, every leaf of the four walks. -/
def ok : Bool :=
  W.cA.rs == (17, W.fsz + 8) :: rest cb W.cp && W.cA.hregs.isEmpty && W.cA.heap == [blk es] &&
    W.cA.rs.all (fun q => decide (0 < q.2)) &&
    W.cD.rs == (17, W.fsz + 8) :: rest cb W.cp && W.cD.heap.isEmpty && W.cD.hregs.isEmpty &&
    (!W.zt || W.cZ.rs == (17, W.fsz + 8) :: rest cb W.cp && W.cZ.heap.isEmpty) &&
    decide (cb + 16 ≤ W.fsz + 8) && decide (W.fsz % 16 = 0) && decide (0 < es) &&
    (W.pm || W.rust || W.alloc == "malloc") && (!W.pm || !W.rust && W.alloc == "posix_memalign") &&
    (!W.pm || decide (8 ≤ W.pmo ∧ W.pmo + 8 ≤ W.fsz + 8)) &&
    decide (W.nb ≤ 2 ^ 64) && (W.trap.isEmpty || decide (W.nb ≤ es * W.nlim)) &&
    decide (W.aln = 2 ^ W.aln.log2) && decide (W.aln < 2 ^ 64) && (!W.cp || decide (cb = 8)) &&
    walkAll W.code W.jumps W.stops (W.cE cb) (eLeaf W es cb) &&
    walkAll W.code W.jumps W.stops W.cB (dLeaf W cb task W.cB [] (.var 19) (.var 18) true) &&
    (!W.zt || walkAll W.code W.jumps W.stops W.cZ
      (dLeaf W cb task W.cZ [(19, .lit W.al)] (.lit W.al) (.lit 0) false)) &&
    walkAll W.code W.jumps W.stops W.cD (rLeaf W)

end MCW


/-! ## The decided facts, named -/

/-- `MCW.ok`'s conjuncts. -/
structure MCW.Facts (W : MCW) (Q : SlotsFam) : Prop where
  rsA : W.cA.rs = (17, W.fsz + 8) :: MCW.rest Q.cb W.cp
  hrA : W.cA.hregs = []
  hpA : W.cA.heap = [MCW.blk Q.es]
  posA : W.cA.rs.all (fun q => decide (0 < q.2)) = true
  rsD : W.cD.rs = (17, W.fsz + 8) :: MCW.rest Q.cb W.cp
  hpD : W.cD.heap = []
  hrD : W.cD.hregs = []
  rsZ : W.zt = true → W.cZ.rs = (17, W.fsz + 8) :: MCW.rest Q.cb W.cp ∧ W.cZ.heap = []
  cbf : Q.cb + 16 ≤ W.fsz + 8
  f16 : W.fsz % 16 = 0
  esPos : 0 < Q.es
  mal : W.pm = true ∨ W.rust = true ∨ W.alloc = "malloc"
  pmR : W.pm = true → W.rust = false ∧ W.alloc = "posix_memalign"
  pmo : W.pm = true → 8 ≤ W.pmo ∧ W.pmo + 8 ≤ W.fsz + 8
  nbLe : W.nb ≤ 2 ^ 64
  nlimOk : W.trap = [] ∨ W.nb ≤ Q.es * W.nlim
  alnP : W.aln = 2 ^ W.aln.log2
  alnL : W.aln < 2 ^ 64
  cb8 : W.cp = true → Q.cb = 8
  cpq : W.cp = Q.cp
  wE : walkAll W.code W.jumps W.stops (W.cE Q.cb) (MCW.eLeaf W Q.es Q.cb) = true
  wB : walkAll W.code W.jumps W.stops W.cB (MCW.dLeaf W Q.cb Q.task W.cB [] (.var 19) (.var 18) true) = true
  wZ : W.zt = true → walkAll W.code W.jumps W.stops W.cZ
    (MCW.dLeaf W Q.cb Q.task W.cZ [(19, .lit W.al)] (.lit W.al) (.lit 0) false) = true
  wD : walkAll W.code W.jumps W.stops W.cD (MCW.rLeaf W) = true

theorem MCW.facts {W : MCW} {Q : SlotsFam} (h : W.ok Q.es Q.cb Q.task = true) (hcp : W.cp = Q.cp := by rfl) :
    W.Facts Q := by
  simp only [MCW.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff, Bool.or_eq_true,
    Bool.not_eq_true', and_assoc, or_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h10, h11, h9, h12, hpr, hpo, hnb, hnl, hap, hal, hc8, h13, h14, h15, h16⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, fun hz => h8.resolve_left (by rw [hz]; decide), h10, h11, h9,
    h12, fun h => hpr.resolve_left (by rw [h]; decide), fun h => hpo.resolve_left (by rw [h]; decide), hnb, hnl,
    hap, hal, fun hc => hc8.resolve_left (by rw [hc]; decide), hcp, h13, h14,
    fun hz => h15.resolve_left (by rw [hz]; decide), h16⟩

/-! ## Evaluation helpers -/

theorem MCW.zC_eval [Labels] (env : Env) (t : Sym) : (MCW.zC t).eval env = (t.eval env == 0#64) := by
  simp only [MCW.zC, SBool.eval, Sym.eval, BinOp.apply, CmpOp.apply, low_W64, ext_W64, BitVec.and_self]

theorem MCW.eaxC_eval [Labels] (env : Env) : MCW.eaxC.eval env = decide ((env.vars 20).toNat % 2 ^ 32 ≠ 0) := by
  simp only [MCW.eaxC, SBool.eval, ev_bin, ev_var, ev_lit]
  rw [cmp_eq32_and, cmp_eq32_ofNat]
  by_cases h : (env.vars 20).toNat % 2 ^ 32 = 0 <;> simp [h]

theorem MCW.linReg_eval [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {r : Reg64}
    {t : Sym} (h : MCW.linReg S r t = true) : reg d r = t.eval env := by
  unfold MCW.linReg at h
  cases hu : S.reg r with
  | none => rw [hu] at h; cases h
  | some u =>
    rw [hu] at h
    rw [reg, hm.regs r u hu]
    exact linEq_eval _ h

section
variable [XHostV] {k : Nat} {m : MachineData} {fsz : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

theorem At2H.ev_rsi (hA : At2H k m fsz O A P g st) : (Sym.var 4).eval (A.envAt k g st.data) = reg m .rsi := by
  rw [ev_var, vars_envAt, Fixed.rsi hA.fixed]

/-- A zero test of `n` (`.var 4` at the entry) among a leaf's conditions. -/
theorem At2H.nIn_of (hA : At2H k m fsz O A P g st) {cs : List (SBool × Bool)}
    (hc : CondsOk (A.envAt k g st.data) cs) {b : Bool} (hz : cs.contains (MCW.zC (.var 4), b) = true) :
    (nIn m = 0 ↔ b = true) := by
  have h := condsOk_mem hc hz
  rw [MCW.zC_eval, At2H.ev_rsi hA] at h
  unfold nIn
  constructor
  · intro h0
    rw [← h]
    simp only [beq_iff_eq]
    exact BitVec.eq_of_toNat_eq (by rw [h0]; rfl)
  · intro hb
    rw [hb, beq_iff_eq] at h
    rw [h]
    rfl

/-- **The zero test, on `n` or on the byte size**: `n = 0` as the conditions say, given `es n < 2^64`, `es > 0`. -/
theorem At2H.nIn_ofZ {W : MCW} {es : Nat} (hes : 0 < es) (hlt : es * nIn m < 2 ^ 64) (hA : At2H k m fsz O A P g st)
    {cs : List (SBool × Bool)} (hc : CondsOk (A.envAt k g st.data) cs) {b : Bool} (hz : W.zcOk es b cs = true) :
    (nIn m = 0 ↔ b = true) := by
  unfold MCW.zcOk at hz
  split at hz
  · obtain ⟨⟨c1, c2⟩, hcm, hh⟩ := List.any_eq_true.mp hz
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨rfl, hh⟩ := hh
    split at hh
    · rename_i t t'
      simp only [Bool.and_eq_true, beq_iff_eq] at hh
      obtain ⟨rfl, hl⟩ := hh
      have h := hc.of_mem hcm
      change (MCW.zC t).eval _ = _ at h
      rw [MCW.zC_eval, linEq_eval _ hl, ev_bin, ev_var, vars_envAt, Fixed.rsi hA.fixed, ev_lit, ap_mul] at h
      subst h
      rw [beq_iff_eq]
      constructor
      · intro h0
        have hr : m.regs.get64 Reg64.rsi = 0 := BitVec.eq_of_toNat_eq (by simpa [nIn, reg] using h0)
        rw [hr]
        simp
      · intro h0
        have h1 : (reg m .rsi).toNat * (es % 2 ^ 64) % 2 ^ 64 = 0 := by
          have := congrArg BitVec.toNat h0
          rw [BitVec.toNat_mul, BitVec.toNat_ofNat] at this
          exact this
        refine Classical.byContradiction fun hn => ?_
        have hn' : 0 < nIn m := Nat.pos_of_ne_zero hn
        have hes' : es < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn') hlt
        rw [Nat.mod_eq_of_lt hes'] at h1
        rw [Nat.mul_comm] at hlt
        have h2 : (reg m .rsi).toNat * es < 2 ^ 64 := hlt
        rw [Nat.mod_eq_of_lt h2] at h1
        have h3 : (reg m .rsi).toNat * es = 0 := by simpa using h1
        have h4 : 0 < (reg m .rsi).toNat := hn'
        exact absurd h3 (Nat.pos_iff_ne_zero.mp (Nat.mul_pos h4 hes))
    · cases hh
  · exact At2H.nIn_of hA hc hz

end

/-- **The registry after the allocation of `n` bytes at `p`** (none for `n = 0`): `p`'s entry `n` bytes, every other
entry as at `m`; every byte not data memory at `m` outside the block and the registry still not. -/
def RegB [AllocModel] (m : MachineData) (p : BitVec 64) (n : Nat) (d : DataMem) : Prop :=
  (0 < n → live d p = some n) ∧ (∀ q, (0 < n → q ≠ p) → live d q = live m.dmem q) ∧
    ∀ q, m.dmem.get? q = none → ¬ InRange p n q → ¬ InRange base size q → d.get? q = none

/-! ## The registry kept -/

section
variable [AllocModel] {fsz c : Nat} {m : MachineData}

/-- The registry's bytes outside a range apart from it. -/
theorem regOut {x : BitVec 64} {n : Nat} (hnw : NoWrap x n) (hg : Apart x n base size) {i : Nat} (hi : i < size) :
    ¬ InRange x n (base + BitVec.ofNat 64 i) :=
  fun h => not_in_apart hnw base_nw hg h (DispatchKit.inRange_self base_nw hi)

/-- **A leaf of a cut whose regions 0 and 1 are the frame and the header keeps the registry** (its writes inside
them, decided). -/
theorem leafReg [XHostV] {k : Nat} {O : List (BitVec 64 × Nat)} {A : Cut2H}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {S : SState}
    {d' : MachineData} (hW : MCWin fsz c m) (hA : At2H k m fsz O A P g st) (hr0 : A.rs[0]? = some (17, fsz + 8))
    (hr1 : A.rs[1]? = some (5, 24))
    (hlim : (limOf S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true)
    (hm : Match (A.envAt k g st.data) S d') : live d'.dmem = live st.data.dmem :=
  live_congr fun _ hi => hm.sameOutside_within hA.wf (writesWithin_limOf S) _ fun h =>
    (inLim_mc hA hW.win hr0 hr1 hlim h).elim (regOut hW.win.nw hW.win.g hi) (regOut hW.oNw hW.oG hi)

/-- **`dispatch` keeps the registry**: its outputs miss it, its window lies in the stack window. -/
theorem post_reg {d d' : MachineData} (hW : MCWin fsz c m) (hE : DispEntry fsz c m d) {D : Nat} {F : Family}
    (hK : D + F.S ≤ stack + c) (hof : ∀ p, F.out d 0 (nOf d) p → ¬ InRange base size p) (hq : Post D F d d') :
    live d'.dmem = live d.dmem := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hr : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hE.rsp, toNat_below (by omega)]
  have : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  refine live_congr fun i hi => hq.2.1 _ fun h => h.elim (fun h => hof _ h (DispatchKit.inRange_self base_nw hi))
    fun h => regOut hW.win.nw hW.win.g hi ?_
  have h' : InRange (rspOf d - BitVec.ofNat 64 (D + F.S)) (D + F.S) (base + BitVec.ofNat 64 i) := h
  rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h'
  exact (inRange_iff (by omega)).mpr (by omega)

/-- **A range below a wrapper's frame inside its stack window misses what was not data memory at the entry.** -/
theorem below_frame {d : MachineData} (hW : MCWin fsz c m) (hr : rspOf d = rspOf m - BitVec.ofNat 64 fsz) {K : Nat}
    (hK : K ≤ stack + c) {q : BitVec 64} (hq : m.dmem.get? q = none) :
    ¬ InRange (rspOf d - BitVec.ofNat 64 K) K q := by
  intro h
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  have hd : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hr, toNat_below (by omega)]
  rw [inRange_iff (by rw [toNat_below (by omega)]; omega), toNat_below (by omega)] at h
  have := hW.mapped (a := q) (.inl ((inRange_iff (by omega)).mpr (by omega)))
  rw [hq] at this
  cases this

end

/-! ## The contract -/

section
variable [XHostV] [AllocModel]

/-- **The wrapper's precondition**: its frame and header (`MCWin`, the window `D + S` for `dispatch` and the task),
the read-only ranges (`ROk`, the closure's source among them unless the closure is RDX itself), the buffer's size
below the wrapper's bound `W.nb` (`2^64`, or the overflow test's), the task's code below `2^32` (`movl $call, %esi`),
the window large enough for the allocator. -/
structure MCPre (W : MCW) (Q : SlotsFam) (D : Nat) (m : MachineData) : Prop where
  w : MCWin W.fsz (D + Q.S) m
  ro : ROk W.fsz (D + Q.S) m (Q.ro m)
  clo : 0 < Q.cb → Q.cp = false → (reg m .rdx, Q.cb) ∈ Q.ro m
  nes : Q.es * nIn m < W.nb
  lab : (Labels.label Q.task).toBitVec.toNat < 2 ^ 32
  c32 : 32 ≤ D + Q.S
  npos : W.zt = false → 0 < nIn m

theorem MCPre.nes64 {W : MCW} {Q : SlotsFam} {D : Nat} {m : MachineData} (hpre : MCPre W Q D m) (hF : W.Facts Q) :
    Q.es * nIn m < 2 ^ 64 := Nat.lt_of_lt_of_le hpre.nes hF.nbLe

/-- Back from the allocator: `n`, the buffer fresh at the entry (`posix_memalign`: EAX, ghost 20, zero). -/
def MCW.InvA (pm : Bool) (es : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = reg m .rsi ∧ 0 < nIn m ∧ g 19 ≠ 0 ∧ NoWrap (g 19) (es * nIn m) ∧ Mapped d.dmem (g 19) (es * nIn m) ∧
    Apart (g 19) (es * nIn m) base size ∧ (∀ i < es * nIn m, m.dmem.get? (g 19 + BitVec.ofNat 64 i) = none) ∧
    (pm = true → (g 20).toNat % 2 ^ 32 = 0) ∧ RegB m (g 19) (es * nIn m) d.dmem

/-- The `n = 0` path: the registry kept. -/
def MCW.InvZ (W : MCW) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  g 18 = reg m .rsi ∧ nIn m = 0 ∧ W.zt = true ∧ RegB m (BitVec.ofNat 64 W.al) 0 d.dmem

/-- Back from `dispatch`: `InvDQ` and the registry. -/
def InvDL (Q : SlotsFam) (al : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  InvDQ Q al m g d ∧ RegB m (ptrOf m d.dmem) (Q.es * nIn m) d.dmem

/-- **`map_collect`'s return**: `MCPost` and the registry (the buffer's entry, the others kept, no other byte made data
memory). -/
def MCPostL (es al fsz c : Nat) (R : MachineData → Nat → DataMem → BitVec 64 → Prop) (m m' : MachineData) :
    Prop :=
  MCPost es al fsz c R m m' ∧ RegB m (ptrOf m m'.dmem) (es * nIn m) m'.dmem

end


/-! ## The entry -/

section
variable [XHostV] [AllocModel] {fsz c : Nat} {m : MachineData}

/-- **The wrapper's entry with the caller's closure** (`cb` bytes at RDX) a region besides the frame and the
header. -/
theorem mcEntryC {k ret cb : Nat} (hW : MCWin fsz c m) (hcm : Mapped m.dmem (reg m .rdx) cb)
    (hcn : NoWrap (reg m .rdx) cb) (hco : Apart (reg m .rdx) cb (outOf m) 24)
    (hcw : Apart (reg m .rdx) cb (winBase m fsz c) (stack + c + fsz + 8)) (hcg : Apart (reg m .rdx) cb base size) :
    At2H k m fsz (allocO m fsz c ++ []) { toCut2 := Cut2.entry fsz [(5, 24), (3, cb)] [] [] ret }
      (fun _ _ => True) (entryG m fsz []) ⟨m, Host.addrOf k⟩ := by
  have hsp : stack + c + fsz ≤ (rspOf m).toNat := hW.win.sp
  have hnw : (winBase m fsz c).toNat + (stack + c + fsz + 8) ≤ 2 ^ 64 := hW.win.nw
  have hg : (winBase m fsz c).toNat + (stack + c + fsz + 8) ≤ base.toNat ∨
    base.toNat + size ≤ (winBase m fsz c).toNat := hW.win.g
  have ho : (outOf m).toNat + 24 ≤ (winBase m fsz c).toNat ∨
    (winBase m fsz c).toNat + (stack + c + fsz + 8) ≤ (outOf m).toNat := hW.oW
  have hoG : (outOf m).toNat + 24 ≤ base.toNat ∨ base.toNat + size ≤ (outOf m).toNat := hW.oG
  have hb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below hsp
  have hf : (rspOf m - BitVec.ofNat 64 fsz).toNat = (rspOf m).toNat - fsz := toNat_below (by omega)
  have hcn' : (reg m .rdx).toNat + cb ≤ 2 ^ 64 := hcn
  unfold Apart at hco hcw hcg
  rw [List.append_nil]
  refine entryO (Env.wf_of ⟨⟨fun i hi => ?_, (by unfold NoWrap; omega : NoWrap (rspOf m - BitVec.ofNat 64 fsz)
    (fsz + 8))⟩, ⟨hW.oMap, hW.oNw⟩, ⟨hcm, hcn⟩, trivial⟩ ?_) (fun r b n hb' o ho' => ?_) hW.win.onw
  · have hi' : i < fsz + 8 := hi
    show (m.dmem.get? (rspOf m - BitVec.ofNat 64 fsz + BitVec.ofNat 64 i)).isSome
    rw [addr_eq (b := winBase m fsz c) (j := stack + c + i) (by omega) (by omega)]
    exact hW.map _ (by omega)
  · show List.Pairwise (fun e e' => Apart e.1 e.2 e'.1 e'.2)
      [(rspOf m - BitVec.ofNat 64 fsz, fsz + 8), (outOf m, 24), (reg m .rdx, cb)]
    refine List.Pairwise.cons (fun e he => ?_) (List.Pairwise.cons (fun e he => ?_)
      (List.Pairwise.cons (fun _ h => nomatch h) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> (unfold Apart; dsimp only; omega)
    · rw [List.mem_singleton] at he
      subst he
      unfold Apart
      dsimp only
      omega
  · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho'
    have hb'' : [(rspOf m - BitVec.ofNat 64 fsz, fsz + 8), (outOf m, 24), (reg m .rdx, cb)][r]? = some (b, n) :=
      hb'
    unfold Apart
    rcases r with _ | _ | _ | r <;> simp at hb'' <;> obtain ⟨rfl, rfl⟩ := hb'' <;> rcases ho' with rfl | rfl <;>
      (try dsimp only) <;> omega

end

section
variable [XHostV] [AllocModel] {W : MCW} {Q : SlotsFam} {k D : Nat} {m : MachineData}

/-- **The entry's template holds at the entry.** -/
theorem MCW.entryAt (hpre : MCPre W Q D m) (hcp : W.cp = Q.cp) :
    At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ []) (W.cE Q.cb) (fun _ _ => True) (entryG m W.fsz [])
      ⟨m, Host.addrOf k⟩ := by
  by_cases h0 : Q.cb = 0 ∨ W.cp = true
  · have hr : MCW.rest Q.cb W.cp = [(5, 24)] := by simp [MCW.rest, h0]
    unfold MCW.cE
    rw [hr]
    exact mcEntry hpre.w
  · have hr : MCW.rest Q.cb W.cp = [(5, 24), (3, Q.cb)] := by simp [MCW.rest, h0]
    have hx := hpre.clo (Nat.pos_of_ne_zero fun h => h0 (.inl h)) (by
      rw [← hcp]; exact Bool.eq_false_iff.mpr fun h => h0 (.inr h))
    unfold MCW.cE
    rw [hr]
    exact mcEntryC hpre.w (hpre.ro.map _ hx) (hpre.ro.nw _ hx) (hpre.ro.out _ hx) (hpre.ro.win _ hx)
      (hpre.ro.reg _ hx)

omit [AllocModel] in
/-- **A result in memory after a call**: the word the callee wrote at region `rA`'s offset `off`. -/
theorem gCH_resM1 {σ0 : List (Nat × Sym)} {r : Reg64} {j' rA off j : Nat} {A B : Cut2H} {S : SState} {env : Env}
    {d2 : MachineData} (h : j' ≠ j) :
    gCH σ0 [(r, j')] [(rA, off, j)] A B S env d2 j = word d2.dmem (env.base rA + BitVec.ofNat 64 off) := by
  unfold gCH gC
  simp [h]

omit [XHostV] [AllocModel] in
/-- A word of the frame above the return address's slot lies in the wrapper's stack window. -/
theorem cell_win [AllocModel] {fsz c o : Nat} {m : MachineData} (hW : MCWin fsz c m) (ho : o + 8 ≤ fsz + 8)
    {a : BitVec 64}
    (ha : InRange (rspOf m - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) 8 a) :
    InRange (winBase m fsz c) (stack + c + fsz + 8) a := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hf : (rspOf m - BitVec.ofNat 64 fsz).toNat = (rspOf m).toNat - fsz := toNat_below (by omega)
  have hn : (rspOf m - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - fsz + o := by
    rw [toNat_add_ofNat _ _ (by omega), hf]
  have hb : (winBase m fsz c).toNat = (rspOf m).toNat - (stack + c + fsz) := toNat_below (by omega)
  have hnw' : NoWrap (rspOf m - BitVec.ofNat 64 fsz + BitVec.ofNat 64 o) 8 := by
    unfold NoWrap
    rw [hn]
    omega
  have := (inRange_iff hnw').mp ha
  rw [hn] at this
  exact (inRange_iff hW.win.nw).mpr (by omega)

/-- **The entry**: the allocator's call back at `cA` (`n > 0`), or the `n = 0` path at `cZ`; the registry tracked. -/
theorem MCW.entry (hp : Placed W.code k) (hx : ExtFs) (hF : W.Facts Q) (hpre : MCPre W Q D m)
    (hmal : W.mallocUsed = true → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hpmS : W.pm = true → Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess) :
    Eventually (stepX) (fun st =>
      (∃ g, At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ []) W.cA (MCW.InvA W.pm Q.es m) g st) ∨
      ∃ g, At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ []) W.cZ (MCW.InvZ W m) g st) ⟨m, Host.addrOf k⟩ := by
  have hE := MCW.entryAt (k := k) hpre hF.cpq
  have hr0 : (W.cE Q.cb).rs[0]? = some (17, W.fsz + 8) := rfl
  have hr1 : (W.cE Q.cb).rs[1]? = some (5, 24) := by
    unfold MCW.cE MCW.rest
    split <;> rfl
  refine At2H.walkAll hx hp hE hF.wE fun ⟨cs, S, s⟩ hf st1 hl _ => ?_
  cases s with
  | «at» i =>
    simp only [MCW.eLeaf, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, and_assoc] at hf
    obtain ⟨hlim, hzt, rfl, hnx, hz, hzr, h18⟩ := hf
    exact leafToH hE (σ0 := MCW.named) (B := W.cZ) (P' := MCW.InvZ W m) hnx (fun st' hm hc =>
      ⟨fun q hq => absurd (hzr ▸ hq) List.not_mem_nil,
        ⟨(g'_lin h18).trans (At2H.ev_rsi hE), (At2H.nIn_ofZ hF.esPos (hpre.nes64 hF) hE hc hz).mpr rfl, hzt,
          fun h => absurd h (Nat.lt_irrefl 0), fun q _ => by rw [leafReg hpre.w hE hr0 hr1 hlim hm],
          fun q h0 _ _ => by rw [leaf_fresh hpre.w hE hr0 hr1 hlim hm h0]; exact h0⟩,
        fun hB => .inr ⟨_, hB⟩⟩) st1 hl
  | call l i =>
    simp only [MCW.eLeaf, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', and_assoc] at hf
    obtain ⟨hlim, rfl, rfl, hz, hc2, hfc, hargs, hav, h18⟩ := hf
    have hn0 : 0 < nIn m := by
      cases hzt : W.zt
      · exact hpre.npos hzt
      · have := At2H.nIn_ofZ hF.esPos (hpre.nes64 hF) hE hl.2.1 (hz.resolve_left (by rw [hzt]; decide))
        simp only [Bool.false_eq_true, iff_false] at this
        omega
    have hm := relinE_match MCW.named (W.cE Q.cb).toCut W.cA.toCut hl.1
    have hk1 := hE.kept.trans (hl.1.kept hE.wf)
    have hnes := hpre.nes64 hF
    have hes : Q.es < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn0) hnes
    have hmul : (reg m .rsi * BitVec.ofNat 64 Q.es).toNat = Q.es * nIn m := by
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hes, Nat.mul_comm]
      exact Nat.mod_eq_of_lt hnes
    have hreg1 : live st1.data.dmem = live m.dmem := leafReg hpre.w hE hr0 hr1 hlim hl.1
    have hrsp := hE.rsp_call hm hfc
    -- what every allocator gives back, over any ghosts `g'` with the block and `n`
    have hB : ∀ (g' : Nat → BitVec 64) (st2 : MachineState) (p : BitVec 64), g' 19 = p → g' 18 = reg m .rsi →
        (W.pm = true → (g' 20).toNat % 2 ^ 32 = 0) → p ≠ 0 → Fresh st1.data.dmem st2.data.dmem p (Q.es * nIn m) →
        Adds st1.data.dmem st2.data.dmem p (Q.es * nIn m) →
        (∀ q, m.dmem.get? q = none → ¬ InRange p (Q.es * nIn m) q → ¬ InRange base size q →
          st2.data.dmem.get? q = st1.data.dmem.get? q) →
        heapOf (W.cA.heap.drop (W.cE Q.cb).heap.length) (W.cA.envAt k g' st2.data) =
          [(p, (reg m .rsi * BitVec.ofNat 64 Q.es).toNat)] ∧
        (∀ q ∈ W.cA.aliases, q.1.eval (W.cA.envAt k g' st2.data) =
          (W.cA.envAt k g' st2.data).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
        MCW.InvA W.pm Q.es m g' st2.data := by
      intro g' st2 p g19 g18 heax hax hfr had hfrm
      obtain ⟨hnw, hnone, hmap, hreg⟩ := hfr
      refine ⟨?_, aliases_var hav _ _ _, g18, hn0, ?_, ?_, ?_, ?_, fun i hi => ?_, heax, fun _ => ?_,
        fun q hq => ?_, fun q hq h1 h2 => ?_⟩
      · rw [hF.hpA]
        show heapOf [MCW.blk Q.es] _ = _
        simp only [heapOf, MCW.blk, List.map_cons, List.map_nil, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul, g18,
          g19]
      · rw [g19]; exact hax
      · rw [g19]; exact hnw
      · rw [g19]; exact hmap
      · rw [g19]; exact hreg
      · rw [g19]
        cases h : m.dmem.get? (p + BitVec.ofNat 64 i) with
        | none => rfl
        | some v =>
          have := hk1 _ (by rw [h]; rfl)
          rw [hnone i hi] at this
          cases this
      · rw [g19]; exact had.new
      · rw [g19] at hq
        rw [had.keep q (hq (Nat.mul_pos hF.esPos hn0)), hreg1]
      · rw [g19] at h1
        rw [hfrm q hq h1 h2, leaf_fresh hpre.w hE hr0 hr1 hlim hl.1 hq]
        exact hq
    by_cases hpm : W.pm = true
    · -- `posix_memalign(&cell, aln, size)`
      have hrR := (hF.pmR hpm).1
      have hal : W.alloc = "posix_memalign" := (hF.pmR hpm).2
      have hpo := hF.pmo hpm
      simp only [MCW.argsOk, hpm, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hargs
      obtain ⟨⟨hdi, hdx⟩, -⟩ := hargs
      simp only [MCW.res, MCW.resM, MCW.clim, hpm, ↓reduceIte] at hc2 h18
      have hmz : reg st1.data .rdx = reg m .rsi * BitVec.ofNat 64 Q.es := by
        rw [MCW.linReg_eval hm hdx, ev_bin, At2H.ev_rsi hE, ev_lit, ap_mul]
      have hsz : (reg st1.data .rdx).toNat = Q.es * nIn m := by rw [hmz]; exact hmul
      have hb0 : ((W.cE Q.cb).regions (entryG m W.fsz []))[0]? = some (entryG m W.fsz [] 17, W.fsz + 8) := by
        rw [Cut.regions_get, hr0]
        rfl
      have hrdi0 : reg st1.data .rdi = ((W.cE Q.cb).envAt k (entryG m W.fsz []) m).base 0 + BitVec.ofNat 64 W.pmo := by
        rw [reg, hm.regs .rdi _ hdi]
        show ((W.cE Q.cb).envAt k (entryG m W.fsz []) m).base 0 + BitVec.ofInt 64 W.pmo = _
        rw [BitVec.ofInt_natCast]
      have hrdi : reg st1.data .rdi = rspOf m - BitVec.ofNat 64 W.fsz + BitVec.ofNat 64 W.pmo := by
        rw [hrdi0, Env.base_eq (env := (W.cE Q.cb).envAt k (entryG m W.fsz []) m) hb0, Fixed.frame hE.fixed]
      have hE' := hE
      rw [List.append_nil] at hE'
      have hpc := hl.2.2
      rw [hal] at hpc
      refine (At2H.posixMemalign hE' hpre.w.win (by have := hpre.c32; omega) hm hpc (hpmS hpm) rfl
        (σ0 := MCW.named) (res := [(.rax, 20)]) (resM := [(0, W.pmo, 19)]) (lim := limOf S) (o := W.pmo) hpo hc2 hfc
        hdi fun st2 hq => ?_).mono fun _ h => .inl ⟨_, by rw [List.append_nil]; exact h⟩
      have g20 : gCH MCW.named [(.rax, 20)] [(0, W.pmo, 19)] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data 20 = reg st2.data .rax := gCH_res
      have g19 : gCH MCW.named [(.rax, 20)] [(0, W.pmo, 19)] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data 19 = word st2.data.dmem (reg st1.data .rdi) := by
        rw [gCH_resM1 (by decide), hrdi0]
      have g18 : gCH MCW.named [(.rax, 20)] [(0, W.pmo, 19)] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data 18 = reg m .rsi :=
        (gCH_lin (t := .var 4) (by decide) (by simp) h18).trans (At2H.ev_rsi hE)
      obtain ⟨⟨hz, -, -⟩, h0⟩ := hq
      obtain ⟨hne, hfr, -, had, hf⟩ := hz h0
      rw [hsz] at hfr had hf
      have hcell : ∀ q, m.dmem.get? q = none → ¬ InRange (reg st1.data .rdi) 8 q := fun q h0 h => by
        rw [hrdi] at h
        have := hpre.w.mapped (.inl (cell_win hpre.w hpo.2 h))
        rw [h0] at this
        cases this
      have hB' := hB _ st2 _ g19 g18 (fun _ => by rw [g20]; exact h0) hne hfr had fun q h0 h1 h2 =>
        hf q fun h => h.elim (fun h => h.elim (hcell q h0) h1) fun h => h.elim h2 fun h =>
          below_frame hpre.w hrsp (K := stack) (by omega) h0 h
      rw [hmz]
      exact hB'
    · have hpm' : W.pm = false := by simpa using hpm
      simp only [MCW.argsOk, hpm', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hargs
      obtain ⟨hdi, hsi⟩ := hargs
      simp only [MCW.res, MCW.resM, MCW.clim, hpm', Bool.false_eq_true, ↓reduceIte] at hc2 h18
      have hdiv : reg st1.data .rdi = reg m .rsi * BitVec.ofNat 64 Q.es := by
        rw [MCW.linReg_eval hm hdi, ev_bin, At2H.ev_rsi hE, ev_lit, ap_mul]
      have hsz : (reg st1.data .rdi).toNat = Q.es * nIn m := by rw [hdiv]; exact hmul
      have g19 : ∀ st2 : MachineState, gCH MCW.named [(.rax, 19)] [] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data 19 = reg st2.data .rax := fun _ => gCH_res
      have g18 : ∀ st2 : MachineState, gCH MCW.named [(.rax, 19)] [] (W.cE Q.cb) W.cA
          (relinE MCW.named (W.cE Q.cb).toCut W.cA.toCut S) ((W.cE Q.cb).envAt k (entryG m W.fsz []) m)
          st2.data 18 = reg m .rsi := fun _ =>
        (gCH_lin (t := .var 4) (by decide) (by decide) h18).trans (At2H.ev_rsi hE)
      cases hr : W.rust
      · have hal : W.alloc = "malloc" := (hF.mal.resolve_left hpm).resolve_left (by rw [hr]; decide)
        have hpc := hl.2.2
        rw [hal] at hpc
        refine (At2H.mallocH hE hpre.w.win (by have := hpre.c32; omega) (fun o ho => by cases ho) hm hpc
          (hmal (by simp [MCW.mallocUsed, hr, hpm'])) rfl (σ0 := MCW.named) (res := [(.rax, 19)]) (resM := [])
          (lim := limOf S) hc2 hfc fun st2 hq => ?_).mono fun _ h => .inl ⟨_, h⟩
        obtain ⟨hfr, -, had, hf⟩ := hq.1.2.1 hq.2
        rw [hsz] at hfr had hf
        have := hB _ st2 _ (g19 st2) (g18 st2) (fun h => absurd h hpm) hq.2 hfr had fun q h0 h1 h2 =>
          hf q fun h => h.elim h1 fun h => h.elim h2 fun h => below_frame hpre.w hrsp (K := stack) (by omega) h0 h
        rw [hdiv]
        exact this
      · have hsi' := hsi.resolve_left (by rw [hr]; decide)
        have hE' := hE
        rw [List.append_nil] at hE'
        have hal2 : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2 := by
          unfold RustAlloc.alignOf
          rw [MCW.linReg_eval hm hsi', ev_lit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hF.alnL]
          exact hF.alnP
        refine (At2H.rustAlloc hE' hpre.w.win hpre.c32 hm hl.2.2 (hra hr) rfl (σ0 := MCW.named)
          (res := [(.rax, 19)]) (resM := []) (lim := limOf S) hc2 hfc hal2 fun st2 hq => ?_).mono fun _ h =>
          .inl ⟨_, by rw [List.append_nil]; exact h⟩
        obtain ⟨hfr, -, had, hf⟩ := hq.1.2.1 hq.2
        have hsz' : RustAlloc.sizeOf st1.data = Q.es * nIn m := hsz
        rw [hsz'] at hfr had hf
        have := hB _ st2 _ (g19 st2) (g18 st2) (fun h => absurd h hpm) hq.2 hfr had fun q h0 h1 h2 =>
          hf q fun h => h.elim h1 fun h => h.elim h2 fun h =>
            below_frame hpre.w hrsp (K := stack + 32) (by have := hpre.c32; omega) h0 h
        rw [hsz'.trans hmul.symm]
        exact this
  | stuck i =>
    simp only [MCW.eLeaf, Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨-, hne, rfl⟩ := hf
    have hn : nIn m < W.nlim := by
      refine Classical.byContradiction fun hn => ?_
      rcases hF.nlimOk with h | h
      · simp [h] at hne
      · exact absurd (Nat.lt_of_lt_of_le hpre.nes h) (Nat.not_lt.mpr (Nat.mul_le_mul_left Q.es (Nat.not_lt.mp hn)))
    refine absurd hl.2.1 (W.trapRef _ ?_)
    have := At2H.ev_rsi hE
    rw [ev_var] at this
    rw [this]
    exact hn
  | ret a => simp [MCW.eLeaf] at hf
  | out l => simp [MCW.eLeaf] at hf

end

/-! ## `dispatch` -/

section
variable [XHostV] [AllocModel] {W : MCW} {Q : SlotsFam} {k D : Nat} {m : MachineData} {fsz c : Nat}

/-- **Bytes apart from what the wrapper writes stay as at the entry** at a cut without heap ranges whose dirty
ranges lie in the frame and the header. -/
theorem At2H.keptOut {J : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m fsz (allocO m fsz c ++ J) A P g st) (hJ : J1 m J)
    (hW : MCWin fsz c m) (hr0 : A.rs[0]? = some (17, fsz + 8)) (hr1 : A.rs[1]? = some (5, 24)) (hH : A.heap = [])
    (hd : A.dirty.all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true) {x : BitVec 64} {n : Nat}
    (hm : Mapped m.dmem x n) (hnw : NoWrap x n) (ho : Apart x n (outOf m) 24)
    (hwi : Apart x n (winBase m fsz c) (stack + c + fsz + 8)) (hg : Apart x n base size) :
    ∀ i < n, st.data.dmem.get? (x + BitVec.ofNat 64 i) = m.dmem.get? (x + BitVec.ofNat 64 i) := by
  intro i hi
  have hp : InRange x n (x + BitVec.ofNat 64 i) := DispatchKit.inRange_self hnw hi
  refine hA.frame _ fun h => ?_
  rcases h with h | ⟨o, ho', h⟩ | ⟨o, ho', _⟩
  · rcases inLim_mc hA hW.win hr0 hr1 hd h with h | h
    · exact not_in_apart hnw hW.win.nw hwi hp h
    · exact not_in_apart hnw hW.oNw ho hp h
  · rcases List.mem_append.mp ho' with ho' | ho'
    · simp only [allocO, List.mem_cons, List.not_mem_nil, or_false] at ho'
      rcases ho' with rfl | rfl
      · exact not_in_apart hnw hW.win.nw hwi hp (inRange_mono h (by omega))
      · exact not_in_apart hnw base_nw hg hp h
    · have h1 := hJ.2 o ho'
      have h0 := hJ.1 o ho' 0 (by rw [h1]; omega)
      rw [BitVec.add_zero] at h0
      rw [h1] at h
      have he : x + BitVec.ofNat 64 i = o.1 := by unfold InRange at h; bv_omega
      have := mapped_at hm hnw hp
      rw [he, h0] at this
      cases this
  · simp [Cut2H.H, heapOf, hH] at ho'

/-- **A leaf calling `dispatch`**, the registry carried: `MCW.dispLeaf`'s steps, the registry at the cut kept by the
leaf (`leafReg`) and by `dispatch` (`post_reg`). -/
theorem MCW.dispLeaf (hcbf : Q.cb + 16 ≤ W.fsz + 8) (hf16 : W.fsz % 16 = 0) (hcp : W.cp = Q.cp)
    (hcb8 : W.cp = true → Q.cb = 8) (hpre : MCPre W Q D m) (hL : Q.Laws)
    (hQ : Q.Ok W.fsz (D + Q.S) m)
    {X : Family → MachineData → Prop} (hd : DispSpecX D X)
    (hX : ∀ d G, SD Q W.fsz (D + Q.S) m d G → X86.retOf d = Host.addrOf (k + W.cD.i) → X (Q.F m) d)
    {J : List (BitVec 64 × Nat)} {A : Cut2H} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J) A P g st) (hJ : J1 m J)
    (hrs : A.rs = (17, W.fsz + 8) :: MCW.rest Q.cb W.cp) (hH : A.heap = []) {σ0 : List (Nat × Sym)} {S : SState}
    {cs : List (SBool × Bool)} {Gt capt : Sym} {trap : Bool}
    (hf : MCW.dLeaf W Q.cb Q.task A σ0 Gt capt trap ⟨cs, S, .call dispatchLabel W.cD.i⟩ = true) {G : BitVec 64}
    (hGv : Gt.eval (A.envAt k g st.data) = G) (hcapv : capt.eval (A.envAt k g st.data) = reg m .rsi)
    (h18g : g 18 = reg m .rsi) (hb : ∀ d : MachineData, Kept st.data.dmem d.dmem → BufE Q.es m d G)
    (h0 : nIn m = 0 → G = BitVec.ofNat 64 W.al) (hJout : ∀ a, InRange G (Q.es * nIn m) a → InOuter J a)
    (hreg : RegB m G (Q.es * nIn m) st.data.dmem)
    {st1 : MachineState} (hl : Leaf.Holds (A.envAt k g st.data) k ⟨cs, S, .call dispatchLabel W.cD.i⟩ st1)
    (hfs : st1.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J', J1 m J' ∧ ∃ g', At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J') W.cD
      (InvDL Q W.al m) g' st2) st1 := by
  simp only [MCW.dLeaf, Bool.and_eq_true, beq_iff_eq, true_and, and_assoc] at hf
  obtain ⟨hok, hlim, hsi, hdx, hS0, hS1, hdi, hG, hcap, hptr, hcopy, h18⟩ := hf
  unfold MCW.cloOk at hcopy
  simp only [Bool.or_eq_true, beq_iff_eq] at hcopy
  have hm := hl.1
  have hfc : frameCall A.toCut S W.fsz = true := by
    simp only [callOkO, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hr := hA.rsp_call hm hfc
  have hk := hA.kept.trans (hm.kept hA.wf)
  have hr0 : A.rs[0]? = some (17, W.fsz + 8) := by rw [hrs]; rfl
  have hr1 : A.rs[1]? = some (5, 24) := by rw [hrs]; rfl
  have hlimD : A.dirty.all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true := by
    have := hlim
    rw [List.all_append, Bool.and_eq_true] at this
    exact this.1
  have hlimS : (limOf S).all (fun q => decide (q.1 < 2 ∧ q.2.2 ≤ sizeAt A.toCut q.1)) = true := by
    have := hlim
    rw [List.all_append, Bool.and_eq_true] at this
    exact this.2
  have hK : D + Q.S ≤ stack + (D + Q.S) := by omega
  obtain ⟨hsiv, hdxv⟩ := dispArgs hA hr0 hm hr hsi hdx hpre.lab
  have hn : reg st1.data .rdi = reg m .rsi := by
    rw [MCW.linReg_eval hm hdi, ev_var, vars_envAt, h18g]
  have hGw : word st1.data.dmem (rspOf st1.data + BitVec.ofNat 64 (8 + Q.cb)) = G := by
    rw [frameWord hA hr0 hm hr hS0 (by omega), linEq_eval _ hG, hGv]
  have hbd := hb st1.data (hm.kept hA.wf)
  have hcapw : word st1.data.dmem (outOf m) = reg m .rsi := by
    rw [← BitVec.add_zero (outOf m), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
      hdrWord hA hr1 hm hS1 (by omega), linEq_eval _ hcap, hcapv]
  have hptrw : ptrOf m st1.data.dmem = G := by
    unfold ptrOf
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hdrWord hA hr1 hm hS1 (by omega), linEq_eval _ hptr, hGv]
  have hE := dispEntry_of hA hJ hpre.w.win hr0 hr1 hH hlim hk (At2H.leafFoot hA hm) hr hfs
  have hcl : ∀ i < Q.cb, W.cp = false → st1.data.dmem.get? (dataOf st1.data + BitVec.ofNat 64 i) =
      m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i) := by
    intro i hi hwc
    have hcb : Q.cb ≠ 0 := by omega
    have hcp' : copyOk S.mem 0 8 2 0 Q.cb = true := by
      rcases hcopy with h | h
      · exact absurd h hcb
      · simpa [hwc] using h
    have hx := hpre.clo (by omega) (by rw [← hcp]; exact hwc)
    have hr2 : A.rs[2]? = some (3, Q.cb) := by rw [hrs]; simp [MCW.rest, hcb, hwc]
    have hb0 : (A.regions g)[0]? = some (g 17, W.fsz + 8) := by rw [Cut.regions_get, hr0]; rfl
    have hb2 : (A.regions g)[2]? = some (g 3, Q.cb) := by rw [Cut.regions_get, hr2]; rfl
    have hc := Match.copy hm hcp' hb0 (by omega) hb2 hi
    have hst := At2H.keptOut hA hJ hpre.w hr0 hr1 hH hlimD (hpre.ro.map _ hx) (hpre.ro.nw _ hx) (hpre.ro.out _ hx)
      (hpre.ro.win _ hx) (hpre.ro.reg _ hx) i hi
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hpre.ro.map _ hx i hi)
    have g3 : g 3 = reg m .rdx := hA.fixed.regs .rdx
    have g17 : g 17 = rspOf st1.data := by rw [hr, Fixed.frame hA.fixed]
    rw [show dataOf st1.data = rspOf st1.data + BitVec.ofNat 64 8 from hdxv, ← g17, BitVec.add_assoc,
      ← BitVec.ofNat_add, hc, Nat.zero_add]
    show some ((st.data.dmem.get? (g 3 + BitVec.ofNat 64 i)).getD 0) = _
    rw [g3, hst, hv]
    rfl
  have hclo : if Q.cp = true then word st1.data.dmem (dataOf st1.data) = reg m .rdx else
      ∀ i < Q.cb, st1.data.dmem.get? (dataOf st1.data + BitVec.ofNat 64 i) =
        m.dmem.get? (reg m .rdx + BitVec.ofNat 64 i) := by
    by_cases hq : Q.cp = true
    · have hw : W.cp = true := hcp.trans hq
      simp only [hq, ↓reduceIte]
      have hl1 : linEq (loadSym S.mem 0 8 8) (.var 3) = true := by
        rcases hcopy with h | h
        · exact absurd (hcb8 hw) (by omega)
        · simpa [hw] using h
      have g3 : g 3 = reg m .rdx := hA.fixed.regs .rdx
      rw [show dataOf st1.data = rspOf st1.data + BitVec.ofNat 64 8 from hdxv,
        frameWord hA hr0 hm hr hS0 (by omega), linEq_eval _ hl1, ev_var, vars_envAt, g3]
    · simp only [hq]
      exact fun i hi => hcl i hi (by rw [hcp]; exact Bool.eq_false_iff.mpr hq)
  have hD : SD Q W.fsz (D + Q.S) m st1.data G :=
    ⟨hE, hdxv, by unfold nOf nIn; rw [hn], hsiv, hclo,
      by rw [show dataOf st1.data = rspOf st1.data + BitVec.ofNat 64 8 from hdxv, BitVec.add_assoc,
        ← BitVec.ofNat_add]; exact hGw, hbd⟩
  have h18' : ∀ d2, gCH σ0 [] [] A W.cD (relinE σ0 A.toCut W.cD.toCut S) (A.envAt k g st.data) d2 18 =
      reg m .rsi := fun _ => by
    rw [gCH_lin (t := .var 18) (by decide) (by decide) h18, ev_var, vars_envAt, h18g]
  have hK' : D + (Q.F m).S ≤ stack + (D + Q.S) := by rw [hL.S]; exact hK
  have hof : ∀ p, (Q.F m).out st1.data 0 (nOf st1.data) p → m.dmem.get? p = none := fun p h =>
    (hD.bf.none ((hD.out0 hL).mp h)).1
  have hreg1 : live st1.data.dmem = live st.data.dmem := leafReg hpre.w hA hr0 hr1 hlimS hm
  exact (At2H.callDispatch hd (Q.F m) hA hJ hpre.w.win hok rfl (by rw [hL.S]; exact hK) hpre.w.al hf16 hl
    (fun _ _ _ hwin => ⟨preF_of hL hQ hpre.w hpre.ro hD hcbf hK hwin, hX _ _ hD hl.2.2.2⟩)
    (fun a ha => .inr (hJout a ((hD.out0 hL).mp ha)))
    (fun st2 _ hq => ⟨afterDispQ hL hQ hpre.w hD h0 hcapw hptrw hK hq (h18' _), by
      have hP : ptrOf m st2.data.dmem = G := by
        rw [← hptrw]
        exact word_congr fun i hi => post_header hpre.w hE hK' hof hq (inRange_off hpre.w.oNw (o := 8) (by omega))
      have hlv : live st2.data.dmem = live st.data.dmem :=
        (post_reg hpre.w hE hK' (fun p h => (hD.bf.none ((hD.out0 hL).mp h)).2) hq).trans hreg1
      rw [hP]
      refine ⟨by rw [hlv]; exact hreg.1, fun q hq => by rw [hlv]; exact hreg.2.1 q hq, fun q h0 h1 h2 => ?_⟩
      rw [hq.2.1 q fun h => h.elim (fun h => h1 ((hD.out0 hL).mp h)) fun h => below_frame hpre.w hE.rsp hK' h0 h,
        leaf_fresh hpre.w hA hr0 hr1 hlimS hm h0]
      exact hreg.2.2 q h0 h1 h2⟩)).mono
    fun _ ⟨J', hJ', h⟩ => ⟨J', hJ', _, h⟩

/-- **The `n = 0` path**: `dispatch` over no tasks, back at `cD`. -/
theorem MCW.zStep (hp : Placed W.code k) (hx : ExtFs) (hF : W.Facts Q) (hpre : MCPre W Q D m) (hL : Q.Laws)
    (hQ : Q.Ok W.fsz (D + Q.S) m) {X : Family → MachineData → Prop} (hd : DispSpecX D X)
    (hX : ∀ d G, SD Q W.fsz (D + Q.S) m d G → X86.retOf d = Host.addrOf (k + W.cD.i) → X (Q.F m) d)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ []) W.cZ (MCW.InvZ W m) g st)
    (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J, J1 m J ∧ ∃ g, At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J) W.cD
      (InvDL Q W.al m) g st2) st := by
  obtain ⟨h18, hn0, hzt, hRB⟩ := hA.p
  refine At2H.walkAll hx hp hA (hF.wZ hzt) fun ⟨cs, S, s⟩ hf st1 hl hfs1 => ?_
  cases s with
  | call l i =>
    have hf' := hf
    simp only [MCW.dLeaf, Bool.and_eq_true, beq_iff_eq, and_assoc] at hf'
    obtain ⟨rfl, rfl, -⟩ := hf'
    exact MCW.dispLeaf hF.cbf hF.f16 hF.cpq hF.cb8 hpre hL hQ hd hX hA J1.nil (hF.rsZ hzt).1 (hF.rsZ hzt).2 hf
      (G := BitVec.ofNat 64 W.al) (ev_lit _ _)
      (by rw [ev_lit]; apply BitVec.eq_of_toNat_eq; rw [show (reg m .rsi).toNat = nIn m from rfl, hn0]; rfl) h18
      (fun _ _ => .inl hn0) (fun _ => rfl)
      (fun a ha => absurd (show InRange _ (Q.es * nIn m) a from ha) (by rw [hn0, Nat.mul_zero]; exact not_inRange_zero))
      (by rw [hn0, Nat.mul_zero]; exact hRB) hl (hfs1.trans hfs)
  | stuck i => simp [MCW.dLeaf] at hf
  | «at» i => simp [MCW.dLeaf] at hf
  | ret a => simp [MCW.dLeaf] at hf
  | out l => simp [MCW.dLeaf] at hf

/-- **Back from the allocator**: `MCW.bStep`, the registry carried. -/
theorem MCW.bStep (hp : Placed W.code k) (hx : ExtFs) (hF : W.Facts Q) (hpre : MCPre W Q D m) (hL : Q.Laws)
    (hQ : Q.Ok W.fsz (D + Q.S) m) {X : Family → MachineData → Prop} (hd : DispSpecX D X)
    (hX : ∀ d G, SD Q W.fsz (D + Q.S) m d G → X86.retOf d = Host.addrOf (k + W.cD.i) → X (Q.F m) d)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ []) W.cA (MCW.InvA W.pm Q.es m) g st)
    (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually (stepX) (fun st2 => ∃ J, J1 m J ∧ ∃ g, At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J) W.cD
      (InvDL Q W.al m) g st2) st := by
  obtain ⟨h18, hn0, h19, hnw, hmap, hreg, hfr0, heax, hRB⟩ := hA.p
  have hes := hpre.nes64 hF
  have hB0 := At2H.heapToOut hA hF.hrA (T := []) (e := MCW.blk Q.es) hF.hpA (x := g 19) (l := Q.es * nIn m) (by
    simp only [MCW.blk, ev_var, ev_bin, ev_lit, vars_envAt, ap_mul, h18, Prod.mk.injEq, true_and]
    unfold nIn at hes ⊢
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hn0) hes),
      Nat.mul_comm]
    exact Nat.mod_eq_of_lt hes) hF.posA
  have hB : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ bytesJ (g 19) (Q.es * nIn m)) W.cB
      (MCW.InvA W.pm Q.es m) g st := by
    rw [List.append_nil] at hB0
    exact hB0
  have h18' : (Sym.var 18).eval (W.cB.envAt k g st.data) = reg m .rsi := by rw [ev_var, vars_envAt, h18]
  have h19' : (Sym.var 19).eval (W.cB.envAt k g st.data) = g 19 := by rw [ev_var, vars_envAt]
  refine At2H.walkAll hx hp hB hF.wB fun ⟨cs, S, s⟩ hf st1 hl hfs1 => ?_
  cases s with
  | call l i =>
    have hf' := hf
    simp only [MCW.dLeaf, Bool.and_eq_true, beq_iff_eq, and_assoc] at hf'
    obtain ⟨rfl, rfl, -⟩ := hf'
    exact MCW.dispLeaf hF.cbf hF.f16 hF.cpq hF.cb8 hpre hL hQ hd hX hB (J1.bytes hfr0) hF.rsA rfl hf h19' h18' h18
      (fun _ hk => .inr ⟨hnw, hmap.of_kept hk, hreg, hfr0⟩) (fun h => absurd h (by omega))
      (fun a ha => inOuter_bytesJ hnw ha) hRB hl (hfs1.trans hfs)
  | stuck i =>
    simp only [MCW.dLeaf, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at hf
    refine leafNo (fun hc => ?_) st1 hl
    rcases hf with (h | h) | ⟨hpm, h⟩
    · have h1 := condsOk_mem hc h
      rw [MCW.zC_eval, h19'] at h1
      exact h19 (beq_iff_eq.mp h1)
    · have h' := condsOk_mem hc h
      simp only [SBool.eval, Bool.not_eq_false'] at h'
      rw [MCW.zC_eval, h19'] at h'
      exact h19 (beq_iff_eq.mp h')
    · have h1 := condsOk_mem hc h
      rw [MCW.eaxC_eval, vars_envAt] at h1
      have := heax hpm
      simp [this] at h1
  | «at» i => simp [MCW.dLeaf] at hf
  | ret a => simp [MCW.dLeaf] at hf
  | out l => simp [MCW.dLeaf] at hf

/-- **Back from `dispatch`**: `MCW.retStep`, the registry carried to `MCPostL`. -/
theorem MCW.retStep (hp : Placed W.code k) (hx : ExtFs) (hF : W.Facts Q) (hpre : MCPre W Q D m) (hL : Q.Laws)
    {J : List (BitVec 64 × Nat)} (hJ : J1 m J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m W.fsz (allocO m W.fsz (D + Q.S) ++ J) W.cD (InvDL Q W.al m) g st) :
    Eventually (stepX) (fun st' => st'.pc = X86.retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      MCPostL Q.es W.al W.fsz (D + Q.S) Q.R m st'.data) st := by
  obtain ⟨⟨h18, hcap, hz, hfr, hit⟩, hRB⟩ := hA.p
  have hr0 : W.cD.rs[0]? = some (17, W.fsz + 8) := by rw [hF.rsD]; rfl
  have hr1 : W.cD.rs[1]? = some (5, 24) := by rw [hF.rsD]; rfl
  refine At2H.walkAll hx hp hA hF.wD fun ⟨cs, S, s⟩ hf st1 hl _ => ?_
  cases s with
  | ret a =>
    simp only [MCW.rLeaf, Bool.and_eq_true, beq_iff_eq, and_assoc] at hf
    obtain ⟨hok, hlim, hS1, hl0, hl8, hl16⟩ := hf
    refine leafRetW hA (ws := [1]) hok (fun st' hm _ h1 h2 h3 h4 => ⟨h1, h2, ?_⟩) st1 hl
    have hP : ptrOf m st'.data.dmem = ptrOf m st.data.dmem := hdrKeep hA hr1 hm hS1 (o := 8) (by omega) hl8
    have hkeep : ∀ a, m.dmem.get? a = none → st'.data.dmem.get? a = st.data.dmem.get? a :=
      fun a ha => leaf_fresh hpre.w hA hr0 hr1 hlim hm ha
    have hH : W.cD.H k g st.data = [] := by simp [Cut2H.H, heapOf, hF.hpD]
    have hlv : live st'.data.dmem = live st.data.dmem := leafReg hpre.w hA hr0 hr1 hlim hm
    refine ⟨⟨?_, ?_, fun hn => hP.trans (hz hn), fun hn => ?_, fun i hi => ?_, h4.mono fun a h =>
      mc_frame hpre.w hJ hr1 hA.fixed (by rwa [hH] at h), h3⟩, ?_⟩
    · rw [← hcap, ← BitVec.add_zero (outOf m), show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl]
      exact hdrKeep hA hr1 hm hS1 (by omega) hl0
    · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hdrWord hA hr1 hm hS1 (by omega),
        linEq_eval _ hl16, ev_var, vars_envAt, h18]
    · obtain ⟨hnw, hf, hmap, hg⟩ := hfr hn
      rw [hP]
      exact ⟨hnw, hf, hmap.of_kept (hm.kept hA.wf), hg⟩
    · have hn : 0 < nIn m := by omega
      obtain ⟨-, hf, -, -⟩ := hfr hn
      rw [hP]
      refine hL.R m i _ _ _ (fun j hj => hkeep _ ?_) (hit i hi)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hf _ (by
        have : i + 1 ≤ nIn m := hi
        have := Nat.mul_le_mul_left Q.es this
        rw [Nat.mul_add, Nat.mul_one] at this
        omega)
    · rw [hP]
      refine ⟨by rw [hlv]; exact hRB.1, fun q hq => by rw [hlv]; exact hRB.2.1 q hq, fun q h0 h1 h2 => ?_⟩
      rw [hkeep q h0]
      exact hRB.2.2 q h0 h1 h2
  | «at» i => simp [MCW.rLeaf] at hf
  | call l i => simp [MCW.rLeaf] at hf
  | out l => simp [MCW.rLeaf] at hf
  | stuck i => simp [MCW.rLeaf] at hf

/-- **A `map_collect` wrapper's contract, `X` also from the call's return address** (the wrapper's own code, so no
pool pc: the multithreaded call site's `CallOk.ret`). -/
theorem MCW.specR (hp : Placed W.code k) (hx : ExtFs) (hok : W.ok Q.es Q.cb Q.task = true) (hL : Q.Laws)
    {X : Family → MachineData → Prop} (hd : DispSpecX D X) {Pw : MachineData → Prop}
    (hP : ∀ m, Pw m → MCPre W Q D m) (hQ : ∀ m, Pw m → Q.Ok W.fsz (D + Q.S) m)
    (hX : ∀ m, Pw m → ∀ d G, SD Q W.fsz (D + Q.S) m d G → X86.retOf d = Host.addrOf (k + W.cD.i) →
      X (Q.F m) d)
    (hmal : W.mallocUsed = true → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hpm : W.pm = true → Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess := by
      intro h; exact absurd h (by decide))
    (hcp : W.cp = Q.cp := by rfl) :
    Spec (Host.addrOf k) Pw (MCPostL Q.es W.al W.fsz (D + Q.S) Q.R) :=
  fun m hw => have hpre := hP m hw
  have hF := MCW.facts hok hcp
  bindFs hx (MCW.entry hp hx hF hpre hmal hra hpm) fun _ h hfs => h.elim
    (fun ⟨_, hA⟩ => (MCW.bStep hp hx hF hpre hL (hQ m hw) hd (hX m hw) hA hfs).bind
      fun _ ⟨_, hJ, _, hD⟩ => MCW.retStep hp hx hF hpre hL hJ hD)
    (fun ⟨_, hA⟩ => (MCW.zStep hp hx hF hpre hL (hQ m hw) hd (hX m hw) hA hfs).bind
      fun _ ⟨_, hJ, _, hD⟩ => MCW.retStep hp hx hF hpre hL hJ hD)

/-- **A `map_collect` wrapper's contract**: from its decided code facts, the family's laws and obligations, the
allocator's contract and `dispatch`'s (`DispSpecX D X`, `X` from what `dispatch`'s entry knows), for any entry
predicate `Pw` giving `MCPre`. -/
theorem MCW.spec (hp : Placed W.code k) (hx : ExtFs) (hok : W.ok Q.es Q.cb Q.task = true) (hL : Q.Laws)
    {X : Family → MachineData → Prop} (hd : DispSpecX D X) {Pw : MachineData → Prop}
    (hP : ∀ m, Pw m → MCPre W Q D m) (hQ : ∀ m, Pw m → Q.Ok W.fsz (D + Q.S) m)
    (hX : ∀ m, Pw m → ∀ d G, SD Q W.fsz (D + Q.S) m d G → X (Q.F m) d)
    (hmal : W.mallocUsed = true → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hpm : W.pm = true → Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess := by
      intro h; exact absurd h (by decide))
    (hcp : W.cp = Q.cp := by rfl) :
    Spec (Host.addrOf k) Pw (MCPostL Q.es W.al W.fsz (D + Q.S) Q.R) :=
  MCW.specR hp hx hok hL hd hP hQ (fun m h d G hD _ => hX m h d G hD) hmal hra hpm hcp

open X86.End (numThreadsAddr inTaskAddr) in
/-- **On one thread**: `MCPre`, the ambient state over the wrapper's window, the statics apart from the header and
the read-only ranges. -/
structure MCPreI (W : MCW) (Q : SlotsFam) (D : Nat) (m : MachineData) : Prop where
  toPre : MCPre W Q D m
  amb : Amb (stack + (D + Q.S) + W.fsz) m
  no : Apart numThreadsAddr 8 (outOf m) 24
  io : ¬ InRange (outOf m) 24 (inTaskAddr m)
  it : ∀ x ∈ Q.ro m, ¬ InRange x.1 x.2 (inTaskAddr m)

/-- **The single-thread contract**: `DispatchSpecI D` (proved of the code for `144 ≤ D`, `dispatchSpecI_of`). -/
theorem MCW.specI (hp : Placed W.code k) (hx : ExtFs) (hok : W.ok Q.es Q.cb Q.task = true) (hL : Q.Laws)
    (hd : DispatchKit.DispatchSpecI D) {Pw : MachineData → Prop} (hP : ∀ m, Pw m → MCPreI W Q D m)
    (hQ : ∀ m, Pw m → Q.Ok W.fsz (D + Q.S) m)
    (hmal : W.mallocUsed = true → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hpm : W.pm = true → Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess := by
      intro h; exact absurd h (by decide))
    (hcp : W.cp = Q.cp := by rfl) :
    Spec (Host.addrOf k) Pw (MCPostL Q.es W.al W.fsz (D + Q.S) Q.R) :=
  MCW.spec hp hx hok hL (DispSpecX.ofI hd) (fun m h => (hP m h).toPre) hQ
    (fun m h d G hD => inline_ofQ hL (hQ m h) (hP m h).toPre.w (hP m h).amb (hP m h).no (hP m h).io (hP m h).it hD
      (MCW.facts hok hcp).cbf (by omega))
    hmal hra hpm hcp

end


/-! ## Standard families -/

section
variable [XHostV] [AllocModel] {W : MCW} {k D S es cb : Nat} {task : Label} {ro : MachineData → List (BitVec 64 × Nat)}
  {Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop}

/-- **A standard family's facts the wrapper's caller gives**: the items local to their slot, the tasks' contracts (the
task's precondition at the copied closure, its postcondition as the slots' items), the items at `dispatch`'s entry
the wrapper's. -/
structure MCW.StdFam (W : MCW) (es cb : Nat) (task : Label) (D S : Nat) (ro : MachineData → List (BitVec 64 × Nat))
    (Rd R : MachineData → Nat → DataMem → BitVec 64 → Prop) : Prop where
  hR : ∀ m i (d d' : DataMem) a,
    (∀ j < es, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) → R m i d a → R m i d' a
  hloc : ∀ d i (dd dd' : DataMem) a,
    (∀ j < es, dd'.get? (a + BitVec.ofNat 64 j) = dd.get? (a + BitVec.ofNat 64 j)) → Rd d i dd a → Rd d i dd' a
  hT : ∀ m, MCPreI W (SlotsFam.std S es cb task ro Rd R W.cp) D m →
    ∀ d G, SD (SlotsFam.std S es cb task ro Rd R W.cp) W.fsz (D + S) m d G → Tasks (slotsF S es cb (ro m) Rd) d
  hRd : ∀ m, MCPreI W (SlotsFam.std S es cb task ro Rd R W.cp) D m →
    ∀ d G, SD (SlotsFam.std S es cb task ro Rd R W.cp) W.fsz (D + S) m d G → ∀ i dd a, Rd d i dd a → R m i dd a

/-- **A wrapper over a standard family, on one thread.** -/
theorem MCW.specStdI (hp : Placed W.code k) (hx : ExtFs) (hok : W.ok es cb task = true)
    (hd : DispatchKit.DispatchSpecI D) (hF : W.StdFam es cb task D S ro Rd R)
    (hmal : W.mallocUsed = true → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hpm : W.pm = true → Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess := by
      intro h; exact absurd h (by decide)) :
    Spec (Host.addrOf k) (MCPreI W (SlotsFam.std S es cb task ro Rd R W.cp) D) (MCPostL es W.al W.fsz (D + S) R) :=
  MCW.specI (Q := SlotsFam.std S es cb task ro Rd R W.cp) hp hx hok (SlotsFam.std_laws hF.hR) hd (fun _ h => h)
    (fun m h => SlotsFam.std_ok (hF.hT m h) hF.hloc (hF.hRd m h)) hmal hra hpm

end

end

end X86.Auto

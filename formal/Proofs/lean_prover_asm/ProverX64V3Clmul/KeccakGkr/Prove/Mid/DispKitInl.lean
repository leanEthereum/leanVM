module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitDone

/-!
# `Witness::prove`'s inline dispatches: the inline path and the clear (x86-64)

From the inline path's head (`AtInl`): with no task to the clear (`DispSite.clear`), else the
trampoline's call on `[0, n)` (`inlS`'s walk, its leaves checked by `inlOk`): `inl_step`. From
the trampoline's return or the clear, the clear's walk (`clrS`, `clrOk`) clears `IN_TASK` and
ends at the dispatch's end with `outRegs`: `clear_step`.

- `callee_low`: a callee's stack from region `0`'s `8` is the frame's lowest `16` bytes or the
  callees' stack below the frame;
- `PubKeep.of_low`: `PubKeep` across a write of the frame's lowest `16` bytes;
- `nS_eval`: the task count, as the head's walk named it, along the publication.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load apart_of_not_inRange)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- At the inline path's head: region `0` the frame, RSP its `16`. -/
def inlS : SState := init [2016] [(.rsp, .ptr 0 16)]

/-- No task: the task count `0`. -/
def cZ (K : DispSite) : SBool := .cmp .eq .W64 (.bin .and .W64 K.nS K.nS) (.lit 0)

/-- **The inline path's leaves**: with no task at the clear, memory and RSP and `callRegs` kept;
else the trampoline called on `[0, n)` (RDI the environment, RSI `0`, RDX the count), returning to
`tback`, the return address pushed at region `0`'s `8`, `callRegs` kept. -/
def inlOk (K : DispSite) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦
    (decide (lf.stop = .at K.clear) && decide ((cZ K, true) ∈ lf.conds) && decide (lf.S.mem = []) &&
      keepsAll lf.S (.rsp :: K.callRegs.map Prod.fst)) ||
    (decide (lf.stop = .call K.tramp K.tback) && decide ((cZ K, false) ∈ lf.conds) &&
      decide (lf.S.reg .rdi = some (.ptr 0 K.data)) && decide (lf.S.reg .rsi = some (.lit 0)) &&
      decide (lf.S.reg .rdx = some K.nS) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      decide (lf.S.mem = [⟨0, 8, 8, .retAddr⟩]) && writesIn [0] lf.S &&
      keepsAll lf.S (K.callRegs.map Prod.fst))

/-- At the trampoline's return or the clear: the frame, `IN_TASK` (aliased by the frame word at
`itO` and the registers `itR`). -/
def clrS (K : DispSite) (itR : List Reg64) : SState := endS K.itO itR [] [] [] [] []

/-- The registers the clear knows: the site's `callRegs`. -/
def knCall (K : DispSite) (x : Reg64) (v : DVal) : Bool :=
  K.callRegs.any fun q ↦ decide (q.1 = x) && decide (q.2 = v)

/-- **The clear's leaves**: each at the dispatch's end (`endOk` with the head's slots, writing only
`IN_TASK`). -/
def clrOk (K : DispSite) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ endOk K (knCall K) K.hslots [] lf.S lf.stop

/-- The registers `itR` hold `IN_TASK`'s address: `callRegs` that say so. -/
def itROk (K : DispSite) (itR : List Reg64) : Bool := itR.all fun r ↦ knCall K r .it

/-- The `callRegs` are callee-saved, so the trampoline keeps them. -/
def callSavedOk (K : DispSite) : Bool := K.callRegs.all fun r ↦ calleeSaved r.1

/-- The `callRegs` are named by the head's walk (`rs`). -/
def callRsOk (K : DispSite) (rs : List (Reg64 × Sym)) : Bool :=
  K.callRegs.all fun r ↦ match r.2.sym K with
    | some s => rs.any fun q ↦ decide (q = (r.1, s))
    | none => false

end

/-! ## Facts along the publication -/

public section

variable [Host] {c : Call} {K : DispSite} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {σc : RtState} {d0 : MachineData}

/-- **A callee's stack** from region `0`'s `8`, `S + 8 ≤ c.S` bytes: the frame's lowest `16` bytes
or the callees' stack below the frame. -/
theorem callee_low (he : Entry c) {m : MachineData} (hr : rspOf m = c.base + 8#64) {S : Nat}
    (hS : S + 8 ≤ c.S) {q : BitVec 64} (h : scratch m S q) :
    InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q := by
  obtain ⟨h1, h2, h3, h4, hn, hS0⟩ := he.rsp_toNat
  have hb8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  unfold scratch at h
  rw [hr] at h
  have e : (c.base + 8#64 - BitVec.ofNat 64 S).toNat = c.base.toNat + 8 - S := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, hb8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      hb8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
  by_cases hq : c.base.toNat ≤ q.toNat
  · exact .inl (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
  · exact .inr (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)

/-- **`PubKeep` holds on** across a write of the frame's lowest `16` bytes. -/
theorem PubKeep.of_low (he : Entry c) (hrun : RunAt c lines bl (sp1 c) σc d0)
    (hsl : slotsOk K = true) {sl : List (Nat × Nat × DVal)} (hsub : ∀ s ∈ sl, s ∈ K.slots)
    {d1 d : DataMem} (hk : PubKeep K c sl d0 d1) (hk' : Kept d1 d)
    (hs : SameOutside d1 d (InRange c.base 16)) : PubKeep K c sl d0 d := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hfr : ∀ q, InRange c.base 16 q → InRange c.base 2016 q := fun q hq ↦ low_frame he hq
  refine ⟨fun q hq ↦ hk' q (hk.kept q hq), fun q hq ↦ ?_, ?_, fun q hq hin ↦ ?_, fun s hs' ↦ ?_⟩
  · exact (hs q fun h16 ↦ hq (.inr (.inl (hfr q h16)))).trans (hk.same q hq)
  · exact (hs _ fun h16 ↦ hrun.stackX _ (.inl (frame_scratch he (hfr _ h16))) (shared_it rfl)).trans hk.it
  · exact (hs q fun h16 ↦ hq (.inr (.inl h16))).trans (hk.frame q hq hin)
  · have hsl' := List.all_eq_true.mp hsl s (hsub s hs')
    simp only [decide_eq_true_eq] at hsl'
    refine (hk.slots s hs').of_agree fun i hi ↦ hs _ fun h16 ↦ ?_
    rw [add_add_ofNat] at h16
    have hb : (c.base + BitVec.ofNat 64 (s.1 + i)).toNat = c.base.toNat + (s.1 + i) :=
      toNat_add_ofNat _ _ (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at h16
    omega

/-- **The task count** along the publication: as the head's walk names it (a register `rs` says
the head's walk keeps, or a frame word off the slots). -/
theorem nS_eval (he : Entry c) (hrun : RunAt c lines bl (sp1 c) σc d0) (hsl : slotsOk K = true)
    {rs : List (Reg64 × Sym)} (hn : nOk K rs = true) {sl : List (Nat × Nat × DVal)} {d : MachineData}
    (hk : PubKeep K c sl d0 d.dmem)
    (hregs : ∀ r ∈ rs, reg d r.1 = r.2.eval (DispSite.headEnv c d0)) {env : Env}
    (hr : ∀ x, env.regs x = reg d x) (hb0 : env.base 0 = c.base) (hm : env.mem0 = d.dmem) :
    K.nS.eval env = K.nS.eval (DispSite.headEnv c d0) := by
  revert hn
  cases hK : K.nS <;> intro hn <;> simp only [nOk, hK, Bool.false_eq_true] at hn
  case reg r =>
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqr
    have := hregs q hq
    rw [hqr.1, hqr.2] at this
    exact (hr r).trans this
  case load r o w =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨rfl, rfl⟩, hf⟩ := hn
    have hf' := hf
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    have hwo : wordOf d.dmem (c.base + BitVec.ofNat 64 o) 8 =
        wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8 := wordOf_congr fun i hi ↦ by
      rw [add_add_ofNat]
      exact frame_same he hrun hk (by omega) (by omega) (offSlots_of_free he hsl hf hi)
    show env.load 0 o 8 = (DispSite.headEnv c d0).load 0 o 8
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf', ProverX64V3Clmul.Trace.load_eq_wordOf', hb0, hm]
    exact congrArg (BitVec.ofNat 64) hwo

/-- **The `callRegs`' values**: from registers that hold the head's walk's values (`rs`). -/
theorem callRegs_val {rs : List (Reg64 × Sym)} (hcr : callRsOk K rs = true)
    (hit : K.itS.eval (DispSite.headEnv c d0) = c.X.it) {v : Reg64 → BitVec 64}
    (hv : ∀ r ∈ rs, v r.1 = r.2.eval (DispSite.headEnv c d0)) :
    ∀ r ∈ K.callRegs, v r.1 = r.2.eval c d0 := fun r hr ↦ by
  have hc := List.all_eq_true.mp hcr r hr
  cases hsym : r.2.sym K with
  | none => simp only [hsym] at hc; cases hc
  | some s =>
    simp only [hsym, List.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨q, hq, rfl⟩ := hc
    rw [hv _ hq]
    exact DVal.sym_eval hit hsym

end

end ProverX64V3Clmul.KeccakGkr.Prove

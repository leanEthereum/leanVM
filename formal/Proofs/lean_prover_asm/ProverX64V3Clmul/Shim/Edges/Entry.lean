module

public import ProverX64V3Clmul.Shim.Steps
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the drop loops' edges, the entry

Each edge for either loop, from a leaf of the walk from one cut to the next cut's facts
(`Shim/Edges.lean`).

- `entry_head`, `entry_done`: the loop's entry, to the first element or past the elements.
-/


namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- **The first element**, from the loop's entry. -/
theorem entry_head (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lEntry L st) (PEntry C c x r st) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lEntry L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lHead L st).i))
    (hc : (SBool.cmp .eq .W64 (.var 24) (.lit 0)).eval ((lEntry L st).envAt c.k g s.data) = false)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk (lEntry L st) lim = true)
    (hw : writesWithin S lim = true)
    (hok : edgeOk2 sigE (lEntry L st) (lHead L st) 6 S lim = true)
    (hcv : ((lEntry L st).dirty ++ lim).all (covered sigE [] (lEntry L st) (lHead L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lHead L st) (PHead C c x r st 0)
      (gOf sigE ((lEntry L st).envAt c.k g s.data)) s1 (rtRel c.σ₀.own) := by
  have hp : LF C c x r st (r.elems 0 ++ r.wb ++ r.bl) g s.data := hA.p
  have := hr.wcap
  have hi : 0 < r.wlen := by
    rw [eval_cmp0] at hc
    have h24 : (Sym.var 24).eval ((lEntry L st).envAt c.k g s.data) = BitVec.ofNat 64 r.wlen := hp.wlen
    rw [h24] at hc
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [h0] at hc
    exact absurd hc (by decide)
  have hrt1 := (leaf_rt he rfl hA hm hw hlim hp.rt).1
  have hg : ∀ j, (j < 40 ∨ 47 ≤ j) → gOf sigE ((lEntry L st).envAt c.k g s.data) j = g j :=
    fun j hj ↦ gOf_out (by decide) _ hj
  have h41 : gOf sigE ((lEntry L st).envAt c.k g s.data) 41 = r.elem 0 := by
    show g 21 = _
    rw [hp.wptr]
    simp [Run.elem]
  have hwbm : r.wblk ∈ r.elems 0 ++ r.wb ++ r.bl := by simp [Run.wb_eq (hr.wcap_ne hi)]
  refine next_edge he rfl hA hp.rt hp.df hm hpc hok hlim hcv ?_ ?_
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hrt' hdf hb ↦
      ⟨hp.mono hrt' hdf hb hg, rfl, h41, hi⟩
  · refine fresh2_elem he hr (A := lEntry L st) rfl rfl hA
      (fun r hr ↦ by interval_cases r <;> rfl) (by simp [lHead, mk, baseRs])
      (by show 6 ∈ [6]; decide) hrt1 hwbm hi ?_ (le_refl 6)
    rw [Cut.regions_get]
    show some (gOf sigE _ 41, 48) = _
    rw [h41]
  · intro q hq
    simp only [lHead, mk, List.mem_singleton] at hq
    subst hq
    exact alias_elem rfl hp.wptr rfl h41

/-- **No element**: the loop's entry past the elements. -/
theorem entry_done (he : EntryHyp c x R) (hr : RunOk PR c x r) {L : LoopIdx} {st : Bool}
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out NoH (lEntry L st) (PEntry C c x r st) g s (rtRel c.σ₀.own))
    {S : SState} {s1 : MachineState} (hm : Match ((lEntry L st).envAt c.k g s.data) S s1.data)
    (hpc : s1.pc = Host.addrOf (c.k + (lDone L st).i))
    (hc : (SBool.cmp .eq .W64 (.var 24) (.lit 0)).eval ((lEntry L st).envAt c.k g s.data) = true)
    {lim : List (Nat × Nat × Nat)} (hlim : limOk (lEntry L st) lim = true)
    (hok : edgeOk2 [] (lEntry L st) (lDone L st) 6 S lim = true)
    (hcv : ((lEntry L st).dirty ++ lim).all (covered [] [] (lEntry L st) (lDone L st)) = true) :
    At2 c.k c.m0 frameSize c.Out NoH (lDone L st) (PDone C c x r st) g s1 (rtRel c.σ₀.own) := by
  have hp : LF C c x r st (r.elems 0 ++ r.wb ++ r.bl) g s.data := hA.p
  have := hr.wcap
  have hw0 : r.wlen = 0 := by
    rw [eval_cmp0] at hc
    have h24 : (Sym.var 24).eval ((lEntry L st).envAt c.k g s.data) = BitVec.ofNat 64 r.wlen := hp.wlen
    rw [h24] at hc
    exact (ofNat_eq_iff (by omega) (by decide)).mp (by simpa using hc)
  have htodo : r.elems 0 ++ r.wb ++ r.bl = r.wb ++ r.bl := by
    rw [← hw0, Run.elems_wlen, List.nil_append]
  have h := next_edge he rfl hA hp.rt hp.df hm hpc (σ := []) (p := 6) hok hlim
    hcv (fresh2_none (B := lDone L st) (by simp [lDone, lAfter, mk, baseRs]))
    (fun _ hq ↦ (List.not_mem_nil hq).elim) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (P' := PDone C c x r st) fun hrt' hdf hb ↦ hp.mono (htodo ▸ hrt') hdf hb fun _ _ ↦ rfl
  rwa [gOf_nil] at h

end

end

end ProverX64V3Clmul.Shim

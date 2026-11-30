module

public import X86.Pilot.ADEntry6
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s entry: the decrement at 62, `EntryOk`

The walk from 62 (`step62`): RBX decremented; while nonzero back to 56; past the third zero, the claims' count tested
(none: the cells observed, `C2`) and the children's count `min(npi, nc - nc / 2) = npi` stored at 24 (zero: refuted;
nonzero: the children's loop, `C1 0`). `entryOk`: `ADCuts.EntryOk` from the steps.
-/

namespace X86.Pilot.ADEntry

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit X86.Pilot.ADKit2
open X86.Pilot.ADCallPre X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims
open X86.Pilot.SampleVecModel

@[expose] public section

variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
/-- The children's count's test, as the binary evaluates it. -/
theorem cnt_test [Labels] (E : Env) (h : (E.load 0 1016 8).toNat = 2 * (E.regs .r14).toNat) {b : Bool}
    (hc : (SBool.cmp .eq .W64 (.bin .and .W64 cntS cntS) (.lit 0)).eval E = b) :
    decide ((E.regs .r14).toNat = 0) = b := by
  have he := cnt_eval E h
  simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self] at hc
  rw [← hc, he, eqN]
  rfl

omit [XHost] [AllocModel] in
/-- The decrement's test: RBX one. -/
theorem rbx_cond [Labels] (E : Env) {t : Nat} (ht : t < 3) (hx : E.regs .rbx = BitVec.ofNat 64 (3 - t)) {b : Bool}
    (h : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbx) (.lit 1)) (.lit 0))).eval E = b) :
    b = !decide (t = 2) := by
  simp only [SBool.eval, Sym.eval, BinOp.apply, low_W64, ext_W64, hx] at h
  have e : BitVec.ofNat 64 (3 - t) - 1#64 = BitVec.ofNat 64 (2 - t) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [e, eqN] at h
  rw [← h]
  simp only [BitVec.toNat_ofNat]
  by_cases h2 : t = 2
  · subst h2; rfl
  · have h3 : (2 - t) % 2 ^ 64 ≠ 0 % 2 ^ 64 := by omega
    simp only [h3, h2, decide_false]

omit [XHost] [AllocModel] in
/-- The claims' count's test. -/
theorem nc_cond [Labels] (E : Env) {n : Nat} (hn : n < 2 ^ 64) (hx : E.load 0 1016 8 = BitVec.ofNat 64 n) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.load 0 1016 8) (.lit 0)).eval E = b) : b = decide (n = 0) := by
  simp only [SBool.eval, Sym.eval, hx] at h
  rw [eqN] at h
  rw [← h]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.zero_mod]

/-- **The decrement at 62.** -/
theorem step62 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {t : Nat} {st : MachineState}
    (hA : A62 k K m t st) :
    Eventually stepX (fun st' => (t < 2 ∧ L56 k K m (t + 1) st') ∨ (t = 2 ∧ (C1 k K m 0 st' ∨ C2 k K m st'))) st := by
  have hR := r0_map hpre hA.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 62)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hr13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 496 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S62 st.data := by match_with using [S62] [hrsp, hr13] []
  ok_split w62_ok with k0 b0 sp0 r0 mem0 rg0 k1 b1 sp1 r1 mem1 rg1 k2 a2 b2 sp2 r2 ww2 rg2 k3 a3 b3 sp3 r3 r143 ww3
    rg3
  ok_split w62_cnt with c2 c3
  have hnc : E.load 0 1016 8 = BitVec.ofNat 64 (nc m) := nc_load hpre hA.bd
  have h14 : E.regs .r14 = reg m .r8 := hA.r14
  have hxy : (E.load 0 1016 8).toNat = 2 * (E.regs .r14).toNat := by
    rw [hnc, h14, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (nc_lt m), hpre.c2]; rfl
  have hn64 := nc_lt m
  have hc2 := hpre.c2
  have hlt3 := hA.lt
  refine walk_then hp w62 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · by_cases ht : t < 2
    · have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
      have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
      refine .done _ (.inl ⟨ht, eb_step hpre hA.toEB (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
        (fun _ h => h.elim) (by rw [hd]; exact Kept.refl _) hm1.df hsp1 (reg_all hm1 k0 (by simp)), hpc1,
        by omega, ?_, ?_, ?_⟩)
      · rw [reg_of hm1 r0]; exact (eval_ptr rfl 496).trans (r0_fa m rfl)
      · rw [reg_of hm1 b0]
        show BinOp.apply .sub .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
        rw [hA.rbx, subN (by omega), show 3 - t - 1 = 3 - (t + 1) by omega]
      · rw [hd]; exact hA.fs
    · exfalso
      have := rbx_cond E hlt3 hA.rbx hc1.1
      simp only [show t = 2 by omega, decide_true, Bool.not_true, Bool.true_eq_false] at this
  · have ht : t = 2 := by
      have := rbx_cond E hlt3 hA.rbx hc1.2.1
      exact Decidable.byContradiction fun h2 => by simp [h2] at this
    subst ht
    have h0 : nc m = 0 := by have := nc_cond E hn64 hnc hc1.1; simpa using this.symm
    refine .done _ (.inr ⟨rfl, .inr (c2_of hpre hA (hm1.dmem_eq hwf mem1)
      ((reg_of hm1 sp1).trans ((eval_ptr rfl 8).trans (r0_8 m))) hm1.df hpc1 (by omega))⟩)
  · exfalso
    have hz := cnt_test E hxy hc1.1
    have hnz : nc m ≠ 0 := by have := nc_cond E hn64 hnc hc1.2.1; simpa using this.symm
    rw [h14] at hz
    have : (reg m .r8).toNat = 0 := of_decide_eq_true hz
    exact hnz (by rw [hc2]; exact congrArg (2 * ·) this)
  · have ht : t = 2 := by
      have := rbx_cond E hlt3 hA.rbx hc1.2.2.1
      exact Decidable.byContradiction fun h2 => by simp [h2] at this
    subst ht
    have hz := cnt_test E hxy hc1.1
    rw [h14] at hz
    have hlt : 0 < npi m := Nat.pos_of_ne_zero (of_decide_eq_false hz)
    have h24 : word st1.data.dmem (G m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (npi m) := by
      rw [show G m + BitVec.ofNat 64 24 = R0 m + BitVec.ofNat 64 32 from (r0_fa m rfl).symm,
        hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg3]; rfl) rfl (by decide), c3, cnt_eval E hxy, h14]
      exact BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show npi m < 2 ^ 64 from (reg m .r8).isLt)]; rfl)
    refine .done _ (.inr ⟨rfl, .inl (c1_of hpre hA (frR hm1 hwf ww3 (r := 0) rfl (by decide)) (hm1.kept hwf)
      ((reg_of hm1 sp3).trans ((eval_ptr rfl 8).trans (r0_8 m))) hm1.df hpc1 hlt (reg_of hm1 a3)
      ((reg_of hm1 r143).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))) h24)⟩)

/-- The padding's loop, from `t` zeros absorbed to its exits. -/
theorem padLoop {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) :
    ∀ n t, t + n = 2 → ∀ st, L56 k K m t st → Eventually stepX (fun st' => C1 k K m 0 st' ∨ C2 k K m st') st := by
  intro n
  induction n with
  | zero =>
    intro t hn st h
    exact (turn56 hp hc hpre h).bind fun _ h1 => (step62 hp hpre h1).bind fun _ h2 =>
      h2.elim (fun ⟨ht, _⟩ => absurd ht (by omega)) fun h => .done _ h.2
  | succ n ih =>
    intro t hn st h
    exact (turn56 hp hc hpre h).bind fun _ h1 => (step62 hp hpre h1).bind fun st2 h2 =>
      h2.elim (fun ⟨_, h⟩ => ih (t + 1) (by omega) st2 h) fun h => .done _ h.2

/-- **The entry** (0 to 77 or 158). -/
theorem entryOk {k : Nat} : EntryOk k K Kc D := fun hp hc _ hpre =>
  (entry20 hp hc hpre).bind fun _ h1 => (step20 hp hc hpre h1).bind fun _ h2 =>
    (step36 hp hc hpre h2).bind fun _ h3 => (step48 hp hc hpre h3).bind fun _ h4 =>
      (step50 hp hc hpre h4).bind fun _ h5 => (step55 hp hpre h5).bind fun st6 h6 =>
        padLoop hp hc hpre 2 0 rfl st6 h6

end

end X86.Pilot.ADEntry

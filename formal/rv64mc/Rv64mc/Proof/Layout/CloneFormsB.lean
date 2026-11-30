/-
  Rv64mc.Proof.Layout.CloneFormsB

  `<Vec<Form> as Clone>::clone` (168) never aborts where the heap at entry holds `FormSizeB.cloneFormsBudget`: its
  total contract with the clones' terms' blocks fresh (`CloneFormsFreshT.PostT`) with no stopping set, under `Fits`.
  The budget is read at entry: the result's block `24 n + 7` and per source `Form` its terms' block `40 len + 7`
  (`alloc`'s `allocBudget`) and per term its monomial's clone `8 len + 7` (`CloneB.cloneBudget 8`). The source lies
  below `NEXT` at entry, so the loops read the sizes the budget read.

  The proof is `CloneFormsFreshT`'s, each callee by its no-abort contract with its heap use: `alloc` by
  `StateDerivedB.AllocW`, the monomial's clone by `CloneW` (`CloneB.within`'s form). Both size checks pass (the
  result's `24 n` and each `Form`'s `40 len` are below the bounds' words, from the source's buffers), and `alloc`'s
  null branch is refuted by its post. The parts that do not allocate are `CloneFormsBParts`'; the loops carry the room
  left (`OInvB`: the `Form`s not yet cloned; `IInvB`: the monomials not yet cloned and the `Form`s after).

  ## Main definitions

  * `PreB`, `SpecB`, `CloneW`, `IInvB`, `OInvB`

  ## Main results

  * `innerB`, `outerB`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.CloneFormsBParts
import Rv64mc.Proof.Layout.StateDerivedB
import Rv64mc.Proof.Runtime.CloneB

namespace Rv64mc.Proof.Layout.CloneFormsB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT RawVecT VecT)
open Rv64mc.Proof.Runtime.CloneT (ClonePostT)
open Rv64mc.Proof.Runtime.CloneB (cloneBudget)
open Rv64mc.Proof.Layout.StateDerivedB (AllocW)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.FormSizeB
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq post_ok)
open Rv64mc.Gen.Alloc.Vec.VecForm.AsClone.Clone (Link tmpl d_c8_d6dfd6bc_words d_c8_51ab739d_words)
open Rv64mc.Proof.Layout.CloneFormsT hiding PostT SpecT exit join back after inner outer total
open Rv64mc.Proof.Layout.CloneFormsFreshT (OInvC IInvC TInvC CapsT addr_eq exit)
open Rv64mc.Proof.Layout.CloneFormsBParts

/-- **The precondition with no abort**: `CloneFormsT.PreT`, and the heap at entry holding `cloneFormsBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  CloneFormsT.PreT env regs m ∧ Fits env cloneFormsBudget regs m

/-- **`<Vec<Form> as Clone>::clone` with no abort**, the clones' terms' blocks fresh. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (CloneFormsFreshT.PostT env) SretVecOut

/-- `<Vec<usize>>::clone` with no abort and its heap use (`CloneB.within`). -/
def CloneW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Runtime.CloneB.ClonePreB env 8)
    (fun regs m r' m' => ClonePostT env 8 regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + cloneBudget 8 regs m) SretVecOut

variable {env : Env}

/-! ## The inner loop -/

/-- **The inner loop's head with no abort**: `IInvC` with `q` terms left, the length bound's word in its frame slot,
    the heap holding their monomials' clones and `rb` besides. -/
def IInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : Word) (H j k : Nat) (a T : Word)
    (rb q : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  IInvC env m top ret regs D H j k a T q R M ∧ M.getMem (top + 18446744073709551464#64) = 0x0333333333333333#64 ∧
    (env.next M).toNat + (termsBudget m (vecPtr m a) (vecLen m a).toNat -
      termsBudget m (vecPtr m a) ((vecLen m a).toNat - q)) + rb ≤ env.heapEnd.toNat

/-- The room for term `t`'s monomial, of `L` words, from the room for the terms from `t`. -/
theorem mono_room {N L rb H T0 T1 TL mb : Nat} (hB : N + (TL - T0) + rb ≤ H) (hs : T1 = T0 + mb) (hm : T1 ≤ TL)
    (hmb : mb = 8 * L + 7) : N + (L * 8 + 7) + (TL - T1) + rb ≤ H := by omega

set_option rv_sym.heap true in
/-- **The inner loop with no abort** (`CloneFormsFreshT.inner`): each monomial cloned by `CloneW` within the room
    `IInvB` carries. -/
theorem innerB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 176 + needC ≤ need) (hcl : CloneW env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (CloneFormsFreshT.PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {D a T : Word} {H j k rb : Nat}
    (ha : a.toNat = (regs .x11).toNat + 24 * j) (hjk : j + k + 1 = (regs .x12).toNat) (hFa : FormT env m a)
    (hDH : D.toNat + 24 * (regs .x12).toNat ≤ H)
    (h78 : 0 < k → ∀ R M, OInvC env m top ret regs D (k - 1) R M → (env.next M).toNat + rb ≤ env.heapEnd.toNat →
      R .x22 = 0x0333333333333333#64 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩) :
    ∀ q R M, IInvB env m top ret regs D H j k a T rb q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (IInvB env m top ret regs D H j k a T rb) fun q R M hI ih => ?_
  have hlay := env.layout
  have hFL40 : (vecLen m a).toNat * 40 < 2 ^ 63 := by
    have := (vecT_buf hFa.1).2; have := Nat.mul_le_mul_right 40 this.1; omega
  obtain ⟨hstk, hW, h16, -, -, -, -, -⟩ := id hA
  obtain ⟨⟨⟨hR, h19, h24, h25, h26, h21, h22, sT, s23, hHT, hT2, hT8, hB, hdone, hM, t, htq, h27, h20, hterms⟩, hC⟩,
    hsl, hroom⟩ := id hI
  clear hI
  have := hW.nextAddr_ge
  rw [show (vecLen m a).toNat - q = t by omega] at hroom
  rcases Nat.eq_zero_or_pos q with hq | hq
  · -- no term left: to the join
    have hJ := joinB hp hL hk hA (H := H) (j := j) (N := (env.next M).toNat)
      (fun hk0 R' M' hO hN hx => h78 hk0 R' M' hO (by omega) hx)
    clear hA hFa ih h78
    have hx : R .x21 = 0#64 := BitVec.eq_of_toNat_eq (by rw [h21, hq]; rfl)
    have hfl : t = (vecLen m a).toNat := by omega
    have hR' := And.intro hR hx
    clear hroom
    rv_introT hR'
    rv_symT hp stop [194] with [hL]
    refine hJ _ _ ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_ ?_ hjk ?_ ?_ (.inr ⟨?_, ?_, ?_, ?_, ?_⟩) hB hDH (by omega) hdone hM
      ?_ hC (le_refl _) ?_
    · simp only [Tactic.rf]; rw [h19]; exact ha
    · simpa only [Tactic.rf] using h24
    · simpa only [Tactic.rf] using h25
    · simpa only [Tactic.rf] using s23
    · simp only [Tactic.rf]; rw [h26]; exact hFL40
    · simp only [Tactic.rf]
    · simp only [Tactic.rf]; rw [sT]; exact hHT
    · simp only [Tactic.rf]; rw [sT, h26]; exact hT2
    · simp only [Tactic.rf]; rw [sT]; exact hT8
    · simp only [Tactic.rf]; rw [sT, h26, ← hfl]; exact hterms
    · simp only [Tactic.rf]; rw [h26, ← addr_eq ha]
    · simpa only [Tactic.rf] using hsl
  · have hFL : 0 < (vecLen m a).toNat := by omega
    obtain ⟨hP1, hP2, hP8⟩ := hFa.foot.resolve_left (by omega)
    have hx27 : R .x27 = vecPtr m a + BitVec.ofNat 64 (40 * t) :=
      BitVec.eq_of_toNat_eq (by rw [h27, toNat_add_ofNat (by omega)])
    have hnm := hM.2.1.1
    have hnM := hM.2.1.2.1
    have hW1 := hW.heapEnd_le
    have hSt : env.Static M := hM.2.2.1
    have hcM : M.code = m.code := hM.2.2.2
    have w8 : (R .x27 + 8#64).toNat = (R .x27).toNat + 8 := toNat_add_ofNat (by omega)
    have w16 : (R .x27 + 16#64).toNat = (R .x27).toNat + 16 := toNat_add_ofNat (by omega)
    have ag : ∀ b : Word, b.toNat < (env.next m).toNat → M.getMem b = m.getMem b := fun b hb =>
      hM.2.1.getMem_below_next (by omega) hb id
    have hBt : BufT env M (M.getMem (R .x27 + 16#64)) (M.getMem (R .x27 + 8#64)) 8 := by
      have hv := (vecT_buf (hFa.2 t (by omega))).1
      rw [← hx27, vecLen_eq, vecPtr_eq] at hv
      rw [ag _ (by omega), ag _ (by omega)]
      exact hv.mono hnm
    -- the room for this monomial's clone, the terms after it, and `rb`
    have hmb : monoBudget m (vecPtr m a + BitVec.ofNat 64 (40 * t)) = 8 * (M.getMem (R .x27 + 16#64)).toNat + 7 := by
      rw [ag _ (by omega), monoBudget, vecLen_eq, hx27]
    have hr := mono_room hroom (termsBudget_succ m (vecPtr m a) t)
      (termsBudget_mono m (vecPtr m a) (show t + 1 ≤ (vecLen m a).toNat by omega)) hmb
    obtain ⟨rT, hrT⟩ : ∃ rT, rT = termsBudget m (vecPtr m a) (vecLen m a).toNat - termsBudget m (vecPtr m a) (t + 1) :=
      ⟨_, rfl⟩
    rw [← hrT] at hr
    have hafter := fun (N : Nat) (hNb : N + rT + rb ≤ env.heapEnd.toNat) =>
      afterB hp hL hk hA (T := T) (t := t) (q := q) (N := N) ha hjk hDH hFL40 hP1 hP2 hP8
        (fun hk0 R' M' hO hN hx => h78 hk0 R' M' hO (by omega) hx) fun R' M' hI' hN hs => by
          refine ih (q - 1) R' M' (by omega) ⟨hI', hs, ?_⟩
          rw [show (vecLen m a).toNat - (q - 1) = t + 1 by omega, ← hrT]
          omega
    obtain ⟨b1, b2, b3⟩ := hB
    clear hA hFa ag hroom hmb ih h78 hrT
    rv_introT hR
    rv_symT hp stop [144, 194] with [hL] using [hcl]
    · exact absurd (congrArg BitVec.toNat hc) (by rw [h21]; simp only [BitVec.toNat_ofNat]; omega)
    · simp only [cloneBudget, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, Tactic.rf]; omega
    · -- after the clone
      have e144 := es (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
      have e168 := es (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
      have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
      have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
      have hb1 := hret1_24
      simp only [cloneBudget, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte, Tactic.rf] at hb1
      obtain ⟨hM1, hn1, hk1⟩ := call_keep hstk hM hret1_14 hret1_15 hret1_25 (fun b hb => by
        obtain ⟨h1, h2⟩ := hb
        change (top + 18446744073709551472#64).toNat ≤ b.toNat at h1
        change b.toNat < (top + 18446744073709551472#64).toNat + 24 at h2
        omega) keep1_2
      refine hafter (env.next m1).toNat (by omega) _ _ ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ h19 h24 h25 h26 h21 h22 h27 h20
        htq hq ?_ ?_ hHT (by omega) hT8 ⟨b1, by omega, b3⟩ ?_ hM1 ?_ ?_ ?_ (le_refl _) ?_
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact sT
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact s23
      · exact DoneT.keep hdone (by omega) (by omega) hn1 fun b hb => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact TermsT.keep hterms (by omega) hn1 fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega))
      · exact ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
      · exact hC.keep (by omega) fun b h1 h2 => hk1 b (.inl (by omega)) (.inl (by omega))
      · rw [hk1 _ (.inr (by omega)) (.inl (by omega))]; exact hsl

/-! ## The outer loop -/

/-- **The outer loop's head with no abort**: `OInvC` with `k + 1` `Form`s left, the length bound's word in `x22`,
    the heap holding their clones. -/
def OInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  OInvC env m top ret regs D k R M ∧ R .x22 = 0x0333333333333333#64 ∧
    (env.next M).toNat + (formsBudget m (regs .x11) (regs .x12).toNat -
      formsBudget m (regs .x11) ((regs .x12).toNat - (k + 1))) ≤ env.heapEnd.toNat

/-- The room for `Form` `j`'s clone, from the room for the `Form`s from `j`. -/
theorem form_room {N H F0 F1 FN fb L tb : Nat} (hB : N + (FN - F0) ≤ H) (hs : F1 = F0 + fb) (hm : F1 ≤ FN)
    (hfb : fb = 40 * L + 7 + tb) : N + (40 * L + 7) + tb + (FN - F1) ≤ H := by omega

set_option rv_sym.heap true in
/-- **The outer loop with no abort** (`CloneFormsFreshT.outer`): each terms' block allocated by `AllocW`, each
    `Form`'s monomials by `innerB`, within the room `OInvB` carries. -/
theorem outerB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needC needH : Nat} (hnA : 176 + needA ≤ need) (hnC : 176 + needC ≤ need)
    (hnH : 176 + needH ≤ need) (hal : AllocW env p L.alloc.idx needA) (hcl : CloneW env p L.clone.idx needC)
    (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (CloneFormsFreshT.PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hA : Args env m top regs) {D : Word} :
    ∀ k R M, OInvB env m top ret regs D k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (OInvB env m top ret regs D) fun k R M hI ih => ?_
  have hlay := env.layout
  obtain ⟨⟨⟨hR, h23, j, hjk, h19, h24, h25, hB, hdone, hM⟩, hC⟩, hx22, hroom⟩ := hI
  rw [show (regs .x12).toNat - (k + 1) = j by omega] at hC hroom
  obtain ⟨rF, hrF⟩ : ∃ rF, rF = formsBudget m (regs .x11) (regs .x12).toNat - formsBudget m (regs .x11) (j + 1) :=
    ⟨_, rfl⟩
  have h78 : 0 < k → ∀ R M, OInvC env m top ret regs D (k - 1) R M → (env.next M).toNat + rF ≤ env.heapEnd.toNat →
      R .x22 = 0x0333333333333333#64 → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩ :=
    fun hk0 R' M' h hb hx => ih (k - 1) R' M' (by omega)
      ⟨h, hx, by rw [show (regs .x12).toNat - (k - 1 + 1) = j + 1 by omega, ← hrF]; exact hb⟩
  obtain ⟨hstk, hW, h16, -, -, -, hsrc, hforms⟩ := id hA
  have hsrc' : (regs .x11).toNat + 24 * (regs .x12).toNat ≤ (env.next m).toNat := by
    rcases hsrc with h | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; omega
  have ha : R .x19 = regs .x11 + BitVec.ofNat 64 (24 * j) :=
    BitVec.eq_of_toNat_eq (by rw [h19, toNat_add_ofNat (by omega)])
  have hFa : FormT env m (R .x19) := ha ▸ hforms j (by omega)
  have hFL40 : (vecLen m (R .x19)).toNat * 40 < 2 ^ 63 := by
    have := (vecT_buf hFa.1).2; have := Nat.mul_le_mul_right 40 this.1; omega
  have hlt := vecT_lt hFa.1
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hW1 := hW.heapEnd_le
  have := hW.nextAddr_ge
  have hSt : env.Static M := hM.2.2.1
  have hcM : M.code = m.code := hM.2.2.2
  have ag8 : M.getMem (R .x19 + 8#64) = vecPtr m (R .x19) :=
    hM.2.1.getMem_below_next (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) id
  have ag16 : M.getMem (R .x19 + 16#64) = vecLen m (R .x19) :=
    hM.2.1.getMem_below_next (by omega) (by rw [toNat_add_ofNat (by omega)]; omega) id
  have w8 : (R .x19 + 8#64).toNat = (R .x19).toNat + 8 := toNat_add_ofNat (by omega)
  have w16 : (R .x19 + 16#64).toNat = (R .x19).toNat + 16 := toNat_add_ofNat (by omega)
  -- the room for this `Form`'s terms' block and monomials, and the `Form`s after it
  have hfb : formBudget m (regs .x11 + BitVec.ofNat 64 (24 * j)) =
      40 * (M.getMem (R .x19 + 16#64)).toNat + 7 + termsBudget m (vecPtr m (R .x19)) (vecLen m (R .x19)).toNat := by
    rw [formBudget, ag16, ha]
  have hr := form_room hroom (formsBudget_succ m (regs .x11) j)
    (formsBudget_mono m (regs .x11) (show j + 1 ≤ (regs .x12).toNat by omega)) hfb
  rw [← hrF] at hr
  obtain ⟨rT, hrT⟩ : ∃ rT, rT = termsBudget m (vecPtr m (R .x19)) (vecLen m (R .x19)).toNat := ⟨_, rfl⟩
  rw [← hrT] at hr
  clear hsrc hforms hroom hfb hrF
  have hJ := fun (N : Nat) (hNb : N + rF ≤ env.heapEnd.toNat) => joinB hp hL hk hA (N := N)
    (fun hk0 R' M' hO hN hx => h78 hk0 R' M' hO (by omega) hx) (H := (env.next M).toNat) (j := j)
  have hin := fun T => innerB hp hL hnC hcl hk hneed hA (a := R .x19) (T := T) (H := (env.next M).toNat) (rb := rF)
    h19 hjk hFa (by have := hB.2.1; omega) h78
  obtain ⟨b1, b2, b3⟩ := id hB
  have hFLn : (M.getMem (R .x19 + 16#64)).toNat * 40 < 2 ^ 63 := by rw [ag16]; exact hFL40
  have hLs : M.getMem (R .x19 + 16#64) = vecLen m (regs .x11 + BitVec.ofNat 64 (24 * j)) := by rw [ag16, ha]
  have hDj : D.toNat + 24 * j < 2 ^ 64 := by omega
  have s40 : (M.getMem (R .x19 + 16#64) <<< 5 + M.getMem (R .x19 + 16#64) <<< 3).toNat =
      40 * (M.getMem (R .x19 + 16#64)).toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have sh : M.getMem (R .x19 + 16#64) <<< 3 >>> 3 = M.getMem (R .x19 + 16#64) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have e176 := es (top := top) (c := 18446744073709551440#64) (k := 176) rfl (by omega)
  clear ih h78
  rv_introT hR
  rv_symT hp stop [130, 194, 218] with [hL] using [hal, hhe]
  · -- `x19 = x23`: not reached, `j < n`
    exact absurd (congrArg BitVec.toNat hc) (by rw [h19, h23]; omega)
  · -- the length check's failure: not reached, `40 len < 2^63`
    intro _ _ _ _ _ _
    rw [BitVec.lt_def, hx22] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  · -- no terms, no block
    have hF0 : (M.getMem (R .x19 + 16#64)).toNat = 0 := by
      have := congrArg BitVec.toNat hc; rw [s40] at this; simp only [BitVec.toNat_ofNat] at this; omega
    clear hc
    exact hJ (env.next M).toNat (by omega) _ _ ⟨rfl, rfl, rfl, rfl⟩ h19 h24 h25 hjk h23 hFLn (.inl ⟨rfl, hF0⟩) hB b2
      (Nat.le_refl _) hdone hM hLs hC (Nat.le_refl _) (by simpa only [Tactic.rf] using hx22)
  · -- `alloc`'s `Fits`, from the room for this `Form`
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [s40]; omega
  · -- `alloc` returning null: not reached, its result is at least `NEXT`
    exfalso; rw [hc] at hret2_16; have := hW.next_ge; simp only [BitVec.toNat_ofNat] at hret2_16; omega
  · -- after `alloc`, no terms
    have hF0 : (M.getMem (R .x19 + 16#64)).toNat = 0 := by rw [hc]; rfl
    clear hc
    have hb2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb2
    rw [s40] at hb2
    obtain ⟨hM2, hn2, hk2⟩ := call_keep hstk hM hret2_14 hret2_15 hret2_20 (fun b hb => hb.elim)
      (fun a h _ => keep2_2 a h)
    exact hJ (env.next m2).toNat (by omega) _ _ ⟨rfl, rfl, rfl, rfl⟩ h19 h24 h25 hjk h23 hFLn (.inl ⟨rfl, hF0⟩)
      ⟨b1, by omega, b3⟩ b2 hn2
      (DoneT.keep hdone (by omega) (by omega) hn2 fun b hb => hk2 b (.inl (by omega)) (.inl (by omega))) hM2
      hLs (hC.keep hDj fun b h1 h2 => hk2 b (.inl (by omega)) (.inl (by omega))) (Nat.le_refl _)
      (by simpa only [Tactic.rf] using hx22)
  · -- `min(n, n - 1)` is `n`: not reached
    have hF1 : (M.getMem (R .x19 + 16#64)).toNat ≠ 0 := fun h => hc_5 (BitVec.eq_of_toNat_eq h)
    rw [sh, BitVec.lt_def, BitVec.toNat_add] at hc
    simp only [BitVec.toNat_ofNat] at hc
    omega
  · -- into the inner loop
    have hF1 : (M.getMem (R .x19 + 16#64)).toNat ≠ 0 := fun h => hc_5 (BitVec.eq_of_toNat_eq h)
    clear hc
    have hb2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb2
    rw [s40] at hb2
    obtain ⟨-, hP2, -⟩ := hFa.foot.resolve_left (by rw [← ag16]; exact hF1)
    rw [← ag8, ← ag16] at hP2
    have e1 : (M.getMem (R .x19 + 16#64) + 18446744073709551615#64).toNat = (M.getMem (R .x19 + 16#64)).toNat - 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e22 : (M.getMem (R .x19 + 8#64) + ((M.getMem (R .x19 + 16#64) + 18446744073709551615#64) <<< 5 +
        (M.getMem (R .x19 + 16#64) + 18446744073709551615#64) <<< 3) + 40#64).toNat =
        (M.getMem (R .x19 + 8#64)).toNat + 40 * (M.getMem (R .x19 + 16#64)).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
        Nat.shiftLeft_eq, Nat.shiftLeft_eq, e1]
      simp only [BitVec.toNat_ofNat]
      have : 2 ^ 5 * ((M.getMem (R .x19 + 16#64)).toNat - 1) + 2 ^ 3 * ((M.getMem (R .x19 + 16#64)).toNat - 1) + 40 =
        40 * (M.getMem (R .x19 + 16#64)).toNat := by omega
      omega
    obtain ⟨hM2, hn2, hk2⟩ := call_keep hstk hM hret2_14 hret2_15 hret2_20 (fun b hb => hb.elim)
      (fun a h _ => keep2_2 a h)
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
    have e168 := es (top := top) (c := 18446744073709551448#64) (k := 168) rfl (by omega)
    have e160 := es (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have e152 := es (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
    obtain ⟨m3, n3, k3⟩ := frame_store (a := top + 18446744073709551456#64) (v := R .x23) hstk hM2 (by omega)
      (by omega)
    obtain ⟨m4, n4, k4⟩ := frame_store (a := top + 18446744073709551464#64) (v := R .x22) hstk m3 (by omega)
      (by omega)
    obtain ⟨m5, n5, k5⟩ := frame_store (a := top + 18446744073709551448#64) (v := r2 .x10) hstk m4 (by omega)
      (by omega)
    have hN : env.next (((m2.setMem (top + 18446744073709551456#64) (R .x23)).setMem (top + 18446744073709551464#64)
        (R .x22)).setMem (top + 18446744073709551448#64) (r2 .x10)) = env.next m2 := by rw [n5, n4, n3]
    refine hin (r2 .x10) (vecLen m (R .x19)).toNat _ _ ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, h24, h25, ag16,
      by rw [← ag16]; exact s40, by rw [← ag8, ← ag16]; exact e22, MachineState.getMem_setMem_eq, ?_, hret2_16,
      by rw [hN, ← ag16]; rw [s40] at hret2_18; omega, hret2_17, ⟨b1, by rw [hN]; omega, b3⟩, ?_, m5, 0, by omega,
      by simp only [Tactic.rf]; rw [← ag8]; omega, by simp only [Tactic.rf]; omega,
      fun t ht => absurd ht (Nat.not_lt_zero _)⟩, ?_⟩, ?_, ?_⟩
    · rw [k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]; exact h23
    · refine DoneT.keep hdone (by omega) (by omega) (by rw [hN]; exact hn2) fun b hb => ?_
      rw [k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))]
      exact hk2 b (.inl (by omega)) (.inl (by omega))
    · refine hC.keep hDj fun b h1 h2 => ?_
      rw [k5 _ (ne _ _ (by omega)), k4 _ (ne _ _ (by omega)), k3 _ (ne _ _ (by omega))]
      exact hk2 b (.inl (by omega)) (.inl (by omega))
    · rw [k5 _ (ne _ _ (by omega)), MachineState.getMem_setMem_eq]; exact hx22
    · rw [Nat.sub_self, termsBudget_zero, Nat.sub_zero, ← hrT, hN]; omega

/-! ## The entry -/

set_option rv_sym.heap true in
/-- **`<Vec<Form> as Clone>::clone` never aborts** where the heap holds `cloneFormsBudget`, with 176 bytes of stack
    beyond its callees', given its two bounds' words in the static data. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words), (L.d_c8_51ab739d, d_c8_51ab739d_words)])
    {need needA needC needH : Nat} (hnA : 176 + needA ≤ need) (hnC : 176 + needC ≤ need) (hnH : 176 + needH ≤ need)
    (hal : AllocW env p L.alloc.idx needA) (hcl : CloneW env p L.clone.idx needC)
    (hhe : Aborts env p L.handleError.idx needH) : SpecB env p i need := by
  have hw1 := hd.words (List.mem_cons_self ..)
  have hw2 := hd.words (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rv_autoT hp stop [78, 226] with [hL, hw1, hw2] using [hal, hhe]
  all_goals
    have hlay := env.layout
    rw [hpre_2] at hpre_6
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have hM0 := saved_ok (ret := ret) (regs := regs) hlim hpre_5 hpre_4
    simp only [saved] at hM0
    have hA : Args env m top regs := ⟨hlim, hpre_14, hpre_13, ⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, hpre_11⟩
    have hW1 := hpre_14.heapEnd_le
    have hsm : (regs .x12).toNat = 0 ∨ (regs .x11).toNat + 24 * (regs .x12).toNat ≤ 0x78000000 := by
      rcases hpre_10 with h | ⟨-, h2, -⟩
      · exact .inl h
      · unfold Env.Live at h2; exact .inr (by omega)
    have hsm' : 24 * (regs .x12).toNat ≤ 0x78000000 := by rcases hsm with h | h <;> omega
    have s24 : (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * (regs .x12).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
  · exact (data_ok hpre_14 hd (List.mem_cons_self ..) (by decide)).1
  · exact (data_ok hpre_14 hd (List.mem_cons_self ..) (by decide)).2
  · -- no `Form`s: the empty vector
    have hn0 : regs .x12 = 0#64 := BitVec.eq_of_toNat_eq (by
      have := congrArg BitVec.toNat hc; rw [s24] at this; simp only [BitVec.toNat_ofNat] at this ⊢; omega)
    clear hc
    exact exit hp hL hk hA (D := 8#64) _ _ ⟨rfl, rfl, rfl, by simp only [Tactic.rf]; exact hn0.symm, rfl⟩ hM0
      (.inl (by rw [hn0]; rfl)) fun _ h => absurd h (by rw [hn0]; simp)
  · rw [s24]; omega
  · -- `alloc`'s `Fits`, from `cloneFormsBudget`
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [s24]
    unfold cloneFormsBudget at hpre_12
    omega
  · -- `n = 0` after `alloc`: not reached, the empty vector all the same
    obtain ⟨hM1, -, -⟩ := call_keep hlim hM0 hret1_14 hret1_15 hret1_20 (fun b hb => hb.elim)
      (fun a h _ => keep1_2 a h)
    exact exit hp hL hk hA (D := r1 .x10) _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ hM1 (.inl (by rw [hc]; rfl))
      fun _ h => absurd h (by rw [hc]; simp)
  · exact (data_ok hpre_14 hd (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)).1
  · exact (data_ok hpre_14 hd (List.mem_cons_of_mem _ (List.mem_singleton_self _)) (by decide)).2
  · -- into the outer loop
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    clear hc
    replace hsm := hsm.resolve_left hn0
    have hb1 := hret1_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb1
    rw [s24] at hb1
    unfold cloneFormsBudget at hpre_12
    obtain ⟨hM1, hn1, -⟩ := call_keep hlim hM0 hret1_14 hret1_15 hret1_20 (fun b hb => hb.elim)
      (fun a h _ => keep1_2 a h)
    have hnm := hM0.2.1.1
    rw [s24] at hret1_18
    exact outerB hp hL hnA hnC hnH hal hcl hhe hk hpre_3 hA ((regs .x12).toNat - 1) _ _
      ⟨⟨⟨⟨rfl, rfl, rfl, rfl⟩, by simp only [Tactic.rf]; rw [BitVec.toNat_add, s24]; omega, 0, by omega,
        by simp only [Tactic.rf]; omega, rfl, by simp only [Tactic.rf]; omega,
        ⟨by simp only [Tactic.rf]; omega, by simp only [Tactic.rf]; omega, hret1_17⟩,
        fun _ h => absurd h (Nat.not_lt_zero _), hM1⟩, fun _ h => absurd h (by omega)⟩, by simp only [Tactic.rf],
        by rw [show (regs .x12).toNat - ((regs .x12).toNat - 1 + 1) = 0 by omega, formsBudget_zero]; omega⟩

/-! ## The heap use -/

/-- **`PreB` at the heap end `NEXT + cloneFormsBudget`**: the result's slot on the stack or below `NEXT`, the source's
    buffer and its `Form`s below `NEXT`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + cloneFormsBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hb, hF⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, Runtime.WinB.InWin.lower hw ?_ hn hge, ha, hb, StateDerivedB.formsT_lower hF ?_ hn hge⟩, ?_⟩
  · rcases hp.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · rcases hb with h0 | ⟨-, h2, -⟩
    · exact .inl h0
    · unfold Env.Live at h2; exact .inr (by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`clone`'s heap use**: `NEXT` at most `cloneFormsBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => CloneFormsFreshT.PostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + cloneFormsBudget regs m) SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.CloneFormsB

/-- info: 'Rv64mc.Proof.Layout.CloneFormsB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CloneFormsB.total

/-- info: 'Rv64mc.Proof.Layout.CloneFormsB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.CloneFormsB.within

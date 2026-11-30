/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinK2

  The final level's point in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof (template steps
  773 to 810), the twins of `VerifyWhirB.f12_okB` and `f13_okB`: from `FinK.FK2F` through `Fc1F` to `Fc2F`, or to
  the exit (`XF`).

  After `sumcheck` the run is `fT`'s. On `sumcheck`'s `Err` the run fails and the code returns the payload (`FkScF`'s
  `ErrPay`); unchecked (the transcript's `checked` byte zero) `fT` returns at the transcript's state
  (`fk_fT_unchecked`) and the code returns `Ok`; checked, the run is `fP`'s (`fk_fT_checked`). `concat` (`FkCcF`:
  `CcW` with its functional partial contract) builds the point `alphas ++ tail` at `sp + 0x228`, then the point
  rotated by `folds[0] = 6` (`fkRot`, `F0Of cfg = 6` from `derive_config`'s folds) at `sp + 0x1c8`: each slice is a
  live vector's elements (`fk_slice`, `fk_slice'`), the result a fresh vector (`fk_evec_fresh`).

  ## Main definitions

  * `FkCcS`, `FkCcQ`, `FkCcF`, `Fc1F`, `fkRot`, `Fc2F`

  ## Main results

  * `fkCcF_of`, `fk_fT_unchecked`, `fk_fT_checked`, `fk_byte`, `fk_vec_align`, `fk_slice`, `fk_elist_take`,
    `fk_slice'`, `fk_evec_fresh`, `f12_okF`, `f13_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinK
import Rv64mc.Spec.Runtime.ConcatSlice

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB FK2B Fc1B Fc2B GLB Fc3B RB FVB FdB ChB muOf LOf FOf CcW EbW fK2 fC1 fC2
  xb_fit rb_frame rb_stx fvb_keepK fdb_keep chb_keep cat_bud live_of_vecTK fin_sum CatPreB catN lenSum2)
open Rv64mc.Proof.Whir.VerifyWhirT (FinM fin_slot fin_call fr_out tr_frame hdrs_keep)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A register of a call's register file. -/
local macro "rg" : tactic => `(tactic| simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])

/-! ## `concat`'s functional form -/

/-- `concat`'s functional precondition, sealed for the executor. -/
@[irreducible] def FkCcS (env : Env) (xss : List (List E)) (regs : Reg → Word) (m : MachineState) : Prop :=
  ConcatSlice.Pre env xss regs m

/-- `concat`'s functional postcondition, sealed for the executor. -/
@[irreducible] def FkCcQ (env : Env) (xss : List (List E)) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  ConcatSlice.Post env xss regs m r' m'

/-- **`concat` with no abort and its values**: `CcW` with the functional partial contract. -/
def FkCcF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ xss, HoldsT env p i need (fun regs m => CatPreB env regs m ∧ FkCcS env xss regs m)
    (fun regs m r' m' => (Runtime.ConcatSliceET.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Runtime.ConcatSliceEB.csBudget regs m) ∧
      FkCcQ env xss regs m r' m')
    SretVecOut

theorem fkCcF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : CcW env p i need)
    (hs : ∀ xss, HoldsW env p i need
      (fun regs m => Runtime.ConcatSliceET.PreT env regs m ∧ ConcatSlice.Pre env xss regs m)
      (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧ ConcatSlice.Post env xss regs m r' m')
      SretVecOut) : FkCcF env p i need := fun xss =>
  fk_ofW hB (hs xss) (fun _ _ h => by
      unfold CatPreB at h; unfold FkCcS at h; exact ⟨h.1, h.1.1, h.2⟩)
    fun _ _ _ _ h1 h2 => ⟨h1, by unfold FkCcQ; exact h2.2⟩

/-! ## The invariants -/

/-- **After the first `concat` with values** (step 794): `Fc1B`; `TailV` (the challenges `tail` at `x23`, the final
    claim `cl` in `x18`/`x21`); the point `al ++ tail` at `sp + 0x228`; the run `fP`'s. -/
def Fc1F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Fc1B env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded tail : List E) (cl : E),
    TailV env top regs cfg lv s rate rest al rs folded tail cl R M ∧
    EVecF M (top + 18446744073709551464#64) (al ++ tail) ∧
    RunAt env M (regs .x10) G (fP (lvd regs cfg basis lv rate rest s c al rs sub) folded tail cl)

/-- The point rotated by the lane folds `folds[0]`, as the terminal weight evaluates the basis. -/
abbrev fkRot (cfg : Model.WhirConfigRust) (pt : List E) : List E := pt.drop (F0Of cfg) ++ pt.take (F0Of cfg)

/-- **After the second `concat` with values** (step 811): `Fc2B`; `TailV`; the point `al ++ tail` at `x9`, live;
    the rotated point at `sp + 0x1c8`; the run `fP`'s. -/
def Fc2F (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  Fc2B env ret top regs m fp N0 lv R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded tail : List E) (cl : E),
    TailV env top regs cfg lv s rate rest al rs folded tail cl R M ∧
    EListAt M (R .x9) ((al ++ tail).map Model.limbs) ∧ env.Live M (R .x9) (16 * (al ++ tail).length) ∧
    EVecF M (top + 18446744073709551368#64) (fkRot cfg (al ++ tail)) ∧
    RunAt env M (regs .x10) G (fP (lvd regs cfg basis lv rate rest s c al rs sub) folded tail cl)

/-! ## Lemmas -/

section Run

variable (d : LvD) (folded tail : List E) (cl : E) (t : Model.TState)

theorem fk_fT_unchecked (h : t.checked = false) : (fT d folded tail cl).run t = some ((), t) := by
  unfold fT; simp [Model.TM.checked, StateT.run, h, bind, StateT.bind]; rfl

theorem fk_fT_checked (h : t.checked = true) : (fT d folded tail cl).run t = (fP d folded tail cl).run t := by
  unfold fT; simp [Model.TM.checked, StateT.run, h, bind, StateT.bind]

end Run

/-- The `checked` byte, zero-extended, is zero exactly when unchecked. -/
theorem fk_byte {b : Bool} : BitVec.zeroExtend 64 (boolByte b) = 0#64 ↔ b = false := by
  cases b <;> decide

/-- A vector of positive length has an aligned buffer. -/
theorem fk_vec_align {env : Env} {M : MachineState} {a : Word} {s : Nat} (h : VecT env M a s)
    (h0 : 0 < (vecLen M a).toNat) : (vecPtr M a).toNat % 8 = 0 := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  rcases hb with hb | ⟨-, -, hb⟩
  · omega
  · exact hb

/-- **A slice of a live vector's elements**, read through a memory keeping the heap below `NEXT`. -/
theorem fk_slice {env : Env} {M X : MachineState} {sp a h : Word} {k : Nat} {xs : List E}
    (hv : VecT env M h 16) (hl : (vecLen M h).toNat = xs.length) (he : EListAt M (vecPtr M h) (xs.map Model.limbs))
    (hp : X.getMem (a + BitVec.ofNat 64 (16 * k)) = vecPtr M h)
    (hn : X.getMem (a + BitVec.ofNat 64 (16 * k + 8)) = vecLen M h)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hnx : (env.next M).toNat ≤ (env.next X).toNat) : ConcatSlice.Slice env X sp a k xs := by
  unfold ConcatSlice.Slice
  rw [hp, hn]
  rcases Nat.eq_zero_or_pos xs.length with h0 | h0
  · have hx : xs = [] := List.eq_nil_of_length_eq_zero h0
    subst hx
    refine ⟨⟨fk_word_eq (by simpa using hl), ⟨by have := he.1; simpa using this, nofun⟩⟩, .inl rfl⟩
  · have hlv := fk_vec_live hv (by omega)
    rw [hl] at hlv
    have hal := fk_vec_align hv (by omega)
    refine ⟨⟨fk_word_eq (by rw [List.length_map]; exact hl), he.keep fun b hb => hk b ?_⟩,
      .inr ⟨hal, .inl ?_, ?_⟩⟩
    · unfold InRange at hb; unfold Env.Live at hlv
      simp only [Layouts.E.byteSize, List.length_map] at hb; omega
    · unfold Env.Live at hlv; omega
    · have := (env.next M).isLt; unfold Env.Live at hlv; omega

/-- The first elements of a slice. -/
theorem fk_elist_take {m : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt m a es) (k : Nat) :
    EListAt m a (es.take k) := by
  refine ⟨by have := h.1; simp only [Layouts.E.byteSize, List.length_take] at this ⊢; omega, fun j hj => ?_⟩
  simp only [List.length_take] at hj
  rw [List.getElem_take]
  exact h.2 j (by omega)

/-- **A slice** given by its words, its elements, its alignment and its liveness. -/
theorem fk_slice' {env : Env} {X : MachineState} {sp a q n : Word} {k : Nat} {xs : List E}
    (hp : X.getMem (a + BitVec.ofNat 64 (16 * k)) = q) (hn : X.getMem (a + BitVec.ofNat 64 (16 * k + 8)) = n)
    (hlen : n.toNat = xs.length) (he : EListAt X q (xs.map Model.limbs)) (hal : q.toNat % 8 = 0)
    (hl : q.toNat + 16 * xs.length ≤ (env.next X).toNat) : ConcatSlice.Slice env X sp a k xs := by
  unfold ConcatSlice.Slice
  rw [hp, hn]
  exact ⟨⟨fk_word_eq (by rw [List.length_map]; exact hlen), he⟩,
    .inr ⟨hal, .inl hl, by have := (env.next X).isLt; omega⟩⟩

/-- A fresh vector's header and elements. -/
theorem fk_evec_fresh {env : Env} {m m' : MachineState} {a : Word} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env m m' a xs) : EVecF m' a xs := by
  obtain ⟨ptr, cap, hv, -⟩ := h
  have h1 := hv.len_le
  have h2 := hv.cap_lt
  refine ⟨?_, by rw [hv.ptr_eq]; exact hv.elems⟩
  rw [hv.len_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), List.length_map]

set_option rv_sym.heap true in
/-- **The point with values** (steps 773 to 793): `sumcheck`'s `Err` (the run fails, its payload returned) and the
    unchecked transcript (the run returns at the transcript's state) to the exit; else `alphas` and the challenges
    concatenated into `sp + 0x228` (`al ++ tail`), the run `fP`'s, to `Fc1F`. -/
theorem f12_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 704 + needC ≤ need) (hcat : FkCcF env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, Fc1F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, FK2F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1546, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h8, hS, h130, hF, hV⟩, hRB, hVF, h25, hFd, hlen⟩, s, rate, rest', c, al, rs, sub, folded,
    hRd, hFo, hErr, hOk⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hT5 := hB.2.1.2.1
  have hsum := fin_sum hF hRB
  have hA : (M.getMem (top + 18446744073709551216#64)).toNat = VerifyWhirB.aOf (LOf regs) lv + FOf (LOf regs) lv := by
    rw [h130]; exact hRB.2.1
  have hfit : (env.next M).toNat + catN (LOf regs) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (catN (LOf regs) + fC1 regs m lv) ≤ _ at hb
    generalize fC1 regs m lv = K at hb
    generalize catN (LOf regs) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h8
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 (And.intro hV (And.intro hRB (And.intro hVF
    (And.intro h25 (And.intro hFd hlen))))))))
  by_cases htag : M.getMem (slTag top) = 18446744073709551615#64
  · -- `sumcheck` returned `Err`: the run fails
    obtain ⟨hGn, hpay⟩ := hErr htag
    have hpay' : M.getMem (top + 18446744073709551408#64) ≠ BitVec.ofNat 64 Layouts.ResultUnit.Ok.tag := by
      have := hpay htag
      simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at this
      exact this
    subst hGn
    clear hF hS h130 hV hB hRB hVF h25 hFd hlen hRd hFo hErr hOk hpay
    rv_symT hp stop [1250, 1588] with [hL, hlim] using [hcat [al, []]]
    all_goals first
      | exact absurd htag hc_1
      | (obtain ⟨hF, -⟩ := hX.down
         exact hexit _ _ ⟨rfl, hF.1.base, by simp only [Tactic.rf_get_x25]; exact hpay'⟩)
  · obtain ⟨tail, cl, hl, he, hc1, hc2, tk, hGk, hTk⟩ := hOk htag
    have hZ := PLift.up (And.intro hRd (And.intro hFo (And.intro hl (And.intro he (And.intro hc1 (And.intro hc2
      (And.intro hGk hTk)))))))
    clear hF hS h130 hV hB hRB hVF h25 hFd hlen hRd hFo hErr hOk hl he hc1 hc2 hGk hTk
    rv_symT hp stop [1250, 1588] with [hL, hlim] using [hcat [al, tail]]
    all_goals try exact absurd hc htag
    all_goals
      obtain ⟨hF, hS, h130, hV, hRB, hVF, h25, hFd, hlen⟩ := hX.down
      obtain ⟨hRd, hFo, hl, he, hc1, hc2, hGk, hTk⟩ := hZ.down
      have hB := hF.1.base
      have hlay := env.layout
      have hck : M.getByte (regs .x10 + 352#64) = boolByte tk.checked := hTk.checked
    · -- unchecked: the run returns at the transcript's state
      rw [hck] at hc
      have hf := fk_byte.1 hc
      exact hexit _ _ ⟨rfl, hB, by
        rw [hGk, fk_fT_unchecked _ _ _ _ _ hf]; exact ⟨by simp only [Tactic.rf_get_x25], hTk⟩⟩
    all_goals
      rw [hck] at hc
      have hct : tk.checked = true := by
        cases h : tk.checked
        · exact absurd (fk_byte.2 h) hc
        · rfl
      clear hc hck
      have hV' := hV hc_1
      have hmuC := hlen hc_1
      obtain ⟨hs1, n1⟩ := fin_slot (a := top + 18446744073709551400#64)
        (v := M.getMem (top + 18446744073709551304#64)) hF hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
      obtain ⟨hs2, n2⟩ := fin_slot (a := top + 18446744073709551408#64)
        (v := M.getMem (top + 18446744073709551216#64)) hs1 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
      obtain ⟨hs3, n3⟩ := fin_slot (a := top + 18446744073709551416#64)
        (v := M.getMem (top + 18446744073709551408#64)) hs2 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
      obtain ⟨hs4, n4⟩ := fin_slot (a := top + 18446744073709551000#64)
        (v := M.getMem (top + 18446744073709551416#64)) hs3 hO0 hlim (by tn) (by tn) (.inl (by tn))
      obtain ⟨hs5, n5⟩ := fin_slot (a := top + 18446744073709551424#64)
        (v := M.getMem (top + 18446744073709551416#64)) hs4 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
      obtain ⟨-, -, -, pA, lA⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
      obtain ⟨-, -, -, pC, lC⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
      rw [show (18446744073709551296#64 : Word) + 8#64 = 18446744073709551304#64 by decide] at pA
      rw [show (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 by decide] at pC
      rw [show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at lC
      have hLs : (M.getMem (top + 18446744073709551216#64)).toNat + (M.getMem (top + 18446744073709551416#64)).toNat =
          LOf regs := by rw [hA, hmuC]; exact hsum.1
      have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
      have e1400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
      have e1408 : (top + 18446744073709551408#64).toNat + 208 = top.toNat := by tn
      have e1416 : (top + 18446744073709551416#64).toNat + 200 = top.toNat := by tn
      have e1424 : (top + 18446744073709551424#64).toNat + 192 = top.toNat := by tn
    · unfold CatPreB Runtime.ConcatSliceEB.PreB
      refine ⟨?_, ?_⟩
      · unfold Runtime.ConcatSliceET.PreT
        simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
          ite_false, show (2#64).toNat = 2 from rfl, SretPre, Layouts.Vec.byteSize]
        have htl := hW.top_le
        have a464 : (top + 18446744073709551464#64).toNat + 152 = top.toNat := by tn
        have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
        refine ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, by decide,
          ⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, fun k hk => ?_⟩
        have hX5 : (env.next M).toNat ≤ (env.next (((((M.setMem (top + 18446744073709551400#64)
            (M.getMem (top + 18446744073709551304#64))).setMem (top + 18446744073709551408#64)
            (M.getMem (top + 18446744073709551216#64))).setMem (top + 18446744073709551416#64)
            (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551000#64)
            (M.getMem (top + 18446744073709551416#64))).setMem (top + 18446744073709551424#64)
            (M.getMem (top + 18446744073709551416#64)))).toNat := by rw [n5, n4, n3, n2, n1]
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
            show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551400#64 by simp,
            show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551408#64 by
              rw [BitVec.add_assoc]; rfl]
          simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
          have hA' := VerifyWhirT.sliceT_of_vecT (sp := top + 18446744073709550912#64) hF.1.aV (Nat.le_refl _) hnM
            hX5 hW
          rw [pA, ← h130] at hA'
          exact hA'
        · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
            show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551416#64 by
              rw [BitVec.add_assoc]; rfl,
            show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551424#64 by
              rw [BitVec.add_assoc]; rfl]
          simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
          have hA' := VerifyWhirT.sliceT_of_vecT (sp := top + 18446744073709550912#64) hV' (Nat.le_refl _) hnM hX5 hW
          rw [pC, lC] at hA'
          exact hA'
      · unfold Fits
        rw [cat_bud (L := LOf regs) ?_ ?_, n5, n4, n3, n2, n1]
        · exact hfit
        · rg; rfl
        · rg; simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
            MachineState.getMem_setMem_eq]; exact hLs
    · -- the slices `alphas` and the challenges
      unfold FkCcS ConcatSlice.Pre
      refine ⟨by rg; rfl, fun k hk => ?_⟩
      have hk5 : ∀ b : Word, b.toNat < (env.next M).toNat →
          (((((M.setMem (top + 18446744073709551400#64)
            (M.getMem (top + 18446744073709551304#64))).setMem (top + 18446744073709551408#64)
            (M.getMem (top + 18446744073709551216#64))).setMem (top + 18446744073709551416#64)
            (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551000#64)
            (M.getMem (top + 18446744073709551416#64))).setMem (top + 18446744073709551424#64)
            (M.getMem (top + 18446744073709551416#64))).getMem b = M.getMem b := by
        intro b hb
        repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
        all_goals omega
      have hn5 : (env.next M).toNat ≤ (env.next (((((M.setMem (top + 18446744073709551400#64)
            (M.getMem (top + 18446744073709551304#64))).setMem (top + 18446744073709551408#64)
            (M.getMem (top + 18446744073709551216#64))).setMem (top + 18446744073709551416#64)
            (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551000#64)
            (M.getMem (top + 18446744073709551416#64))).setMem (top + 18446744073709551424#64)
            (M.getMem (top + 18446744073709551416#64)))).toNat := by rw [n5, n4, n3, n2, n1]
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, List.length_cons, List.length_nil] at hk ⊢
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · refine fk_slice hF.1.aV hRd.2.1.1 hRd.2.1.2 ?_ ?_ hk5 hn5
        · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551400#64 by simp]
          simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
          exact pA.symm
        · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551408#64 by
            rw [BitVec.add_assoc]; rfl]
          simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
          exact h130
      · refine fk_slice hV' (by rw [lC]; exact hl) (by rw [pC]; exact he) ?_ ?_ hk5 hn5
        · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551416#64 by
            rw [BitVec.add_assoc]; rfl]
          simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
          exact pC.symm
        · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551424#64 by
            rw [BitVec.add_assoc]; rfl]
          simp only [MachineState.getMem_setMem_eq]
          exact lC.symm
    have V1 : VecT env m1 (top + 18446744073709551464#64) 16 :=
      ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
    have hout := fun a (ha : InRange (top + 18446744073709551464#64) Layouts.Vec.byteSize a) =>
      fr_out (top := top) (by omega) (by decide) (by decide) ha
    have hT := tr_frame hs5.1.base hO0 (by tn) (by omega) hret1_14 fun a ha => by have := hout a ha; omega
    obtain ⟨hF1, rd2, rd⟩ := fin_call hs5 hO0 hlim htr hro hret1_14 hret1_26 hret1_15
      (fun a ha => .inl (hout a ha)) keep1_1 hT.1 hT.2
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
    simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq] at k1000 k1184 k1192
    have hSC := VerifyWhirT.sliceE_of_vecT hV' hnM
    rw [pC, lC] at hSC
    have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m1.getMem a = M.getMem a := by
      intro a h1 h2
      rw [rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2]
      repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
      all_goals omega
    have hn5 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1; rw [n5, n4, n3, n2, n1] at this; exact this
    have hn1 := hret1_24
    rw [cat_bud (L := LOf regs) ?_ ?_] at hn1
    rotate_left
    · rg; rfl
    · rg; simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
        MachineState.getMem_setMem_eq]; exact hLs
    have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fC1 regs m lv) m1 := by
      refine rb_frame (k := fK2 regs m lv) ?_ hs5.1.g.1 hret1_14 (fun b hb => by have := hout b hb; omega) ?_
        (by omega) fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
      · refine rb_stx (rb_stx (rb_stx (rb_stx (rb_stx hRB hF.1.g.1 hlim hnM ?_ ?_ ?_) hs1.1.g.1 hlim
          (by rw [n1]; exact hnM) ?_ ?_ ?_) hs2.1.g.1 hlim (by rw [n2, n1]; exact hnM) ?_ ?_ ?_) hs3.1.g.1 hlim
          (by rw [n3, n2, n1]; exact hnM) ?_ ?_ ?_) hs4.1.g.1 hlim (by rw [n4, n3, n2, n1]; exact hnM) ?_ ?_ ?_
        all_goals omega
      · rw [n5, n4, n3, n2, n1]
        change _ ≤ _ + (catN (LOf regs) + fC1 regs m lv)
        generalize fC1 regs m lv = K
        generalize catN (LOf regs) = S at hn1 ⊢
        omega
    have h0 : 0 < (vecLen M (top + 18446744073709551400#64)).toNat := by rw [lC, hmuC]; omega
    have hlv := live_of_vecTK hV' hn5 h0
    rw [pC, lC, hmuC] at hlv
    have hl1 := hret1_22
    simp only [show (2#64 : Word).toNat = 2 from rfl, lenSum2] at hl1
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
      MachineState.getMem_setMem_eq] at hl1
    -- the values: the heap below `NEXT` and the words at or above `top` kept
    have kH : HeapKept env M m1 := ⟨hn5, fun b hb => by
      have hb' : b.toNat < (env.next M).toNat := hb
      rw [keep1_2 b (.inl (by rw [n5, n4, n3, n2, n1]; exact hb')) fun ha => by have := hout b ha; omega]
      repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
      all_goals omega⟩
    have kT : ∀ y : Word, top.toNat ≤ y.toNat → m1.getMem y = M.getMem y := fun y hy => by
      rw [rd2 y (by omega) fun ha => by have := hout y ha; omega]
      repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
      all_goals omega
    have hRd1 := rdF_keep hRd hF.1.aV hF.1.rV hF.1.g.1 kH (by omega)
      (fun a h1 h2 => k6 a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2) (fun y h1 _ => kT y (hro.trans h1))
      hP.down.2.2.2.2.2.1 (k6 (top + 18446744073709551024#64) (by tn) (by tn))
    have hFo1 := fk_fold_keep hFo kH (fk_fold_live hFo hFd) k1184 k1192
    have hle : EListAt m1 (M.getMem (top + 18446744073709551408#64)) (tail.map Model.limbs) :=
      he.keep (kH.keeps (by
        have hlvM := live_of_vecTK hV' (Nat.le_refl _) h0
        rw [pC, lC, hmuC] at hlvM
        unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map]; rw [← hl]; simp only [slLen]; rw [hmuC]
        exact hlvM))
    have hEV : EVecF m1 (top + 18446744073709551464#64) (al ++ tail) := by
      have hq := hret1_25
      unfold FkCcQ ConcatSlice.Post at hq
      simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, List.flatten_cons, List.flatten_nil,
        List.append_nil] at hq
      exact fk_evec_fresh hq
    have hRun : RunAt env m1 (regs .x10) G
        (fP (lvd regs cfg basis lv rate rest' s c al rs sub) folded tail cl) :=
      runAt_call ⟨tk, hGk.trans (fk_fT_checked _ _ _ _ _ hct), hTk⟩ hB.2.2.1 kH kT
    apply hok
    exact ⟨⟨⟨rfl, by rw [k1000]; exact hSC, by rw [k1184, k1192]; exact hS, hF1, V1⟩, R1,
      fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hn5, ⟨by rw [k1000]; exact hmuC, hlv⟩,
      by rw [hl1]; exact hLs⟩, s, rate, rest', c, al, rs, sub, folded, tail, cl,
      ⟨hRd1, hFo1, by rw [k1000]; exact hl, hle, hc1, hc2, by rw [← hRd.2.1.1]; exact hRB.2.1⟩, hEV, hRun⟩

set_option rv_sym.heap true in
/-- **The reordered point with values** (steps 794 to 810): `folds[0] = 6` at most the point's `log_n` (the
    `slice_index_fail` dead), the second `concat` of the point's last `log_n - 6` and first `6` elements into
    `sp + 0x1c8`, to `Fc2F`. -/
theorem f13_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needF : Nat} (hnC : 704 + needC ≤ need) (hnF : 704 + needF ≤ need)
    (hcat : FkCcF env p L.concat.idx needC) (hsif : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hok : ∀ R X, Fc2F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1622, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fc1F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, hC, hS, hF, hV⟩, hRB, hVF, h25, hFd, hCh, hlen⟩, s, rate, rest', c, al, rs, sub, folded,
    tail, cl, hTV, hEV, hRun⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  obtain ⟨-, hcnt, -, hfw, hfa, -⟩ := hF.1.w
  have hf0 := VerifyWhirT.idx8 (j := 0) hfw hfa (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt) hW
  simp only [show (BitVec.ofNat 64 0 <<< 3 : Word) = 0#64 from rfl, BitVec.add_zero] at hf0
  have h6 : M.getMem (M.getMem (top + 18446744073709551040#64)) = 6#64 := by
    have hl := (VerifyWhirB.xl_get hRB.1).2.2.1
    have := VerifyWhirB.xb_folds hRB.2.2 0 (by omega)
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, VerifyWhirB.fOf_zero] at this
    rw [(VerifyWhirB.xl_get hRB.1).1]
    exact this
  have hF0 : F0Of cfg = 6 := by
    show cfg.folds.getD 0 0 = 6
    rw [(DeriveConfigW.shape hcfg).1]; exact VerifyWhirB.fOf_zero _
  have h16L : 16 ≤ LOf regs := (DeriveConfigW.adm hF.1.w.2.2.2.2.2.2.2.1).1
  obtain ⟨-, -, -, pP, lP⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 M
  rw [show (18446744073709551464#64 : Word) + 8#64 = 18446744073709551472#64 by decide] at pP
  rw [show (18446744073709551464#64 : Word) + 16#64 = 18446744073709551480#64 by decide] at lP
  have hL19 : (M.getMem (top + 18446744073709551480#64)).toNat = LOf regs := by rw [← lP]; exact hlen
  have hLs : (M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64))).toNat +
      (M.getMem (M.getMem (top + 18446744073709551040#64))).toNat = LOf regs := by
    rw [h6, BitVec.toNat_sub_of_le (BitVec.le_def.2 (by rw [hL19, show (6#64 : Word).toNat = 6 from rfl]; omega))]
    simp only [show (6#64 : Word).toNat = 6 from rfl]
    omega
  have hfit : (env.next M).toNat + catN (LOf regs) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (catN (LOf regs) + fC2 regs m lv) ≤ _ at hb
    generalize fC2 regs m lv = K at hb
    generalize catN (LOf regs) = S at hb ⊢
    omega
  -- the point's facts at `M`
  have hptL : (al ++ tail).length = LOf regs := by rw [← hEV.1]; exact hlen
  have h0 : 0 < (vecLen M (top + 18446744073709551464#64)).toNat := by rw [hlen]; omega
  have hplv := fk_vec_live hV h0
  have hpal := fk_vec_align hV h0
  rw [pP, hlen] at hplv
  rw [pP] at hpal
  have hpe := hEV.2
  rw [pP] at hpe
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hV (And.intro hRB (And.intro hVF
    (And.intro h25 (And.intro hFd (And.intro hCh hlen)))))))))
  have hZ := PLift.up (And.intro hTV (And.intro hEV (And.intro hRun (And.intro hplv (And.intro hpal hpe)))))
  clear hF hS hC hV hB hRB hVF h25 hFd hCh hlen hTV hEV hRun hplv hpal hpe
  rv_symT hp stop [1622] with [hL, hlim] using [hcat [(al ++ tail).drop 6, (al ++ tail).take 6], hsif]
  · intro _ _ _ _ _ _
    exfalso
    rw [h6] at hc
    have := BitVec.lt_def.1 hc
    rw [hL19, show (6#64 : Word).toNat = 6 from rfl] at this
    omega
  all_goals
    obtain ⟨hF, hS, hC, hV, hRB, hVF, h25, hFd, hCh, hlen⟩ := hX.down
    obtain ⟨hTV, hEV, hRun, hplv, hpal, hpe⟩ := hZ.down
    have hB := hF.1.base
    have hlay := env.layout
    have hk : (M.getMem (M.getMem (top + 18446744073709551040#64))).toNat ≤
        (vecLen M (top + 18446744073709551464#64)).toNat := by
      rw [lP]; exact BitVec.le_def.1 hc
    obtain ⟨hs1, n1⟩ := fin_slot (a := top + 18446744073709551400#64)
      (v := M.getMem (top + 18446744073709551472#64) + M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)
      hF hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs2, n2⟩ := fin_slot (a := top + 18446744073709551408#64)
      (v := M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))
      hs1 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs3, n3⟩ := fin_slot (a := top + 18446744073709551416#64)
      (v := M.getMem (top + 18446744073709551472#64)) hs2 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs4, n4⟩ := fin_slot (a := top + 18446744073709551424#64)
      (v := M.getMem (M.getMem (top + 18446744073709551040#64))) hs3 hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inr (by tn))))
    have e1400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have e1408 : (top + 18446744073709551408#64).toNat + 208 = top.toNat := by tn
    have e1416 : (top + 18446744073709551416#64).toNat + 200 = top.toNat := by tn
    have e1424 : (top + 18446744073709551424#64).toNat + 192 = top.toNat := by tn
  · unfold CatPreB Runtime.ConcatSliceEB.PreB
    refine ⟨?_, ?_⟩
    · unfold Runtime.ConcatSliceET.PreT
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false, show (2#64).toNat = 2 from rfl, SretPre, Layouts.Vec.byteSize]
      have htl := hW.top_le
      have a368 : (top + 18446744073709551368#64).toNat + 248 = top.toNat := by tn
      have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
      refine ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, by decide,
        ⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, fun k hk' => ?_⟩
      have hX4 : (env.next M).toNat ≤ (env.next ((((M.setMem (top + 18446744073709551400#64)
            (M.getMem (top + 18446744073709551472#64) +
              M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)).setMem
            (top + 18446744073709551408#64)
            (M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))).setMem
            (top + 18446744073709551416#64) (M.getMem (top + 18446744073709551472#64))).setMem
            (top + 18446744073709551424#64) (M.getMem (M.getMem (top + 18446744073709551040#64))))).toNat := by
        rw [n4, n3, n2, n1]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551400#64 by simp,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551408#64 by
            rw [BitVec.add_assoc]; rfl]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        have hA := VerifyWhirT.sliceT_drop_vecT (sp := top + 18446744073709550912#64) hV hk hnM hX4 hW
        rw [pP, lP] at hA
        exact hA
      · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551416#64 by
            rw [BitVec.add_assoc]; rfl,
          show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551424#64 by
            rw [BitVec.add_assoc]; rfl]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        have hA := VerifyWhirT.sliceT_of_vecT (sp := top + 18446744073709550912#64) hV hk hnM hX4 hW
        rw [pP] at hA
        exact hA
    · unfold Fits
      rw [cat_bud (L := LOf regs) ?_ ?_, n4, n3, n2, n1]
      · exact hfit
      · rg; rfl
      · rg; simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
          MachineState.getMem_setMem_eq]; exact hLs
  · -- the point's last `log_n - 6` and first `6` elements
    unfold FkCcS ConcatSlice.Pre
    refine ⟨by rg; rfl, fun k hk' => ?_⟩
    have hk4 : ∀ b : Word, b.toNat < (env.next M).toNat → ((((M.setMem (top + 18446744073709551400#64)
            (M.getMem (top + 18446744073709551472#64) +
              M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)).setMem
            (top + 18446744073709551408#64)
            (M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))).setMem
            (top + 18446744073709551416#64) (M.getMem (top + 18446744073709551472#64))).setMem
            (top + 18446744073709551424#64) (M.getMem (M.getMem (top + 18446744073709551040#64)))).getMem b =
          M.getMem b := by
      intro b hb
      repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
      all_goals omega
    have hn4 : env.next ((((M.setMem (top + 18446744073709551400#64)
            (M.getMem (top + 18446744073709551472#64) +
              M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)).setMem
            (top + 18446744073709551408#64)
            (M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))).setMem
            (top + 18446744073709551416#64) (M.getMem (top + 18446744073709551472#64))).setMem
            (top + 18446744073709551424#64) (M.getMem (M.getMem (top + 18446744073709551040#64)))) =
          env.next M := by rw [n4, n3, n2, n1]
    have hpe4 : EListAt ((((M.setMem (top + 18446744073709551400#64)
            (M.getMem (top + 18446744073709551472#64) +
              M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)).setMem
            (top + 18446744073709551408#64)
            (M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))).setMem
            (top + 18446744073709551416#64) (M.getMem (top + 18446744073709551472#64))).setMem
            (top + 18446744073709551424#64) (M.getMem (M.getMem (top + 18446744073709551040#64))))
          (M.getMem (top + 18446744073709551472#64)) ((al ++ tail).map Model.limbs) :=
      hpe.keep fun b hb => hk4 b (by
        unfold InRange at hb; unfold Env.Live at hplv
        simp only [Layouts.E.byteSize, List.length_map] at hb; rw [hptL] at hb; omega)
    unfold Env.Live at hplv
    have hpq : (M.getMem (top + 18446744073709551472#64) + BitVec.ofNat 64 (16 * 6)).toNat =
        (M.getMem (top + 18446744073709551472#64)).toNat + 96 := toNat_add_ofNat (by omega)
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, List.length_cons, List.length_nil] at hk' ⊢
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp only [List.getElem_cons_zero]
      refine fk_slice' (q := M.getMem (top + 18446744073709551472#64) + BitVec.ofNat 64 (16 * 6))
        (n := M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))
        ?_ ?_ ?_ ?_ ?_ ?_
      · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551400#64 by simp]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
        rw [h6]; rfl
      · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551408#64 by
          rw [BitVec.add_assoc]; rfl]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      · rw [h6] at hLs ⊢
        simp only [show (6#64 : Word).toNat = 6 from rfl] at hLs
        simp only [List.length_drop, hptL]
        omega
      · have := Multilinear.OwnSliceT.EListAt.drop hpe4 6
        rwa [← List.map_drop] at this
      · rw [hpq]; omega
      · rw [hpq, hn4]; simp only [List.length_drop, hptL]; omega
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      refine fk_slice' (q := M.getMem (top + 18446744073709551472#64))
        (n := M.getMem (M.getMem (top + 18446744073709551040#64))) ?_ ?_ ?_ ?_ hpal ?_
      · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551416#64 by
          rw [BitVec.add_assoc]; rfl]
        simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      · rw [show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551424#64 by
          rw [BitVec.add_assoc]; rfl]
        simp only [MachineState.getMem_setMem_eq]
      · rw [h6]; simp only [List.length_take, hptL, show (6#64 : Word).toNat = 6 from rfl]; omega
      · have := fk_elist_take hpe4 6
        rwa [← List.map_take] at this
      · rw [hn4]; simp only [List.length_take, hptL]; omega
  have V2 : VecT env m2 (top + 18446744073709551368#64) 16 :=
    ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  have hout := fun a (ha : InRange (top + 18446744073709551368#64) Layouts.Vec.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hs4.1.base hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, rd2, rd⟩ := fin_call hs4 hO0 hlim htr hro hret2_14 hret2_26 hret2_15
    (fun a ha => .inl (hout a ha)) keep2_1 hT.1 hT.2
  have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  simp (disch := decide) only [getMem_setMem_off] at k1000 k1184 k1192
  have hO := Multilinear.OwnSliceT.OwnSlice.of_bufT (top := top + 18446744073709550912#64)
    (n := (vecLen M (top + 18446744073709551464#64)).toNat) hV.2.1.2.2.1 hV.2.2 hnM
  rw [show M.getMem (rvPtrAt (top + 18446744073709551464#64)) = vecPtr M (top + 18446744073709551464#64) from rfl,
    pP, lP] at hO
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := by
    have := hret2_14.1; rw [n4, n3, n2, n1] at this; exact this
  have k6 : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 → m2.getMem a = M.getMem a := by
    intro a h1 h2
    rw [rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
    all_goals omega
  have hn1 := hret2_24
  rw [cat_bud (L := LOf regs) ?_ ?_] at hn1
  rotate_left
  · rg; rfl
  · rg; simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
      MachineState.getMem_setMem_eq]; exact hLs
  have R1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (fC2 regs m lv) m2 := by
    refine rb_frame (k := fC1 regs m lv) ?_ hs4.1.g.1 hret2_14 (fun b hb => by have := hout b hb; omega) ?_
      (by omega) fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    · refine rb_stx (rb_stx (rb_stx (rb_stx hRB hF.1.g.1 hlim hnM ?_ ?_ ?_) hs1.1.g.1 hlim
        (by rw [n1]; exact hnM) ?_ ?_ ?_) hs2.1.g.1 hlim (by rw [n2, n1]; exact hnM) ?_ ?_ ?_) hs3.1.g.1 hlim
        (by rw [n3, n2, n1]; exact hnM) ?_ ?_ ?_
      all_goals omega
    · rw [n4, n3, n2, n1]
      change _ ≤ _ + (catN (LOf regs) + fC2 regs m lv)
      generalize fC2 regs m lv = K
      generalize catN (LOf regs) = S at hn1 ⊢
      omega
  have hl2 := hret2_22
  simp only [show (2#64 : Word).toNat = 2 from rfl, lenSum2] at hl2
  simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, getMem_setMem_off,
    MachineState.getMem_setMem_eq] at hl2
  -- the values: the heap below `NEXT` and the words at or above `top` kept
  have kH : HeapKept env M m2 := ⟨hn2, fun b hb => by
    have hb' : b.toNat < (env.next M).toNat := hb
    rw [keep2_2 b (.inl (by rw [n4, n3, n2, n1]; exact hb')) fun ha => by have := hout b ha; omega]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
    all_goals omega⟩
  have kT : ∀ y : Word, top.toNat ≤ y.toNat → m2.getMem y = M.getMem y := fun y hy => by
    rw [rd2 y (by omega) fun ha => by have := hout y ha; omega]
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat ?_)]
    all_goals omega
  obtain ⟨hRd, hFo, hl, he, hc1, hc2, hal⟩ := hTV
  have hRd1 := rdF_keep hRd hF.1.aV hF.1.rV hF.1.g.1 kH (by omega)
    (fun a h1 h2 => k6 a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2) (fun y h1 _ => kT y (hro.trans h1))
    hP.down.2.2.2.2.2.1 (k6 (top + 18446744073709551024#64) (by tn) (by tn))
  have hFo1 := fk_fold_keep hFo kH (fk_fold_live hFo hFd) k1184 k1192
  have hle : EListAt m2 (R .x23) (tail.map Model.limbs) :=
    he.keep (kH.keeps (by
      unfold Env.Live; simp only [Layouts.E.byteSize, List.length_map]; rw [← hl, hCh.1]; exact hCh.2))
  have hpe2 : EListAt m2 (M.getMem (top + 18446744073709551472#64)) ((al ++ tail).map Model.limbs) :=
    hpe.keep (kH.keeps (by
      unfold Env.Live at hplv ⊢; simp only [Layouts.E.byteSize, List.length_map]; rw [hptL]; exact hplv))
  have hEV2 : EVecF m2 (top + 18446744073709551368#64) (fkRot cfg (al ++ tail)) := by
    have hq := hret2_25
    unfold FkCcQ ConcatSlice.Post at hq
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, List.flatten_cons, List.flatten_nil,
      List.append_nil] at hq
    rw [fkRot, hF0]
    exact fk_evec_fresh hq
  apply hok
  exact ⟨⟨⟨rfl, by rw [k1000]; exact hC, VerifyWhirT.ownSlice_mono hO hn2, by rw [k1184, k1192]; exact hS,
    hF1, V2⟩, R1, fvb_keepK (by omega) hVF k6, h25, fdb_keep (by omega) hFd k6 hn2, chb_keep hCh k1000 hn2, hL19,
    by rw [hl2]; exact hLs⟩, s, rate, rest', c, al, rs, sub, folded, tail, cl,
    ⟨hRd1, hFo1, by rw [k1000]; exact hl, hle, hc1, hc2, hal⟩, hpe2,
    by have h1 := hplv; unfold Env.Live at h1 ⊢; rw [hptL]; exact Nat.le_trans h1 hn2, hEV2,
    runAt_call hRun hB.2.2.1 kH kT⟩

end Rv64mc.Proof.Whir.VerifyWhirW

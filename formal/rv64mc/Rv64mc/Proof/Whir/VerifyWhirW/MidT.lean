/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidT

  What the glued pushes and the level's end of `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional
  proof share (template steps 518 to 623, the twins of `VerifyWhirB.gl1_okB` .. `le_okB`): the level's values while
  `glued` grows by its two claims (`MtV`), the intermediate invariants (`KAF` .. `KDF`, `KAB` .. `KDB` with the
  values), and how memory keeps the values.

  **The values** (`MtV`): `MtN` (the levels' pairs, `alphas`, the claim's second limb, the next root, the OOD point
  and value, the queries and their weights, `alphas`' and the rounds' buffers below `nb`, the rounds' below `NEXT`,
  the rates, `RtF`),
  the rounds' buffer apart from `glued`'s, `WG` at the glued claims pushed so far and the old root, and `MtWA` (the
  three weights' buffers the new claims point to miss `glued`'s buffer). They are kept by a call or a spill keeping
  the heap and the frame but `sp + 0x118`, `sp + 0x128` (`mtV_keep`), by `glued`'s grow, which copies the claims
  into a buffer above `NEXT` (`mtV_grow`), and by a push of a claim into `glued`'s room (`mtV_push`).

  The new claims (`mtOod`, `mtQry`) are built from their ten stored words (`mt_ood_at`, `mt_qry_at`); the run is kept
  by calls and spills (`mt_run_keep`) and by the copy of the next root over the root (`mt_run_tr`), which also gives
  `WG` at the next root's digest (`mt_digest_copy`, `mt_wg_root`).

  ## Main definitions

  * `MtW`, `MtWA`, `MtB`, `MtN`, `MtV`, `MtF`, `KAF`, `KBF`, `KCF`, `KDF`, `mtOod`, `mtQry`

  ## Main results

  * `mtN_keep'`, `mtN_keep`, `mtV_keep`, `mt_gca_move`, `mtV_grow`, `mt_wg_push`, `mtV_push`, `mtV_of`
  * `mt_ood_at`, `mt_qry_at`, `mt_run_keep`, `mt_run_tr`, `mt_digest_copy`, `mt_wg_root`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.MidDefs
import Rv64mc.Proof.Whir.VerifyWhirW.RoundM
import Rv64mc.Proof.Whir.VerifyWhirW.RoundQMem
import Rv64mc.Proof.Whir.VerifyWhirB.MidT

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT (OwnedT)
open Rv64mc.Proof.Whir.VerifyWhirB (KAB KBB KCB KDB LOf FOf aOf)
open Rv64mc.Proof.Whir.VerifyWhirT (ApartV)
open Rv64mc.Spec.Whir.GluedWeightEvaluate (GluedWeightAt)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-! ## The values -/

/-- **The weights' bytes**: in the OOD point's, the queries' or the query weights' buffer, as `X`'s frame says. -/
def MtW (top : Word) (X : MachineState) (b : Word) : Prop :=
  InRange (X.getMem (top + 18446744073709550992#64)) (16 * (X.getMem (top + 18446744073709551000#64)).toNat) b ∨
    InRange (X.getMem (top + 18446744073709550936#64)) (8 * (X.getMem (top + 18446744073709550928#64)).toNat) b ∨
    InRange (X.getMem (top + 18446744073709551496#64)) (16 * (X.getMem (top + 18446744073709551504#64)).toNat) b

/-- **The new claims' weights' buffers miss `glued`'s buffer**: the OOD point's (`sp + 0x50`, `0x58`), the queries'
    (`sp + 0x18`, `0x10`) and the query weights' (`sp + 0x248`, `0x250`). -/
def MtWA (top : Word) (X : MachineState) : Prop :=
  ∀ b : Word, MtW top X b → ¬ InRange (vecPtr X (hG top)) (80 * (vecCap X (hG top)).toNat) b

/-- **`alphas`' and the rounds' buffers end at or below `nb`**, the rounds' at or below `NEXT`. -/
def MtB (env : Env) (top : Word) (nb : Nat) (X : MachineState) : Prop :=
  (vecCap X (hA top) = 0#64 ∨ (vecPtr X (hA top)).toNat + 16 * (vecCap X (hA top)).toNat ≤ nb) ∧
    (vecCap X (hR top) = 0#64 ∨ (vecPtr X (hR top)).toNat + 32 * (vecCap X (hR top)).toNat ≤ nb) ∧
    (vecCap X (hR top) = 0#64 ∨ (vecPtr X (hR top)).toNat + 32 * (vecCap X (hR top)).toNat ≤ (env.next X).toNat)

/-- **The level's values `glued` does not hold**: the levels' pairs, `alphas` `al` (`aOf + F` of them), the claim's
    second limb, the next root, the OOD point and value, the queries and their weights, `MtB`, the rates (`RtF`). -/
def MtN (env : Env) (top : Word) (regs : Reg → Word) (cfg : Model.WhirConfigRust) (lv rate : Nat)
    (rest : List (ℕ × ℕ)) (c : E) (al : List E) (nb : Nat) (nr : List (BitVec 8)) (op : List E) (ov : E)
    (qs : List (BitVec 64)) (lam : E) (X : MachineState) : Prop :=
  (pairsOf cfg).drop lv = (FOf (LOf regs) lv, rate) :: rest ∧ EVecF X (hA top) al ∧
    al.length = aOf (LOf regs) lv + FOf (LOf regs) lv ∧ X.getMem (c2Slot top) = (Model.limbs c).2 ∧
    DigestAt X (top + 18446744073709551368#64) nr ∧ OodF env X top nb op ov ∧ QsF env X top nb qs ∧
    WtF env X top nb (qwOf lam qs) ∧ MtB env top nb X ∧ RtF env top cfg X

/-- **The level's values through the glued pushes**: `MtN`, the rounds' buffer apart from `glued`'s, `WG` at the
    glued claims `gl` and the root `rt`, `MtWA`. -/
def MtV (env : Env) (top : Word) (regs : Reg → Word) (cfg : Model.WhirConfigRust) (lv rate : Nat)
    (rest : List (ℕ × ℕ)) (rt : List (BitVec 8)) (c : E) (al : List E) (nb : Nat) (nr : List (BitVec 8))
    (op : List E) (ov : E) (qs : List (BitVec 64)) (lam : E) (gl : List Model.GluedClaimRust) (X : MachineState) :
    Prop :=
  MtN env top regs cfg lv rate rest c al nb nr op ov qs lam X ∧ ApartV X (hR top) 32 (hG top) 80 ∧
    WG env top (regs .x15) gl rt X ∧ MtWA top X

/-- The `Ood` claim of `lambda`, at `alphas.len()`. -/
abbrev mtOod (lam : E) (al op : List E) : Model.GluedClaimRust := ⟨lam, al.length, .ood op⟩

/-- The `Queries` claim of `lambda^2`, at `alphas.len()`. -/
abbrev mtQry (regs : Reg → Word) (lam : E) (al : List E) (qs : List (BitVec 64)) : Model.GluedClaimRust :=
  ⟨lam * lam, al.length, .queries (LOf regs - al.length) qs (qwOf lam qs)⟩

/-! ## The intermediate invariants -/

/-- **`glued` with room for the `Ood` claim, with values** (step 537): `KAB`; `MtV` at the old glued claims; the
    batched value in `x18`/`x21`, `lambda` in `x8`/`x22`, `lambda * ood_value` at `sp + 0x118` and in `x24`, the
    claim's first limb at `sp + 0x128`; the run `mE`'s. -/
def KAF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (X : MachineState) : Prop :=
  KAB env ret top regs m fp N0 lv R X ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam b : E),
    MtV env top regs cfg lv rate rest s.currentRoot c al nb nr op ov qs lam s.glued X ∧
    R .x18 = (Model.limbs b).1 ∧ R .x21 = (Model.limbs b).2 ∧ R .x8 = (Model.limbs lam).1 ∧
    R .x22 = (Model.limbs lam).2 ∧ X.getMem (top + 18446744073709551192#64) = (Model.limbs (lam * ov)).1 ∧
    R .x24 = (Model.limbs (lam * ov)).2 ∧ X.getMem (c1Slot top) = (Model.limbs c).1 ∧
    RunAt env X (regs .x10) G (mE (lvd regs cfg basis lv rate rest s c al rs sub) nr op ov qs lam b)

/-- **The `Ood` claim pushed, with values** (step 555): `KBB`; `MtV` with the `Ood` claim; the registers and words
    as at `KAF`; the run `mE`'s. -/
def KBF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (X : MachineState) : Prop :=
  KBB env ret top regs m fp N0 lv R X ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam b : E),
    MtV env top regs cfg lv rate rest s.currentRoot c al nb nr op ov qs lam (s.glued ++ [mtOod lam al op]) X ∧
    R .x18 = (Model.limbs b).1 ∧ R .x21 = (Model.limbs b).2 ∧ R .x8 = (Model.limbs lam).1 ∧
    R .x22 = (Model.limbs lam).2 ∧ X.getMem (top + 18446744073709551192#64) = (Model.limbs (lam * ov)).1 ∧
    R .x24 = (Model.limbs (lam * ov)).2 ∧ X.getMem (c1Slot top) = (Model.limbs c).1 ∧
    RunAt env X (regs .x10) G (mE (lvd regs cfg basis lv rate rest s c al rs sub) nr op ov qs lam b)

/-- **`glued` with room for the `Queries` claim, with values** (step 574): `KCB`; `MtV` with the `Ood` claim;
    `lambda^2` in `x23`/`x22`, `lambda^2 * batched` in `x19`/`x8`, `lambda * ood_value` at `sp + 0x118` and in `x24`,
    the claim's first limb at `sp + 0x128`; the run `mE`'s. -/
def KCF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (X : MachineState) : Prop :=
  KCB env ret top regs m fp N0 lv R X ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam b : E),
    MtV env top regs cfg lv rate rest s.currentRoot c al nb nr op ov qs lam (s.glued ++ [mtOod lam al op]) X ∧
    R .x23 = (Model.limbs (lam * lam)).1 ∧ R .x22 = (Model.limbs (lam * lam)).2 ∧
    R .x19 = (Model.limbs (lam * lam * b)).1 ∧ R .x8 = (Model.limbs (lam * lam * b)).2 ∧
    X.getMem (top + 18446744073709551192#64) = (Model.limbs (lam * ov)).1 ∧
    R .x24 = (Model.limbs (lam * ov)).2 ∧ X.getMem (c1Slot top) = (Model.limbs c).1 ∧
    RunAt env X (regs .x10) G (mE (lvd regs cfg basis lv rate rest s c al rs sub) nr op ov qs lam b)

/-- **The `Queries` claim pushed, with values** (step 608): `KDB`; `MtV` with both claims; the new claim
    `c + lambda * ood_value + lambda^2 * batched`, its first limb at `sp + 0x128`, its second in `x23`; the run
    `mE`'s. -/
def KDF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (X : MachineState) : Prop :=
  KDB env ret top regs m fp N0 lv R X ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (nb : Nat) (nr : List (BitVec 8)) (op : List E) (ov : E)
      (qs : List (BitVec 64)) (lam b : E),
    MtV env top regs cfg lv rate rest s.currentRoot c al nb nr op ov qs lam
      (s.glued ++ [mtOod lam al op] ++ [mtQry regs lam al qs]) X ∧
    X.getMem (c1Slot top) = (Model.limbs (c + lam * ov + lam * lam * b)).1 ∧
    R .x23 = (Model.limbs (c + lam * ov + lam * lam * b)).2 ∧
    RunAt env X (regs .x10) G (mE (lvd regs cfg basis lv rate rest s c al rs sub) nr op ov qs lam b)

/-! ## Memory keeping the values -/

section Keep

variable {env : Env} {top : Word} {regs : Reg → Word} {cfg : Model.WhirConfigRust} {lv rate : Nat}
  {rest : List (ℕ × ℕ)} {rt : List (BitVec 8)} {c : E} {al : List E} {nb : Nat} {nr : List (BitVec 8)}
  {op : List E} {ov : E} {qs : List (BitVec 64)} {lam : E} {gl : List Model.GluedClaimRust}

/-- A vector of three words kept by a memory keeping the heap. -/
private theorem mt_sv {α : Type} {El : MachineState → Word → List α → Prop} {sz : Nat} {X Y : MachineState}
    {cap ptr len : Word} {xs : List α} (h : SV env El sz X cap ptr len nb xs)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat)
    (he : El X ptr xs → env.Live X ptr (sz * xs.length) → El Y ptr xs) : SV env El sz Y cap ptr len nb xs :=
  ⟨h.1, h.2.1, h.2.2.1, he h.2.2.2.1 h.2.2.2.2.1, by have := h.2.2.2.2.1; unfold Env.Live at *; omega,
    h.2.2.2.2.2⟩

/-- **The words `Y` keeps of `X`**: every word at or above `top - 704` but the frame words `KW` (`sp + 0x118`,
    `sp + 0x128`, `glued`'s header). -/
def MtF (top : Word) (X Y : MachineState) : Prop :=
  ∀ b : Word, top.toNat - 704 ≤ b.toNat →
    (b.toNat < top.toNat → ¬ VerifyWhirT.KW (b.toNat + 704 - top.toNat)) →
    Y.getMem b = X.getMem b

/-- `MtF` at a frame word `top + c`. -/
theorem mtF_at {X Y : MachineState} (h : MtF top X Y) (ht : 704 ≤ top.toNat) {c : Word}
    (h1 : 18446744073709550912 ≤ c.toNat) (h2 : ¬ VerifyWhirT.KW (c.toNat - 18446744073709550912)) :
    Y.getMem (top + c) = X.getMem (top + c) := by
  have e := VerifyWhirT.fr_toNat' (top := top) h1 ht
  have := c.isLt
  exact h _ (by omega) fun _ => by rwa [show (top + c).toNat + 704 - top.toNat = c.toNat - 18446744073709550912 by
    omega]

/-- A vector's buffer lies below `NEXT`, or it has no capacity. -/
private theorem mt_buf {X : MachineState} {h : Word} {sz : Nat} (hV : VecT env X h sz) :
    vecCap X h = 0#64 ∨ (vecPtr X h).toNat + sz * (vecCap X h).toNat ≤ (env.next X).toNat := by
  obtain ⟨-, ⟨-, -, hb', -⟩, -⟩ := hV
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb'
  rcases hb' with h0 | ⟨-, hl, -⟩
  · exact .inl (BitVec.eq_of_toNat_eq h0)
  · unfold Env.Live at hl; rw [Nat.mul_comm]; exact .inr hl

/-- **`MtN` kept** by a memory with `NEXT` no lower, `MtF`, keeping `alphas`' elements, the weights' bytes below
    `NEXT` and the words below `NEXT` and `glued`'s buffer, `glued`'s header carried. -/
theorem mtN_keep' {X Y : MachineState} (h : MtN env top regs cfg lv rate rest c al nb nr op ov qs lam X)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) (ht : 704 ≤ top.toNat) (hf : MtF top X Y)
    (hka : Keeps X Y (vecPtr X (hA top)) (16 * al.length))
    (hkw : ∀ b : Word, b.toNat < (env.next X).toNat → MtW top X b → Y.getMem b = X.getMem b)
    (hkr : ∀ b : Word, b.toNat < (env.next X).toNat →
      (vecCap X (hG top) = 0#64 ∨ b.toNat < (vecPtr X (hG top)).toNat) → Y.getMem b = X.getMem b)
    (hG' : FreshUp env X Y (hG top)) :
    MtN env top regs cfg lv rate rest c al nb nr op ov qs lam Y := by
  obtain ⟨hp, hEA, hal, hc2, hnr, ⟨o1, o2, o3⟩, hq, hw, ⟨b1, b2, b3⟩, hRt⟩ := h
  have k := fun (c : Word) (h1 : 18446744073709550912 ≤ c.toNat)
    (h2 : ¬ VerifyWhirT.KW (c.toNat - 18446744073709550912)) => mtF_at hf ht h1 h2
  obtain ⟨-, -, cAY, pAY, lAY⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Y
  obtain ⟨-, -, cAX, pAX, lAX⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cRY, pRY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Y
  obtain ⟨-, -, cRX, pRX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  simp only [BitVec.reduceAdd] at pAY pAX lAY lAX pRY pRX
  have cA : vecCap Y (hA top) = vecCap X (hA top) := by rw [cAY, cAX]; exact k _ (by decide) (by decide)
  have pA : vecPtr Y (hA top) = vecPtr X (hA top) := by rw [pAY, pAX]; exact k _ (by decide) (by decide)
  have lA : vecLen Y (hA top) = vecLen X (hA top) := by rw [lAY, lAX]; exact k _ (by decide) (by decide)
  have cR : vecCap Y (hR top) = vecCap X (hR top) := by rw [cRY, cRX]; exact k _ (by decide) (by decide)
  have pR : vecPtr Y (hR top) = vecPtr X (hR top) := by rw [pRY, pRX]; exact k _ (by decide) (by decide)
  have kw : ∀ (ptr len : Word) (sz : Nat), (∀ b, InRange ptr (sz * len.toNat) b → MtW top X b) →
      env.Live X ptr (sz * len.toNat) → Keeps X Y ptr (sz * len.toNat) := fun ptr len sz hm hl b hb =>
    hkw b (by unfold Env.Live at hl; unfold InRange at hb; omega) (hm b hb)
  refine ⟨hp, evec_keep hEA lA pA (by rw [← hal] at *; exact hka), hal,
    by rw [c2Slot, k _ (by decide) (by decide)]; exact hc2, Transcript.digest_keep hnr fun y h1 h2 => ?_,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · have e : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
    rw [toNat_alignToDword, e] at h1
    rw [e] at h2
    exact hf y (by omega) fun _ => by unfold VerifyWhirT.KW; omega
  · rw [k _ (by decide) (by decide), k _ (by decide) (by decide), k _ (by decide) (by decide)]
    refine mt_sv o1 hn fun he hl => he.keep ?_
    have e := o1.1; simp only [List.length_map] at e hl ⊢
    rw [← e] at hl ⊢
    exact kw _ _ 16 (fun b hb => .inl hb) hl
  · rw [k _ (by decide) (by decide)]; exact o2
  · rw [k _ (by decide) (by decide)]; exact o3
  · unfold QsF at *
    rw [k _ (by decide) (by decide), k _ (by decide) (by decide), k _ (by decide) (by decide)]
    refine mt_sv hq hn fun he hl => he.keep ?_
    have e := hq.1
    rw [← e] at hl ⊢
    exact kw _ _ 8 (fun b hb => .inr (.inl hb)) hl
  · unfold WtF at *
    rw [k _ (by decide) (by decide), k _ (by decide) (by decide), k _ (by decide) (by decide)]
    refine mt_sv hw hn fun he hl => he.keep ?_
    have e := hw.1; simp only [List.length_map] at e hl ⊢
    rw [← e] at hl ⊢
    exact kw _ _ 16 (fun b hb => .inr (.inr hb)) hl
  · rw [cA, pA]; exact b1
  · rw [cR, pR]; exact b2
  · rw [cR, pR]; exact b3.imp_right fun h => le_trans h hn
  · have e70 : Y.getMem (rpSlot top) = X.getMem (rpSlot top) := k _ (by decide) (by decide)
    show RtAt _ _ (Y.getMem (rpSlot top)) _ _ _
    rw [e70]
    have hl := rtAt_live hRt
    obtain ⟨-, bG, -⟩ := rtAt_below hRt
    have hnx := (env.next X).isLt
    refine rtAt_keep hRt hn (fun j hj => hkr _ ?_ ?_) (freshUp_eq cA pA) hG' fun _ => .inl ⟨rfl, freshUp_eq cR pR⟩
    · rw [toNat_add_ofNat (by omega)]; omega
    · rw [toNat_add_ofNat (by omega)]; exact bG.imp_right fun h => by omega

/-- `alphas`' elements lie below `NEXT`. -/
theorem mt_alive {X : MachineState} (vA : VecT env X (hA top) 16) (hE : EVecF X (hA top) al) {b : Word}
    (hb : InRange (vecPtr X (hA top)) (16 * al.length) b) : b.toNat < (env.next X).toNat := by
  have hlc : (vecLen X (hA top)).toNat ≤ (vecCap X (hA top)).toNat := by
    obtain ⟨-, -, hlc⟩ := vA; rwa [vecLen_eq] at hlc
  rw [hE.1] at hlc
  unfold InRange at hb
  rcases mt_buf vA with h0 | h0
  · have : (vecCap X (hA top)).toNat = 0 := by rw [h0]; rfl
    omega
  · omega

/-- **`MtN` kept** by a memory keeping the heap and `MtF`, `glued`'s header carried. -/
theorem mtN_keep {X Y : MachineState} (h : MtN env top regs cfg lv rate rest c al nb nr op ov qs lam X)
    (vA : VecT env X (hA top) 16) (hk : HeapKept env X Y) (ht : 704 ≤ top.toNat) (hf : MtF top X Y)
    (hG' : FreshUp env X Y (hG top)) : MtN env top regs cfg lv rate rest c al nb nr op ov qs lam Y :=
  mtN_keep' h hk.1 ht hf (fun b hb => hk.2 b (mt_alive vA h.2.1 hb)) (fun b hb _ => hk.2 b hb)
    (fun b hb _ => hk.2 b hb) hG'

/-- The headers `MtV` reads besides `MtN`'s: `glued`'s, `alphas`' and the rounds' capacity and pointer. -/
private theorem mt_hdr {X Y : MachineState} (ht : 704 ≤ top.toNat) (hf : MtF top X Y)
    (hgh : ∀ c : Word,
      (c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64) →
      Y.getMem (top + c) = X.getMem (top + c)) :
    vecCap Y (hA top) = vecCap X (hA top) ∧ vecPtr Y (hA top) = vecPtr X (hA top) ∧
      vecCap Y (hR top) = vecCap X (hR top) ∧ vecPtr Y (hR top) = vecPtr X (hR top) ∧
      vecCap Y (hG top) = vecCap X (hG top) ∧ vecPtr Y (hG top) = vecPtr X (hG top) ∧
      vecLen Y (hG top) = vecLen X (hG top) := by
  obtain ⟨-, -, cAY, pAY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Y
  obtain ⟨-, -, cAX, pAX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cRY, pRY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Y
  obtain ⟨-, -, cRX, pRX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, cGY, pGY, lGY⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Y
  obtain ⟨-, -, cGX, pGX, lGX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  simp only [BitVec.reduceAdd] at pAY pAX pRY pRX pGY pGX lGY lGX
  refine ⟨by rw [cAY, cAX]; exact mtF_at hf ht (by decide) (by decide),
    by rw [pAY, pAX]; exact mtF_at hf ht (by decide) (by decide),
    by rw [cRY, cRX]; exact mtF_at hf ht (by decide) (by decide),
    by rw [pRY, pRX]; exact mtF_at hf ht (by decide) (by decide),
    by rw [cGY, cGX]; exact hgh _ (.inl rfl), by rw [pGY, pGX]; exact hgh _ (.inr (.inl rfl)),
    by rw [lGY, lGX]; exact hgh _ (.inr (.inr rfl))⟩

/-- The root's digest kept by `MtF`, the root at or above `top`, aligned. -/
private theorem mt_root {X Y : MachineState} {a : Word} {d : List (BitVec 8)} (hd : DigestAt X a d)
    (hf : MtF top X Y) (hro : top.toNat ≤ a.toNat) (hra : a.toNat % 8 = 0) : DigestAt Y a d :=
  Transcript.digest_keep hd fun y h1 _ => hf y (by rw [toNat_alignToDword] at h1; omega)
    fun h => by rw [toNat_alignToDword] at h1; omega

/-- **`MtV` kept** by a memory keeping the heap, `MtF` and `glued`'s header. -/
theorem mtV_keep {X Y : MachineState} (h : MtV env top regs cfg lv rate rest rt c al nb nr op ov qs lam gl X)
    (vA : VecT env X (hA top) 16) (vG : VecT env X (hG top) 80) (hk : HeapKept env X Y) (ht : 704 ≤ top.toNat)
    (hro : top.toNat ≤ (regs .x15).toNat) (hra : (regs .x15).toNat % 8 = 0) (hf : MtF top X Y)
    (hgh : ∀ c : Word,
      (c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64) →
      Y.getMem (top + c) = X.getMem (top + c)) :
    MtV env top regs cfg lv rate rest rt c al nb nr op ov qs lam gl Y := by
  obtain ⟨hN, hRG, hwg, hwa⟩ := h
  obtain ⟨cA, pA, cR, pR, cG, pG, lG⟩ := mt_hdr ht hf hgh
  refine ⟨mtN_keep hN vA hk ht hf (freshUp_eq cG pG), by unfold ApartV at hRG ⊢; rw [cR, pR, cG, pG]; exact hRG,
    wg_heap hwg vG hk pG lG cG (by rw [cA, pA]; exact gAp_keep (wg_get hwg).2.1 (wg_get hwg).1 vG hk pG) pR cR
      (mt_root (wg_get hwg).2.2.2 hf hro hra), ?_⟩
  unfold MtWA MtW at hwa ⊢
  rw [mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide),
    mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide),
    mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide), pG, cG]
  exact hwa

/-- An address `a + x + y` is `a + (x + y)`. -/
theorem mt_add (a : Word) (x y : Nat) : a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

/-- **A vector header moved**: its three words copied from `p` to `p'`, its elements kept. -/
private theorem mt_vec_move {α : Type} {El : MachineState → Word → List α → Prop} {X Y : MachineState}
    {a a' ptr : Word} {f cap : Nat} {xs : List α} (h : VecAt El X (a + BitVec.ofNat 64 f) ptr cap xs)
    (hw : ∀ k, k < 3 → Y.getMem (a' + BitVec.ofNat 64 (f + 8 * k)) = X.getMem (a + BitVec.ofNat 64 (f + 8 * k)))
    (he : El X ptr xs → El Y ptr xs) : VecAt El Y (a' + BitVec.ofNat 64 f) ptr cap xs := by
  have g := fun k (hk : k < 3) (o : Nat) (ho : o = 8 * k) =>
    show Y.getMem (a' + BitVec.ofNat 64 f + BitVec.ofNat 64 o) =
      X.getMem (a + BitVec.ofNat 64 f + BitVec.ofNat 64 o) by rw [mt_add, mt_add, ho]; exact hw k hk
  exact ⟨by rw [← h.ptr_eq]; exact g 1 (by decide) _ rfl, by rw [← h.cap_eq]; exact g 0 (by decide) _ rfl,
    by rw [← h.len_eq]; exact g 2 (by decide) _ rfl, h.len_le, h.cap_lt, he h.elems⟩

/-- **A glued claim moved**: its ten words copied from `a` to `a'`, its weight's buffers kept, `NEXT` no lower; its
    buffers the same. -/
theorem mt_gca_move {X Y : MachineState} {a a' : Word} {g : Model.GluedClaimRust} (h : GluedClaimAt env X a g)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) (hkb : ∀ b, WFoot X a g.weight b → Y.getMem b = X.getMem b)
    (hw : ∀ c, c ≤ 72 → c % 8 = 0 → Y.getMem (a' + BitVec.ofNat 64 c) = X.getMem (a + BitVec.ofNat 64 c)) :
    GluedClaimAt env Y a' g ∧ ∀ b, WFoot Y a' g.weight b ↔ WFoot X a g.weight b := by
  obtain ⟨hs, hfs, hgw⟩ := h
  have hv : ∀ f, f + 16 ≤ 72 → f % 8 = 0 →
      ∀ k, k < 3 → Y.getMem (a' + BitVec.ofNat 64 (f + 8 * k)) = X.getMem (a + BitVec.ofNat 64 (f + 8 * k)) :=
    fun f hf h8 k hk => hw _ (by omega) (by omega)
  have hpt : ∀ f, f + 16 ≤ 72 → f % 8 = 0 →
      vecPtr Y (a' + BitVec.ofNat 64 f) = vecPtr X (a + BitVec.ofNat 64 f) :=
    fun f hf h8 => by
      unfold vecPtr; rw [mt_add, mt_add]; exact hw _ (by simp only [Layouts.Vec.ptr]; omega)
        (by simp only [Layouts.Vec.ptr]; omega)
  have hlv : ∀ ptr n, env.Live X ptr n → env.Live Y ptr n := fun _ _ hl => by unfold Env.Live at *; omega
  refine ⟨⟨?_, by rw [hw _ (by decide) (by decide)]; exact hfs, ?_⟩, ?_⟩
  · simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.GluedClaim.scalar, mt_add] at hs ⊢
    rw [hw _ (by decide) (by decide), hw _ (by decide) (by decide)]; exact hs
  · cases hw' : g.weight with
    | ood point =>
      rw [hw'] at hgw hkb
      obtain ⟨ht, ptr, cap, hvc, hl⟩ := hgw
      refine ⟨by rw [hw _ (by decide) (by decide)]; exact ht, ptr, cap,
        mt_vec_move hvc (hv _ (by decide) (by decide)) fun e => e.keep fun b hb => hkb b ?_, hlv _ _ hl⟩
      simp only [WFoot, Layouts.GluedWeight.Ood.f0]; rw [hvc.ptr_eq]; simpa [Layouts.E.byteSize] using hb
    | queries ml q qw =>
      rw [hw'] at hgw hkb
      obtain ⟨ht, ⟨p1, c1, v1, l1⟩, ⟨p2, c2, v2, l2⟩⟩ := hgw
      refine ⟨by rw [hw _ (by decide) (by decide)]; exact ht,
        ⟨p1, c1, mt_vec_move v1 (hv _ (by decide) (by decide)) fun e => e.keep fun b hb => hkb b ?_, hlv _ _ l1⟩,
        p2, c2, mt_vec_move v2 (hv _ (by decide) (by decide)) fun e => e.keep fun b hb => hkb b ?_, hlv _ _ l2⟩
      · simp only [WFoot, Layouts.GluedWeight.Queries.queries]; rw [v1.ptr_eq]; exact .inl hb
      · simp only [WFoot, Layouts.GluedWeight.Queries.query_weights]; rw [v2.ptr_eq]
        exact .inr (by simpa [Layouts.E.byteSize] using hb)
  · intro b
    cases g.weight with
    | ood point => simp only [WFoot]; rw [hpt _ (by decide) (by decide)]
    | queries ml q qw => simp only [WFoot]; rw [hpt _ (by decide) (by decide), hpt _ (by decide) (by decide)]

/-- **A slot below a vector's length**: its address, the buffer below `NEXT`, the slot below the capacity. -/
theorem mt_slot {X : MachineState} {h : Word} {j : Nat} (hV : VecT env X h 80) (hj : j < (vecLen X h).toNat) :
    (vecPtr X h + BitVec.ofNat 64 (80 * j)).toNat = (vecPtr X h).toNat + 80 * j ∧
      (vecPtr X h).toNat + 80 * (vecCap X h).toNat ≤ (env.next X).toNat ∧ j < (vecCap X h).toNat := by
  have hlc : (vecLen X h).toNat ≤ (vecCap X h).toNat := by
    obtain ⟨-, -, hlc⟩ := hV; rwa [vecLen_eq] at hlc
  have hnx := (env.next X).isLt
  rcases mt_buf hV with h0 | hb
  · rw [h0] at hlc; simp at hlc; omega
  · exact ⟨toNat_add_ofNat (by omega), hb, by omega⟩

/-- The weights' buffers `MtWA` reads lie below `NEXT`. -/
theorem mt_wlive {X : MachineState} (hN : MtN env top regs cfg lv rate rest c al nb nr op ov qs lam X)
    {b : Word} (hb : MtW top X b) : b.toNat < (env.next X).toNat := by
  obtain ⟨-, -, -, -, -, ⟨o1, -⟩, q1, w1, -⟩ := hN
  obtain ⟨o1, -, -, -, o5, -⟩ := o1
  obtain ⟨q1, -, -, -, q5, -⟩ := q1
  obtain ⟨w1, -, -, -, w5, -⟩ := w1
  unfold Env.Live at o5 q5 w5
  simp only [List.length_map] at o1 o5 w1 w5
  unfold MtW InRange at hb
  omega

/-- **`MtV` across `glued`'s grow**: the claims' words copied into a buffer at or above `NEXT`, the heap and `MtF`
    kept, `glued`'s length the same. -/
theorem mtV_grow {X Y : MachineState} (h : MtV env top regs cfg lv rate rest rt c al nb nr op ov qs lam gl X)
    (vA : VecT env X (hA top) 16) (vG' : VecT env Y (hG top) 80)
    (hk : HeapKept env X Y) (ht : 704 ≤ top.toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hra : (regs .x15).toNat % 8 = 0) (hf : MtF top X Y) (hl : vecLen Y (hG top) = vecLen X (hG top))
    (hfr : (env.next X).toNat ≤ (vecPtr Y (hG top)).toNat)
    (hw : ∀ j, j < (vecLen X (hG top)).toNat → ∀ c, c ≤ 72 → c % 8 = 0 →
      Y.getMem (vecPtr Y (hG top) + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c) =
        X.getMem (vecPtr X (hG top) + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c)) :
    MtV env top regs cfg lv rate rest rt c al nb nr op ov qs lam gl Y := by
  obtain ⟨hN, -, hwg, -⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := wg_get hwg
  have hgo := wg_own hwg
  obtain ⟨-, -, cAY, pAY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Y
  obtain ⟨-, -, cAX, pAX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cRY, pRY, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Y
  obtain ⟨-, -, cRX, pRX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  simp only [BitVec.reduceAdd] at pAY pAX pRY pRX
  have cA : vecCap Y (hA top) = vecCap X (hA top) := by rw [cAY, cAX]; exact mtF_at hf ht (by decide) (by decide)
  have pA : vecPtr Y (hA top) = vecPtr X (hA top) := by rw [pAY, pAX]; exact mtF_at hf ht (by decide) (by decide)
  have cR : vecCap Y (hR top) = vecCap X (hR top) := by rw [cRY, cRX]; exact mtF_at hf ht (by decide) (by decide)
  have pR : vecPtr Y (hR top) = vecPtr X (hR top) := by rw [pRY, pRX]; exact mtF_at hf ht (by decide) (by decide)
  have bA := mt_buf vA
  have bR := hN.2.2.2.2.2.2.2.2.1.2.2
  have mv := fun j (hj : j < gl.length) => mt_gca_move (g1.2 j hj) hk.1
    (fun b hb => hk.2 b (wfoot_lt (g1.2 j hj).2.2 hb)) (hw j (by rw [g1.1]; exact hj))
  have hs := fun j (hj : j < gl.length) => mt_slot vG' (j := j) (by rw [hl, g1.1]; exact hj)
  have hfoot : ∀ j (hj : j < gl.length) b, WFoot Y (vecPtr Y (hG top) + BitVec.ofNat 64 (80 * j)) gl[j].weight b →
      b.toNat < (env.next X).toNat := fun j hj b hb => wfoot_lt (g1.2 j hj).2.2 (((mv j hj).2 b).1 hb)
  refine ⟨mtN_keep hN vA hk ht hf (.inr hfr), ?_, wg_of ⟨by rw [hl]; exact g1.1, fun j hj => (mv j hj).1⟩ ?_ ?_
    (mt_root g4 hf hro hra) ?_ (wg_small hwg), ?_⟩
  · unfold ApartV; rw [cR, pR]
    rcases bR with h0 | h0
    · exact .inl h0
    · exact .inr (.inr (.inl (by omega)))
  · intro j hj b hb hin
    rw [cA, pA] at hin
    rcases hb with hb | hb
    · unfold InRange at hb hin; rw [(hs j hj).1] at hb
      rcases bA with h0 | h0
      · rw [h0] at hin; simp at hin; omega
      · omega
    · exact g2 j hj b (.inr (((mv j hj).2 b).1 hb)) hin
  · intro j hj b hb hin
    rw [cR, pR] at hin
    rcases hb with hb | hb
    · unfold InRange at hb hin; rw [(hs j hj).1] at hb
      rcases bR with h0 | h0
      · rw [h0] at hin; simp at hin; omega
      · omega
    · exact g3 j hj b (.inr (((mv j hj).2 b).1 hb)) hin
  · intro j hj b hb hin
    have := hfoot j hj b hb
    unfold InRange at hin; omega
  · intro b hb hin
    unfold MtW at hb
    rw [mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide),
      mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide),
      mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide)] at hb
    have := mt_wlive hN hb
    unfold InRange at hin; omega

/-- The weights' bytes lie at or above `nb`. -/
theorem mt_wnb {X : MachineState} (hN : MtN env top regs cfg lv rate rest c al nb nr op ov qs lam X) {b : Word}
    (hb : MtW top X b) : nb ≤ b.toNat := by
  obtain ⟨-, -, -, -, -, ⟨o1, -⟩, q1, w1, -⟩ := hN
  obtain ⟨o1, o2, -, -, -, o6⟩ := o1
  obtain ⟨q1, q2, -, -, -, q6⟩ := q1
  obtain ⟨w1, w2, -, -, -, w6⟩ := w1
  simp only [List.length_map] at o1 o2 w1 w2
  unfold MtW InRange at hb
  omega

/-- **`WG` across a push into `glued`'s room**: the old claims kept (their bytes and buffers miss the new slot), the
    new claim `g` at the slot, its buffers the weights'. -/
theorem mt_wg_push {X Z : MachineState} {g : Model.GluedClaimRust}
    (h : MtV env top regs cfg lv rate rest rt c al nb nr op ov qs lam gl X) (vG : VecT env X (hG top) 80)
    (hag : ApartV X (hA top) 16 (hG top) 80) (ht : 704 ≤ top.toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hra : (regs .x15).toNat % 8 = 0) (hlt : (vecLen X (hG top)).toNat < (vecCap X (hG top)).toNat)
    (hn : (env.next X).toNat ≤ (env.next Z).toNat)
    (hkz : ∀ b : Word, b.toNat < (env.next X).toNat →
      ¬ InRange (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)) 80 b →
      Z.getMem b = X.getMem b) (hf : MtF top X Z)
    (hgh : ∀ c : Word, (c = 18446744073709551320#64 ∨ c = 18446744073709551328#64) →
      Z.getMem (top + c) = X.getMem (top + c))
    (hl : (vecLen Z (hG top)).toNat = (vecLen X (hG top)).toNat + 1)
    (hg : GluedClaimAt env Z (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)) g)
    (hgw : ∀ b, WFoot Z (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)) g.weight b →
      MtW top X b) (hsm : GSmall [g]) :
    WG env top (regs .x15) (gl ++ [g]) rt Z := by
  obtain ⟨hN, hRG, hwg, hwa⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := wg_get hwg
  have hgo := wg_own hwg
  obtain ⟨-, -, cAZ, pAZ, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 Z
  obtain ⟨-, -, cAX, pAX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  obtain ⟨-, -, cRZ, pRZ, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Z
  obtain ⟨-, -, cRX, pRX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, cGZ, pGZ, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Z
  obtain ⟨-, -, cGX, pGX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  simp only [BitVec.reduceAdd] at pAZ pAX pRZ pRX pGZ pGX
  have cA : vecCap Z (hA top) = vecCap X (hA top) := by rw [cAZ, cAX]; exact mtF_at hf ht (by decide) (by decide)
  have pA : vecPtr Z (hA top) = vecPtr X (hA top) := by rw [pAZ, pAX]; exact mtF_at hf ht (by decide) (by decide)
  have cR : vecCap Z (hR top) = vecCap X (hR top) := by rw [cRZ, cRX]; exact mtF_at hf ht (by decide) (by decide)
  have pR : vecPtr Z (hR top) = vecPtr X (hR top) := by rw [pRZ, pRX]; exact mtF_at hf ht (by decide) (by decide)
  have cG : vecCap Z (hG top) = vecCap X (hG top) := by rw [cGZ, cGX]; exact hgh _ (.inl rfl)
  have pG : vecPtr Z (hG top) = vecPtr X (hG top) := by rw [pGZ, pGX]; exact hgh _ (.inr rfl)
  have hnx := (env.next X).isLt
  have hb := mt_buf vG
  have hbG : (vecPtr X (hG top)).toNat + 80 * (vecCap X (hG top)).toNat ≤ (env.next X).toNat := by
    rcases hb with h0 | h0
    · have : (vecCap X (hG top)).toNat = 0 := by rw [h0]; rfl
      omega
    · exact h0
  have hn1 := g1.1
  have ea : (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)).toNat =
      (vecPtr X (hG top)).toNat + 80 * (vecLen X (hG top)).toNat := toNat_add_ofNat (by omega)
  have ej : ∀ j, j < gl.length → (vecPtr X (hG top) + BitVec.ofNat 64 (80 * j)).toNat =
      (vecPtr X (hG top)).toNat + 80 * j := fun j hj => toNat_add_ofNat (by omega)
  -- The slot lies in `glued`'s buffer.
  have hsl : ∀ b : Word, InRange (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)) 80 b →
      InRange (vecPtr X (hG top)) (80 * (vecCap X (hG top)).toNat) b := fun b hb => by
    unfold InRange at hb ⊢; rw [ea] at hb; omega
  have mv : ∀ j (hj : j < gl.length), GluedClaimAt env Z (vecPtr X (hG top) + BitVec.ofNat 64 (80 * j)) gl[j] ∧
      ∀ b, WFoot Z (vecPtr X (hG top) + BitVec.ofNat 64 (80 * j)) gl[j].weight b ↔
        WFoot X (vecPtr X (hG top) + BitVec.ofNat 64 (80 * j)) gl[j].weight b := fun j hj =>
    mt_gca_move (g1.2 j hj) hn (fun b hb => hkz b (wfoot_lt (g1.2 j hj).2.2 hb)
      fun hin => hgo j hj b hb (hsl b hin)) fun c hc _ => by
        have e : (vecPtr X (hG top) + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c).toNat =
            (vecPtr X (hG top)).toNat + 80 * j + c := by rw [toNat_add_ofNat (by rw [ej j hj]; omega), ej j hj]
        exact hkz _ (by rw [e]; omega) fun hin => by unfold InRange at hin; rw [ea, e] at hin; omega
  have hglen : (vecLen X (hG top)).toNat = gl.length := hn1
  have hnew : vecPtr Z (hG top) + BitVec.ofNat 64 (80 * gl.length) =
      vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat) := by rw [pG, hglen]
  apply wg_of
  · refine ⟨by rw [hl, hn1, List.length_append, List.length_singleton], fun j hj => ?_⟩
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getElem_append_left hj, pG]; exact (mv j hj).1
    · rw [List.getElem_append_right (Nat.le_refl _)]; simp only [Nat.sub_self, List.getElem_singleton]
      rw [hnew]; exact hg
  · intro j hj b hb hin
    rw [cA, pA] at hin
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getElem_append_left hj, pG] at hb
      exact g2 j hj b (hb.imp id fun hw => ((mv j hj).2 b).1 hw) hin
    · rw [List.getElem_append_right (Nat.le_refl _)] at hb; simp only [Nat.sub_self, List.getElem_singleton] at hb
      rw [hnew] at hb
      rcases hb with hb | hb
      · have := hsl b hb
        unfold ApartV Apart at hag
        unfold InRange at this hin
        rcases hag with h0 | h0 | h0
        · have : (vecCap X (hA top)).toNat = 0 := by rw [h0]; rfl
          omega
        · have : (vecCap X (hG top)).toNat = 0 := by rw [h0]; rfl
          omega
        · omega
      · have h1 := mt_wnb hN (hgw b hb)
        have h2 := hN.2.2.2.2.2.2.2.2.1.1
        unfold InRange at hin
        rcases h2 with h0 | h0
        · have : (vecCap X (hA top)).toNat = 0 := by rw [h0]; rfl
          omega
        · omega
  · intro j hj b hb hin
    rw [cR, pR] at hin
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getElem_append_left hj, pG] at hb
      exact g3 j hj b (hb.imp id fun hw => ((mv j hj).2 b).1 hw) hin
    · rw [List.getElem_append_right (Nat.le_refl _)] at hb; simp only [Nat.sub_self, List.getElem_singleton] at hb
      rw [hnew] at hb
      rcases hb with hb | hb
      · have := hsl b hb
        unfold ApartV Apart at hRG
        unfold InRange at this hin
        rcases hRG with h0 | h0 | h0
        · have : (vecCap X (hR top)).toNat = 0 := by rw [h0]; rfl
          omega
        · have : (vecCap X (hG top)).toNat = 0 := by rw [h0]; rfl
          omega
        · omega
      · have h1 := mt_wnb hN (hgw b hb)
        have h2 := hN.2.2.2.2.2.2.2.2.1.2.1
        unfold InRange at hin
        rcases h2 with h0 | h0
        · have : (vecCap X (hR top)).toNat = 0 := by rw [h0]; rfl
          omega
        · omega
  · exact mt_root g4 hf hro hra
  · intro j hj b hb
    rw [cG, pG]
    rw [List.length_append, List.length_singleton] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [List.getElem_append_left hj, pG] at hb
      exact hgo j hj b (((mv j hj).2 b).1 hb)
    · rw [List.getElem_append_right (Nat.le_refl _)] at hb; simp only [Nat.sub_self, List.getElem_singleton] at hb
      rw [hnew] at hb
      exact hwa b (hgw b hb)
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact wg_small hwg x hx
    · exact hsm x hx

/-- **`MtV` across a push into `glued`'s room**: `mt_wg_push`, the rest kept. -/
theorem mtV_push {X Z : MachineState} {g : Model.GluedClaimRust}
    (h : MtV env top regs cfg lv rate rest rt c al nb nr op ov qs lam gl X) (vA : VecT env X (hA top) 16)
    (vG : VecT env X (hG top) 80) (hag : ApartV X (hA top) 16 (hG top) 80) (ht : 704 ≤ top.toNat)
    (hro : top.toNat ≤ (regs .x15).toNat) (hra : (regs .x15).toNat % 8 = 0)
    (hlt : (vecLen X (hG top)).toNat < (vecCap X (hG top)).toNat)
    (hn : (env.next X).toNat ≤ (env.next Z).toNat)
    (hkz : ∀ b : Word, b.toNat < (env.next X).toNat →
      ¬ InRange (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)) 80 b →
      Z.getMem b = X.getMem b) (hf : MtF top X Z)
    (hgh : ∀ c : Word, (c = 18446744073709551320#64 ∨ c = 18446744073709551328#64) →
      Z.getMem (top + c) = X.getMem (top + c))
    (hl : (vecLen Z (hG top)).toNat = (vecLen X (hG top)).toNat + 1)
    (hg : GluedClaimAt env Z (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)) g)
    (hgw : ∀ b, WFoot Z (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)) g.weight b →
      MtW top X b) (hsm : GSmall [g]) :
    MtV env top regs cfg lv rate rest rt c al nb nr op ov qs lam (gl ++ [g]) Z := by
  have hW := mt_wg_push h vG hag ht hro hra hlt hn hkz hf hgh hl hg hgw hsm
  obtain ⟨hN, hRG, -, hwa⟩ := h
  obtain ⟨-, -, cRZ, pRZ, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 Z
  obtain ⟨-, -, cRX, pRX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, cGZ, pGZ, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 Z
  obtain ⟨-, -, cGX, pGX, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 X
  simp only [BitVec.reduceAdd] at pRZ pRX pGZ pGX
  have cR : vecCap Z (hR top) = vecCap X (hR top) := by rw [cRZ, cRX]; exact mtF_at hf ht (by decide) (by decide)
  have pR : vecPtr Z (hR top) = vecPtr X (hR top) := by rw [pRZ, pRX]; exact mtF_at hf ht (by decide) (by decide)
  have cG : vecCap Z (hG top) = vecCap X (hG top) := by rw [cGZ, cGX]; exact hgh _ (.inl rfl)
  have pG : vecPtr Z (hG top) = vecPtr X (hG top) := by rw [pGZ, pGX]; exact hgh _ (.inr rfl)
  have hnx := (env.next X).isLt
  have hbG := mt_buf vG
  have hsl : ∀ b : Word, InRange (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)) 80 b →
      InRange (vecPtr X (hG top)) (80 * (vecCap X (hG top)).toNat) b := fun b hb => by
    rcases hbG with h0 | h0
    · have : (vecCap X (hG top)).toNat = 0 := by rw [h0]; rfl
      omega
    · have ea : (vecPtr X (hG top) + BitVec.ofNat 64 (80 * (vecLen X (hG top)).toNat)).toNat =
          (vecPtr X (hG top)).toNat + 80 * (vecLen X (hG top)).toNat := toNat_add_ofNat (by omega)
      unfold InRange at hb ⊢; rw [ea] at hb; omega
  have hRG' : ApartV Z (hR top) 32 (hG top) 80 := by unfold ApartV at hRG ⊢; rw [cR, pR, cG, pG]; exact hRG
  refine ⟨mtN_keep' hN hn ht hf (fun b hb => hkz b (mt_alive vA hN.2.1 hb) fun hin => ?_)
    (fun b hb hw => hkz b hb fun hin => hwa b hw (hsl b hin))
    (fun b hb hlo => hkz b hb fun hin => by
      have h1 := hsl b hin
      unfold InRange at h1
      rcases hlo with h0 | h0
      · rw [h0] at hlt; simp at hlt
      · omega) (freshUp_eq cG pG), hRG', hW, ?_⟩
  · have h1 := hsl b hin
    have hlc : (vecLen X (hA top)).toNat ≤ (vecCap X (hA top)).toNat := by
      obtain ⟨-, -, hlc⟩ := vA; rwa [vecLen_eq] at hlc
    rw [hN.2.1.1] at hlc
    unfold ApartV Apart at hag
    unfold InRange at hb h1
    rcases hag with h0 | h0 | h0
    · have : (vecCap X (hA top)).toNat = 0 := by rw [h0]; rfl
      omega
    · have : (vecCap X (hG top)).toNat = 0 := by rw [h0]; rfl
      omega
    · omega
  · unfold MtWA MtW at hwa ⊢
    rw [mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide),
      mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide),
      mtF_at hf ht (by decide) (by decide), mtF_at hf ht (by decide) (by decide), pG, cG]
    exact hwa

/-- A word is the number it holds. -/
theorem mt_ofNat {w : Word} {n : Nat} (h : w.toNat = n) : w = BitVec.ofNat 64 n :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, ← h, Nat.mod_eq_of_lt w.isLt])

/-- **The `Ood` claim at `a`** from its ten words: the niche tag, the OOD point's header as `X`'s frame holds it,
    `lambda`, `alphas.len()`; its point's elements kept. Its buffers are the weights'. -/
theorem mt_ood_at {X Z : MachineState} {a : Word} (hN : MtN env top regs cfg lv rate rest c al nb nr op ov qs lam X)
    (hn : (env.next X).toNat ≤ (env.next Z).toNat) (hkw : ∀ b, MtW top X b → Z.getMem b = X.getMem b)
    (w0 : Z.getMem a = 18446744073709551615#64)
    (w8 : Z.getMem (a + 8#64) = X.getMem (top + 18446744073709550968#64))
    (w16 : Z.getMem (a + 16#64) = X.getMem (top + 18446744073709550992#64))
    (w24 : Z.getMem (a + 24#64) = X.getMem (top + 18446744073709551000#64))
    (w56 : Z.getMem (a + 56#64) = (Model.limbs lam).1) (w64 : Z.getMem (a + 64#64) = (Model.limbs lam).2)
    (w72 : (Z.getMem (a + 72#64)).toNat = al.length) :
    GluedClaimAt env Z a (mtOod lam al op) ∧ ∀ b, WFoot Z a (mtOod lam al op).weight b → MtW top X b := by
  obtain ⟨⟨o1, o2, o3, o4, o5, -⟩, -⟩ := hN.2.2.2.2.2.1
  simp only [List.length_map] at o1 o5 o2
  have ep : vecPtr Z (a + BitVec.ofNat 64 Layouts.GluedWeight.Ood.f0) = X.getMem (top + 18446744073709550992#64) := by
    unfold vecPtr; rw [mt_add]; exact w16
  refine ⟨⟨?_, mt_ofNat w72, ?_⟩, fun b hb => ?_⟩
  · simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.GluedClaim.scalar, mt_add]
    exact ⟨w56, w64⟩
  · refine ⟨by simpa using w0, _, (X.getMem (top + 18446744073709550968#64)).toNat, ⟨ep, ?_, ?_,
      by simpa using o2, o3, ?_⟩, ?_⟩
    · unfold vecCap; rw [mt_add]; exact w8.trans (mt_ofNat rfl)
    · unfold vecLen; rw [mt_add]; exact w24.trans (mt_ofNat (by simpa using o1))
    · exact o4.keep fun b hb => hkw b (.inl (by
        unfold InRange at hb ⊢; simp only [List.length_map, Layouts.E.byteSize] at hb; omega))
    · unfold Env.Live at o5 ⊢; simp only [Layouts.E.byteSize]; omega
  · simp only [WFoot, ep] at hb
    unfold MtW InRange at *; omega

/-- **The `Queries` claim at `a`** from its ten words: the queries' and the query weights' headers as `X`'s frame
    holds them, `mu`, `lambda^2`, `alphas.len()`; their elements kept. Its buffers are the weights'. -/
theorem mt_qry_at {X Z : MachineState} {a : Word} (hN : MtN env top regs cfg lv rate rest c al nb nr op ov qs lam X)
    (hn : (env.next X).toNat ≤ (env.next Z).toNat) (hkw : ∀ b, MtW top X b → Z.getMem b = X.getMem b)
    (w0 : Z.getMem a = X.getMem (top + 18446744073709550960#64))
    (w8 : Z.getMem (a + 8#64) = X.getMem (top + 18446744073709550936#64))
    (w16 : Z.getMem (a + 16#64) = X.getMem (top + 18446744073709550928#64))
    (w24 : Z.getMem (a + 24#64) = X.getMem (top + 18446744073709551488#64))
    (w32 : Z.getMem (a + 32#64) = X.getMem (top + 18446744073709551496#64))
    (w40 : Z.getMem (a + 40#64) = X.getMem (top + 18446744073709551504#64))
    (w48 : (Z.getMem (a + 48#64)).toNat = LOf regs - al.length)
    (w56 : Z.getMem (a + 56#64) = (Model.limbs (lam * lam)).1)
    (w64 : Z.getMem (a + 64#64) = (Model.limbs (lam * lam)).2)
    (w72 : (Z.getMem (a + 72#64)).toNat = al.length) :
    GluedClaimAt env Z a (mtQry regs lam al qs) ∧
      ∀ b, WFoot Z a (mtQry regs lam al qs).weight b → MtW top X b := by
  obtain ⟨q1, q2, q3, q4, q5, -⟩ := hN.2.2.2.2.2.2.1
  obtain ⟨u1, u2, u3, u4, u5, -⟩ := hN.2.2.2.2.2.2.2.1
  rw [List.length_map] at u2 u5
  have e1 : vecPtr Z (a + BitVec.ofNat 64 Layouts.GluedWeight.Queries.queries) =
      X.getMem (top + 18446744073709550936#64) := by unfold vecPtr; rw [mt_add]; exact w8
  have e2 : vecPtr Z (a + BitVec.ofNat 64 Layouts.GluedWeight.Queries.query_weights) =
      X.getMem (top + 18446744073709551496#64) := by unfold vecPtr; rw [mt_add]; exact w32
  refine ⟨⟨?_, mt_ofNat w72, ?_, ?_, ?_⟩, fun b hb => ?_⟩
  · simp only [EAt, Layouts.E.c0, Layouts.E.c1, Layouts.GluedClaim.scalar, mt_add]
    exact ⟨w56, w64⟩
  · exact mt_ofNat w48
  · refine ⟨_, (X.getMem (top + 18446744073709550960#64)).toNat, ⟨e1, ?_, ?_, q2, q3, ?_⟩, ?_⟩
    · unfold vecCap; rw [mt_add]; show Z.getMem (a + 0#64) = _; rw [BitVec.add_zero]; exact w0.trans (mt_ofNat rfl)
    · unfold vecLen; rw [mt_add]; exact w16.trans (mt_ofNat q1)
    · exact q4.keep fun b hb => hkw b (.inr (.inl (by unfold InRange at hb ⊢; omega)))
    · unfold Env.Live at q5 ⊢; omega
  · refine ⟨_, (X.getMem (top + 18446744073709551488#64)).toNat, ⟨e2, ?_, ?_, by simpa using u2, u3, ?_⟩, ?_⟩
    · unfold vecCap; rw [mt_add]; exact w24.trans (mt_ofNat rfl)
    · unfold vecLen; rw [mt_add]; exact w40.trans (mt_ofNat u1)
    · exact u4.keep fun b hb => hkw b (.inr (.inr (by rw [u1]; exact hb)))
    · unfold Env.Live at u5 ⊢; simp only [Layouts.E.byteSize]; omega
  · simp only [WFoot, e1, e2] at hb
    rw [List.length_map] at u1
    unfold MtW InRange at *; omega

/-- **The values at the query loop's end** (`QEF`'s) as `MtV`, at the glued claims and root of the locals `s`. -/
theorem mtV_of {M : MachineState} {s : Model.WhirLocals} {rs : List FoldRound}
    (hL : LvC env top regs cfg lv s rate rest c al rs nb M) (hd : DigestAt M (top + 18446744073709551368#64) nr)
    (ho : OodF env M top nb op ov) (hq : QsF env M top nb qs) (hw : WtF env M top nb (qwOf lam qs))
    (hal : (vecLen M (hA top)).toNat = aOf (LOf regs) lv + FOf (LOf regs) lv) (vR : VecT env M (hR top) 32)
    (hrg : ApartV M (hR top) 32 (hG top) 80) :
    MtV env top regs cfg lv rate rest s.currentRoot c al nb nr op ov qs lam s.glued M := by
  obtain ⟨⟨hp, hEA, -, -, -, hwg, hRt⟩, hc2, b1, b2, b3⟩ := hL
  have hN : MtN env top regs cfg lv rate rest c al nb nr op ov qs lam M :=
    ⟨hp, hEA, by rw [← hEA.1, hal], hc2, hd, ho, hq, hw, ⟨b1, b2, mt_buf vR⟩, hRt⟩
  refine ⟨hN, hrg, hwg, fun b hb hin => ?_⟩
  have := mt_wnb hN hb
  unfold InRange at hin
  rcases b3 with h0 | h0
  · have : (vecCap M (hG top)).toNat = 0 := by rw [h0]; rfl
    omega
  · omega

end Keep

/-! ## The run -/

/-- **The run kept** by a memory keeping the heap below `NEXT` and the words at or above `top`. -/
theorem mt_run_keep {env : Env} {M M' : MachineState} {a top : Word} {G : Option (Unit × Model.TState)}
    {k : Model.TM Unit} (h : RunAt env M a G k) (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64)
    (hta : top.toNat ≤ a.toNat) (hq : ProofSafe env M top a) (hn : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat ∨ top.toNat ≤ b.toNat → M'.getMem b = M.getMem b) :
    RunAt env M' a G k := by
  obtain ⟨tk, hG, ht⟩ := h
  exact ⟨tk, hG, tr_keep ht ha hta hq hn hk⟩

/-- **The run kept** by a memory keeping the heap, the transcript's bytes and its proof's. -/
theorem mt_run_tr {env : Env} {M M' : MachineState} {a : Word} {G : Option (Unit × Model.TState)}
    {k : Model.TM Unit} (h : RunAt env M a G k) (ha : a.toNat + Layouts.Transcript.byteSize < 2 ^ 64)
    (hk : HeapKept env M M') (ht : Keeps M M' a Layouts.Transcript.byteSize)
    (hq : Keeps M M' (M.getMem (a + BitVec.ofNat 64 Layouts.Transcript.proof)) Layouts.Proof.byteSize) :
    RunAt env M' a G k := by
  obtain ⟨tk, hG, htk⟩ := h
  exact ⟨tk, hG, htk.keep ha ht hq hk⟩

/-- **A digest copied** byte by byte from `src` to `dst`. -/
theorem mt_digest_copy {M X : MachineState} {dst src : Word} {d : List (BitVec 8)} (hd : DigestAt M src d)
    (hw : dst.toNat + 32 < 2 ^ 64)
    (hc : ∀ k, k < 32 → X.getByte (dst + BitVec.ofNat 64 k) = M.getByte (src + BitVec.ofNat 64 k)) :
    DigestAt X dst d := by
  obtain ⟨hl, -, hb⟩ := hd
  simp only [Layouts.Digest.byteSize] at hl
  exact ⟨hl, by omega, fun k hk => by rw [hc k (by omega)]; exact hb k hk⟩

/-- **`WG` at a new root's digest** by a memory keeping the heap and the headers `WG` reads. -/
theorem mt_wg_root {env : Env} {top root : Word} {gs : List Model.GluedClaimRust} {rt rt' : List (BitVec 8)}
    {M X : MachineState} (h : WG env top root gs rt M) (hV : VecT env M (hG top) 80) (hk : HeapKept env M X)
    (gp : vecPtr X (hG top) = vecPtr M (hG top)) (gl : vecLen X (hG top) = vecLen M (hG top))
    (gc : vecCap X (hG top) = vecCap M (hG top)) (ap : vecPtr X (hA top) = vecPtr M (hA top))
    (ac : vecCap X (hA top) = vecCap M (hA top)) (rp : vecPtr X (hR top) = vecPtr M (hR top))
    (rc : vecCap X (hR top) = vecCap M (hR top)) (hd : DigestAt X root rt') : WG env top root gs rt' X := by
  obtain ⟨h1, h2, h3, -⟩ := wg_get h
  refine wg_of (gvecF_keep h1 hV hk gp gl) ?_ ?_ hd (gOwn_keep (wg_own h) gp gc fun j hj b hb =>
    wfoot_keep hk (by have := claim_live hV h1.1 hj; unfold Env.Live at this ⊢; omega) hb) (wg_small h)
  · rw [ap, ac]; exact gAp_keep h2 h1 hV hk gp
  · rw [rp, rc]; exact gAp_keep h3 h1 hV hk gp

end Rv64mc.Proof.Whir.VerifyWhirW

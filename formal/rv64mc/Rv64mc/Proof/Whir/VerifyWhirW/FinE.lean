/-
  Rv64mc.Proof.Whir.VerifyWhirW.FinE

  The final level's checked query loop in `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof
  (template steps 711 to 756, the twins of `VerifyWhirB.FinEB`): what its parts share, and its entry `f5_okF`.

  **The run.** After `merkle` the run is `fC`'s: `TM.whenChecked` reads the transcript's `checked` byte (step 716);
  unchecked, it is `fS`'s (`fe_unchecked`); checked, it is `feB`'s, the checks over every `(query, row)` pair
  (`Model.finalChecksRust`), then `fS` (`fe_checked`). The loop checks one pair at a time
  (`Model.finalChecks_take_succ`): the first `j` pass (`fe_checks_succ`), a failing one fails them all
  (`fe_checks_fail`), and once `j` covers the pairs they all pass (`fe_checks_all`).

  **The values** (`FeV`): the level's (`FeC`: `FinV`, `SubF`, the three headers `RdF` reads, the transcript owned, the
  run), the folded scalars at `sp + 0x110` (live), the queries left from a cursor (live) and the rows left from a
  cursor (`SlicesT`). They are kept (`fe_keep`) by a memory agreeing below `NEXT`, on the frame words
  `[top - 432, top - 248)`, the rates' pointer (`sp + 0x70`) and at or above `top`, which is what each call of an
  iteration keeps from the iteration's start (`FeIt`, `feIt_call`).

  `Fi4F`'s queries are live (allocated below `NEXT`), so the loop's calls keep them.

  ## Main definitions

  * `FeLoS`, `FeLoQ`, `FeLoF`, `feB`, `FeC`, `FeV`, `FeIt`, `FQF`

  ## Main results

  * `feLoF_of`, `fe_checked`, `fe_unchecked`, `feB_ok`, `feB_fail`, `fe_nil`, `fe_byte`, `fe_zip_get`,
    `fe_checks_all`, `fe_checks_fail`, `fe_checks_succ`, `fe_check_eq`, `fe_words_drop`, `fe_arr_drop`, `fe_c_keep`,
    `fe_keep`, `feIt_refl`, `feIt_call`, `fe_it`, `feV_run`, `f5_okF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.FinDefs
import Rv64mc.Proof.Whir.VerifyWhirW.MidI2
import Rv64mc.Proof.Whir.VerifyWhirW.MidO2
import Rv64mc.Proof.Whir.VerifyWhirW.After
import Rv64mc.Proof.Whir.VerifyWhirB.FinEB
import Rv64mc.Proof.Whir.LanesOfW

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
open Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Proof.Whir.VerifyWhirB (Fi4B FQB FCB RB FVB FdB RowsF muOf qOf leafN LOf FOf cN LoW
  rb_mono rb_scr fvb_keep rowsF_call get_slot_hi)
open Rv64mc.Proof.Whir.VerifyWhirT (FinM SlicesT fin_slot hdrs_keep slices_keep slicesT_of spill_at shl_w
  fr_store fr_toNat' vecT_of3)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-! ## `lanes_of`'s combined form -/

/-- `lanes_of`'s row, sealed for the executor. -/
@[irreducible] def FeLoS (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  LanesOf.Pre env ws regs m

/-- `lanes_of`'s lanes, sealed for the executor. -/
@[irreducible] def FeLoQ (env : Env) (ws : List Word) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  LanesOfW.PostW env ws regs m r' m'

/-- **`lanes_of` with no abort and its lanes**: `LoW` with `LanesOfW.FnT`. -/
def FeLoF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ ws, HoldsT env p i need (fun regs m => LanesOfB.PreB env regs m ∧ FeLoS env ws regs m)
    (fun regs m r' m' => (LanesOfT.PostT env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + LanesOfB.loBudget regs m) ∧ FeLoQ env ws regs m r' m')
    (SretOut Layouts.Vec.byteSize)

/-- `FeLoF` from `LoW` and `LanesOfW.FnT`. -/
theorem feLoF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hB : LoW env p i need)
    (hF : LanesOfW.FnT env p i need) : FeLoF env p i need := by
  intro ws
  unfold FeLoS FeLoQ
  exact (hB.and_both (hF ws)).mono
    (fun _ _ _ _ ⟨⟨he, hs', hst, hn, ⟨hP, hA⟩, hal⟩, hw⟩ =>
      ⟨⟨he, hs', hst, hn, ⟨hP, hP.1, hA⟩, hal⟩, hw⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

/-! ## The run and the checks -/

section Model

open Model

/-- **`fC`'s checked branch**: the checks over every pair, then `fS`. -/
abbrev feB (d : LvD) (folded : List E) (qs : List (BitVec 64)) (words : List (List (BitVec 64))) : TM Unit :=
  TM.ofOption (finalChecksRust d.subspace (lanesOfRust d.level) d.rounds folded qs words) >>= fun _ => fS d folded

variable {d : LvD} {folded : List E} {qs : List (BitVec 64)} {words : List (List (BitVec 64))} {t : TState}

theorem fe_checked (h : t.checked = true) : (fC d folded qs words).run t = (feB d folded qs words).run t := by
  simp only [fC, TM.whenChecked, bind_assoc, StateT.run_bind]
  simp [TM.checked, StateT.run, h]

theorem fe_unchecked (h : t.checked = false) : (fC d folded qs words).run t = (fS d folded).run t := by
  simp only [fC, TM.whenChecked, bind_assoc, StateT.run_bind]
  simp [TM.checked, StateT.run, h]
  rfl

theorem feB_ok (h : finalChecksRust d.subspace (lanesOfRust d.level) d.rounds folded qs words = some ()) :
    feB d folded qs words = fS d folded := by
  simp only [feB, h, TM.ofOption, pure_bind]

theorem feB_fail (h : finalChecksRust d.subspace (lanesOfRust d.level) d.rounds folded qs words = none) :
    (feB d folded qs words).run t = none := by
  simp only [feB, h, TM.ofOption, StateT.run_bind]
  rfl

end Model

/-- Pair `j` of the queries and the rows. -/
theorem fe_zip_get {qs : List (BitVec 64)} {words : List (List (BitVec 64))} {j : Nat}
    (hj : j < (qs.zip words).length) : (qs.zip words)[j] = (qs.getD j 0, words.getD j []) := by
  rw [List.length_zip] at hj
  rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

section Checks

variable {sub : Model.SubspaceRust} {lo : List (BitVec 64) → List E} {rs : List FoldRound} {folded : List E}
  {qs : List (BitVec 64)} {words : List (List (BitVec 64))} {j : Nat}

/-- **Every pair checked** once the first `j` pass and cover the pairs. -/
theorem fe_checks_all (h : ((qs.zip words).take j).forM (finalCheck sub lo rs folded) = some ())
    (hj : (qs.zip words).length ≤ j) : Model.finalChecksRust sub lo rs folded qs words = some () := by
  rw [finalChecksRust_eq_take, List.take_length]
  rwa [List.take_of_length_le hj] at h

/-- **A failing pair fails the checks.** -/
theorem fe_checks_fail (h : ((qs.zip words).take j).forM (finalCheck sub lo rs folded) = some ())
    (hj : j < (qs.zip words).length) (hc : finalCheck sub lo rs folded (qs.zip words)[j] = none) :
    Model.finalChecksRust sub lo rs folded qs words = none := by
  rw [finalChecksRust_eq_take, List.take_length, ← List.take_append_drop (j + 1) (qs.zip words), forM_append',
    finalChecks_take_succ _ _ _ _ _ hj, h]
  simp only [List.getElem_zip] at hc
  simp [hc]

/-- **One more pair checked.** -/
theorem fe_checks_succ (h : ((qs.zip words).take j).forM (finalCheck sub lo rs folded) = some ())
    (hj : j < (qs.zip words).length) (hc : finalCheck sub lo rs folded (qs.zip words)[j] = some ()) :
    ((qs.zip words).take (j + 1)).forM (finalCheck sub lo rs folded) = some () := by
  rw [finalChecks_take_succ _ _ _ _ _ hj, h]
  simpa using hc

/-- **One pair's check** is the comparison of its folded row with `novel_eval` at its point. -/
theorem fe_check_eq {qr : BitVec 64 × List (BitVec 64)} {v e : E}
    (hv : Model.foldRowRust (lo qr.2) (BF64.ofBitVec qr.1) rs = some v)
    (he : Model.novelEvalRust folded (sub.at (BF64.ofBitVec qr.1)) = some e) :
    finalCheck sub lo rs folded qr = if v = e then some () else none := by
  simp only [finalCheck, hv, he, Option.bind_eq_bind, Option.bind_some]
  rfl

end Checks

/-! ## The cursors -/

/-- **The query at the cursor** and the cursor past it. -/
theorem fe_words_drop {M : MachineState} {a : Word} {l : List Word} {j : Nat} (h : WordsAt M a (l.drop j))
    (hj : j < l.length) : M.getMem a = l.getD j 0 ∧ WordsAt M (a + 8#64) (l.drop (j + 1)) ∧
      (a + 8#64).toNat = a.toNat + 8 := by
  rw [List.drop_eq_getElem_cons hj] at h
  obtain ⟨h1, h2⟩ := h
  simp only [List.length_cons] at h1 h2
  have e8 : (a + 8#64).toNat = a.toNat + 8 := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat (by omega)]
  have h0 := h2 0 (by omega)
  rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  refine ⟨by rw [h0, List.getD_eq_getElem _ _ hj]; rfl, ⟨by omega, fun k hk => ?_⟩, e8⟩
  have := h2 (k + 1) (by omega)
  rw [show a + 8#64 + BitVec.ofNat 64 (8 * k) = a + BitVec.ofNat 64 (8 * (k + 1)) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega, this]
  rfl

/-- **The row at the cursor** and the cursor past it. -/
theorem fe_arr_drop {M : MachineState} {a : Word} {l : List (List Word)} {j : Nat}
    (h : ArrayAt 16 Merkle.SliceWordsAt M a (l.drop j)) (hj : j < l.length) :
    Merkle.SliceWordsAt M a (l.getD j []) ∧ ArrayAt 16 Merkle.SliceWordsAt M (a + 16#64) (l.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj] at h
  have h0 := h 0 (Nat.succ_pos _)
  rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero] at h0
  refine ⟨by rw [List.getD_eq_getElem _ _ hj]; exact h0, fun k hk => ?_⟩
  have := h (k + 1) (Nat.succ_lt_succ hk)
  rwa [show a + BitVec.ofNat 64 (16 * (k + 1)) = a + 16#64 + BitVec.ofNat 64 (16 * k) by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

/-! ## The values -/

/-- **The level's values at `M`** with the run `k` left: `FinV`, `SubF`, the headers of `alphas`, the rounds and
    `glued`, the transcript owned. -/
def FeC (env : Env) (top : Word) (regs : Reg → Word) (G : Option (Unit × Model.TState))
    (cfg : Model.WhirConfigRust) (lv : Nat) (s : Model.WhirLocals) (rate : Nat) (rest : List (ℕ × ℕ)) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (k : Model.TM Unit) (M : MachineState) : Prop :=
  FinV env top regs cfg lv s rate rest c al rs M ∧ SubF env top regs al sub M ∧
    VecT env M (hA top) 16 ∧ VecT env M (hR top) 32 ∧ VecT env M (hG top) 80 ∧
    OwnedT env M top (regs .x10) ∧ RunAt env M (regs .x10) G k

/-- **The loop's values at `M`**: `FeC`; the folded scalars at `sp + 0x110`, live; past the first `j`, the queries
    from `q`, live, and the rows from `r`. -/
def FeV (env : Env) (top : Word) (regs : Reg → Word) (G : Option (Unit × Model.TState))
    (cfg : Model.WhirConfigRust) (lv : Nat) (s : Model.WhirLocals) (rate : Nat) (rest : List (ℕ × ℕ)) (c : E)
    (al : List E) (rs : List FoldRound) (sub : Model.SubspaceRust) (k : Model.TM Unit) (folded : List E)
    (qs : List (BitVec 64)) (words : List (List (BitVec 64))) (j : Nat) (q r : Word) (M : MachineState) : Prop :=
  FeC env top regs G cfg lv s rate rest c al rs sub k M ∧
    FoldF M top (M.getMem (top + 18446744073709551184#64)) folded ∧
    env.Live M (M.getMem (top + 18446744073709551184#64)) (16 * folded.length) ∧
    WordsAt M q (qs.drop j) ∧ env.Live M q (8 * (qs.drop j).length) ∧
    ArrayAt 16 Merkle.SliceWordsAt M r (words.drop j) ∧ SlicesT env M r (words.drop j).length

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`FeC` kept** by a memory agreeing below `NEXT`, on the frame words `[top - 408, top - 248)`, the rates' pointer
    and at or above `top`, `NEXT` no lower. -/
theorem fe_c_keep {env : Env} {top : Word} {regs : Reg → Word} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {lv : Nat} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {k : Model.TM Unit} {M X : MachineState}
    (h : FeC env top regs G cfg lv s rate rest c al rs sub k M) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hz : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hf : ∀ a : Word, top.toNat - 408 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hh : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a) (hO : OwnedT env X top (regs .x10))
    (htop : 704 ≤ top.toNat) (hro : top.toNat ≤ (regs .x15).toNat) (h8 : (regs .x15).toNat % 8 = 0)
    (h70 : X.getMem (rpSlot top) = M.getMem (rpSlot top)) :
    FeC env top regs G cfg lv s rate rest c al rs sub k X := by
  obtain ⟨⟨hRd, h1, h2⟩, hS, vA, vR, vG, hOM, hRun⟩ := h
  have hH : HeapKept env M X := ⟨hn, hz⟩
  have hc : ∀ c : Word, 18446744073709551208 ≤ c.toNat → c.toNat < 18446744073709551368 →
      X.getMem (top + c) = M.getMem (top + c) := fun c c1 c2 => by
    have := fr_toNat' (top := top) (c := c) (by omega) htop
    exact hf _ (by omega) (by omega)
  have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  refine ⟨⟨rdF_keep hRd vA vR vG hH htop (fun a a1 a2 => hf a ((Nat.sub_le_sub_left (by decide) _).trans a1) a2)
    (fun y y1 _ => hh y (hro.trans y1)) h8 h70,
    by rw [hc _ (by decide) (by decide)]; exact h1, by rw [hc _ (by decide) (by decide)]; exact h2⟩,
    ⟨hS.1, subAt_keep hS.2 hH (by omega) fun b b1 b2 => hf b (by omega) (by omega)⟩,
    vecT_of3 vA hn (hc _ (by decide) (by decide)) (hc _ (by decide) (by decide)) (hc _ (by decide) (by decide)),
    vecT_of3 vR hn (hc _ (by decide) (by decide)) (hc _ (by decide) (by decide)) (hc _ (by decide) (by decide)),
    vecT_of3 vG hn (hc _ (by decide) (by decide)) (hc _ (by decide) (by decide)) (hc _ (by decide) (by decide)),
    hO, runAt_call hRun hOM hH hh⟩

/-- **`FeV` kept** by a memory agreeing below `NEXT`, on the frame words `[top - 432, top - 248)`, the rates' pointer
    and at or above `top`, `NEXT` no lower. -/
theorem fe_keep {env : Env} {top : Word} {regs : Reg → Word} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {lv : Nat} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {k : Model.TM Unit} {folded : List E}
    {qs : List (BitVec 64)} {words : List (List (BitVec 64))} {j : Nat} {q r : Word} {M X : MachineState}
    (h : FeV env top regs G cfg lv s rate rest c al rs sub k folded qs words j q r M)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hz : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b)
    (hf : ∀ a : Word, top.toNat - 432 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hh : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a) (hO : OwnedT env X top (regs .x10))
    (htop : 704 ≤ top.toNat) (hro : top.toNat ≤ (regs .x15).toNat) (h8 : (regs .x15).toNat % 8 = 0)
    (h70 : X.getMem (rpSlot top) = M.getMem (rpSlot top)) :
    FeV env top regs G cfg lv s rate rest c al rs sub k folded qs words j q r X := by
  obtain ⟨hC, ⟨fc, fe⟩, fl, hq, hql, hw, hS⟩ := h
  have hH : HeapKept env M X := ⟨hn, hz⟩
  have k1184 : X.getMem (top + 18446744073709551184#64) = M.getMem (top + 18446744073709551184#64) :=
    hf _ (by tn) (by tn)
  have k1192 : X.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709551192#64) :=
    hf _ (by tn) (by tn)
  refine ⟨fe_c_keep hC hn hz (fun a a1 a2 => hf a ((Nat.sub_le_sub_left (by decide) _).trans a1) a2) hh hO htop
      hro h8 h70,
    ⟨by rw [k1192]; exact fc, by rw [k1184]; exact fe.keep (hH.keeps (by simpa using fl))⟩,
    by rw [k1184]; exact hH.live fl, hq.keep (hH.keeps (by simpa using hql)), hH.live hql, ?_,
    slices_keep hS hn fun a a1 a2 => hz a ?_⟩
  · refine arr_keep hw hz ?_ fun i hi => ?_
    · rcases hS with h0 | ⟨-, -, hl, -⟩
      · exact .inl h0
      · exact .inr hl
    · rcases hS with h0 | ⟨-, -, -, hK⟩
      · omega
      · exact hK i hi
  · rcases hS with h0 | ⟨-, -, hl, -⟩
    · omega
    · unfold Env.Live at hl; omega

/-- **What an iteration keeps** from its start `X0`: `NEXT` no lower, the heap below `X0`'s `NEXT`, the frame words
    `[top - 704, top - 248)`, the words at or above `top`. -/
def FeIt (env : Env) (top : Word) (X0 M : MachineState) : Prop :=
  (env.next X0).toNat ≤ (env.next M).toNat ∧
    (∀ b : Word, b.toNat < (env.next X0).toNat → M.getMem b = X0.getMem b) ∧
    (∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → M.getMem a = X0.getMem a) ∧
    HiKept top X0 M

theorem feIt_refl {env : Env} {top : Word} {M : MachineState} : FeIt env top M M :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- **`FeIt` across a call** keeping the heap below the iteration's `NEXT`, the frame words and the words at or above
    `top`. -/
theorem feIt_call {env : Env} {top : Word} {X0 M X : MachineState} (h : FeIt env top X0 M)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hz : ∀ b : Word, b.toNat < (env.next X0).toNat → X.getMem b = M.getMem b)
    (hf : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (hh : ∀ a : Word, top.toNat ≤ a.toNat → X.getMem a = M.getMem a) : FeIt env top X0 X :=
  ⟨h.1.trans hn, fun b hb => (hz b hb).trans (h.2.1 b hb), fun a a1 a2 => (hf a a1 a2).trans (h.2.2.1 a a1 a2),
    fun a ha => (hh a ha).trans (h.2.2.2 a ha)⟩

/-- **`FeV` moved to the iteration's end.** -/
theorem fe_it {env : Env} {top : Word} {regs : Reg → Word} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {lv : Nat} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {k : Model.TM Unit} {folded : List E}
    {qs : List (BitVec 64)} {words : List (List (BitVec 64))} {j : Nat} {q r : Word} {X0 X : MachineState}
    (h : FeV env top regs G cfg lv s rate rest c al rs sub k folded qs words j q r X0) (hI : FeIt env top X0 X)
    (hO : OwnedT env X top (regs .x10)) (htop : 704 ≤ top.toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (h8 : (regs .x15).toNat % 8 = 0) : FeV env top regs G cfg lv s rate rest c al rs sub k folded qs words j q r X :=
  fe_keep h hI.1 hI.2.1 (fun a a1 a2 => hI.2.2.1 a ((Nat.sub_le_sub_left (by decide) _).trans a1) a2) hI.2.2.2 hO
    htop hro h8 (hI.2.2.1 (top + 18446744073709551024#64) (by tn) (by tn))

/-- **`FeV` with another run left**, equal to it from every transcript at `M`. -/
theorem feV_run {env : Env} {top : Word} {regs : Reg → Word} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} {lv : Nat} {s : Model.WhirLocals} {rate : Nat} {rest : List (ℕ × ℕ)} {c : E}
    {al : List E} {rs : List FoldRound} {sub : Model.SubspaceRust} {k k' : Model.TM Unit} {folded : List E}
    {qs : List (BitVec 64)} {words : List (List (BitVec 64))} {j : Nat} {q r : Word} {M : MachineState}
    (h : FeV env top regs G cfg lv s rate rest c al rs sub k folded qs words j q r M)
    (he : ∀ tk, TranscriptAt env M (regs .x10) tk → k.run tk = k'.run tk) :
    FeV env top regs G cfg lv s rate rest c al rs sub k' folded qs words j q r M := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, tk, hG, hT⟩, hr⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, tk, hG.trans (he tk hT), hT⟩, hr⟩

/-- No query or no row: `fC` is `fS`. -/
theorem fe_nil {d : LvD} {folded : List E} {qs : List (BitVec 64)} {words : List (List (BitVec 64))}
    {t : Model.TState} (h : qs = [] ∨ words = []) : (fC d folded qs words).run t = (fS d folded).run t := by
  have hz : Model.finalChecksRust d.subspace (Model.lanesOfRust d.level) d.rounds folded qs words = some () := by
    rcases h with rfl | rfl <;> simp [Model.finalChecksRust]
  cases hc : t.checked
  · exact fe_unchecked hc
  · rw [fe_checked hc, feB_ok hz]

/-- The `checked` byte read as the code tests it. -/
theorem fe_byte {b : Bool} : (BitVec.zeroExtend 64 (boolByte b) = 0#64) ↔ b = false := by
  cases b <;> decide

/-! ## The invariants -/

/-- **The checked query loop's head with values** (step 722), `n` queries and `k` rows left, `j` pairs checked:
    `FQB`; `FeV` with the queries from `x11` and the rows from `x9`, the run `feB`'s; the first `j` pairs pass. -/
def FQF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (fp : Word) (N0 lv n k : Nat)
    (G : Option (Unit × Model.TState)) (cfg : Model.WhirConfigRust) (basis : List E → Option E) (R : Reg → Word)
    (M : MachineState) : Prop :=
  FQB env ret top regs m fp N0 lv n k R M ∧
    ∃ (s : Model.WhirLocals) (rate : ℕ) (rest : List (ℕ × ℕ)) (c : E) (al : List E) (rs : List FoldRound)
      (sub : Model.SubspaceRust) (folded : List E) (qs : List (BitVec 64)) (words : List (List (BitVec 64)))
      (j : Nat),
    FeV env top regs G cfg lv s rate rest c al rs sub
      (feB (lvd regs cfg basis lv rate rest s c al rs sub) folded qs words) folded qs words j (R .x11) (R .x9) M ∧
    qs.length = j + n ∧ words.length = j + k ∧
    ((qs.zip words).take j).forM (finalCheck sub (Model.lanesOfRust lv) rs folded) = some ()

/-! ## The entry -/

set_option rv_sym.heap true in
/-- **The final level's rows with values** (steps 711 to 721): `f5_okB` with the run: `merkle`'s `Err` to the exit
    with its payload; the folded scalars' pointer spilled; unchecked or no query, past the loop with the run `fS`'s;
    else the loop's head with no pair checked, the run `feB`'s. -/
theorem f5_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + 704 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hloop : ∀ R X n k, FQF env ret top regs m fp N0 lv n k G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1444, ret, top⟩ :: rest, R, X⟩)
    (hpast : ∀ R X, FCF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1514, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fi4F env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1422, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨⟨h2, h19, h20, h26, h22, hS, hq, h130, hF, hV⟩, hRB, hgr, hFV, h25, h18, hFd, hx24, hrw⟩, s,
    rate, rest', c, al, rs, sub, folded, qs, hFi, hSub, hFo, hqw, hql, hqn, hErr, hOk⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hs0 := hB.1.2.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hR8 : (regs .x15).toNat % 8 = 0 := hpre.2.2.2.2.2.1
  have hT5 := hB.2.1.2.1
  clear hpre
  have hR := And.intro h2 (And.intro h19 h20)
  rv_introT hR
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hq (And.intro h130 (And.intro h26
    (And.intro h22 (And.intro hV (And.intro hRB (And.intro hgr (And.intro hFV (And.intro h25 (And.intro h18
    (And.intro hFd (And.intro hx24 hrw))))))))))))))
  have hVv := PLift.up (And.intro hFi (And.intro hSub (And.intro hFo (And.intro hqw (And.intro hql
    (And.intro hqn (And.intro hErr hOk)))))))
  clear hF hS hq h130 h26 h22 hV hB hRB hgr hFV h25 h18 hFd hx24 hrw hFi hSub hFo hqw hql hqn hErr hOk
  rv_symT hp stop [1250, 1444, 1514] with [hstk]
  all_goals
    obtain ⟨hF, hS, hq, h130, h26, h22, hV, hRB, hgr, hFV, h25, h18, hFd, hx24, hrw⟩ := hX.down
    obtain ⟨hFi, hSub, hFo, hqw, hql, hqn, hErr, hOk⟩ := hVv.down
    have hB := hF.1.base
    have hlay := env.layout
    have hnM := hB.1.1.2.1
  · -- `merkle`'s `Err`: its payload to the exit
    obtain ⟨hGn, hpay⟩ := hErr hc
    subst hGn
    have hp' := hpay hc
    simp only [slTag, BitVec.add_assoc, BitVec.reduceAdd] at hp'
    exact hexit _ _ ⟨rfl, hB, hp'⟩
  all_goals
    obtain ⟨hF1, n1⟩ := fin_slot (a := top + 18446744073709551184#64) (v := R Reg.x23) hF hO0 hstk (by tn) (by tn)
      (.inr (.inl ⟨by tn, by tn⟩))
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) →
        (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem a = M.getMem a := fun a _ _ h3 _ =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun e => h3 (spill_at (by rw [e]; exact e1184)
        (by decide) (by decide)))
    obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (by omega) hk _ (.inl rfl)
    obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (by omega) hk _ (.inr (.inr rfl))
    have k1192 : (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551192#64) =
        M.getMem (top + 18446744073709551192#64) := by simp (disch := decide) only [getMem_setMem_off]
    have k1216 : (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551216#64) =
        M.getMem (top + 18446744073709551216#64) := by simp (disch := decide) only [getMem_setMem_off]
    have RB1 : RB env top regs fp N0 lv (FOf (LOf regs) lv) (VerifyWhirB.fM regs m lv)
        (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) :=
      rb_scr hRB hF.1.g.1 hstk hnM (by omega) (by omega)
    have gr1 : Ground (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) (regs .x10) false := by
      unfold Ground at hgr ⊢
      rw [get_slot_hi (by decide) (by omega) htr]
      exact hgr
    have FV1 : FVB top regs lv (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) :=
      fvb_keep hFV (by simp (disch := decide) only [getMem_setMem_off])
        (by simp (disch := decide) only [getMem_setMem_off]) (by simp (disch := decide) only [getMem_setMem_off])
        (by simp (disch := decide) only [getMem_setMem_off])
    have Fd1 : FdB env top regs lv (M.setMem (top + 18446744073709551184#64) (R Reg.x23))
        ((M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551184#64)) :=
      ⟨by rw [k1192]; exact hFd.1, by rw [MachineState.getMem_setMem_eq, n1]; exact hFd.2⟩
    -- the values past the spill
    have e432 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := by tn
    have kS : ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat - 408 ≤ b.toNat) →
        (M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem b = M.getMem b := fun b hb =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e432]; omega))
    have hmk : ∀ k, RunAt env M (regs .x10) G k → FeC env top regs G cfg lv s rate rest' c al rs sub k
        (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) := fun k hk =>
      fe_c_keep ⟨hFi, hSub, hF.1.aV, hF.1.rV, hF.1.g.1, hB.2.2.1, hk⟩ (le_of_eq (congrArg BitVec.toNat n1).symm)
        (fun b hb => kS b (.inl hb)) (fun a a1 _ => kS a (.inr a1)) (fun a ha => kS a (.inr (by omega)))
        hF1.1.base.2.2.1 (by omega) hro hR8
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e432]; tn)))
    have hcf : folded.length = cN regs lv := by rw [← hFo.1, ← hFd.1]
    have hFo1 : FoldF (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) top
        ((M.setMem (top + 18446744073709551184#64) (R Reg.x23)).getMem (top + 18446744073709551184#64)) folded := by
      rw [MachineState.getMem_setMem_eq]
      refine ⟨by rw [k1192]; exact hFo.1, hFo.2.keep fun b hb => kS b (.inl ?_)⟩
      unfold InRange at hb
      have := hFd.2
      simp only [List.length_map, Layouts.E.byteSize] at hb
      rw [hcf] at hb
      omega
    obtain ⟨words, hwl, hArr, tk, hG, hT⟩ := hOk hc_1
    have hck : M.getByte (regs .x10 + 352#64) = boolByte tk.checked := hT.checked
  · -- unchecked: past the loop, the run `fS`'s
    have hf : tk.checked = false := by rw [← fe_byte, ← hck]; exact hc
    have hC1 := hmk _ ⟨tk, hG.trans (fe_unchecked hf), hT⟩
    exact hpast _ _ ⟨⟨⟨rfl, by rw [MachineState.getMem_setMem_eq, k1192]; exact hS, by rw [k1216, h130, lA],
      hF1⟩, rb_mono RB1 (Nat.le_add_left _ _), gr1, FV1, h25, Fd1⟩, s, rate, rest', c, al, rs, sub, folded, hC1.1,
      hFo1, hC1.2.2.2.2.2.2⟩
  · -- no query: past the loop, the run `fS`'s
    have hq0 : qs = [] := List.eq_nil_of_length_eq_zero (by rw [← hqn, hc]; rfl)
    have hC1 := hmk _ ⟨tk, hG.trans (fe_nil (.inl hq0)), hT⟩
    exact hpast _ _ ⟨⟨⟨rfl, by rw [MachineState.getMem_setMem_eq, k1192]; exact hS, by rw [k1216, h130, lA],
      hF1⟩, rb_mono RB1 (Nat.le_add_left _ _), gr1, FV1, h25, Fd1⟩, s, rate, rest', c, al, rs, sub, folded, hC1.1,
      hFo1, hC1.2.2.2.2.2.2⟩
  -- the loop's head, no pair checked
  have ht : tk.checked = true := by
    cases h : tk.checked
    · exact absurd (by rw [hck, h]; rfl) hc_2
    · rfl
  have hC1 := hmk _ ⟨tk, hG.trans (fe_checked ht), hT⟩
  obtain ⟨hv, hsl⟩ := hV hc_1
  obtain ⟨hql', hrows⟩ := hrw hc_1
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  have e8 : (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 := by decide
  have e16 : (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 := by decide
  rw [BitVec.add_assoc, BitVec.add_assoc, ← pS, ← lS] at hsl
  rw [e8] at pS
  rw [e16] at lS
  have hSl := slicesT_of hv hsl hnM
  have hfS := fr_store (top := top) (a := top + 18446744073709551184#64) (v := R Reg.x23)
    (Env.Frame.refl hnM) (by omega) (by omega)
  have hRw : RowsF (M.setMem (top + 18446744073709551184#64) (R Reg.x23)) (vecPtr M (top + 18446744073709551400#64))
      (vecLen M (top + 18446744073709551400#64)).toNat (leafN lv (FOf (LOf regs) lv)) := by
    refine rowsF_call ?_ hSl hfS hnM fun _ h => h.elim
    rw [pS, lS, hql']; exact hrows
  have hSl' := slices_keep (X := M.setMem (top + 18446744073709551184#64) (R Reg.x23)) hSl (by rw [n1])
    fun a h1 h2 => by
      rcases hSl with h0 | ⟨-, -, hl, -⟩
      · omega
      · unfold Env.Live at hl
        exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  rw [pS] at hSl hSl' hRw
  have hkw : (vecLen M (top + 18446744073709551400#64)).toNat = words.length := by rw [lS]; exact hwl
  rw [hkw] at hSl
  have hArr1 : ArrayAt 16 Merkle.SliceWordsAt (M.setMem (top + 18446744073709551184#64) (R Reg.x23))
      (M.getMem (top + 18446744073709551408#64)) words := by
    refine arr_keep hArr (fun a ha => kS a (.inl ha)) ?_ fun j hj => ?_
    · rcases hSl with h0 | ⟨-, -, hl, -⟩
      · exact .inl h0
      · exact .inr hl
    · rcases hSl with h0 | ⟨-, -, -, hK⟩
      · omega
      · exact hK j hj
  have hcap := hv.2.1.2.2.2
  have hlc := hv.2.2
  have hn : (R Reg.x24).toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have hq' := hq.resolve_left hn
  refine hloop _ _ (R Reg.x24).toNat (vecLen M (top + 18446744073709551400#64)).toNat
    ⟨⟨⟨rfl, h26.trans pR.symm, h22.trans lR.symm, Nat.pos_of_ne_zero hn, by rw [shl_w]; rfl, hq'.1, hq'.2,
    by rw [← lS, shl_w (vecLen M (top + 18446744073709551400#64)) 4]; rfl, ?_, hSl',
    by rw [MachineState.getMem_setMem_eq, k1192]; exact hS, by rw [k1216, h130, lA], hF1⟩,
    by rw [hx24]; exact RB1, gr1, FV1, h25, h18, Fd1, hRw⟩, s, rate, rest', c, al, rs, sub, folded, qs, words, 0,
    ⟨hC1, hFo1, ?_, hqw.keep fun b hb => kS b (.inl ?_), by unfold Env.Live; rw [n1]; exact hql, hArr1, ?_⟩,
    by omega, by rw [hkw]; omega, rfl⟩
  · have e1 : vecCap M (top + 18446744073709551400#64) =
        M.getMem (rvCapAt (top + 18446744073709551400#64)) := rfl
    rw [← e1] at hcap
    omega
  · unfold Env.Live; rw [MachineState.getMem_setMem_eq, n1, hcf]; exact hFd.2
  · unfold InRange at hb; unfold Env.Live at hql; omega
  · show SlicesT env _ _ words.length
    rw [← hkw]; exact hSl'

end Rv64mc.Proof.Whir.VerifyWhirW

/-
  LeanVM.Guest.B1.KeccakGkr.VkOpen

  `verify_keccak`'s opening up to the slices: `gamma`, the batch, the plain rounds over the step and
  the slot.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.Interface
import LeanVM.Guest.B1.KeccakGkr.VkSpec
import LeanVM.Guest.B1.KeccakGkr.OpenLoop
import LeanVM.Guest.B1.KeccakGkr.Plain
import LeanVM.Guest.B1.KeccakGkr.Lib
import LeanVM.Guest.B1.KeccakGkr.PackLoop
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.StmtsAppend
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# The opening's sumcheck

After the layers, `gamma` is squeezed (a `0`-bit grind) and the batch
`last + gamma·(committed + gamma·in_value)` runs one plain sumcheck of degree two over the step's
`τ` coordinates and the slot's `6`: `keccak_plain_rounds__L4` over a pack's instances, the loop
`verify_keccak_loop0` over the pack coordinates (`openLoop_sound`), `keccak_plain_rounds__L6`
over the slot. Its point is at `z_vals`; the loop's last record `opened` (`682`) holds
`eq(P, step)` and `eq(rho, step)` at offsets `3` and `4`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-- `eq(rho, z)` on the pack's four coordinates. -/
theorem eqLowT_holds {C : CallRel} {b : ℕ} {rs zs : List E} (hrs : 4 ≤ rs.length)
    (hzs : zs.length = 4) (hr : ReadsAt rd (σ (.n 3)) rs) (hz : ReadsAt rd (σ (.n 7)) zs)
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (eqLowT b) next kret) :
    σ (.n (b + 22)) = eqEval (rs.take 4) zs ∧ next := by
  rw [eqLowT, holdsList_append] at h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e0, r0, a0, z0, a1, h⟩ := h
  obtain ⟨hall, hn⟩ := (holdsList_range_flatten _ _ (fun _ ↦ rfl) _ _).1 h
  have R : ∀ i < 4, ∀ v, LoadHolds rd (σ (.n 3)) i v → v = rs.getD i 0 := fun i hi v hv ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact loadHolds_unique hv (hr i (by omega))
  have Z : ∀ i < 4, ∀ v, LoadHolds rd (σ (.n 7)) i v → v = zs.getD i 0 := fun i hi v hv ↦ by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact loadHolds_unique hv (hz i (by omega))
  have blk : ∀ j < 3, σ (.n (b + 5 + 6 * j + 5)) =
      σ (.n (if j = 0 then b + 4 else b + 5 + 6 * j - 1)) *
        (1 + rs.getD (j + 1) 0 + zs.getD (j + 1) 0) := by
    intro j hj
    have hb := hall j hj
    simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, and_true] at hb
    obtain ⟨e, r, a, z, a', m⟩ := hb
    rw [m, a', a, e, word_one, R _ (by omega) _ r, Z _ (by omega) _ z]
  have hf0 : σ (.n (b + 4)) = 1 + rs.getD 0 0 + zs.getD 0 0 := by
    rw [a1, a0, e0, word_one, R 0 (by omega) _ r0, Z 0 (by omega) _ z0]
  refine ⟨?_, hn⟩
  have b2 := blk 2 (by omega)
  have b1 := blk 1 (by omega)
  have b0 := blk 0 (by omega)
  simp only [show b + 5 + 6 * 2 + 5 = b + 22 by ring, show (2 : ℕ) = 0 ↔ False by decide,
    show b + 5 + 6 * 2 - 1 = b + 5 + 6 * 1 + 5 by omega, ↓reduceIte] at b2
  simp only [show (1 : ℕ) = 0 ↔ False by decide, show b + 5 + 6 * 1 - 1 = b + 5 + 6 * 0 + 5 by omega,
    ↓reduceIte] at b1
  simp only [↓reduceIte] at b0
  rw [b2, b1, b0, hf0]
  obtain ⟨a0, a1', a2, a3, rest, rfl⟩ : ∃ a b c d rest, rs = a :: b :: c :: d :: rest := by
    match rs, hrs with
    | a :: b :: c :: d :: rest, _ => exact ⟨a, b, c, d, rest, rfl⟩
  obtain ⟨y0, y1, y2, y3, rfl⟩ : ∃ a b c d, zs = [a, b, c, d] := by
    match zs, hzs with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  simp [eqEval]

theorem foldl_mul_one (l : List E) (a : E) : l.foldl (· * ·) a = a * l.foldl (· * ·) 1 := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; rw [ih, ih (1 * x)]; ring

theorem eqEval_append' (a1 a2 b1 b2 : List E) (h : a1.length = b1.length) :
    eqEval (a1 ++ a2) (b1 ++ b2) = eqEval a1 b1 * eqEval a2 b2 := by
  simp only [eqEval, List.zipWith_append h, List.foldl_append]
  rw [foldl_mul_one _ (List.foldl _ 1 _)]

theorem word_g4 : word 16 0 = gen ^ 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 from rfl]; exact word_two_pow (by decide)

/-- **The opening up to the slices**, on a table's reader from the token `634` naming `S2` (the
layers' end), the last claim `c` at `claims·g^264`: `gamma` (`636`) squeezed, then the plain rounds
`ms` over the step and the slot from the batch, their point `pt` at `z_vals` and final claim `689`;
the slot point at `683 = z_vals·g^τ`, the record `682` holding `eq(P, step)` and
`eq(rho, step)`. -/
theorem vkOpenT_holds (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {S2 : KeccakState}
    (ht : rd.TokenOf (σ (.n 634)) S2) {τ : ℕ} (hτ1 : 9 ≤ τ) (hτ2 : τ ≤ 28)
    (h12 : σ (.n 12) = gen ^ (τ - 4)) (htg : σ (.n 2) = gen ^ τ) (z61 : σ (.n 61) = 0)
    (z62 : σ (.n 62) = 0) {chis : List E} (hchiL : τ ≤ chis.length)
    (hchi : ReadsAt rd (σ (.n 3)) chis) {c : KeccakClaim}
    (hcr : ClaimRec rd ((0 : ℕ) = 1) (σ (.n 69) * gen ^ (22 * 12)) c (τ - 3))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ vkOpenT next kret) :
    ∃ (S3 : KeccakState) (ms : List (E × E)) (pt : List E) (s4 : Fs),
      (⟨S2, []⟩ : Fs).squeeze = (σ (.n 636), ⟨S3, []⟩) ∧ ms.length = τ + qkeccakSlotBits ∧
      ReadsAt rd (σ (.n 635)) (ms.flatMap fun m ↦ [m.1, m.2]) ∧
      plainRun ms (c.value + σ (.n 636) * (σ (.n 66) + σ (.n 636) * σ (.n 5))) ⟨S3, []⟩ =
        (pt, σ (.n 689), s4) ∧
      ReadsAt rd (σ (.n 7)) pt ∧ s4.pend = [] ∧ rd.TokenOf (σ (.n 687)) s4.state ∧
      σ (.n 688) = σ (.n 635) * gen ^ (2 * (τ + qkeccakSlotBits)) ∧
      σ (.n 683) = σ (.n 7) * gen ^ τ ∧
      LoadHolds rd (σ (.n 682)) 3 (eqEval (c.point.take (τ - 4)) ((pt.take τ).drop 4)) ∧
      LoadHolds rd (σ (.n 682)) 4 (eqEval (chis.take τ) (pt.take τ)) ∧
      ReadsAt rd (σ (.n 670)) c.point ∧ next := by
  obtain ⟨-, hptL, hval, -, -, ⟨pp, hpp, hppR⟩, -⟩ := hcr
  rw [vkOpenT, holdsList_append, holdsList_append] at h
  obtain ⟨hp, h⟩ := (holds_permA (C := coreProgram.Rel rd) (rd := rd) (σ := σ)
    (msgs := permIns 0 [] 61) (tok := .n 634) (c := .n 636) (d := .n 637) (t' := .n 638)
    (by simp [permIns]) _ kret).1 h
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at h
  obtain ⟨l639, e640, e641, e642, e643, cA, h⟩ := h
  -- gamma
  have hmsg : (permIns 0 [] 61).map σ = permMsgs ([] : List (E × ℕ)) := by
    rw [permMsgs_eq _ (by simp)]
    simp [permIns, pendCells, z61, z62]
  rw [hmsg] at hp
  obtain ⟨q1, q2, -⟩ := hp.squeeze (s := ⟨S2, []⟩) hf hrows (by simp) ht
  -- the pack's instances
  have hval' : σ (.n 639) = c.value := by
    rw [loadHolds_mul_gen_pow] at hval
    exact loadHolds_unique l639 (by simpa using hval)
  have mA := (keccak_plain_rounds_holds 4 (by simp) rd _ _).1 cA
  obtain ⟨msA, hmsAL, hcurA, hzA, hpeA, tA, htA, hretA⟩ :=
    MeaningPlainRounds.sound hf hrows (by norm_num) mA q2
  simp only [List.cons.injEq, and_true] at hretA
  obtain ⟨e644, e645, e646⟩ := hretA
  set rA := plainRun msA (σ (.n 643)) ⟨(⟨S2, []⟩ : Fs).squeeze.2.state, []⟩ with hrA
  have hzAL : rA.1.length = 4 := by rw [hrA, plainRun_length, hmsAL]
  -- eq(rho, z) on the pack
  obtain ⟨h669, h⟩ := eqLowT_holds (b := 647) (by omega) hzAL hchi hzA h
  obtain ⟨l670, l644, l645, l646, e671, l671, l669, e672, e673, e674, e675, e676, e677, e678,
    -, hloop, e679, e680, e681, e682, e683, l684, l685, l686, cC, hn⟩ := h
  -- the loop over the pack coordinates
  have hne : σ (.n 673) ≠ 0 := by
    rw [e673, e672, word_one, h12]; exact gen_pow_ne_one (by omega) (by unfold ordG; omega)
  have hL := hloop hne
  simp only [e674, word_one] at hL
  have hpp' : σ (.n 670) = pp := by
    rw [loadHolds_mul_gen_pow] at hpp
    exact loadHolds_unique l670 (by simpa using hpp)
  have h676 : σ (.n 676) = σ (.n 7) * gen ^ 4 := by rw [e676, e675, word_g4]
  have h678 : σ (.n 678) = σ (.n 3) * gen ^ 4 := by rw [e678, e677, word_g4]
  have hptsR : ReadsAt rd (σ (.n 678)) (chis.drop 4) := by
    rw [h678]; intro k hk
    rw [loadHolds_mul_gen_pow, List.getElem_drop]
    exact hchi _ (by simp at hk; omega)
  obtain ⟨msB, hmsBL, hcurB, hzB, hpeB, tB, htB, r0, r1, r2, r3, r4⟩ :=
    openLoop_sound hf hrows h12 (by unfold ordG; omega) hL (lps := c.point) (pts := chis.drop 4)
      (by omega) (by simp; omega) (by rw [hpp']; exact hppR) hptsR l644 l645 l646
      (by rw [e671, word_one] at l671; exact l671) l669 (by rw [e644]; exact htA)
  have h682 : σ (.n 682) = σ (.n 54) * gen ^ (5 * (τ - 4)) := by
    rw [e682, e681, e680, e679, h12, pow_mul]; ring
  rw [← h682] at r0 r1 r2 r3 r4
  have hsA : rA.2.2 = ⟨rA.2.2.state, []⟩ := Fs.eq_of_pend hpeA
  set rB := plainRun msB (σ (.n 646)) ⟨rA.2.2.state, []⟩ with hrB
  -- the slot
  have mC := (keccak_plain_rounds_holds 6 (by simp) rd _ _).1 cC
  rw [loadHolds_unique l684 r0, loadHolds_unique l685 r1, loadHolds_unique l686 r2] at mC
  obtain ⟨msC, hmsCL, hcurC, hzC, hpeC, tC, htC, hretC⟩ :=
    MeaningPlainRounds.sound hf hrows (by norm_num) mC htB
  simp only [List.cons.injEq, and_true] at hretC
  obtain ⟨e687, e688, e689⟩ := hretC
  have hsB : rB.2.2 = ⟨rB.2.2.state, []⟩ := Fs.eq_of_pend hpeB
  set rC := plainRun msC rB.2.1 ⟨rB.2.2.state, []⟩ with hrC
  have hzBL : rB.1.length = τ - 4 := by rw [hrB, plainRun_length, hmsBL]
  have hzCL : rC.1.length = 6 := by rw [hrC, plainRun_length, hmsCL]
  -- the whole run
  have hv : c.value + σ (.n 636) * (σ (.n 66) + σ (.n 636) * σ (.n 5)) = σ (.n 643) := by
    rw [e643, e642, e641, e640, hval']
  have e1 : plainRun (msB ++ msC) (σ (.n 646)) ⟨rA.2.2.state, []⟩ = (rB.1 ++ rC.1, rC.2.1, rC.2.2) := by
    rw [plainRun_append, ← hrB]
    dsimp only
    rw [hsB, ← hrC]
  have hrun : plainRun (msA ++ (msB ++ msC)) (σ (.n 643))
      ⟨(⟨S2, []⟩ : Fs).squeeze.2.state, []⟩ = (rA.1 ++ (rB.1 ++ rC.1), rC.2.1, rC.2.2) := by
    rw [plainRun_append, ← hrA]
    dsimp only
    rw [hsA, ← e646, e1]
  have h645 : σ (.n 645) = σ (.n 635) * gen ^ (2 * 4) := e645
  have hpt_take : (rA.1 ++ (rB.1 ++ rC.1)).take τ = rA.1 ++ rB.1 := by
    rw [← List.append_assoc]
    exact List.take_left' (by simp [hzAL, hzBL]; omega)
  have hchi_take : chis.take τ = chis.take 4 ++ (chis.drop 4).take (τ - 4) := by
    conv_lhs => rw [show τ = 4 + (τ - 4) by omega]
    rw [List.take_add]
  refine ⟨(⟨S2, []⟩ : Fs).squeeze.2.state, msA ++ (msB ++ msC), rA.1 ++ (rB.1 ++ rC.1), rC.2.2,
    Prod.ext q1.symm (Fs.eq_of_pend rfl), ?_, ?_, by rw [hv, hrun, e689], ?_, hpeC,
    by rw [e687]; exact htC, ?_, by rw [e683, htg], ?_, ?_, ?_, hn⟩
  · simp [hmsAL, hmsBL, hmsCL, qkeccakSlotBits_eq']; omega
  · rw [List.flatMap_append, readsAt_append, List.flatMap_append, readsAt_append]
    refine ⟨hcurA, ?_, ?_⟩
    · rw [pairs_length, hmsAL, ← h645]; exact hcurB
    · rw [pairs_length, pairs_length, hmsAL, hmsBL, ← h645]
      exact hcurC
  · rw [readsAt_append, readsAt_append]
    refine ⟨hzA, ?_, ?_⟩
    · rw [hzAL, ← word_g4, ← e675, ← e676]; exact hzB
    · rw [hzAL, hzBL, mul_assoc, ← pow_add, show 4 + (τ - 4) = τ by omega, ← htg, ← e683]
      exact hzC
  · rw [e688, mul_assoc, ← pow_add, h645, mul_assoc, ← pow_add, qkeccakSlotBits_eq']
    congr 2; omega
  · rw [hpt_take, List.drop_left' hzAL]; exact r3
  · rw [hpt_take, hchi_take, eqEval_append' _ _ _ _ (by simp [hzAL]; omega), ← h669]; exact r4
  · rw [hpp']; exact hppR

end
end LeanVM.Guest.B1.VerifySub

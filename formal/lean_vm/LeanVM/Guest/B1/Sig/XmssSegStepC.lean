/-
  LeanVM.Guest.B1.Sig.XmssSegStepC

  leanXMSS's chain step inline in `main_loop2`, for completeness: the step clamped to the chains,
  steps and powers the codeword uses, its reads below the codeword's base; a block completing
  inside another's range, and a `KECCAK` writing an earlier run.
-/

module

import LeanVM.Guest.B1.Sig.XmssStep
public import LeanVM.Guest.B1.Sig.XmssSegT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop2
public import LeanVM.Guest.B1.Sig.WotsCongr
public import LeanVM.Guest.B1.Sig.XmssScheme
public import LeanVM.Guest.B1.Sig.WotsComplete
import LeanVM.Guest.B1.Sig.KMsgComplete
import LeanVM.Guest.B1.Sig.Merkle
import LeanVM.Guest.B1.Sig.WotsArm

/-!
# The chain step in `main_loop2`, complete

* `sWc`: `sW` with its step's address and power clamped (`sW_weq`, `sW_power`), so that every
  value it reads lies below the codeword's digits or is the step's own;
* `SGood`: the values the step reads that its proofs need (the padding run and the powers `g^s`,
  `s < 13`); `sWc_shape`, `sGood_stable`, `sWc_sound`;
* `kecS_complete_at`: a `KECCAK` writing a run its inputs avoid.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol.Verifier (gen eOfNat)

@[expose] public section

variable {C : CallRel} {rd : Reader}

/-! ## The step, clamped -/

/-- **`sW` clamped**: the step's address and power clamped to the ones the codeword uses. -/
def sWc (b : Nat) : WotsT where
  step i s v c o := if i = 0 then k64 sLxPad sLxPP (.n (sA b + 2 * min s 2 + 1)) v (.n (sLxPad + 1)) c o
    else cst c (word i 0) :: k64 sLxPad sLxPP (.n (sA b + 2 * min s 2 + 1)) v (.n c) (c + 1) o
  size := sSize
  power j := sPower (min j 12)

theorem sW_weq (b : Nat) : WEq (sW b) (sWc b) 64 := by
  refine ⟨rfl, fun i hi s hs => ?_, fun j hj => ?_⟩
  · funext v c o
    simp only [sW, sWots, sWc, Nat.min_eq_left (show s ≤ 2 by omega)]
  · simp only [sW, sWots, sWc, Nat.min_eq_left (show j ≤ 12 by omega)]

theorem sW_power (b : Nat) {j : Nat} (hj : j ≤ 12) : (sW b).power j = (sWc b).power j := by
  simp only [sW, sWots, sWc, Nat.min_eq_left hj]

/-- The values leanXMSS's chain step reads that its proofs need: the padding run and the powers. -/
def SGood (σ : Val) : Prop :=
  PadOK σ sLxPad ∧ ∀ s < 13, σ (sPower s) = gen ^ s

theorem sWc_atoms (b : Nat) : StepAtoms (sWc b) := fun i _ _ _ _ => by
  show atomsOnly (if i = 0 then _ else _) = true
  split <;> rfl

theorem sWc_shape {b : Nat} (hB : (val% «main_loop2» "digest[0]") ≤ sA b) : StepShape (sWc b) (sA b + 6) := by
  intro i s v c o hc ho hco h1 h2
  have hs2 : min s 2 ≤ 2 := Nat.min_le_right _ _
  -- the cells the hash reads below the codeword are not its output
  have hpp : ¬ InR o 1 sLxPP := by
    rintro ⟨j, hj, e⟩; simp only [sLxPP, V.mk.injEq, true_and] at e; omega
  have had : ¬ InR o 1 (.n (sA b + 2 * min s 2 + 1)) := by
    rintro ⟨j, hj, e⟩; simp only [V.mk.injEq, true_and] at e; omega
  by_cases hi : i = 0
  · subst hi
    have hsz : (sWc b).size 0 = 1 := rfl
    have hst : (sWc b).step 0 s v c o =
        k64 sLxPad sLxPP (.n (sA b + 2 * min s 2 + 1)) v (.n (sLxPad + 1)) c o := rfl
    rw [hsz] at hco h1 ⊢
    rw [hst]
    refine ⟨k64_ssa hco (fun x hx => ?_) (Or.inl (by simp only [sLxPad]; omega)), fun x hx => ?_,
      fun x hx => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hpp
      · exact had
      · exact h2
      · rintro ⟨j, hj, e⟩; simp only [sLxPad, V.mk.injEq, true_and] at e; omega
    · rw [k64_outs] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl ⟨0, by omega, by simp⟩
      · exact Or.inr (mem_runV.mp hx)
    · rcases k64_vals _ _ _ _ _ c o hx with hx | rfl | ⟨k, hk, rfl⟩ | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inl ⟨val% «main_loop2» "pp", by omega, rfl⟩)
        · exact Or.inr (Or.inl ⟨_, by omega, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨sLxPad + 1, by simp only [sLxPad]; omega, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp⟩))
      · exact Or.inr (Or.inl ⟨_, by simp only [sLxPad]; omega, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr hx))
  · have hsz : (sWc b).size i = 2 := by
      show (if i = 0 then 1 else 2) = 2
      simp only [hi, ↓reduceIte]
    have hst : (sWc b).step i s v c o = [cst c (word i 0)] ++
        k64 sLxPad sLxPP (.n (sA b + 2 * min s 2 + 1)) v (.n c) (c + 1) o := by
      show (if i = 0 then _ else _) = _
      simp only [hi, ↓reduceIte]
      rfl
    rw [hsz] at hco h1 ⊢
    rw [hst]
    have hk : SSA (k64 sLxPad sLxPP (.n (sA b + 2 * min s 2 + 1)) v (.n c) (c + 1) o) :=
      k64_ssa (by omega) (fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hpp
        · exact had
        · exact h2
        · rintro ⟨j, hj, e⟩; simp only [V.mk.injEq, true_and] at e; omega)
        (Or.inl (by simp only [sLxPad]; omega))
    refine ⟨SSA.append' (ssa_single_atom trivial (by simp [aReads])) hk (P := fun x => x = .n c)
      (Q := fun x => x = .n (c + 1) ∨ InR o 1 x)
      (fun x hx => by simpa [cst, Stmt.vals, Atom.vals] using hx)
      (fun x hx => by
        rw [k64_outs] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl rfl
        · exact Or.inr (mem_runV.mp hx))
      (fun x hq hp => by
        subst hp
        rcases hq with e | ⟨j, hj, e⟩ <;> simp only [V.mk.injEq, true_and] at e <;> omega),
      fun x hx => ?_, fun x hx => ?_⟩
    · rw [outsList_append, k64_outs] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have e : x = .n c := by simpa [cst, outsList, aOuts] using hx
        subst e
        exact Or.inl ⟨0, by omega, by simp⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inl ⟨1, by omega, rfl⟩
        · exact Or.inr (mem_runV.mp hx)
    · rw [valsList_append] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have e : x = .n c := by simpa [cst, Stmt.vals, Atom.vals] using hx
        subst e
        exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp⟩))
      · rcases k64_vals _ _ _ _ _ (c + 1) o hx with hx | rfl | ⟨k, hk', rfl⟩ | hx
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact Or.inr (Or.inl ⟨val% «main_loop2» "pp", by omega, rfl⟩)
          · exact Or.inr (Or.inl ⟨_, by omega, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl ⟨0, by omega, by simp⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨1, by omega, rfl⟩))
        · exact Or.inr (Or.inl ⟨_, by simp only [sLxPad]; omega, rfl⟩)
        · exact Or.inr (Or.inr (Or.inr hx))

theorem sPower_nb (j : Nat) : NBv (val% «main_loop2» "rho") (sPower (min j 12)) :=
  ⟨(val% «main_loop2» "powers[0]") + min j 12, by have := Nat.min_le_right j 12; omega, rfl⟩

theorem sGood_congr {b : Nat} (hB : (val% «main_loop2» "digest[0]") ≤ sA b) {σ σ' : Val}
    (hσ : AgreeBelow (sA b + 6) σ σ') (h : SGood σ) : SGood σ' := by
  obtain ⟨g4, g5⟩ := h
  refine ⟨g4.congr (b := sA b + 6) (by simp [sLxPad]; omega) hσ, fun s hs => ?_⟩
  rw [show sPower s = V.n ((val% «main_loop2» "powers[0]") + s) from rfl,
    hσ.apply ⟨(val% «main_loop2» "powers[0]") + s, by omega, rfl⟩]
  exact g5 s hs

theorem sGood_stable {b : Nat} (hB : (val% «main_loop2» "digest[0]") ≤ sA b) :
    GoodStable (sA b + 6) (SGood) :=
  fun _ _ hσ h => sGood_congr hB hσ h

theorem sWc_sound {b : Nat} {σ : Val} (hg : SGood σ) :
    StepSound rd σ (sWc b)
      (fun i s y => (hcell [σ sLxPP, σ (.n (sA b + 2 * min s 2 + 1)), y, eOfNat i]).1) := by
  intro i s v c o h
  show σ (.n o) = (hcell [σ sLxPP, σ (.n (sA b + 2 * min s 2 + 1)), σ v, eOfNat i]).1
  by_cases hi : i = 0
  · subst hi
    have hst : (sWc b).step 0 s v c o =
        k64 sLxPad sLxPP (.n (sA b + 2 * min s 2 + 1)) v (.n (sLxPad + 1)) c o := rfl
    rw [hst] at h
    rw [k64_sound hg.1 h, hg.1.2.1, eOfNat_zero]
  · have hst : (sWc b).step i s v c o =
        cst c (word i 0) :: k64 sLxPad sLxPP (.n (sA b + 2 * min s 2 + 1)) v (.n c) (c + 1) o := by
      show (if i = 0 then _ else _) = _
      simp only [hi, ↓reduceIte]
    rw [hst] at h
    have e : σ (.n c) = word i 0 := h.atom (List.mem_cons_self ..)
    rw [k64_sound hg.1 (h.sub fun x hx => List.mem_cons_of_mem _ hx), e, word_eq_eOfNat]

theorem sWc_pow {b : Nat} {σ : Val} (hg : SGood σ) :
    ∀ s < 13, σ ((sWc b).power s) = gen ^ s := by
  intro s hs
  simp only [sWc, Nat.min_eq_left (show s ≤ 12 by omega)]
  exact hg.2 s hs

theorem sWc_pw (b : Nat) (hB : (val% «main_loop2» "digest[0]") ≤ sA b) : ∀ j, NBv (sA b + 6) ((sWc b).power j) :=
  fun j => (sPower_nb j).mono' (by omega)

/-! ## A `KECCAK` writing an earlier run -/

/-- **A `KECCAK` completes** writing the run of its `n` outputs (one, two or thirteen) at `o`, its
inputs off the run. -/
theorem kecS_complete_at (σ : Val) {ins : List V} (o : Nat) {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 13)
    (hl : ins.length = 13) (hin : ∀ v ∈ ins, ¬ InR o n v) (inOdd outOdd : Bool) :
    Completes C rd o (o + n) [kecS ins (runV o n) inOdd outOdd] σ
      (fun σ' => ∀ c < n, σ' (.n (o + c)) = kOut (ins.map σ) inOdd outOdd c) := by
  obtain ⟨oc, rfl⟩ := exists_cellCount hn
  have hins : ins.map (updRun σ o oc.cellCount (kOut (ins.map σ) inOdd outOdd)) = ins.map σ :=
    List.map_congr_left fun v hv => (updRun_ext σ o _ _) v (fun k h1 h2 e => hin v hv ⟨k - o,
      by omega, by rw [e]; congr 1; omega⟩)
  refine completes_atoms rfl (updRun_ext σ o _ _) (fun c hc => updRun_at σ o _ _ hc)
    (fun a ha => ?_)
  simp only [kecS, List.mem_singleton, Stmt.atom.injEq] at ha
  subst ha
  refine ⟨hl, oc, by simp [runV], ?_⟩
  rw [hins]
  intro c hco
  simp only [cells13, runV, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hco, Option.map_some, Option.getD_some, Function.comp]
  rw [updRun_at σ o _ _ hco, kOut]
  simp [c.isLt]

end
end LeanVM.Guest.B1.Sig

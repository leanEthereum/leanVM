/-
  Guest.Functions.Place.LpBound

  A words bound of `level_positions`' trees bounds its placed words, frames below `2^32`.
-/

module

import Guest.Functions.Place.LpProof
public import Guest.Functions.Whir.DataSpec
public import Guest.Functions.Selectors.LayoutBasic
public import Guest.Memory.Uniform
public import Guest.Functions.Place.Lp
import Guest.Value.Bits
import Mathlib.Tactic.NormNum

/-!
# A fresh memory

`freshRd L`: `layRd L` (a run's word at its addresses) with `0` elsewhere, so defined below every
`2^κ` (`lowDef_freshRd`); it holds `L` when its runs are disjoint and below the order of `g`
(`memL_freshRd`). `fresh_exists`: such a memory exists; `fresh_pair`: one holding a layout below
`b` and one within `[b, b + n)`. `relAtIn_leOn`: a words bound of a function's trees on the arguments `Pre` holds of bounds a
placed tree's words.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common

@[expose] public section

/-- The layout's words at its addresses, `0` elsewhere. -/
noncomputable def freshRd (L : Layout) : Reader := fun a ↦ some ((Tables.layRd L a).getD 0)

theorem lowDef_freshRd (κ : ℕ) (L : Layout) : LowDef κ (freshRd L) := fun _ _ ↦ rfl

theorem memL_freshRd {L : Layout} (hd : DisjL L) (hl : ∀ q ∈ L, q.1 + q.2.length < 2 ^ 64 - 1) :
    MemL (freshRd L) L := by
  intro q hq j hj
  have h := Tables.memLay_layRd (L := L) hd hl q hq j hj
  refine ⟨h.1, ?_⟩
  show some ((Tables.layRd L _).getD 0) = _
  rw [h.2]
  rfl

/-- **A memory defined low holds a layout of disjoint runs below the order of `g`.** -/
theorem fresh_exists (κ : ℕ) {L : Layout} (hd : DisjL L)
    (hl : ∀ q ∈ L, q.1 + q.2.length < 2 ^ 64 - 1) : ∃ rd, LowDef κ rd ∧ MemL rd L :=
  ⟨freshRd L, lowDef_freshRd κ L, memL_freshRd hd hl⟩

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem relAtIn_leOn {rd : Reader} {R D : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E}
    (h : RelAtIn coreProgram fs cert rd R D fp n f args rets) {Pre : List E → Prop} {B : ℕ}
    (hT : TotalLeOn coreProgram fs f Pre (fun _ ↦ B)) (hp : Pre args) : n ≤ B := by
  obtain ⟨t, hn, hv, hb, -, ht, -⟩ := h
  rw [← ht]
  exact hT rd t args rets hn hp hv hb

/-- Two layouts, one below `b` and one within `[b, b + n)`, disjoint and below the order of `g`. -/
theorem fresh_pair (κ : ℕ) {L Lin : Layout} {b n : ℕ} (hd : DisjL L) (hw : Within L b n)
    (hd' : DisjL Lin) (hw' : Within Lin 0 b) (hlt : b + n < 2 ^ 64 - 1) :
    ∃ rd, LowDef κ rd ∧ MemL rd (L ++ Lin) := by
  refine fresh_exists κ ?_ fun q hq ↦ ?_
  · refine List.pairwise_append.mpr ⟨hd, hd', fun a ha c hc ↦ Or.inr ?_⟩
    have := hw a ha
    have := hw' c hc
    omega
  · rcases List.mem_append.mp hq with hq | hq
    · have := hw q hq; omega
    · have := hw' q hq; omega

end
end LeanVM.Guest.Functions
/-!
# `level_positions` within a words bound

A placed tree on some memory is a valid tree, so a words bound of the function's trees (`TotalLeOn`)
bounds its words (`relAtIn_leOn`). `lp_bound`: with every frame below `2^32`, `level_positions`
placed after a fresh window table, fresh records (positions, and window pointers `qWins` past
them, the positions at most `qWins`) and a fresh run of a sponge holds on a fresh memory (`fresh_exists`), so
`lpN ≤ B`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol LeanVM.Protocol.Compile
open Common.Transcript
open Common

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem lpN_lt {name loop : FnId} {S d cd : ℕ} (hfs : ∀ f, fs f < 2 ^ 32) (hS : S ≤ 64) :
    lpN fs name loop S d cd < 2 ^ 40 := by
  unfold lpN sqTot
  have h1 := hfs name
  have h2 := hfs (dqwName d cd)
  have h3 := hfs loop
  have h4 := hfs (sqDecName (lpLvP d cd))
  have h5 := hfs (Memory.tailKey loop)
  have e1 : (S - 1 - 0) * fs loop ≤ 64 * 2 ^ 32 := Nat.mul_le_mul (by omega) h3.le
  have e2 : (S - 1 - 0) * fs (sqDecName (lpLvP d cd)) ≤ 64 * 2 ^ 32 := Nat.mul_le_mul (by omega) h4.le
  omega

/-- **A words bound of `level_positions`' trees bounds `lpN`**, frames below `2^32`. -/
theorem lp_bound (κ : ℕ) {name loop : FnId} {S d cd : ℕ}
    (hlp : FnIs name (osParams 5) (lpBody d cd loop))
    (hl : FnIs loop (osParams 5) (lpLoopBody d cd loop)) (hS : 0 < S) (hSo : S < ordG) (hSB : S ≤ 64)
    (hSQ : S * (128 / d) ≤ qWins)
    (hpw : digitsVal (osPowDigits (128 / d)) 1 = 128 / d)
    (hdec : QwDecodeAtDE fs cert κ d cd (dqwName d cd)) (hfit : cert loop (.n 17) + 13 ≤ fs loop)
    (hfs : ∀ f, fs f < 2 ^ 32) {B : ℕ}
    (hT : TotalLeOn coreProgram fs name (fun a ↦ a.getD 4 0 = ofK (addressOfIndex S)) (fun _ ↦ B)) :
    lpN fs name loop S d cd ≤ B := by
  set Q := 128 / d with hQ
  set M := S * Q with hM
  have hQle : Q ≤ 128 := Nat.div_le_self _ _
  have hMle : M ≤ 64 * 128 := Nat.mul_le_mul hSB hQle
  set S0 : KeccakState := Vector.replicate 25 0 with hS0
  set w : ℕ → E := fun j ↦ if j = 0 then 0 else challengeOf (sqStates S0 j) with hwd
  set pE := 2048 + qWins + M with hpE
  set fp0 := pE + 13 with hfp0
  set tabW : List E := (List.range 2048).map eOfNat with htabW
  set posW : List E := (List.range M).map fun k ↦ eOfNat (qwPosOf d (w (k / Q)) (k % Q))
    with hposW
  set ptrW : List E := (List.range M).map fun k ↦
    qwPtrAt cert (dqwName d cd) (lpDecPos fs name loop S d cd fp0 (k / Q)) d cd (k % Q) with hptrW
  set Lin0 : Layout := [(0, tabW), (2048, posW), (2048 + qWins, ptrW), (pE, cellsList S0)] with hLin0
  have hlC : (cellsList S0).length = 13 := by simp [cellsList]
  have hLW : Within Lin0 0 fp0 := by
    intro q hq
    simp only [hLin0, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> simp [htabW, hposW, hptrW, hlC] <;> omega
  have hlT : tabW.length = 2048 := by simp [htabW]
  have hlP : posW.length = M := by simp [hposW]
  have hlR : ptrW.length = M := by simp [hptrW]
  have hLD : DisjL Lin0 := by
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons
      (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · left; simp only [hlT]; omega
      · left; simp only [hlT]; omega
      · left; simp only [hlT]; omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · left; simp only [hlP]; omega
      · left; simp only [hlP]; omega
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      left; simp only [hlR]; omega
  have hmemQ : ∀ j < S, ∀ i < Q, j * Q + i < M := fun j hj i hi ↦ by
    have := Nat.mul_le_mul_right Q (show j + 1 ≤ S by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have hdm : ∀ j < S, ∀ i < Q, (j * Q + i) / Q = j ∧ (j * Q + i) % Q = i := fun j _ i hi ↦ by
    have hQ0 : 0 < Q := by omega
    refine ⟨?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ0, Nat.div_eq_of_lt hi, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  obtain ⟨Lown, hW, hD, hR⟩ := lp_placed fs cert κ hlp hl hS hSo hSB hpw hdec hfit
    (w := w) (t0 := ofK (addressOfIndex pE)) (S0 := S0)
    (fun t _ ↦ by simp [hwd, Nat.add_comm 1 t]) (eq := 2048) (tabs := ofK (addressOfIndex 0))
    (Lin := Lin0) fp0
    (fun k hk ↦ ⟨⟨(2048, posW), by simp [hLin0], Nat.le_add_right _ _, by rw [hlP]; exact Nat.add_lt_add_left hk _⟩,
      ⟨(2048 + qWins, ptrW), by simp [hLin0], by omega, by
        rw [hlR, Nat.add_assoc]
        exact Nat.add_lt_add_left (Nat.add_lt_add_left hk _) _⟩⟩)
    (fun t ht ↦ ⟨t, by rw [Main.addr_ofK, Nat.zero_add],
      ⟨(0, tabW), by simp [hLin0], by omega, by rw [hlT]; omega⟩⟩)
    (fun o h1 h2 ↦ ⟨pE + o, Main.addr_ofK _ _,
      ⟨(pE, cellsList S0), by simp [hLin0], by omega, by rw [hlC]; omega⟩⟩)
    (fun rd _ hm ↦ by
      have hT0 := hm (0, tabW) (by simp [hLin0])
      have hP0 := hm (2048, posW) (by simp [hLin0])
      have hW0 := hm (2048 + qWins, ptrW) (by simp [hLin0])
      have hC0 := hm (pE, cellsList S0) (by simp [hLin0])
      refine ⟨sq_ptrAt_of_reads hC0, fun n hn ↦ ?_, fun j hj i hi ↦ ⟨?_, ?_⟩⟩
      · have h := hT0 n (by simp [htabW]; norm_num [winTabBits] at hn; omega)
        simpa [htabW] using h
      · have h := hP0 (j * Q + i) (by simp [hposW]; exact hmemQ j hj i hi)
        simp only [hposW, List.getElem_map, List.getElem_range, (hdm j hj i hi).1, (hdm j hj i hi).2] at h
        exact h
      · have h := hW0 (j * Q + i) (by simp [hptrW]; exact hmemQ j hj i hi)
        simp only [hptrW, List.getElem_map, List.getElem_range, (hdm j hj i hi).1,
          (hdm j hj i hi).2] at h
        exact (loadHolds_ofK_iff (by
          show 2048 + qWins + (j * Q + i) = 2048 + (qWins + (j * Q + i))
          omega)).mp h)
  have hlt := lpN_lt (name := name) (loop := loop) (d := d) (cd := cd) hfs hSB
  have hqW : qWins < 2 ^ 20 := by decide
  obtain ⟨rd, hlow, hm⟩ := fresh_pair κ hD hW hLD hLW (by omega)
  exact relAtIn_leOn (hR rd hlow hm) hT (by simp [gen_pow_eq_ofK])

end
end LeanVM.Guest.Functions

/-
  LeanVM.Guest.B1.VerifySub.Ctab

  `verify_sub`'s ring map: its sixteen challenges, and their Frobenius coefficients
  `c_table`.
-/

module

import LeanVM.Guest.B1.VerifySub.Front
public import LeanVM.Guest.B1.VerifySub.Template
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.VerifySub.Bus
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.Lib
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The ring map's challenges and `c_table`

* `vsMapsT_holds`: the first squeeze of the sponge `verify_keccak` leaves (a full queue) and fifteen
  more from the state its pointer names, stored in `map_challenges`: from that sponge, `ringSwitch`
  returns the target and weight of these sixteen challenges.
* `vsCtabT_holds`: `c_table[8p + b] = f_p · g_b^(2^(8p))`, by eight squarings per block, is
  `ringCoefficients f g`; then the call of `ring_switch_target`.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {next : Prop} {kret : List E → Prop}

/-! ## The ring map's challenges -/

theorem loads_map {p : ℕ} (f : ℕ → ℕ) : ∀ (l : List ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ (l.map fun i ↦ vsLd (f i) p i) nx kret →
      (∀ i ∈ l, LoadHolds rd (σ (.n p)) i (σ (.n (f i)))) ∧ nx
  | [], _, h => ⟨fun _ h ↦ absurd h (by simp), h⟩
  | i :: l, _, h => by
    obtain ⟨li, h⟩ := h
    obtain ⟨hl, hn⟩ := loads_map f l h
    exact ⟨fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact li
      · exact hl x hx, hn⟩

/-- The block of the ring map's squeeze `i`: the permutation, its challenge copied. -/
def vsMapSqz (i : ℕ) : List Stmt :=
  [permA (vsZeroRate ++ vRun (vsMapPrev i) 5) (vRun (v% "map_run[1]" + 17 * i) 13)] ⧺
    challengeT (.n (v% "map_run[1]" + 17 * i)) (.n (v% "map_run[1][1]" + 17 * i)) (v% "map_ch[1]~0" + 17 * i) ⧺
    [vsCopy (v% "map_ch[1]" + 17 * i) (v% "map_ch[1]~2" + 17 * i)]

theorem vsMapPrev_succ (n : ℕ) : vsMapPrev (n + 1) = v% "map_run[1]" + 17 * n + 8 := by
  simp only [vsMapPrev, Nat.add_one_ne_zero, ↓reduceIte]; omega

/-- **The fifteen squeezes**: after `n` of them from the state `N` whose cells `8 .. 12` are at
`map_cap`, the next squeeze reads the state of the `n`, squeeze `i` the challenge `i + 1`. -/
theorem maps_loop (hz : PadRunOk σ 7) {N : KeccakState} (hc :
    (vRun v% "map_cap" 5).map σ = capOf N) :
    ∀ (n : ℕ) {nx : Prop}, Stmt.HoldsList C rd σ ((List.range n).flatMap vsMapSqz) nx kret →
      (vRun (vsMapPrev n) 5).map σ = capOf ((⟨N, []⟩ : Fs).squeezeN n).2.state ∧
        (∀ i < n, σ (.n (vsCh (i + 1))) = ((⟨N, []⟩ : Fs).squeezeN n).1.getD i 0) ∧ nx := by
  intro n
  induction n with
  | zero => exact fun h ↦ ⟨hc, fun i hi ↦ absurd hi (by omega), h⟩
  | succ n ih =>
    intro nx h
    rw [List.range_succ, List.flatMap_append, holdsList_append] at h
    obtain ⟨hcn, hv, h'⟩ := ih h
    rw [List.flatMap_singleton, vsMapSqz, holdsList_append, holdsList_append] at h'
    obtain ⟨hp, h''⟩ := Tables.permHolds_of (by simp [vsZeroRate, rateIns]) h'
    obtain ⟨hch, h3⟩ := (holds_challengeT _ _ _ _ _).1 h''
    obtain ⟨hcp, hn⟩ := holds_atom1.1 h3
    simp only [Atom.Holds] at hcp
    set T := ((⟨N, []⟩ : Fs).squeezeN n).2 with hT
    have hTp : T = ⟨T.state, []⟩ := vs_fs_eta (vs_squeezeN_pend n _ rfl)
    have hr : RunOf σ (vRun (v% "map_run[1]" + 17 * n) 13) (⟨T.state, []⟩ : Fs).perm :=
      permA_carried (by simp) (by rw [List.map_append, vsZeroRate_map hz, hcn]) hp
    have hsq : (⟨N, []⟩ : Fs).squeezeN (n + 1) =
        (((⟨N, []⟩ : Fs).squeezeN n).1 ++ [challengeOf (⟨T.state, []⟩ : Fs).perm],
          ⟨(⟨T.state, []⟩ : Fs).perm, []⟩) := by
      rw [squeezeN_succ', ← hT, hTp]
      rfl
    have hlen : ((⟨N, []⟩ : Fs).squeezeN n).1.length = n := vs_squeezeN_length n _
    have hcv : σ (.n (vsCh (n + 1))) = challengeOf (⟨T.state, []⟩ : Fs).perm := by
      rw [show v% "map_run[1][1]" + 17 * n = v% "map_run[1]" + 17 * n + 1 by ring] at hch
      have := Tables.runOf_challenge hr hch
      rw [show vsCh (n + 1) = v% "map_ch[1]" + 17 * n by simp [vsCh]; omega, hcp]
      rwa [show v% "map_ch[1]~0" + 17 * n + 2 = v% "map_ch[1]~2" + 17 * n by ring] at this
    refine ⟨?_, fun i hi ↦ ?_, hn⟩
    · rw [hsq, vsMapPrev_succ, ← Tables.vRun_drop8, hr.cap_eq (by simp)]
    · rw [hsq]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hv i hi, List.getD_append _ _ _ _ (by omega)]
      · rw [hcv, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        rfl

/-- **The ring map's challenges**: from the sponge `s` whose first squeeze `verify_keccak` returns
(`map_first`, copied as the first challenge) with a pointer `sp` naming the state it leaves,
`ringSwitch` returns the target and weight of the sixteen challenges stored at `map_challenges`, and the cells `8 .. 12`
of the state it leaves are at `lambda_cap`. -/
theorem vsMapsT_holds (hz : PadRunOk σ 7) {s : Fs} (ht : PtrOf rd (σ (.n v% "sp")) s.squeeze.2.state)
    (h586 : σ (.n v% "map_first") = s.squeeze.1) (h : Stmt.HoldsList C rd σ vsMapsT next kret) :
    ∃ (chs : List E) (S' : KeccakState), chs.length = 16 ∧ (∀ i < 16, σ (.n (vsCh i)) = chs.getD i 0) ∧
      ReadsAt rd (σ (.n v% "map_challenges")) chs ∧
      (∀ point sl : List E, RunsTo (ringSwitch point sl) s []
        (ringTarget sl (chs.take ringMapWidth) (chs.drop ringMapWidth),
          fun r ↦ ringWeight point r
            (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth))) ⟨S', []⟩) ∧
      (vRun v% "lambda_cap" 5).map σ = capOf S' ∧ next := by
  simp only [vsMapsT, holdsList_append] at h
  obtain ⟨c587, h⟩ := holds_atom1.1 h
  simp only [Atom.Holds] at c587
  obtain ⟨hl0, h⟩ := (holds_stLoadT _ _ _ _).1 h
  set N := s.squeeze.2.state
  have hc := stLoadT_capOf hl0 ht
  obtain ⟨hc15, hv15, h⟩ := maps_loop hz hc 15 h
  obtain ⟨-, h⟩ := h
  obtain ⟨hl, hn⟩ := loads_map vsCh (List.range 16) h
  set chs := (List.range 16).map fun i ↦ σ (.n (vsCh i)) with hchs
  have hchs' : s.squeeze.1 :: ((⟨N, []⟩ : Fs).squeezeN 15).1 = chs := by
    apply List.ext_getElem (by simp [chs, vs_squeezeN_length])
    intro i h1 h2
    rcases i with _ | i
    · simp [chs, vsCh, c587, h586]
    · have hi : i < 15 := by
        have h16 := h1
        simp only [List.length_cons, vs_squeezeN_length] at h16
        omega
      have e : (((⟨N, []⟩ : Fs).squeezeN 15).1).getD i 0 = σ (.n (vsCh (i + 1))) := (hv15 i hi).symm
      rw [List.getElem_cons_succ, ← List.getD_eq_getElem _ 0, e]
      simp only [chs, List.getElem_map, List.getElem_range]
  have hend : ((⟨N, []⟩ : Fs).squeezeN 15).2 = ⟨((⟨N, []⟩ : Fs).squeezeN 15).2.state, []⟩ :=
    vs_fs_eta (vs_squeezeN_pend 15 _ rfl)
  obtain ⟨hs1, hs2⟩ := Fs.squeezeN_parts
    (show s.squeezeN 16 = (chs, ((⟨N, []⟩ : Fs).squeezeN 15).2) by
      rw [← hchs']
      rfl)
  refine ⟨chs, _, by simp [chs], fun i hi ↦ by simp [chs, List.getD_eq_getElem?_getD, hi],
    fun k hk ↦ ?_, fun point sl ↦ ?_, by simpa [vsMapPrev] using hc15, hn⟩
  · simp only [chs, List.length_map, List.length_range] at hk
    simpa [chs] using hl k (List.mem_range.2 hk)
  · have r := (runsTo_sampleN 16 s).bind (f := fun challenges ↦ do
        let f := challenges.take ringMapWidth
        let g := challenges.drop ringMapWidth
        let coefficients := ringCoefficients f g
        let target := ringTarget sl f g
        return (target, fun rPrime ↦ ringWeight point rPrime coefficients)) (runsTo_ret _ _)
    rw [hs1, hs2] at r
    exact r.of_eq rfl rfl rfl hend

/-! ## `c_table` -/

/-- **Eight squarings** from the previous power `a`. -/
theorem vsSqT_holds {b s q : ℕ} {a : E} {nx : Prop}
    (ha : σ (.n (if q = 0 then vsCh (8 + b) else s + 1 + 9 * q - 2)) = a)
    (h : Stmt.HoldsList C rd σ (vsSqT b s q) nx kret) :
    σ (.n (s + 1 + 9 * q + 7)) = a ^ 2 ^ 8 ∧ nx := by
  rw [vsSqT, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl] at h
  simp only [List.map_cons, List.map_nil, vsMul] at h
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, hn⟩ := h
  have e2 : ∀ t : ℕ, t + 2 - 1 = t + 1 := fun t ↦ by omega
  simp only [Atom.Holds, ↓reduceIte, Nat.add_zero, Nat.add_sub_cancel, e2,
    OfNat.ofNat_ne_zero, one_ne_zero] at m0 m1 m2 m3 m4 m5 m6 m7
  rw [ha] at m0
  refine ⟨?_, hn⟩
  rw [m7, m6, m5, m4, m3, m2, m1, m0]
  ring

/-- The steps of block `b` from term `j`: `k` squaring runs, products and stores. -/
theorem ctab_chain {b s : ℕ} : ∀ (k j : ℕ) {nx : Prop},
    σ (.n (if j = 0 then vsCh (8 + b) else s + 1 + 9 * j - 2)) =
      σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * j) →
    Stmt.HoldsList C rd σ ((List.range' j k).flatMap fun q ↦
      vsSqT b s q ++ [vsMul (s + 1 + 9 * q + 8) (vsCh (q + 1)) (s + 1 + 9 * q + 7),
        vsLd (s + 1 + 9 * q + 8) v% "c_table" (8 * (q + 1) + b)]) nx kret →
    (∀ q, j ≤ q → q < j + k → LoadHolds rd (σ (.n v% "c_table")) (8 * (q + 1) + b)
      (σ (.n (vsCh (q + 1))) * σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * (q + 1)))) ∧ nx
  | 0, j, _, _, h => ⟨fun q h1 h2 ↦ absurd h2 (by omega), h⟩
  | k + 1, j, _, ha, h => by
    rw [List.range'_succ, List.flatMap_cons, holdsList_append, holdsList_append] at h
    obtain ⟨e7, h⟩ := vsSqT_holds ha h
    obtain ⟨m8, l8, h⟩ := h
    simp only [Atom.Holds] at m8 l8
    have ha' : σ (.n (if j + 1 = 0 then vsCh (8 + b) else s + 1 + 9 * (j + 1) - 2)) =
        σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * (j + 1)) := by
      simp only [Nat.add_one_ne_zero, ↓reduceIte]
      rw [show s + 1 + 9 * (j + 1) - 2 = s + 1 + 9 * j + 7 by omega, e7, ← pow_mul, ← pow_add,
        show 8 * (j + 1) = 8 * j + 8 by ring]
    obtain ⟨ih, hn⟩ := ctab_chain k (j + 1) ha' h
    refine ⟨fun q h1 h2 ↦ ?_, hn⟩
    rcases Nat.eq_or_lt_of_le h1 with e | h1
    · rw [← e]
      rw [m8, e7, ← pow_mul, ← pow_add] at l8
      rw [show 8 * (j + 1) = 8 * j + 8 by ring]
      exact l8
    · exact ih q h1 (by omega)

/-- **Block `b` of `c_table`**: `c[8p + b] = f_p · g_b^(2^(8p))`. -/
theorem ctab_block {b : ℕ} {nx : Prop} (h : Stmt.HoldsList C rd σ (vsCtabBlock b) nx kret) :
    (∀ p < 8, LoadHolds rd (σ (.n v% "c_table")) (8 * p + b)
      (σ (.n (vsCh p)) * σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * p))) ∧ nx := by
  simp only [vsCtabBlock, holdsList_append] at h
  obtain ⟨m0, l0, h⟩ := h
  simp only [Atom.Holds] at m0 l0
  rw [List.range_eq_range'] at h
  obtain ⟨hc, hn⟩ := ctab_chain (b := b) (s := v% "c_term[0]" + 64 * b) 7 0 (by simp) h
  refine ⟨fun p hp ↦ ?_, hn⟩
  rcases p with _ | q
  · rw [m0] at l0
    simpa using l0
  · exact hc q (by omega) (by omega)

theorem ctab_blocks : ∀ (l : List ℕ) {nx : Prop},
    Stmt.HoldsList C rd σ (l.flatMap vsCtabBlock) nx kret →
      (∀ b ∈ l, ∀ p < 8, LoadHolds rd (σ (.n v% "c_table")) (8 * p + b)
        (σ (.n (vsCh p)) * σ (.n (vsCh (8 + b))) ^ 2 ^ (8 * p))) ∧ nx
  | [], _, h => ⟨fun _ h ↦ absurd h (by simp), h⟩
  | b :: l, _, h => by
    rw [List.flatMap_cons, holdsList_append] at h
    obtain ⟨hb, h⟩ := ctab_block h
    obtain ⟨hl, hn⟩ := ctab_blocks l h
    exact ⟨fun x hx ↦ by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hb
      · exact hl x hx, hn⟩

/-- `ringCoefficients`' fold from block `j`: block `p` is `f_p` times the row raised to
`2^(8 (j + p))`. -/
theorem ringCoefficients_foldl (g : List E) : ∀ (f acc : List E) (j : ℕ),
    (f.foldl (fun (acc : List E × List E) fP ↦ (acc.1 ++ acc.2.map (fP * ·),
        acc.2.map (frobenius8 · 1))) (acc, g.map (· ^ 2 ^ (8 * j)))).1 =
      acc ++ (List.range f.length).flatMap fun p ↦ g.map fun x ↦ f.getD p 0 * x ^ 2 ^ (8 * (j + p))
  | [], acc, j => by simp
  | fP :: f, acc, j => by
    have hg : (g.map (· ^ 2 ^ (8 * j))).map (frobenius8 · 1) = g.map (· ^ 2 ^ (8 * (j + 1))) := by
      rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp only [Function.comp, frobenius8, ringMapWidth, ← pow_mul, ← pow_add,
        show 8 * j + 8 * 1 = 8 * (j + 1) by ring]
    have ih := ringCoefficients_foldl g f (acc ++ (g.map (· ^ 2 ^ (8 * j))).map (fP * ·)) (j + 1)
    rw [← hg] at ih
    rw [List.foldl_cons]
    refine ih.trans ?_
    rw [List.append_assoc, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    refine congrArg (acc ++ ·) (congrArg₂ (· ++ ·) ?_ ?_)
    · rw [List.map_map]
      refine List.map_congr_left fun x _ ↦ ?_
      simp
    · refine List.flatMap_congr fun p _ ↦ List.map_congr_left fun x _ ↦ ?_
      simp only [List.getD_cons_succ, show j + 1 + p = j + (p + 1) by omega]

/-- **`ringCoefficients` of eight `f`s**, block by block. -/
theorem ringCoefficients_eq {f g : List E} (hf : f.length = 8) :
    ringCoefficients f g =
      (List.range 8).flatMap fun p ↦ g.map fun x ↦ f.getD p 0 * x ^ 2 ^ (8 * (0 + p)) := by
  have hg0 : g.map (· ^ 2 ^ (8 * 0)) = g := by simp
  have e := ringCoefficients_foldl g f [] 0
  rw [hg0, hf, List.nil_append] at e
  exact e

theorem readsAt_flatMap8 {p : E} {F : ℕ → List E} (hF : ∀ q, (F q).length = 8) :
    ∀ n, (∀ q < n, ∀ b < 8, LoadHolds rd p (8 * q + b) ((F q).getD b 0)) →
      ReadsAt rd p ((List.range n).flatMap F)
  | 0, _ => by simp [ReadsAt]
  | n + 1, h => by
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine readsAt_append.2 ⟨readsAt_flatMap8 hF n fun q hq ↦ h q (by omega), ?_⟩
    have hl : ((List.range n).flatMap F).length = 8 * n := by
      simp [List.length_flatMap, hF, mul_comm]
    rw [hl]
    intro b hb
    rw [loadHolds_mul_gen_pow]
    have := h n (by omega) b (by rw [hF] at hb; exact hb)
    rwa [List.getD_eq_getElem _ _ hb] at this

/-- **`c_table`**: the Frobenius coefficients of the sixteen challenges, then the
call of `ring_switch_target`. -/
theorem vsCtabT_holds {chs : List E} (hl : chs.length = 16)
    (hch : ∀ i < 16, σ (.n (vsCh i)) = chs.getD i 0)
    (h : Stmt.HoldsList C rd σ vsCtabT next kret) :
    ReadsAt rd (σ (.n v% "c_table")) (ringCoefficients (chs.take ringMapWidth) (chs.drop ringMapWidth)) ∧
      C fn_idx% «ring_switch_target» [σ (.n v% "slices"), σ (.n v% "map_challenges")] [σ (.n v% "target@1")] ∧
          next := by
  simp only [vsCtabT, holdsList_append] at h
  obtain ⟨-, h⟩ := h
  obtain ⟨hb, h⟩ := ctab_blocks (List.range 8) h
  obtain ⟨hc, hn⟩ := h
  refine ⟨?_, hc, hn⟩
  have hft : (chs.take ringMapWidth).length = 8 := by simp [ringMapWidth, hl]
  rw [ringCoefficients_eq hft]
  refine readsAt_flatMap8 (fun q ↦ by simp [ringMapWidth, hl]) 8 fun p hp b hb' ↦ ?_
  have e := hb b (List.mem_range.2 hb') p hp
  rw [hch p (by omega), hch (8 + b) (by omega)] at e
  have h1 : (chs.take ringMapWidth).getD p 0 = chs.getD p 0 := by
    simp [List.getD_eq_getElem?_getD, ringMapWidth, hp]
  have h3 : (chs.drop ringMapWidth).getD b 0 = chs.getD (8 + b) 0 := by
    simp [List.getD_eq_getElem?_getD, ringMapWidth, List.getElem?_drop]
  have hb8 : b < (chs.drop ringMapWidth).length := by simp [ringMapWidth, hl]; omega
  have h4 : (chs.drop ringMapWidth)[b]'hb8 = chs.getD (8 + b) 0 := by
    rw [← List.getD_eq_getElem _ 0 hb8, h3]
  rw [List.getD_eq_getElem _ _ (by simpa using hb8), List.getElem_map]
  simp only [h1, h4, zero_add]
  exact e

end
end LeanVM.Guest.B1.VerifySub

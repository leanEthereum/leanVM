/-
  LeanVM.Guest.B1.Tables.VtC.AHTail

  What `verify_tables`' callees read, on a memory holding the caller's buffers, the frame runs and the
  own buffers; its two last calls by the kernel.
-/

module

import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
public import LeanVM.Guest.B1.Tables.VtC.APSec

/-!
# What the callees read

`ownW_getElem?_ne`, `ownW_getD_tail`: the own buffers' words but the records' do not depend on the records'
pointers; the last four buffers' words. `ownF_mem`: own buffer `j` in the own buffers' layout.
`linP_sub`, `epcL_sub`: the prefix's and `eq_prefix_chain_rev`'s words are caller's buffers or own buffers.
`vt_cur_rounds`: the stream words of the rounds loop. `vt_loopLin`, `vt_loopLin_region`: the rounds loop's
words, inside the caller's buffers, the frame runs and the own buffers. `vtPreB_callS`: the two last calls
(the kernel), none a dispatch.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

/-! ## Lists -/

theorem getElem?_append4 {α : Type} (X : List α) (a a' b c d : α) {j : ℕ} (hj : j ≠ X.length) :
    (X ++ [a, b, c, d])[j]? = (X ++ [a', b, c, d])[j]? := by
  rcases Nat.lt_or_ge j X.length with h | h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right h, List.getElem?_append_right h]
    obtain ⟨m, hm⟩ : ∃ m, j - X.length = m + 1 := ⟨j - X.length - 1, by omega⟩
    rw [hm]
    simp

theorem readsAt_left {rd : Reader} {p : E} {l m : List E} (h : ReadsAt rd p (l ++ m)) : ReadsAt rd p l :=
  (readsAt_append.mp h).1

theorem readsAt_dropP {rd : Reader} {b : ℕ} {L : List E} (j : ℕ) (h : ReadsAt rd (ptr b) L) :
    ReadsAt rd (ptr (b + j)) (L.drop j) := by
  rcases Nat.le_total j L.length with hj | hj
  · have := readsAt_ptr_append (b := b) (xs := L.take j) (ys := L.drop j) (by rwa [List.take_append_drop])
    rwa [List.length_take, min_eq_left hj] at this
  · rw [List.drop_eq_nil_of_le hj]
    exact readsAt_nil _ _

theorem regionL_of_sub {L : Main.Layout} {q : ℕ × List E} (hq : q ∈ L) {b : ℕ} {l : List E} (h1 : q.1 ≤ b)
    (h2 : b + l.length ≤ q.1 + q.2.length) {i : ℕ} (hi1 : b ≤ i) (hi2 : i < b + l.length) : RegionL L i :=
  ⟨q, hq, by omega, by omega⟩

theorem regionL_of_mem {L : Main.Layout} {q : ℕ × List E} (hq : q ∈ L) {i : ℕ} (hi1 : q.1 ≤ i)
    (hi2 : i < q.1 + q.2.length) : RegionL L i :=
  ⟨q, hq, hi1, hi2⟩

/-! ## The own buffers -/

namespace VtHonest

variable (H : VtHonest) (B : VtBases)

/-- **The own buffers' words but the records' do not depend on the records' pointers.** -/
theorem ownW_getElem?_ne (tr tr' : ℕ → E) {j : ℕ} (hj : j ≠ lit% vtOwnZ) : (H.ownW B tr)[j]? = (H.ownW B tr')[j]? := by
  unfold VtHonest.ownW
  exact getElem?_append4 _ _ _ _ _ _ (by simp [VtHonest.shW_length]; omega)

/-- **The last four own buffers' words**: the records, the running products, the challenges, `zc_peq`. -/
theorem ownW_getD_tail (tr : ℕ → E) (i : ℕ) : (H.ownW B tr).getD (lit% vtOwnZ + i) [] =
    [(zcRoundsW tr H.Sz H.target (vtCurZ B) H.xsR H.n).take 105 ++ List.replicate (105 - 3 * (H.n + 1)) 0,
      (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0,
      (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0,
      ((List.range (H.n + 1)).map (prefixProd 1 H.chiW ((H.point.map (1 + ·)).take H.n))).take 35 ++
        List.replicate (35 - (H.n + 1)) 0].getD i [] := by
  unfold VtHonest.ownW
  exact getD_append_len (by simp [VtHonest.shW_length])

variable {cert : FnId → V → ℕ} {fs : FnId → ℕ} {fp : ℕ} {fps : List ℕ}

theorem ownF_length : (H.ownF B cert fs fp fps).length = lit% vtNOwn := H.ownW_length B _

/-- **Own buffer `j`** in the own buffers' layout. -/
theorem ownF_mem {j : ℕ} (hj : j < lit% vtNOwn) :
    (H.ownJ fs fp j, (H.ownF B cert fs fp fps).getD j []) ∈
      bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps) := by
  have hl := H.ownF_length B (cert := cert) (fs := fs) (fp := fp) (fps := fps)
  have hb : (bases (fp + fs fn_idx% «verify_tables») H.sizes).length = lit% vtNOwn := by
    rw [length_bases, H.sizes_length]
  rw [bufL, VtHonest.ownJ, VtHonest.ownAt, List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega)]
  exact List.mem_iff_getElem.mpr ⟨j, by simp [hl, hb, hj], by simp⟩

/-- Own buffer `j`, not the records, holds its honest words. -/
theorem ownF_getD_ne {j : ℕ} (hj : j ≠ lit% vtOwnZ) : (H.ownF B cert fs fp fps).getD j [] = H.ownW0 B j := by
  have := congrArg (fun o ↦ Option.getD o []) (H.ownW_getElem?_ne B (vtTr fs cert fp (fps.getD lit% vtNPre 0)) (fun _ ↦ 0) hj)
  simp only [← List.getD_eq_getElem?_getD] at this
  exact this

/-- The records' buffer. -/
theorem ownF_rounds : (H.ownF B cert fs fp fps).getD lit% vtOwnZ [] =
    (zcRoundsW (vtTr fs cert fp (fps.getD lit% vtNPre 0)) H.Sz H.target (vtCurZ B) H.xsR H.n).take 105 ++
      List.replicate (105 - 3 * (H.n + 1)) 0 :=
  H.ownW_getD_tail B _ 0

theorem ownF_cprod : (H.ownF B cert fs fp fps).getD lit% (vtOwnZ + 1) [] =
    (zcCprodW H.Sz H.target H.xsR H.n).take 35 ++ List.replicate (35 - (H.n + 1)) 0 :=
  H.ownW_getD_tail B _ 1

theorem ownF_rk : (H.ownF B cert fs fp fps).getD lit% (vtOwnZ + 2) [] =
    (zcRkW H.Sz H.target H.xsR H.n).take 34 ++ List.replicate (34 - H.n) 0 :=
  H.ownW_getD_tail B _ 2

/-! ## The prefix's and `eq_prefix_chain_rev`'s words -/

variable {S₀ : KeccakState}

/-- **The prefix's words** are the caller's buffers or own buffers. -/
theorem linP_sub {q : ℕ × List E} (hq : q ∈ H.linP B fs S₀ fp) :
    q ∈ H.linLAt B S₀ ∨ q ∈ bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps) := by
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl hq
  · right
    obtain ⟨a, b⟩ := q
    obtain ⟨j, hj, e⟩ := List.mem_eraseIdx_iff_getElem?.mp hq
    rw [bufL, List.getElem?_zip_eq_some] at e
    rw [bufL]
    refine List.mem_iff_getElem?.mpr ⟨j, List.getElem?_zip_eq_some.mpr ⟨e.1, ?_⟩⟩
    rw [VtHonest.ownF, H.ownW_getElem?_ne B _ (fun _ ↦ 0) hj]
    exact e.2

/-- **`eq_prefix_chain_rev`'s words** are the caller's buffers or own buffers. -/
theorem epcL_sub {q : ℕ × List E} (hq : q ∈ H.epcL B fs fp) :
    q ∈ H.linLAt B S₀ ∨ q ∈ bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps) := by
  have own : ∀ j < lit% vtNOwn, j ≠ lit% vtOwnZ → (H.ownJ fs fp j, H.ownW0 B j) ∈
      bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps) := fun j hj h ↦ by
    rw [← H.ownF_getD_ne B h]; exact H.ownF_mem B hj
  simp only [VtHonest.epcL, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact Or.inr (own lit% (vtOwnZ + 3) (by norm_num) (by norm_num))
  · exact Or.inl (by simp [VtHonest.linLAt, VtHonest.linL])
  · exact Or.inr (own lit% (vtOwnZ + 2) (by norm_num) (by norm_num))
  · have e : H.ownW0 B 16 = H.point.map (1 + ·) := H.ownW0_mid B (k := 0) (by norm_num)
    have := own 16 (by norm_num) (by norm_num)
    rw [e] at this
    exact Or.inr this

/-! ## The stream words -/

theorem words_length (h : H.Ok) : H.words.length = 6 + 3 * H.n + H.sentW.length := by
  simp only [VtHonest.words, List.length_append, h.hx5, List.length_singleton, h.hxR]

/-- The rounds loop's words in the stream. -/
theorem words_drop6 (h : H.Ok) : H.words.drop 6 = H.xsR ++ H.sentW := by
  rw [show H.words = (H.xs5 ++ [H.bv]) ++ (H.xsR ++ H.sentW) by simp [VtHonest.words]]
  exact List.drop_left' (by simp [h.hx5])

theorem cur_mem : (B.cur, H.words) ∈ H.linLAt B S₀ := by
  simp [VtHonest.linLAt, VtHonest.linL, VtHonest.curW]

/-- **The rounds loop's words** at the cursor's word `6`. -/
theorem vt_cur_rounds (h : H.Ok) {rd : Reader} (hlin : MemL rd (H.linLAt B S₀)) :
    ReadsAt rd (ptr (B.cur + 6)) H.xsR := by
  have := readsAt_dropP 6 (hlin _ (H.cur_mem B))
  rw [H.words_drop6 h] at this
  exact readsAt_left this

/-- A run of the stream's words from word `j`, `j + m` words at most, lies in the cursor's buffer. -/
theorem cur_region (h : H.Ok) {j m : ℕ} (hjm : j + m ≤ 6 + 3 * H.n) {i : ℕ} (hi1 : B.cur + j ≤ i)
    (hi2 : i < B.cur + j + m) : RegionL (H.linLAt B S₀) i :=
  ⟨_, H.cur_mem B, by omega, by rw [H.words_length h]; omega⟩

/-! ## The rounds loop's words -/

theorem zcCprodW_len {S0 : KeccakState} {cl0 : E} {xs : List E} {n : ℕ} : (zcCprodW S0 cl0 xs n).length = n + 1 := by
  simp [zcCprodW]

theorem zcRkW_len {S0 : KeccakState} {cl0 : E} {xs : List E} {n : ℕ} : (zcRkW S0 cl0 xs n).length = n := by
  simp [zcRkW]

theorem recsW_zero {tr : ℕ → E} {S0 : KeccakState} {cl0 cur0 : E} {xs : List E} {n : ℕ} :
    recsW tr S0 cl0 cur0 xs 0 n = zcRoundsW tr S0 cl0 cur0 xs n := by
  simp [recsW, zcRoundsW]

/-- **The rounds loop's words**, its first record's state the run of `.n (val% «verify_tables» "nxt[0]@2")`, its frames from `fpL`. -/
theorem vt_loopLin (h : H.Ok) (hn : H.n < 31) {rd : Reader} {fpL : ℕ} (hp : fps.getD lit% vtNPre 0 = fpL)
    (hlin : MemL rd (H.linLAt B S₀)) (hfr : MemL rd (vtLret cert H.S' fp ++ vtLfr cert H.Sz fp))
    (hown : MemL rd (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps))) :
    MemL rd (l10Lin fs cert H.Sz H.target H.xsR H.n (H.ownJ fs fp lit% vtOwnZ) (B.cur + 6) (H.ownJ fs fp lit% (vtOwnZ + 2))
      (H.ownJ fs fp lit% (vtOwnZ + 1)) 0 (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) fpL) := by
  have own := fun {j : ℕ} (hj : j < lit% vtNOwn) ↦ hown _ (H.ownF_mem B (cert := cert) (fp := fp) (fps := fps) hj)
  intro q hq
  simp only [l10Lin, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · have r := own (j := lit% vtOwnZ) (by norm_num)
    rw [H.ownF_rounds B, hp, List.take_of_length_le (by rw [zcRoundsW_len]; omega)] at r
    have r := readsAt_left r
    rw [recsW_zero]
    exact r
  · exact hfr _ (List.mem_append_right _ (List.mem_singleton_self _))
  · exact H.vt_cur_rounds B h hlin
  · have r := own (j := lit% (vtOwnZ + 2)) (by norm_num)
    rw [H.ownF_rk B, List.take_of_length_le (by rw [zcRkW_len]; omega)] at r
    exact readsAt_left r
  · have r := own (j := lit% (vtOwnZ + 1)) (by norm_num)
    rw [H.ownF_cprod B, List.take_of_length_le (by rw [zcCprodW_len]; omega)] at r
    exact readsAt_left r

theorem ownF_len_rounds (hn : H.n < 31) : ((H.ownF B cert fs fp fps).getD lit% vtOwnZ []).length = 105 := by
  rw [H.ownF_rounds B, List.length_append, List.length_take, List.length_replicate, zcRoundsW_len]; omega

theorem ownF_len_cprod (hn : H.n < 31) : ((H.ownF B cert fs fp fps).getD lit% (vtOwnZ + 1) []).length = 35 := by
  rw [H.ownF_cprod B, List.length_append, List.length_take, List.length_replicate, zcCprodW_len]; omega

theorem ownF_len_rk (hn : H.n < 31) : ((H.ownF B cert fs fp fps).getD lit% (vtOwnZ + 2) []).length = 34 := by
  rw [H.ownF_rk B, List.length_append, List.length_take, List.length_replicate, zcRkW_len]; omega

/-- **The rounds loop's words lie** in the caller's buffers, the frame runs or the own buffers. -/
theorem vt_loopLin_region (h : H.Ok) (hn : H.n < 31) {fpL i : ℕ}
    (hi : RegionL (l10Lin fs cert H.Sz H.target H.xsR H.n (H.ownJ fs fp lit% vtOwnZ) (B.cur + 6) (H.ownJ fs fp lit% (vtOwnZ + 2))
      (H.ownJ fs fp lit% (vtOwnZ + 1)) 0 (vtRunAt cert (val% «verify_tables» "nxt[0]@2") fp) fpL) i) :
    RegionL (H.linLAt B S₀) i ∨ RegionL (vtLret cert H.S' fp ++ vtLfr cert H.Sz fp) i ∨
      RegionL (bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps)) i := by
  obtain ⟨q, hq, h1, h2⟩ := hi
  simp only [l10Lin, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2
  · refine Or.inr (Or.inr (regionL_of_sub (H.ownF_mem B (j := lit% vtOwnZ) (by norm_num)) le_rfl ?_ h1 h2))
    dsimp only
    rw [H.ownF_len_rounds B hn, recsW_zero, zcRoundsW_len]; omega
  · exact Or.inr (Or.inl (regionL_of_mem (List.mem_append_right _ (List.mem_singleton_self _)) h1 h2))
  · exact Or.inl (H.cur_region B h (j := 6) (m := H.xsR.length) (le_of_eq (by rw [h.hxR])) (by omega) (by omega))
  · refine Or.inr (Or.inr (regionL_of_sub (H.ownF_mem B (j := lit% (vtOwnZ + 2)) (by norm_num)) le_rfl ?_ h1 h2))
    dsimp only
    rw [H.ownF_len_rk B hn, zcRkW_len]; omega
  · refine Or.inr (Or.inr (regionL_of_sub (H.ownF_mem B (j := lit% (vtOwnZ + 1)) (by norm_num)) le_rfl ?_ h1 h2))
    dsimp only
    rw [H.ownF_len_cprod B hn, zcCprodW_len]; omega

end VtHonest

/-! ## The two last calls -/

/-- A statement other than a dispatch. -/
def notDispB : Stmt → Bool
  | .dispatch .. => false
  | _ => true

/-- **The two last calls**, none a dispatch. -/
theorem vtPreB_callS : vtPreB.filterMap Main.Stmt.callS = [
      (some (.n (val% «verify_tables» "s52#1")), fn_idx% «verify_tables_loop0», [.n (val% «verify_tables» "s52#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")], []),
      (none, fn_idx% «eq_prefix_chain_rev», [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")], [])] ∧
    vtPreB.all notDispB = true := by
  rw [vtPreB]; decide +kernel

theorem filterMap_callSF_notDisp {σ : Val} : ∀ {l : List Stmt}, l.all notDispB = true →
    l.filterMap (Stmt.callSF σ) = l.filterMap Main.Stmt.callS
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := filterMap_callSF_notDisp (σ := σ) h.2
    cases s with
    | dispatch => simp [notDispB] at h
    | _ => rw [List.filterMap_cons, List.filterMap_cons, ih]; rfl

/-- **The two last frames.** -/
theorem vtPreB_calls (σ : Val) : flatCalls vtPreB σ = [
      ⟨fn_idx% «verify_tables_loop0», [.n (val% «verify_tables» "s52#2"), .n (val% «verify_tables» "g_zc_n"), .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zc_cprod")], [],
        decide (σ (.n (val% «verify_tables» "s52#1")) ≠ 0)⟩,
      ⟨fn_idx% «eq_prefix_chain_rev», [.n (val% «verify_tables» "zc_peq"), .n (val% «verify_tables» "chi"), .n (val% «verify_tables» "zc_rk"), .n (val% «verify_tables» "zeta1"), .n (val% «verify_tables» "g_zc_n")], [], true⟩] := by
  rw [flatCalls, filterMap_callSF_notDisp vtPreB_callS.2, vtPreB_callS.1]
  rfl

/-- The rounds loop is entered iff it has rounds. -/
theorem vt_one_add_gen_pow_ne_zero {n : ℕ} (hn : n < 31) : (1 + gen ^ n ≠ (0 : E)) ↔ 0 < n := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | h0
    · exact absurd (by rw [pow_zero]; exact CharTwo.add_self_eq_zero 1) h
    · exact h0
  · intro h0 h
    rw [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h
    have e : gen ^ n = gen ^ 0 := by rw [pow_zero]; exact h.symm
    have := LeanVM.Core.Value.gen_pow_inj (by omega) (by omega) e
    omega

end
end LeanVM.Guest.B1.Tables

module

public import ProverAsm.Model.Whir.Induce.Window
public import ProverAsm.Model.Whir.Induce.Writes

/-!
# Pass 1 of the sparse induction

`pass1_spec`: after pass 1, the strip `c` of an occupied window `w` (replica `w / rows`, row
`w mod rows`) holds the values of step `lw` at the window's positions, `partialT L lw`. A window's
nonzeros are a range of the sorted nonzeros, found by two `partition_point`s (`window_split`), and
the nonzeros outside it do not reach its positions at step `lw` (`partialT_window`). `occupied`
marks the windows that hold a nonzero (`occupied_spec`).
-/

@[expose] public section

namespace ProverAsm.Model.Whir.Induce

open LeanVM.Parameters LeanVM.Prover ProverAsm.Model.Ntt

/-! ## The window's nonzeros -/

theorem le_length_takeWhile {α : Type} (p : α → Bool) :
    ∀ (l : List α) (n : Nat), n ≤ l.length → (∀ x ∈ l.take n, p x = true) → n ≤ (l.takeWhile p).length
  | [], n, hn, _ => by simpa using hn
  | x :: l, 0, _, _ => Nat.zero_le _
  | x :: l, n + 1, hn, h => by
    have hx : p x = true := h x (by simp)
    rw [List.takeWhile_cons, hx]
    simp only [ite_true, List.length_cons]
    have := le_length_takeWhile p l n (by simpa using hn) (fun y hy ↦ h y (by simp [hy]))
    omega

theorem takeWhile_parts {α : Type} (p : α → Bool) : ∀ (l : List α),
    l.take (l.takeWhile p).length = l.takeWhile p ∧ l.drop (l.takeWhile p).length = l.dropWhile p ∧
      ∀ x ∈ l.takeWhile p, p x = true
  | [] => by simp
  | y :: l => by
    obtain ⟨h1, h2, h3⟩ := takeWhile_parts p l
    rw [List.takeWhile_cons, List.dropWhile_cons]
    split
    · rename_i hy
      simp only [List.length_cons, List.take_succ_cons, List.drop_succ_cons, h1, h2, true_and]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hy
      · exact h3 x hx'
    · simp

theorem dropWhile_ge {α : Type} (key : α → Nat) (lo : Nat) :
    ∀ (l : List α), l.Pairwise (fun a b ↦ key a ≤ key b) →
      ∀ x ∈ l.dropWhile (fun a ↦ decide (key a < lo)), lo ≤ key x
  | [], _, x, hx => by simp at hx
  | y :: l, hp, x, hx => by
    rw [List.dropWhile_cons] at hx
    split at hx
    · exact dropWhile_ge key lo l (List.pairwise_cons.mp hp).2 x hx
    · rename_i hy
      simp only [decide_eq_true_eq, not_lt] at hy
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hy
      · exact le_trans hy ((List.pairwise_cons.mp hp).1 x hx')

/-- **A window's nonzeros are a range of the sorted list**: the elements below `lo`, those in
`[lo, hi)`, and those from `hi` on. -/
theorem window_split {α : Type} (key : α → Nat) (L : List α) (hs : L.Pairwise (fun a b ↦ key a ≤ key b))
    (lo hi : Nat) (hlh : lo ≤ hi) :
    let a := partitionPoint L fun x ↦ decide (key x < lo)
    let b := partitionPoint L fun x ↦ decide (key x < hi)
    L = L.take a ++ (L.drop a).take (b - a) ++ L.drop b ∧ (∀ x ∈ L.take a, key x < lo) ∧
      (∀ x ∈ (L.drop a).take (b - a), lo ≤ key x ∧ key x < hi) ∧ (∀ x ∈ L.drop b, hi ≤ key x) := by
  intro a b
  have htake : ∀ c, L.take (partitionPoint L fun x ↦ decide (key x < c)) = L.takeWhile fun x ↦ decide (key x < c) :=
    fun c ↦ (takeWhile_parts _ L).1
  have hdrop : ∀ c, L.drop (partitionPoint L fun x ↦ decide (key x < c)) = L.dropWhile fun x ↦ decide (key x < c) :=
    fun c ↦ (takeWhile_parts _ L).2.1
  have hlt : ∀ c, ∀ x ∈ L.take (partitionPoint L fun x ↦ decide (key x < c)), key x < c := fun c x hx ↦ by
    rw [htake] at hx
    simpa using (takeWhile_parts _ L).2.2 x hx
  have hge : ∀ c, ∀ x ∈ L.drop (partitionPoint L fun x ↦ decide (key x < c)), c ≤ key x := fun c x hx ↦ by
    rw [hdrop] at hx
    exact dropWhile_ge key c L hs x hx
  have hab : a ≤ b := by
    have hlen : a ≤ L.length := by
      have := congrArg List.length (htake lo)
      rw [List.length_take] at this
      change partitionPoint L _ ≤ _
      rw [partitionPoint, ← this]; omega
    apply le_length_takeWhile _ L a hlen
    intro x hx
    have := hlt lo x hx
    simp; omega
  refine ⟨?_, hlt lo, fun x hx ↦ ⟨hge lo x (List.mem_of_mem_take hx), ?_⟩, hge hi⟩
  · conv_lhs => rw [← List.take_append_drop a L]
    rw [List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop (b - a) (L.drop a)]
    rw [List.drop_drop, show a + (b - a) = b by omega]
  · rw [← List.drop_take] at hx
    exact hlt hi x (List.mem_of_mem_drop hx)

theorem partialT_append (L₁ L₂ : List (Nat × E)) (s p : Nat) :
    partialT (L₁ ++ L₂) s p = partialT L₁ s p + partialT L₂ s p := by
  simp [partialT]

/-- **The nonzeros outside a window do not reach it at step `lw`.** -/
theorem partialT_window (L : List (Nat × E)) (hs : L.Pairwise (fun a b ↦ a.1 ≤ b.1)) (lw w x : Nat)
    (hx : x < 2 ^ lw) :
    partialT ((L.drop (partitionPoint L fun pv ↦ decide (pv.1 < w <<< lw))).take
        (partitionPoint L (fun pv ↦ decide (pv.1 < (w + 1) <<< lw)) -
          partitionPoint L fun pv ↦ decide (pv.1 < w <<< lw))) lw (w * 2 ^ lw + x) =
      partialT L lw (w * 2 ^ lw + x) := by
  have hsh : ∀ v, v <<< lw = v * 2 ^ lw := fun v ↦ Nat.shiftLeft_eq _ _
  obtain ⟨hL, h1, -, h3⟩ := window_split Prod.fst L hs (w <<< lw) ((w + 1) <<< lw)
    (by rw [hsh, hsh]; exact Nat.mul_le_mul_right _ (by omega))
  conv_rhs => rw [hL]
  have hp : (w * 2 ^ lw + x) >>> lw = w := (div_mod_two_pow w x lw hx).1
  rw [partialT_append, partialT_append, partialT_eq_zero (L.take _) _ _ (fun qw hq he ↦ ?_),
    partialT_eq_zero (L.drop _) _ _ (fun qw hq he ↦ ?_), zero_add, add_zero]
  · have := h3 qw hq
    rw [hp, Nat.shiftRight_eq_div_pow] at he
    rw [hsh] at this
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos lw)).mpr this
    omega
  · have := h1 qw hq
    rw [hp, Nat.shiftRight_eq_div_pow] at he
    rw [hsh] at this
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos lw)).mpr this
    omega


theorem window_mem (L : List (Nat × E)) (hs : L.Pairwise (fun a b ↦ a.1 ≤ b.1)) (lw w : Nat) :
    ∀ pv ∈ (L.drop (partitionPoint L fun pv ↦ decide (pv.1 < w <<< lw))).take
        (partitionPoint L (fun pv ↦ decide (pv.1 < (w + 1) <<< lw)) -
          partitionPoint L fun pv ↦ decide (pv.1 < w <<< lw)),
      w * 2 ^ lw ≤ pv.1 ∧ pv.1 < w * 2 ^ lw + 2 ^ lw := by
  have hsh : ∀ v, v <<< lw = v * 2 ^ lw := fun v ↦ Nat.shiftLeft_eq _ _
  obtain ⟨-, -, h2, -⟩ := window_split Prod.fst L hs (w <<< lw) ((w + 1) <<< lw)
    (by rw [hsh, hsh]; exact Nat.mul_le_mul_right _ (by omega))
  intro pv hpv
  have := h2 pv hpv
  rw [hsh, hsh, Nat.succ_mul] at this
  exact this

/-! ## `occupied` -/

/-- **`occupied` marks the windows holding a nonzero.** -/
theorem occupied_spec (L : List (Nat × E)) (lw N : Nat) (hL : ∀ pv ∈ L, pv.1 >>> lw < N) (w : Nat) :
    (L.foldl (fun occ pv ↦ occ.set! (pv.1 >>> lw) true) (Array.replicate N false)).getD w false = true ↔
      ∃ pv ∈ L, pv.1 >>> lw = w := by
  have h := foldl_set_getD (fun pv : Nat × E ↦ pv.1 >>> lw) (fun _ ↦ true) (fun _ ↦ true) false L
    (Array.replicate N false) (fun pv hpv ↦ by simpa using hL pv hpv) (fun _ _ ↦ rfl) w
  by_cases hw : ∃ pv ∈ L, pv.1 >>> lw = w
  · exact ⟨fun _ ↦ hw, fun _ ↦ h.1 hw⟩
  · rw [h.2 hw]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    constructor
    · intro hc; split at hc <;> simp at hc
    · intro hc; exact absurd hc hw

theorem size_occupied (L : List (Nat × E)) (lw N : Nat) :
    (L.foldl (fun occ pv ↦ occ.set! (pv.1 >>> lw) true) (Array.replicate N false)).size = N := by
  rw [size_foldl_set (fun pv : Nat × E ↦ pv.1 >>> lw) (fun _ ↦ true), Array.size_replicate]

/-! ## Pass 1 -/

/-- The geometry of the passes: windows of `2^lw` positions, `2^k` rows (windows) to a replica,
`2^R` replicas, strips of `2^sl` columns. -/
structure Geom (logD lw k R sl : Nat) : Prop where
  hD : logD ≤ 63
  hsum : logD = R + k + lw
  hsl : sl ≤ lw

/-- Where `stage` holds strip `c` of window `w`, entry `e`. -/
def stageIdx (lw k sl w c e : Nat) : Nat := w / 2 ^ k * (2 ^ k * 2 ^ lw) + (c * 2 ^ k + w % 2 ^ k) * 2 ^ sl + e

/-- The position of `stage`'s entry `i`: the inverse of `stageIdx`. -/
def stagePos (lw k sl i : Nat) : Nat :=
  let q := i % (2 ^ k * 2 ^ lw) / 2 ^ sl
  (i / (2 ^ k * 2 ^ lw) * 2 ^ k + q % 2 ^ k) * 2 ^ lw + q / 2 ^ k * 2 ^ sl + i % (2 ^ k * 2 ^ lw) % 2 ^ sl

theorem stagePos_stageIdx (lw k sl w c e : Nat) (hsl : sl ≤ lw) (hc : c < 2 ^ (lw - sl)) (he : e < 2 ^ sl) :
    stagePos lw k sl (stageIdx lw k sl w c e) = w * 2 ^ lw + c * 2 ^ sl + e := by
  have hrow : w % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hwin : 2 ^ lw = 2 ^ (lw - sl) * 2 ^ sl := by rw [← pow_add]; congr 1; omega
  have hin : (c * 2 ^ k + w % 2 ^ k) * 2 ^ sl + e < 2 ^ k * 2 ^ lw := by
    have h1 : c * 2 ^ k + w % 2 ^ k < 2 ^ (lw - sl) * 2 ^ k := by
      have := Nat.mul_le_mul_right (2 ^ k) (show c + 1 ≤ 2 ^ (lw - sl) by omega)
      rw [Nat.succ_mul] at this; omega
    have := Nat.mul_le_mul_right (2 ^ sl) (show c * 2 ^ k + w % 2 ^ k + 1 ≤ 2 ^ (lw - sl) * 2 ^ k by omega)
    rw [Nat.succ_mul, hwin] at *
    calc _ < (c * 2 ^ k + w % 2 ^ k) * 2 ^ sl + 2 ^ sl := by omega
      _ ≤ 2 ^ (lw - sl) * 2 ^ k * 2 ^ sl := this
      _ = _ := by ring
  have hP : 0 < 2 ^ k * 2 ^ lw := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  simp only [stagePos, stageIdx]
  have e1 : (w / 2 ^ k * (2 ^ k * 2 ^ lw) + ((c * 2 ^ k + w % 2 ^ k) * 2 ^ sl + e)) / (2 ^ k * 2 ^ lw) =
      w / 2 ^ k := by rw [aligned_div _ _ _ hP, Nat.div_eq_of_lt hin, Nat.add_zero]
  have e2 : (w / 2 ^ k * (2 ^ k * 2 ^ lw) + ((c * 2 ^ k + w % 2 ^ k) * 2 ^ sl + e)) % (2 ^ k * 2 ^ lw) =
      (c * 2 ^ k + w % 2 ^ k) * 2 ^ sl + e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hin]
  rw [Nat.add_assoc (w / 2 ^ k * (2 ^ k * 2 ^ lw)), e1, e2, aligned_div _ _ _ (Nat.two_pow_pos sl),
    Nat.div_eq_of_lt he, Nat.add_zero, Nat.add_comm _ e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he,
    Nat.add_comm _ (w % 2 ^ k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrow,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hrow, Nat.zero_add,
    Nat.div_add_mod' w (2 ^ k)]

theorem stageIdx_lt (lw k sl R w c e : Nat) (hsl : sl ≤ lw) (hw : w < 2 ^ (R + k))
    (hc : c < 2 ^ (lw - sl)) (he : e < 2 ^ sl) :
    stageIdx lw k sl w c e < 2 ^ (R + k + lw) := by
  have hrow : w % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
  have hwin : 2 ^ lw = 2 ^ (lw - sl) * 2 ^ sl := by rw [← pow_add]; congr 1; omega
  have hin : (c * 2 ^ k + w % 2 ^ k) * 2 ^ sl + e < 2 ^ k * 2 ^ lw := by
    have := Nat.mul_le_mul_right (2 ^ k) (show c + 1 ≤ 2 ^ (lw - sl) by omega)
    have h2 := Nat.mul_le_mul_right (2 ^ sl) (show c * 2 ^ k + w % 2 ^ k + 1 ≤ 2 ^ (lw - sl) * 2 ^ k by
      rw [Nat.succ_mul] at this; omega)
    rw [Nat.succ_mul] at h2
    calc _ < (c * 2 ^ k + w % 2 ^ k) * 2 ^ sl + 2 ^ sl := by omega
      _ ≤ 2 ^ (lw - sl) * 2 ^ k * 2 ^ sl := h2
      _ = _ := by rw [hwin]; ring
  have hrep : w / 2 ^ k + 1 ≤ 2 ^ R := by
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr (show w < 2 ^ R * 2 ^ k by rwa [← pow_add])
    omega
  have := Nat.mul_le_mul_right (2 ^ k * 2 ^ lw) hrep
  rw [Nat.succ_mul] at this
  rw [stageIdx, pow_add, pow_add, Nat.mul_assoc]
  omega

/-- **Pass 1**: the strip `c` of an occupied window `w` holds step `lw` at the window's
positions. -/
theorem pass1_spec (L : List (Nat × E)) (hs : L.Pairwise (fun a b ↦ a.1 ≤ b.1)) (logD lw k R sl : Nat)
    (g : Geom logD lw k R sl) (occupied : Array Bool) (hocc : occupied.size = 2 ^ (R + k)) (chunk : Nat)
    (hc : 0 < chunk) :
    (pass1 (AdditiveNtt.standard logD) L occupied logD lw (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) chunk).size =
      2 ^ logD ∧
    ∀ w < occupied.size, occupied.getD w false = true → ∀ c < 2 ^ (lw - sl), ∀ e < 2 ^ sl,
      (pass1 (AdditiveNtt.standard logD) L occupied logD lw (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl) chunk).getD
        (stageIdx lw k sl w c e) 0 = partialT L lw (w * 2 ^ lw + c * 2 ^ sl + e) := by
  have hD : 2 ^ logD = 2 ^ (R + k) * 2 ^ lw := by rw [g.hsum, pow_add]
  let V : Nat → E := fun i ↦ partialT L lw (stagePos lw k sl i)
  let I : Nat → Array E → Prop := fun t st ↦ st.size = 2 ^ logD ∧
    ∀ w < t, occupied.getD w false = true → ∀ c < 2 ^ (lw - sl), ∀ e < 2 ^ sl,
      st.getD (stageIdx lw k sl w c e) 0 = V (stageIdx lw k sl w c e)
  have hfin : I occupied.size (pass1 (AdditiveNtt.standard logD) L occupied logD lw (2 ^ k) (2 ^ k * 2 ^ lw)
      (2 ^ sl) chunk) := by
    apply forEachChunk_inv occupied.size chunk hc _ _ _ (fun sc : Array E ↦ sc.size = 2 ^ lw) I
      (by simp) _ ⟨by simp, fun w hw ↦ absurd hw (Nat.not_lt_zero _)⟩
    intro sc o w hw hsc hI
    by_cases hw1 : occupied.getD w false = true
    · set S := (L.drop (partitionPoint L fun pv ↦ decide (pv.1 < w <<< lw))).take
        (partitionPoint L (fun pv ↦ decide (pv.1 < (w + 1) <<< lw)) -
          partitionPoint L fun pv ↦ decide (pv.1 < w <<< lw)) with hS
      have hwin := window_mem L hs lw w
      have ctx : WinCtx logD lw w := ⟨g.hD, by rw [g.hsum]; omega, by
        rw [hD]; exact Nat.mul_le_mul_right _ (by rw [← hocc]; omega)⟩
      obtain ⟨hdsz, hdval⟩ := transposeWindow_spec S logD lw w ctx hwin
      set data := transposeWindow (AdditiveNtt.standard logD) S (Array.replicate (2 ^ lw) 0) (w * 2 ^ lw) logD
      have htask : pass1Task (AdditiveNtt.standard logD) L occupied logD lw (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl)
          (sc, o) w = (data, (List.range (2 ^ (lw - sl))).foldl (fun stage c ↦
            (List.range (2 ^ sl)).foldl (fun stage e ↦
              stage.set! (stageIdx lw k sl w c e) (data.getD (c * 2 ^ sl + e) 0)) stage) o) := by
        have hcnt : data.size / 2 ^ sl = 2 ^ (lw - sl) := by
          rw [hdsz, show 2 ^ lw = 2 ^ (lw - sl) * 2 ^ sl by rw [← pow_add]; congr 1; have := g.hsl; omega,
            Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
        have hd : transposeWindow (AdditiveNtt.standard logD) S (Array.replicate (2 ^ lw) 0) (w <<< lw) logD =
            data := by rw [Nat.shiftLeft_eq]
        rw [pass1Task, ite_of_pos hw1, hsc, ← hcnt]
        dsimp only
        rw [hd]
        rfl
      rw [htask]
      have hF : ∀ c < 2 ^ (lw - sl), ∀ e < 2 ^ sl, stageIdx lw k sl w c e < o.size := fun c hc' e he ↦ by
        rw [hI.1, g.hsum]; exact stageIdx_lt lw k sl R w c e g.hsl (by rw [← hocc]; omega) hc' he
      have hG : ∀ c < 2 ^ (lw - sl), ∀ e < 2 ^ sl,
          data.getD (c * 2 ^ sl + e) 0 = V (stageIdx lw k sl w c e) := fun c hc' e he ↦ by
        have hx : c * 2 ^ sl + e < 2 ^ lw := by
          have := Nat.mul_le_mul_right (2 ^ sl) (show c + 1 ≤ 2 ^ (lw - sl) by omega)
          rw [Nat.succ_mul, ← pow_add, show lw - sl + sl = lw by have := g.hsl; omega] at this
          omega
        simp only [V]
        rw [hdval _ hx, partialT_window L hs lw w _ hx, stagePos_stageIdx lw k sl w c e g.hsl hc' he,
          Nat.add_assoc]
      have hw2 := foldl2_set_getD (2 ^ (lw - sl)) (2 ^ sl) (stageIdx lw k sl w)
        (fun c e ↦ data.getD (c * 2 ^ sl + e) 0) V 0 o hF hG
      refine ⟨hdsz, ⟨by rw [size_foldl2_set, hI.1], fun w' hw' hocc' c hc' e he ↦ ?_⟩⟩
      by_cases hcov : ∃ c' < 2 ^ (lw - sl), ∃ e' < 2 ^ sl, stageIdx lw k sl w c' e' = stageIdx lw k sl w' c e
      · exact (hw2 _).1 hcov
      · rw [(hw2 _).2 hcov]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with h | rfl
        · exact hI.2 w' h hocc' c hc' e he
        · exact absurd ⟨c, hc', e, he, rfl⟩ hcov
    · have htask : pass1Task (AdditiveNtt.standard logD) L occupied logD lw (2 ^ k) (2 ^ k * 2 ^ lw) (2 ^ sl)
          (sc, o) w = (sc, o) := by
        rw [pass1Task, ite_of_neg hw1]
      rw [htask]
      refine ⟨hsc, hI.1, fun w' hw' hocc' c hc' e he ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hw' with h | rfl
      · exact hI.2 w' h hocc' c hc' e he
      · exact absurd hocc' hw1
  refine ⟨hfin.1, fun w hw hocc' c hc' e he ↦ ?_⟩
  rw [hfin.2 w hw hocc' c hc' e he]
  simp only [V]
  rw [stagePos_stageIdx lw k sl w c e g.hsl hc' he]

end ProverAsm.Model.Whir.Induce

end

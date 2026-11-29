/-
  Aggregation.Guest.Packed.ListCol

  The column of a list's rows, built in one pass by a binary counter of blocks: a few operations
  per row, never a lane at a time over the whole column.
-/

module

public import Aggregation.Guest.Packed.TreeCol

/-!
# Columns of lists

A list's rows `F a` (lanes of `W` bits) packed into one column by consing each row onto the
column built so far copies the column at every row: time and memory quadratic in its length. A
**binary counter** of blocks keeps it to a few operations per row and `O(n log n)` bits moved:
slot `j` of the counter is empty (`0`) or a block of `2^j` rows; a row goes into slot `0`, and a
full slot merges with what arrives (its rows first) and carries to the next slot (`ctrPush`, `ctrPush_spec`).
`ctrWalk` pushes every row, in one tail-recursive pass over the list, and `ctrJoin` joins the
slots, the latest rows in slot `0`. `listCol_eq`: `listCol W F L` is the column of `L.map F` and
its length, when every row is a nonzero lane (an empty slot is `0`).

`catR` joins columns given with their lengths (`catR_eq`): a list held as slices is packed slice by
slice, then joined.
-/

namespace LeanVM.Guest.Packed

@[expose] public section

/-- Push block `x` (`2^j` rows, `W` bits) into the counter `c` from slot `j` on: an empty slot takes
it, a full one, earlier rows, merges with it and carries (`ctrPush_spec`). -/
def ctrPush : List ℕ → ℕ → ℕ → List ℕ := fun c ↦
  List.rec (motive := fun _ ↦ ℕ → ℕ → List ℕ) (fun x _ ↦ [x])
    (fun s rest ih x W ↦
      Bool.rec (List.cons 0 (ih (Nat.add s (Nat.shiftLeft x W)) (Nat.mul 2 W))) (List.cons x rest) (Nat.beq s 0)) c

/-- Every row `F a` of `L` pushed into the counter `c`, in order. -/
def ctrWalk (W : ℕ) (F : ℕ → ℕ) (L : List ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ ↦ List ℕ → List ℕ) (fun c ↦ c) (fun a _ ih c ↦ ih (ctrPush c (F a) W)) L

/-- The counter's slots joined after the rows `v` (`n` of them), slot `j` of `W` bits and `k` rows:
the column and its number of rows. -/
def ctrJoin : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ := fun c ↦
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) (fun _ _ v n ↦ (v, n))
    (fun s _ ih W k v n ↦
      Bool.rec (ih (Nat.mul 2 W) (Nat.mul 2 k) (Nat.add s (Nat.shiftLeft v W)) (Nat.add n k))
        (ih (Nat.mul 2 W) (Nat.mul 2 k) v n) (Nat.beq s 0)) c

/-- The column of the rows `F a`, `a ∈ L`, lanes of `W` bits, and its number of rows (`listCol_eq`). -/
def listCol (W : ℕ) (F : ℕ → ℕ) (L : List ℕ) : ℕ × ℕ := ctrJoin (ctrWalk W F L []) W 1 0 0

/-- Columns with their numbers of rows, joined in order (`catR_eq`). -/
def catR (W : ℕ) : List (ℕ × ℕ) → ℕ × ℕ :=
  List.rec (motive := fun _ ↦ ℕ × ℕ) (0, 0)
    (fun p _ ih ↦ (Nat.add p.1 (Nat.shiftLeft ih.1 (Nat.mul W p.2)), Nat.add p.2 ih.2))

/-- The counter `c`, its first slot of blocks of `2^j` rows, holds the rows `B`, earliest first. -/
def Ctr (W : ℕ) : ℕ → List ℕ → List ℕ → Prop
  | _, [], B => B = []
  | j, s :: c, B => ∃ B1 B2, B = B1 ++ B2 ∧ Ctr W (j + 1) c B1 ∧
      ((s = 0 ∧ B2 = []) ∨ (s = packL W B2 ∧ B2.length = 2 ^ j ∧ ∀ x ∈ B2, 0 < x ∧ x < 2 ^ W))

variable {W : ℕ}

theorem packL_pos {L : List ℕ} (hne : L ≠ []) (h : ∀ x ∈ L, 0 < x) : 0 < packL W L := by
  obtain ⟨x, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [packL_cons]
  have := h x List.mem_cons_self
  omega

theorem ctrPush_spec : ∀ (c : List ℕ) (j : ℕ) (B X : List ℕ), Ctr W j c B → X.length = 2 ^ j →
    (∀ y ∈ X, 0 < y ∧ y < 2 ^ W) → Ctr W j (ctrPush c (packL W X) (W * 2 ^ j)) (B ++ X)
  | [], j, B, X, hc, hl, hX => by
    have hB : B = [] := hc
    subst hB
    exact ⟨[], X, rfl, rfl, Or.inr ⟨rfl, hl, hX⟩⟩
  | s :: c, j, B, X, hc, hl, hX => by
    obtain ⟨B1, B2, rfl, h1, h2⟩ := hc
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, hl2, hB2⟩
    · show Ctr W j (packL W X :: c) _
      exact ⟨B1, X, by simp, h1, Or.inr ⟨rfl, hl, hX⟩⟩
    · have hne : B2 ≠ [] := fun h ↦ by simp [h] at hl2; exact (Nat.two_pow_pos j).ne' hl2.symm
      have hpos := packL_pos (W := W) hne fun x hx ↦ (hB2 x hx).1
      have hb : Nat.beq (packL W B2) 0 = false := Bool.eq_false_iff.2 fun h ↦ hpos.ne' (Nat.eq_of_beq_eq_true h)
      have e : ctrPush (packL W B2 :: c) (packL W X) (W * 2 ^ j) =
          0 :: ctrPush c (packL W (B2 ++ X)) (W * 2 ^ (j + 1)) := by
        show Bool.rec (motive := fun _ ↦ List ℕ) _ _ (Nat.beq (packL W B2) 0) = _
        rw [hb, packL_append, hl2, pow_succ]
        show 0 :: ctrPush c (packL W B2 + packL W X <<< (W * 2 ^ j)) (2 * (W * 2 ^ j)) = _
        rw [Nat.shiftLeft_eq, show 2 * (W * 2 ^ j) = W * (2 ^ j * 2) by ring]
      rw [e]
      refine ⟨B1 ++ (B2 ++ X), [], by simp, ctrPush_spec c (j + 1) B1 (B2 ++ X) h1 ?_ ?_, Or.inl ⟨rfl, rfl⟩⟩
      · rw [List.length_append, hl, hl2, pow_succ]; ring
      · intro y hy
        rcases List.mem_append.1 hy with hy | hy
        · exact hB2 y hy
        · exact hX y hy

theorem ctrWalk_spec {F : ℕ → ℕ} (hF : ∀ a, 0 < F a ∧ F a < 2 ^ W) :
    ∀ (L c B : List ℕ), Ctr W 0 c B → Ctr W 0 (ctrWalk W F L c) (B ++ L.map F)
  | [], c, B, hc => by show Ctr W 0 c (B ++ []); simpa using hc
  | a :: L, c, B, hc => by
    show Ctr W 0 (ctrWalk W F L (ctrPush c (F a) W)) _
    have h := ctrPush_spec c 0 B [F a] hc rfl (by simpa using hF a)
    rw [show packL W [F a] = F a by simp [packL, pack], pow_zero, Nat.mul_one] at h
    have := ctrWalk_spec hF L _ _ h
    simpa using this

theorem ctrJoin_spec : ∀ (c : List ℕ) (j : ℕ) (B A : List ℕ), Ctr W j c B →
    ctrJoin c (W * 2 ^ j) (2 ^ j) (packL W A) A.length = (packL W (B ++ A), (B ++ A).length)
  | [], _, B, A, hc => by
    have hB : B = [] := hc
    subst hB; rfl
  | s :: c, j, B, A, hc => by
    obtain ⟨B1, B2, rfl, h1, h2⟩ := hc
    have hw : Nat.mul 2 (W * 2 ^ j) = W * 2 ^ (j + 1) := by show 2 * (W * 2 ^ j) = _; rw [pow_succ]; ring
    have hk : Nat.mul 2 (2 ^ j) = 2 ^ (j + 1) := by show 2 * 2 ^ j = _; rw [pow_succ]; ring
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, hl2, hB2⟩
    · show ctrJoin c (Nat.mul 2 (W * 2 ^ j)) (Nat.mul 2 (2 ^ j)) (packL W A) A.length = _
      rw [hw, hk, ctrJoin_spec c (j + 1) B1 A h1]; simp
    · have hne : B2 ≠ [] := fun h ↦ by simp [h] at hl2; exact (Nat.two_pow_pos j).ne' hl2.symm
      have hpos := packL_pos (W := W) hne fun x hx ↦ (hB2 x hx).1
      have hb : Nat.beq (packL W B2) 0 = false := Bool.eq_false_iff.2 fun h ↦ hpos.ne' (Nat.eq_of_beq_eq_true h)
      show Bool.rec (motive := fun _ ↦ ℕ × ℕ) _ _ (Nat.beq (packL W B2) 0) = _
      rw [hb]
      show ctrJoin c (Nat.mul 2 (W * 2 ^ j)) (Nat.mul 2 (2 ^ j)) (packL W B2 + packL W A <<< (W * 2 ^ j))
        (A.length + 2 ^ j) = _
      have e1 : packL W B2 + packL W A <<< (W * 2 ^ j) = packL W (B2 ++ A) := by
        rw [packL_append, hl2, Nat.shiftLeft_eq]
      have e2 : A.length + 2 ^ j = (B2 ++ A).length := by rw [List.length_append, hl2, Nat.add_comm]
      rw [hw, hk, e1, e2, ctrJoin_spec c (j + 1) B1 (B2 ++ A) h1, List.append_assoc]

/-- **A list's column, by a binary counter**, when every row is a nonzero lane. -/
theorem listCol_eq {F : ℕ → ℕ} (hF : ∀ a, 0 < F a ∧ F a < 2 ^ W) (L : List ℕ) :
    listCol W F L = (packL W (L.map F), L.length) := by
  have h := ctrWalk_spec hF L [] [] rfl
  have := ctrJoin_spec (ctrWalk W F L []) 0 _ [] h
  simp only [pow_zero, Nat.mul_one, List.nil_append, List.append_nil, List.length_map] at this
  exact this

/-- **Columns joined.** -/
theorem catR_eq : ∀ Ls : List (List ℕ),
    catR W (Ls.map fun L ↦ (packL W L, L.length)) = (packL W Ls.flatten, Ls.flatten.length)
  | [] => rfl
  | L :: Ls => by
    show (packL W L + (catR W (Ls.map fun L ↦ (packL W L, L.length))).1 <<< (W * L.length),
      L.length + (catR W (Ls.map fun L ↦ (packL W L, L.length))).2) = _
    rw [catR_eq Ls, List.flatten_cons, packL_append, Nat.shiftLeft_eq, List.length_append]

end
end LeanVM.Guest.Packed

module

public import X86.Pilot.ExecScalarsDec

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's model

`opOf_keccak`: a `KECCAK`'s record. `keccak_ok`: what the model's success gives (the cells in range, the reads within
the model's bound, the `put`s' success, the arm's result). The reads and `put`s in prefixes, as the binary's loops
run them: `readsW_app`, `readsOk_app`, `putsW_app`, `reads_pre` (each read within the bound), `puts_pre` (each prefix
succeeds).
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec

@[expose] public section

/-- A `KECCAK`'s record: a tag past `JUMP`'s, the fields `kopOf` decodes. -/
theorem opOf_keccak {d : DataMem} {a : BitVec 64} {k : KOp} (h : opOf d a = .keccak k) :
    5 ≤ (wordN d a 1).toNat ∧ k = kopOf d a := by
  unfold opOf at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · injection h with h
            exact ⟨by omega, h.symm⟩

/-- The outputs: `cells_of_state` of Keccak-f of the input's lanes. -/
def kOut (k : KOp) (vs : List W2) : List W2 :=
  cellsOfSt (X86.Model.Keccak.keccakF1600 (stateOf (k.inOdd == 1) vs)) (k.outOdd == 1)

/-- **The model's `KECCAK` that succeeds**. -/
theorem keccak_ok {S : Sem} {C : Ctx} {pc fp : Nat} {mem : MemW} {g : S.G} {k : KOp} {r : ArmR S}
    (h : opStep S C pc fp mem g (.keccak k) = .ok r) :
    (∀ c < k.written, k.cellOk fp c) ∧ readsOk ((k.cells fp).take 13) mem = true ∧ ∃ mp,
      putsW (((k.cells fp).drop 13).zip (kOut k (readsW ((k.cells fp).take 13) mem).1))
        (readsW ((k.cells fp).take 13) mem).2 = .ok mp ∧
      r = (5, (MemW.bump (k.cells fp) mp).1 ++ List.replicate (26 - k.written) 0, (MemW.bump (k.cells fp) mp).2, g,
        pc + 1, fp) := by
  unfold kOut
  simp only [opStep] at h
  unfold keccakW at h
  by_cases hc : ∀ c < k.written, k.cellOk fp c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
    by_cases hr : readsOk ((k.cells fp).take 13) mem = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hr)] at h
      refine ⟨hc, hr, ?_⟩
      generalize readsW ((k.cells fp).take 13) mem = p at h ⊢
      obtain ⟨vs, m1⟩ := p
      dsimp only at h ⊢
      cases hp : putsW (((k.cells fp).drop 13).zip
          (cellsOfSt (X86.Model.Keccak.keccakF1600 (stateOf (k.inOdd == 1) vs)) (k.outOdd == 1))) m1 with
      | error e =>
        simp only [hp, bind, Except.bind] at h
        exact absurd h (by simp)
      | ok mp =>
        simp only [hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        exact ⟨mp, rfl, h.symm⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hr)] at h
      exact absurd h (by simp [bind, Except.bind])
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h
    exact absurd h (by simp [bind, Except.bind])

theorem readsW_app (a b : List Nat) (m : MemW) :
    readsW (a ++ b) m = ((readsW a m).1 ++ (readsW b (readsW a m).2).1, (readsW b (readsW a m).2).2) := by
  induction a generalizing m with
  | nil => rfl
  | cons c a ih =>
    simp only [List.cons_append, readsW]
    rw [ih]

theorem readsOk_app (a b : List Nat) (m : MemW) :
    readsOk (a ++ b) m = (readsOk a m && readsOk b (readsW a m).2) := by
  induction a generalizing m with
  | nil => simp [readsOk, readsW]
  | cons c a ih =>
    simp only [List.cons_append, readsOk, readsW]
    rw [ih, Bool.and_assoc]

theorem readsW_length (a : List Nat) (m : MemW) : (readsW a m).1.length = a.length := by
  induction a generalizing m with
  | nil => rfl
  | cons c a ih => simp only [readsW, List.length_cons, ih]

theorem putsW_app (a b : List (Nat × W2)) (m : MemW) : putsW (a ++ b) m = (putsW a m >>= putsW b) := by
  induction a generalizing m with
  | nil => rfl
  | cons p a ih =>
    simp only [List.cons_append, putsW, bind, Except.bind]
    cases m.putS p.1 p.2 with
    | error e => rfl
    | ok m' => exact ih m'

/-- The `i + 1` first reads: the `i` first, then cell `i`. -/
theorem reads_succ {l : List Nat} {i : Nat} (hi : i < l.length) (m : MemW) :
    readsW (l.take (i + 1)) m = ((readsW (l.take i) m).1 ++ [((readsW (l.take i) m).2.read (l.getD i 0)).1],
      ((readsW (l.take i) m).2.read (l.getD i 0)).2) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, readsW_app]
  simp only [readsW, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

/-- **Each read within the bound**: before read `i`, the unwritten reads below `2^32`. -/
theorem reads_pre {l : List Nat} {m : MemW} (h : readsOk l m = true) {i : Nat} (hi : i < l.length) :
    (readsW (l.take i) m).2.unread.length < 2 ^ 32 := by
  have e : l = l.take i ++ (l.getD i 0 :: l.drop (i + 1)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rw [e, readsOk_app] at h
  simp only [readsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2.1

/-- **Each prefix of the `put`s succeeds**, and the next `put` from it. -/
theorem puts_pre {l : List (Nat × W2)} {m mp : MemW} (h : putsW l m = .ok mp) {i : Nat} (hi : i < l.length) :
    ∃ mi mi', putsW (l.take i) m = .ok mi ∧ mi.putS (l.getD i (0, (0, 0))).1 (l.getD i (0, (0, 0))).2 = .ok mi' ∧
      putsW (l.take (i + 1)) m = .ok mi' := by
  have e : l = l.take i ++ (l.getD i (0, (0, 0)) :: l.drop (i + 1)) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have e2 : l.take (i + 1) = l.take i ++ [l.getD i (0, (0, 0))] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  rw [e, putsW_app] at h
  rw [e2, putsW_app]
  cases h1 : putsW (l.take i) m with
  | error x =>
    rw [h1] at h
    exact absurd h (by simp [bind, Except.bind])
  | ok mi =>
    rw [h1] at h
    simp only [bind, Except.bind, putsW] at h ⊢
    cases h2 : mi.putS (l.getD i (0, (0, 0))).1 (l.getD i (0, (0, 0))).2 with
    | error x =>
      rw [h2] at h
      exact absurd h (by simp)
    | ok mi' =>
      exact ⟨mi, mi', rfl, h2, by simp⟩

theorem written_ge (k : KOp) : 14 ≤ k.written ∧ k.written ≤ 26 := by
  unfold KOp.written KOp.outN
  split
  · omega
  · split <;> omega

theorem cells_length (k : KOp) (fp : Nat) : (k.cells fp).length = k.written := by
  simp [KOp.cells]

theorem cells_getD (k : KOp) (fp : Nat) {c : Nat} (hc : c < k.written) : (k.cells fp).getD c 0 = k.cell fp c := by
  simp [KOp.cells, List.getD_eq_getElem?_getD, hc]

theorem cellsOf_length (s : X86.Model.Keccak.KeccakState) (odd : Bool) : (cellsOfSt s odd).length = 13 := by
  unfold cellsOfSt
  rw [List.length_map]
  cases odd <;> decide

end

end X86.Pilot.ExecScalarsK

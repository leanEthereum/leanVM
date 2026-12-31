module

public import LeanVM.Prover.ExecuteCompleteOp
public import LeanVM.Prover.ExecuteKeccak
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.NormNum

/-!
# The executor's `KECCAK` is complete

`keccak_complete`: with its thirteen cells written, the executor's `KECCAK` reads the reference's
cells, forms the reference's input, writes the reference's output cells, which the reference's
reads fix, and moves to the next instruction. The
permutation's value is never evaluated.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- Writes agreeing with `M` succeed. -/
theorem Agree.putList {M : ℕ → E} :
    ∀ (l : List (ℕ × E)) (m : Mem), Agree m M → (∀ x ∈ l, x.1 < maxCells ∧ M x.1 = x.2) →
      ∃ m', l.foldlM (fun m x ↦ m.put x.1 x.2) m = .ok m' ∧ Agree m' M ∧ m ≤ m'
  | [], m, h, _ => ⟨m, rfl, h, Mem.le_refl m⟩
  | x :: l, m, h, hl => by
    obtain ⟨hc, hv⟩ := hl x (List.mem_cons_self ..)
    obtain ⟨m1, e1, h1, le1, -⟩ := h.put hv hc
    obtain ⟨m2, e2, h2, le2⟩ := Agree.putList l m1 h1 fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    exact ⟨m2, by rw [List.foldlM_cons, e1, ok_bind]; exact e2, h2, Mem.le_trans le1 le2⟩

/-- Reading the thirteen cells reads each one. -/
theorem readCells_some {read : K → Option E} {fp : K} {offset : Fin 13 → K} {f : Fin 13 → E}
    (h : readCells read fp offset = some f) (c : Fin 13) : read (fp * offset c) = some (f c) := by
  have key : ∀ (l : List (Fin 13)) (F : Fin 13 → E), l.foldr (fun (c : Fin 13)
      (acc : Option (Fin 13 → E)) ↦ do
        let v ← read (fp * offset c)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ (0 : E)) = some F →
      ∀ c ∈ l, read (fp * offset c) = some (F c) := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro F hF c' hc'
      simp only [List.foldr_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at hF
      obtain ⟨v, hv, rest, hrest, rfl⟩ := hF
      by_cases hc : c' = c
      · subst hc; simpa using hv
      · simp only [hc, ↓reduceIte]
        exact ih rest hrest c' (by simpa [hc] using hc')
  exact key _ f h c (List.mem_finRange c)

/-- **A `KECCAK` completes** where its cells are written. -/
theorem keccak_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E} {r' : Registers K}
    {om : Vector K 9} {ocap : K} {f : KeccakFlags} {L : List ℕ}
    {out : ℕ} (hs : Fine M s) (hrd : RefRd rd M)
    (hL : List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om ocap c)
      (List.finRange 13) L)
    (hsm : OpSmall (.keccak L.toArray out f))
    (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) (hnext : NextOk C r')
    (hex : executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ (.keccak om ocap (g ^ out) f) = some r')
    (hmo : OpModed M s (.keccak L.toArray out f)) :
    ∃ s', runOp C s (.keccak L.toArray out f) = .ok s' ∧ OpDone C M s s' r' := by
  have hr := executeWith_keccak_next hex
  simp only [executeWith_keccak, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨inp, hinp, input, hinput, _, hw, -⟩ := hex
  generalize hO : keccakF1600 input = O at hw
  obtain ⟨hsmI, hsmO⟩ := hsm
  have hmoI : ∀ c : Fin 13, s.mem.written (kCell s.fp L.toArray c) = true := hmo
  have hsmI' : ∀ i ∈ L, i < maxCells := fun i hi ↦ hsmI i (by simpa using hi)
  have hlL : L.length = 13 := by rw [← hL.length_eq, List.length_finRange]
  have hmoI' : ∀ i ∈ L, s.mem.written (s.fp + i) = true := fun i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have := hmoI ⟨j, by rw [← hlL]; exact hj⟩
    simpa [kCell, Array.getD_eq_getD_getElem?, hj] using this
  have hin : ∀ (j : ℕ) (hj : j < 13), s.fp + L[j]'(by rw [hlL]; exact hj) < maxCells ∧
      M (s.fp + L[j]'(by rw [hlL]; exact hj)) = inp ⟨j, hj⟩ := by
    intro j hj
    have h1 := forall₂_getElem hL (i := j) (by simpa using hj) (by rw [hlL]; exact hj)
    simp only [List.getElem_finRange, Fin.cast_mk] at h1
    have h2 := readCells_some hinp ⟨j, hj⟩
    rw [← h1] at h2
    exact hrd.at hs.fp (hsmI' _ (List.getElem_mem _)) h2
  have hcu : ∀ i ∈ L, s.fp + i < maxCells := fun i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    exact (hin j (by rw [← hlL]; exact hj)).1
  -- The output cells the reference reads: `M`'s, below `maxCells`.
  have hrdo : ∀ k v, k < maxCells → rd (g ^ s.fp * (g ^ k * g ^ out)) = some v →
      s.fp + (out + k) < maxCells ∧ M (s.fp + (out + k)) = v := fun k v hk h ↦ by
    rw [← pow_add, ← pow_add, Nat.add_comm k out] at h
    exact hrd _ _ (by have := hs.fp; rw [maxCells_eq] at this hk hsmO; omega) h
  have guard_of {p : Prop} {u : Unit} {i : Decidable p} (h : @guard Option _ p i = some u) : p := by
    by_contra hp; simp [guard, hp] at h
  have hwr : ∀ x ∈ kWrites s.fp out f O, x.1 < maxCells ∧ M x.1 = x.2 := fun x hx ↦ by
    obtain ⟨⟨w, k⟩, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_zipIdx_iff_getElem?] at hk
    have hlt := (List.getElem?_eq_some_iff.mp hk).1
    have hk13 : k < 13 := by
      have := length_keccakWritten f.write O ▸ hlt
      exact this.trans_le f.write.words_le
    refine hrdo k w (by rw [maxCells_eq]; omega) ((guard_of hw ⟨k, hk13⟩ hlt).trans ?_)
    simp only [List.getD_eq_getElem?_getD, hk, Option.getD_some]
  have hcells : L.toArray.toList.mapM (cellAt s.fp) = .ok (L.map (s.fp + ·)) := by
    rw [List.toList_toArray]
    exact exMapM_eq L fun i hi ↦ cellAt_eq (hcu i hi)
  have hwords : (L.map (s.fp + ·)).mapM s.mem.read = .ok ((L.map (s.fp + ·)).map M) := by
    refine exMapM_eq _ fun c hc ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact hs.agree.read (hmoI' i hi)
  have hcell : (fun c : Fin 13 ↦ ((L.map (s.fp + ·)).map M).getD c.val 0) = inp := by
    funext c
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlL]), Option.getD_some]
    simp only [List.getElem_map]
    exact (hin c.val c.isLt).2
  obtain ⟨m1, e1, h1, le1⟩ := hs.agree.putList _ s.mem hwr
  have hall : ∀ c ∈ L.map (s.fp + ·), c < maxCells := fun c hc ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc; exact hcu i hi
  have h2 := h1.foldl_ensure _ m1 hall
  obtain ⟨le2, -⟩ := Mem.foldl_ensure (L.map (s.fp + ·)) m1 h1.wf
  have hwrites := foldlM_cellAt_eq (fp := s.fp) (out := out) (keccakWritten f.write O).zipIdx s.mem
    fun x hx ↦ (hwr _ (List.mem_map_of_mem hx)).1
  refine ⟨{ s with mem := (L.map (s.fp + ·)).foldl Mem.ensure m1, pc := s.pc + 1 }, ?_,
    next_done ⟨h2, hs.dl, hs.small, hs.fp⟩ (Mem.le_trans le1 le2) rfl rfl rfl hr hnext hpc hsz⟩
  simp only [runOp, wordsOfBytes_sizes]
  rw [hcells, ok_bind, hwords, ok_bind, stateOfWords_getD _ (by simp [hlL]), hcell, hinput]
  dsimp only
  rw [hO, St.withMem_eq (show _ = Except.ok ((L.map (s.fp + ·)).foldl Mem.ensure m1) from
    by rw [hwrites.trans e1, ok_bind]; rfl), ok_bind]
  rfl

end

end LeanVM.Prover.Exec

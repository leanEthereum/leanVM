module

public import LeanVM.Prover.ExecuteCompleteOp
public import LeanVM.Prover.ExecuteKeccak
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.NormNum

/-!
# The executor's `KECCAK` is complete

`keccak_complete`: with its seventeen cells written, the executor's `KECCAK` reads the reference's
cells, forms the reference's input, writes the reference's output cells, which the reference's
reads fix (a placed write's other bytes by `KeccakPlacedOk`), and moves to the next instruction. The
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

/-- Reading the seventeen cells reads each one. -/
theorem readCells_some {read : K → Option E} {fp : K} {offset : Fin 17 → K} {f : Fin 17 → E}
    (h : readCells read fp offset = some f) (c : Fin 17) : read (fp * offset c) = some (f c) := by
  have key : ∀ (l : List (Fin 17)) (F : Fin 17 → E), l.foldr (fun (c : Fin 17)
      (acc : Option (Fin 17 → E)) ↦ do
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

theorem Agree.written_lt {m : Mem} {M : ℕ → E} (h : Agree m M) {c : ℕ} (hw : m.written c = true) :
    c < maxCells :=
  lt_of_lt_of_le (h.wf.get_lt (Mem.get_of_written hw).choose_spec) h.used

/-- **A `KECCAK` completes** where its cells are written and its placed write keeps `M`'s
bytes. -/
theorem keccak_complete {C : Ctx} {M : ℕ → E} {s : St} {rd : K → Option E} {r' : Registers K}
    {om : Fin 4 → K} {otail ob8 ocap : K} {ox : Fin 2 → K} {f : KeccakFlags} {L : List ℕ}
    {out : ℕ} (hs : Fine M s) (hrd : RefRd rd M)
    (hL : List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om otail ob8 ocap ox c)
      (List.finRange 17) L)
    (hsm : OpSmall (.keccak L.toArray out f))
    (hpc : s.pc < C.ops.size) (hsz : C.ops.size ≤ 2 ^ 30) (hnext : NextOk C r')
    (hex : executeWith rd ⟨g ^ s.pc, g ^ s.fp⟩ (.keccak om otail ob8 ocap (g ^ out) ox f) = some r')
    (hmo : OpModed M s (.keccak L.toArray out f)) :
    ∃ s', runOp C s (.keccak L.toArray out f) = .ok s' ∧ OpDone C M s s' r' := by
  have hr := executeWith_keccak_next hex
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at hex
  obtain ⟨inp, hinp, input, hinput, hw⟩ := hex
  generalize hO : keccakF1600 input = O at hw
  obtain ⟨hsmI, hsmO⟩ := hsm
  obtain ⟨hmoI, hplace⟩ := hmo
  have hsmI' : ∀ i ∈ L, i < 2 ^ 28 := fun i hi ↦ hsmI i (by simpa using hi)
  have hlL : L.length = 17 := by rw [← hL.length_eq, List.length_finRange]
  have hmoI' : ∀ i ∈ L, s.mem.written (s.fp + i) = true := fun i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have := hmoI ⟨j, by rw [← hlL]; exact hj⟩
    simpa [kCell, Array.getD_eq_getD_getElem?, hj] using this
  have hin : ∀ (j : ℕ) (hj : j < 17), s.fp + L[j]'(by rw [hlL]; exact hj) < maxCells ∧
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
  have hrdo : ∀ k v, k < 2 ^ 28 → rd (g ^ s.fp * (g ^ k * g ^ out)) = some v →
      s.fp + (out + k) < maxCells ∧ M (s.fp + (out + k)) = v := fun k v hk h ↦ by
    rw [← pow_add, ← pow_add, Nat.add_comm k out] at h
    exact hrd _ _ (by have := hs.fp; unfold maxCells at this; omega) h
  have guard_of {p : Prop} {u : Unit} {i : Decidable p} (h : @guard Option _ p i = some u) : p := by
    by_contra hp; simp [guard, hp] at h
  obtain ⟨hwr, hbase⟩ : (∀ x ∈ kWrites s.mem s.fp out f O, x.1 < maxCells ∧ M x.1 = x.2) ∧
      s.fp + out < maxCells := by
    unfold kWrites
    rcases hc : f.place with _ | c <;> simp only [hc, Option.bind_eq_some_iff] at hw ⊢
    · obtain ⟨u, hu, -⟩ := hw
      have hall := guard_of hu
      have hw1 : 0 < f.written := by simp only [KeccakFlagBits.written, hc]; split_ifs <;> omega
      refine ⟨fun x hx ↦ ?_, ?_⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        have hk' := List.mem_range.mp hk
        have hk13 := lt_of_lt_of_le hk' (kWritten_le f)
        have hfin : (⟨k % 13, Nat.mod_lt _ (by native_decide)⟩ : Fin 13) = ⟨k, hk13⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hk13)
        rw [hfin]
        exact hrdo k _ (by omega) (hall ⟨k, hk13⟩ hk')
      · have := (hrdo 0 _ (by norm_num) (hall ⟨0, by decide⟩ hw1)).1
        rwa [Nat.add_zero] at this
    · obtain ⟨written, hmap, u, hu, -⟩ := hw
      obtain ⟨hl2, hb2⟩ := guard_of hu
      have hF := optMapM_ok _ _ _ hmap
      have hlen : written.length = placedCells c := by simpa using hF.length_eq.symm
      have hk28 : ∀ k < placedCells c, k < 2 ^ 28 := fun k hk ↦ by
        have := c.isLt; simp only [placedCells, placedCellsAt, keccakValueBytes] at hk; omega
      have hent : ∀ k (hk : k < placedCells c),
          s.fp + (out + k) < maxCells ∧ M (s.fp + (out + k)) = written[k]'(by omega) := fun k hk ↦ by
        have := forall₂_getElem hF (i := k) (by simpa using hk) (by omega)
        simp only [List.getElem_range] at this
        exact hrdo k _ (hk28 k hk) this
      have hwM : written = (List.range (placedCells c)).map fun k ↦ M (s.fp + (out + k)) := by
        apply List.ext_getElem (by simp [hlen])
        intro i h1 h2
        have hi : i < placedCells c := hlen ▸ h1
        simp [(hent i hi).2]
      have hlt : ∀ k < placedCells c, s.fp + (out + k) < maxCells := fun k hk ↦ (hent k hk).1
      have hp := hplace c hc
      simp only [List.flatMap_map] at hp
      subst hwM
      have hcells := placedWrite_placedBytes c
        (cells := (List.range (placedCells c)).map fun k ↦ s.mem.peek (s.fp + (out + k)))
        (cells' := (List.range (placedCells c)).map fun k ↦ M (s.fp + (out + k)))
        (by simp) hl2 (by simpa [List.flatMap_map] using hp.1)
        (by simpa [List.flatMap_map] using hp.2)
      rw [hb2] at hcells
      have h0 : 0 < placedCells c := by simp only [placedCells, placedCellsAt, keccakValueBytes]; omega
      refine ⟨fun x hx ↦ ?_, by simpa using hlt 0 h0⟩
      rw [kPlaced_eq, hcells] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < placedCells c := by simpa using hi
      simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
      exact ⟨hlt i hi', trivial⟩
  have hcells : L.toArray.toList.mapM (cellAt s.fp) = .ok (L.map (s.fp + ·)) := by
    rw [List.toList_toArray]
    exact exMapM_eq L fun i hi ↦ cellAt_eq (hcu i hi)
  have hwords : (L.map (s.fp + ·)).mapM s.mem.read = .ok ((L.map (s.fp + ·)).map M) := by
    refine exMapM_eq _ fun c hc ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact hs.agree.read (hmoI' i hi)
  have hcell : (fun c : Fin 17 ↦ ((L.map (s.fp + ·)).map M).getD c.val 0) = inp := by
    funext c
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hlL]), Option.getD_some]
    simp only [List.getElem_map]
    exact (hin c.val c.isLt).2
  obtain ⟨m1, e1, h1, le1⟩ := hs.agree.putList _ s.mem hwr
  have hall : ∀ c ∈ L.map (s.fp + ·), c < maxCells := fun c hc ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc; exact hcu i hi
  have h2 := h1.foldl_ensure _ m1 hall
  obtain ⟨le2, -⟩ := Mem.foldl_ensure (L.map (s.fp + ·)) m1 h1.wf
  have hwrites := keccakMem_eq (s := s) (f := f) (output := O) (cells := L.map (s.fp + ·)) rfl
    fun c hc ↦ by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc; exact (hwr x hx).1
  refine ⟨{ s with mem := (L.map (s.fp + ·)).foldl Mem.ensure m1, pc := s.pc + 1 }, ?_,
    next_done ⟨h2, hs.dl, hs.small, hs.fp⟩ (Mem.le_trans le1 le2) rfl rfl rfl hr hnext hpc hsz⟩
  simp only [runOp]
  rw [hcells, ok_bind, hwords, ok_bind, hcell, hinput]
  dsimp only
  rw [hO, cellAt_eq hbase, ok_bind,
    St.withMem_eq (hwrites.trans (by rw [e1, ok_bind]; rfl)), ok_bind]
  rfl

end

end LeanVM.Prover.Exec

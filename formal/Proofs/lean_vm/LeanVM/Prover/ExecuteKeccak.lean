module

public import LeanVM.Prover.ExecuteOp
public import LeanVM.Facts.KeccakWords
import Mathlib.Data.List.Forall2
import LeanVM.Prover.ExecuteCompleteHint

/-!
# The executor's `KECCAK`

`keccak_ok` takes a successful `KECCAK` step apart, and `keccak_spec` makes it a step of the ISA:
on a final memory extending the state after it, the step reads the thirteen cells the executor
read, forms the same input, and reads back the output cells it wrote. The permutation's value is
never evaluated.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

theorem exMapM_ok {ε α β : Type} (f : α → Except ε β) :
    ∀ (l : List α) (l' : List β), l.mapM f = .ok l' → List.Forall₂ (fun a b ↦ f a = .ok b) l l'
  | [], l', h => by simp only [List.mapM_nil, pure_ok] at h; subst h; exact .nil
  | a :: l, l', h => by
    simp only [List.mapM_cons, bind_ok, pure_ok] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    exact .cons hb (exMapM_ok f l bs hbs)

theorem exMapM_eq {ε α β : Type} {f : α → Except ε β} {h : α → β} :
    ∀ l : List α, (∀ x ∈ l, f x = .ok (h x)) → l.mapM f = .ok (l.map h)
  | [], _ => rfl
  | x :: l, H => by
    rw [List.mapM_cons, H x (List.mem_cons_self ..), ok_bind,
      exMapM_eq l fun y hy ↦ H y (List.mem_cons_of_mem _ hy), ok_bind]
    rfl

theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : ℕ} (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    R l₁[i] l₂[i] := by
  have := (List.forall₂_iff_get.mp h).2 i h₁ h₂
  simp only [List.get_eq_getElem] at this
  exact this

/-- A list related entry by entry to the images of `l` is their list. -/
theorem forall₂_eq_map {α β : Type} {f : α → β} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ (fun a b ↦ b = f a) l l' → l' = l.map f
  | _, _, .nil => rfl
  | _, _, .cons h t => by rw [List.map_cons, h, forall₂_eq_map t]

theorem guard_some {p : Prop} [Decidable p] (hp : p) : guard p = some () := by
  simp [guard, hp]

/-- A `KECCAK`'s cell `c`, at `fp`. -/
def kCell (fp : ℕ) (ins : Array ℕ) (c : Fin 13) : ℕ := fp + ins.getD c.val 0

/-- The cells a `KECCAK` at `fp` reads. -/
def kReads (fp : ℕ) (ins : Array ℕ) : List ℕ := ins.toList.map (fp + ·)

/-- A `KECCAK`'s output, from its cells' words and flags; `none` where `keccakInput` refuses
them. -/
def kOutput (cells : Fin 13 → E) (f : KeccakFlags) : Option KeccakState :=
  (keccakInput f.read cells).map keccakF1600

/-- The cells a `KECCAK` at `fp` writes from its output, with their words (`keccakWritten`). -/
def kWrites (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : List (ℕ × E) :=
  (keccakWritten f.write output).zipIdx.map fun x ↦ (fp + (out + x.2), x.1)

/-- The cells a `KECCAK` writes its output to are its output run's. -/
theorem kWrites_fst (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) :
    (kWrites fp out f output).map (·.1) =
      (List.range f.write.words).map fun k ↦ fp + (out + k) := by
  rw [← length_keccakWritten f.write output, List.range_eq_range', ← List.zipIdx_map_snd, kWrites,
    List.map_map, List.map_map]
  rfl

/-- Word `k` written is a write, at `fp + out + k`. -/
theorem mem_kWrites {fp out k : ℕ} {f : KeccakFlags} {output : KeccakState}
    (hk : k < (keccakWritten f.write output).length) :
    (fp + (out + k), (keccakWritten f.write output).getD k 0) ∈ kWrites fp out f output :=
  List.mem_map.mpr ⟨((keccakWritten f.write output).getD k 0, k),
    List.mem_zipIdx_iff_getElem?.mpr (by simp [hk]), rfl⟩

/-! ## The pieces of a step -/

/-- Writes whose cells `cellAt` finds are the writes to those cells, when they lie below
`maxCells`. -/
theorem foldlM_cellAt_eq {fp out : ℕ} :
    ∀ (l : List (E × ℕ)) (m : Mem), (∀ x ∈ l, fp + (out + x.2) < maxCells) →
      l.foldlM (fun m x ↦ do m.put (← cellAt fp (out + x.2)) x.1) m =
        (l.map fun x ↦ (fp + (out + x.2), x.1)).foldlM (fun m x ↦ m.put x.1 x.2) m
  | [], _, _ => rfl
  | x :: l, m, h => by
    simp only [List.foldlM_cons, List.map_cons, cellAt_eq (h x (List.mem_cons_self ..)), ok_bind]
    congr 1
    funext m1
    exact foldlM_cellAt_eq l m1 fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- A successful run of such writes finds each cell below `maxCells`. -/
theorem foldlM_cellAt_lt {fp out : ℕ} :
    ∀ (l : List (E × ℕ)) (m m' : Mem),
      l.foldlM (fun m x ↦ do m.put (← cellAt fp (out + x.2)) x.1) m = .ok m' →
        ∀ x ∈ l, fp + (out + x.2) < maxCells
  | [], _, _, _ => by simp
  | x :: l, m, m', e => by
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨m1, e1, e⟩ := e
    rw [bind_ok] at e1
    obtain ⟨c, hc, -⟩ := e1
    obtain ⟨rfl, hlt⟩ := cellAt_ok hc
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hlt
    · exact foldlM_cellAt_lt l m1 m' e y hy

/-- **A successful `KECCAK` step**, taken apart: its cells, their words `cells` (`0` past the
operands), its output and its writes. -/
theorem keccak_ok {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {f : KeccakFlags}
    (e : runOp C s (.keccak ins out f) = .ok s') :
    ∃ (cells : Fin 13 → E) (output : KeccakState) (m1 : Mem),
      (∀ c ∈ kReads s.fp ins, c < maxCells) ∧
      (∀ c : Fin 13, c.val < ins.size → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      (∀ c : Fin 13, ins.size ≤ c.val → cells c = 0) ∧
      kOutput cells f = some output ∧
      (∀ c ∈ (kWrites s.fp out f output).map (·.1), c < maxCells) ∧
      (kWrites s.fp out f output).foldlM (fun m x ↦ m.put x.1 x.2) s.mem = .ok m1 ∧
      s' = { s with mem := (kReads s.fp ins).foldl Mem.ensure m1, pc := s.pc + 1 } := by
  simp only [runOp, bind_ok] at e
  obtain ⟨cells, hcells, words, hwords, e⟩ := e
  split at e
  on_goal 2 => cases e
  rename_i inp hinp
  simp only [bind_ok, pure_ok] at e
  obtain ⟨s2, hs2, rfl⟩ := e
  obtain ⟨m, hm, rfl⟩ := St.withMem_ok hs2
  simp only [bind_ok (x := List.foldlM _ _ _), pure_ok] at hm
  obtain ⟨m1, hm1, rfl⟩ := hm
  have hlt := foldlM_cellAt_lt _ _ _ hm1
  rw [foldlM_cellAt_eq _ _ hlt] at hm1
  have hall : ∀ c ∈ (kWrites s.fp out f (keccakF1600 inp)).map (·.1), c < maxCells := by
    intro c hc
    rw [kWrites, List.map_map] at hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
    exact hlt x hx
  have hc := exMapM_ok _ _ _ hcells
  have hw := exMapM_ok _ _ _ hwords
  have hceq : cells = kReads s.fp ins :=
    forall₂_eq_map (hc.imp fun _ _ h ↦ (cellAt_ok h).1)
  subst hceq
  have hlc : (kReads s.fp ins).length = ins.size := by simp [kReads]
  have hlw : words.length = ins.size := by rw [← hw.length_eq, hlc]
  refine ⟨fun c ↦ words.getD c.val 0, keccakF1600 inp, m1, fun c hc' ↦ ?_, fun c hc' ↦ ?_,
    fun c hc' ↦ ?_, by rw [kOutput, hinp]; rfl, hall, hm1, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have h := forall₂_getElem hc hj (by simpa [kReads] using hj)
    simpa [kReads] using (cellAt_ok h).2
  · have h := forall₂_getElem hw (i := c.val) (by rw [hlc]; exact hc') (by rw [hlw]; exact hc')
    have h' := Mem.read_ok h
    show _ = some (words.getD c.val 0)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlw]; exact hc'),
      Option.getD_some]
    simpa [kCell, kReads, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc'] using h'
  · show words.getD c.val 0 = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [hlw]; exact hc')]
    rfl

/-! ## The step -/

/-- The output words a `KECCAK` at `fp` reads back on `rd`, its output `output`, are those it
writes. -/
def KOut (rd : K → Option E) (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : Prop :=
  ∀ k < (keccakWritten f.write output).length,
    rd (g ^ (fp + (out + k))) = some ((keccakWritten f.write output).getD k 0)

/-- A reader that reads a `KECCAK`'s writes reads its output back. -/
theorem kOut_of_writes {rd : K → Option E} {fp out : ℕ} {f : KeccakFlags}
    {output : KeccakState} (hw : ∀ x ∈ kWrites fp out f output, rd (g ^ x.1) = some x.2) :
    KOut rd fp out f output :=
  fun _ hk ↦ hw _ (mem_kWrites hk)

/-- Reading the thirteen cells, each reading its word. -/
theorem readCells_eq {read : K → Option E} {fp : K} {offset : Fin 13 → K} {f : Fin 13 → E}
    (h : ∀ c, read (fp * offset c) = some (f c)) : readCells read fp offset = some f := by
  have key : ∀ l : List (Fin 13), l.foldr (fun (c : Fin 13) (acc : Option (Fin 13 → E)) ↦ do
      let v ← read (fp * offset c)
      let rest ← acc
      pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ (0 : E)) =
        some fun c' ↦ if c' ∈ l then f c' else 0 := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      rw [List.foldr_cons, ih]
      simp only [h c, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
      funext c'
      by_cases hc : c' = c
      · subst hc; simp
      · simp [hc]
  unfold readCells
  rw [key]
  congr 1; funext c; simp

/-- **A `KECCAK` is a step of the ISA** on a reader that reads its cells' words `cells`, which
form an input, and that reads its output back. -/
theorem keccak_exec {rd : K → Option E} {pc fp out : ℕ} {om : Vector K 9} {ocap : K}
    {f : KeccakFlags} {cells : Fin 13 → E} {output : KeccakState}
    (hc : readCells rd (g ^ fp) (keccakInputCellOffset om ocap) = some cells)
    (hin : kOutput cells f = some output) (hout : KOut rd fp out f output) :
    executeWith rd ⟨g ^ pc, g ^ fp⟩ (.keccak om ocap (g ^ out) f) =
      some ⟨g ^ (pc + 1), g ^ fp⟩ := by
  obtain ⟨input, hinput, rfl⟩ := Option.map_eq_some_iff.mp hin
  have h : ∀ k : Fin 13, k.val < (keccakWritten f.write (keccakF1600 input)).length →
      rd (g ^ fp * (g ^ k.val * g ^ out)) =
        some ((keccakWritten f.write (keccakF1600 input)).getD k.val 0) := fun k hk ↦ by
    rw [← pow_add, ← pow_add, Nat.add_comm k.val out]
    exact hout k.val hk
  simp only [executeWith, hc, hinput, Option.bind_eq_bind, Option.bind_some, Registers.next,
    ← pow_succ', guard_some h, Option.pure_def]

/-- A `KECCAK` step moves to the next instruction. -/
theorem executeWith_keccak_next {rd : K → Option E} {r r' : Registers K} {om : Vector K 9}
    {ocap oout : K} {f : KeccakFlags}
    (h : executeWith rd r (.keccak om ocap oout f) = some r') : r' = r.next := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  exact (Option.some.inj h).symm

/-- A successful `KECCAK` extends the memory and keeps it well formed, every write landing. -/
theorem keccak_mem {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {f : KeccakFlags}
    (hs : s.Good) (e : runOp C s (.keccak ins out f) = .ok s') :
    ∃ (cells : Fin 13 → E) (output : KeccakState),
      s.mem ≤ s'.mem ∧ s'.Good ∧
      (∀ c : Fin 13, c.val < ins.size → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      kOutput cells f = some output ∧
      (∀ x ∈ kWrites s.fp out f output, s'.mem.get x.1 = some x.2) ∧
      s'.pc = s.pc + 1 ∧ s'.fp = s.fp ∧ s'.steps = s.steps := by
  obtain ⟨cells, output, m1, -, hget, -, hout, -, hm1, rfl⟩ := keccak_ok e
  have hW := Mem.foldlM_ok (fun m (x : ℕ × E) ↦ m.put x.1 x.2)
    (fun x m ↦ m.get x.1 = some x.2) (fun _ _ _ h hle ↦ hle.get _ _ h)
    (fun _ _ _ hm e ↦ Mem.put_ok hm e) _ _ _ hs.wf hm1
  obtain ⟨hle2, hwf2⟩ := Mem.foldl_ensure _ m1 hW.2.1
  exact ⟨cells, output, Mem.le_trans hW.1 hle2, ⟨hwf2, hs.dl⟩, hget, hout,
    fun x hx ↦ hle2.get _ _ (hW.2.2 x hx), rfl, rfl, rfl⟩

/-- **A successful `KECCAK` is a step of the ISA.** -/
theorem keccak_spec {C : Ctx} {s s' : St} {out : ℕ} {f : KeccakFlags} {om : Vector K 9}
    {ocap : K} {l : List ℕ}
    (hl : List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om ocap c)
      (List.finRange 13) l)
    (hs : s.Good) (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size)
    (e : runOp C s (.keccak l.toArray out f) = .ok s') :
    OpSpec (.keccak om ocap (g ^ out) f) C.ops.size s s' := by
  obtain ⟨cells, output, hle, hgood, hget, hout, hw, hpc', hfp', hst⟩ := keccak_mem hs e
  refine ⟨hgood, hle, hst, by omega, by omega, fun M rd hM hF ↦ ?_⟩
  have hll : l.length = 13 := by rw [← hl.length_eq, List.length_finRange]
  rw [hpc', hfp']
  refine keccak_exec (cells := cells) (readCells_eq fun c ↦ ?_) hout
    (kOut_of_writes fun x hx ↦ hF.get hM (hw x hx))
  have hk := forall₂_getElem hl (i := c.val) (by simp) (by rw [hll]; exact c.isLt)
  simp only [List.getElem_finRange, Fin.cast_mk] at hk
  rw [← hk, ← pow_add]
  have := hF.get (Mem.le_trans hle hM) (hget c (by simp [hll]))
  simpa [kCell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hll]; exact c.isLt)]
    using this

end

end LeanVM.Prover.Exec

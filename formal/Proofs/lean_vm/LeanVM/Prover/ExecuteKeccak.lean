module

public import LeanVM.Prover.ExecuteOp
public import LeanVM.Facts.KeccakWords
import Mathlib.Data.List.Forall2
import LeanVM.Prover.ExecuteCompleteHint
import LeanVM.Core.KeccakStep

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

/-- A `KECCAK`'s cell `c`, at `fp`. -/
def kCell (fp : ℕ) (ins : Array ℕ) (c : Fin 13) : ℕ := fp + ins.getD c.val 0

/-- The cells a `KECCAK` at `fp` reads. -/
def kReads (fp : ℕ) (ins : Array ℕ) : List ℕ := ins.toList.map (fp + ·)

/-- A `KECCAK`'s output, from its cells' words and flags; `none` where `keccakInput` refuses
them. -/
def kOutput (cells : Fin 13 → E) (f : KeccakFlags) : Option KeccakState :=
  (keccakInput f.input cells).map keccakF1600

/-- The cells a `KECCAK` at `fp` writes from its output, with their words (`keccakWritten`). -/
def kWrites (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : List (ℕ × E) :=
  (keccakWritten f.output output).zipIdx.map fun x ↦ (fp + (out + x.2), x.1)

/-- The cells a `KECCAK` writes its output to are its output run's. -/
theorem kWrites_fst (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) :
    (kWrites fp out f output).map (·.1) =
      (List.range f.output.words).map fun k ↦ fp + (out + k) := by
  rw [← length_keccakWritten f.output output, List.range_eq_range', ← List.zipIdx_map_snd, kWrites,
    List.map_map, List.map_map]
  rfl

/-- Word `k` written is a write, at `fp + out + k`. -/
theorem mem_kWrites {fp out k : ℕ} {f : KeccakFlags} {output : KeccakState}
    (hk : k < f.output.words) :
    (fp + (out + k), (keccakWritten f.output output).getD k 0) ∈ kWrites fp out f output :=
  List.mem_map.mpr ⟨((keccakWritten f.output output).getD k 0, k),
    List.mem_zipIdx_iff_getElem?.mpr (by simp [length_keccakWritten, hk]), rfl⟩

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

/-- **A successful `KECCAK` step**, taken apart: its cells, their words `cells`, its output and its writes. -/
theorem keccak_ok {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {f : KeccakFlags}
    (e : runOp C s (.keccak ins out f) = .ok s') :
    ∃ (cells : Fin 13 → E) (output : KeccakState) (m1 : Mem),
      (∀ c ∈ kReads s.fp ins, c < maxCells) ∧
      (∀ c : Fin 13, c.val < ins.size → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      (ins.size = 13 → kOutput cells f = some output) ∧
      (∀ c ∈ (kWrites s.fp out f output).map (·.1), c < maxCells) ∧
      (kWrites s.fp out f output).foldlM (fun m x ↦ m.put x.1 x.2) s.mem = .ok m1 ∧
      s' = { s with mem := (kReads s.fp ins).foldl Mem.ensure m1, pc := s.pc + 1 } := by
  simp only [runOp, bind_ok, wordsOfBytes_sizes] at e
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
    fun hi ↦ by rw [kOutput, ← stateOfWords_getD _ (hlw.trans hi), hinp]; rfl, hall, hm1, rfl⟩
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

/-! ## The step -/

/-- The output words a `KECCAK` at `fp` reads back on `rd`, its output `output`, are those it
writes. -/
def KOut (rd : K → Option E) (fp out : ℕ) (f : KeccakFlags) (output : KeccakState) : Prop :=
  ∀ k < f.output.words, rd (g ^ (fp + (out + k))) = some ((keccakWritten f.output output).getD k 0)

/-- A reader that reads a `KECCAK`'s writes reads its output back. -/
theorem kOut_of_writes {rd : K → Option E} {fp out : ℕ} {f : KeccakFlags}
    {output : KeccakState} (hw : ∀ x ∈ kWrites fp out f output, rd (g ^ x.1) = some x.2) :
    KOut rd fp out f output :=
  fun _ hk ↦ hw _ (mem_kWrites hk)

/-- **A `KECCAK` is a step of the ISA** on a reader that reads its cells' words `cells`, which
form an input, and that reads its output back. -/
theorem keccak_exec {rd : K → Option E} {pc fp out : ℕ} {om : Vector K 9} {o9 : K}
    {f : KeccakFlags} {cells : Fin 13 → E} {output : KeccakState}
    (hc : ∀ c, rd (g ^ fp * keccakInputCellOffset om o9 c) = some (cells c))
    (hin : kOutput cells f = some output) (hout : KOut rd fp out f output) :
    executeWith rd ⟨g ^ pc, g ^ fp⟩ (.keccak om o9 (g ^ out) f) =
      some ⟨g ^ (pc + 1), g ^ fp⟩ := by
  obtain ⟨input, hinput, rfl⟩ := Option.map_eq_some_iff.mp hin
  refine executeWith_keccak_iff.mpr ⟨cells, input, hc, hinput, fun k hk ↦ ?_, by rw [Registers.next, ← pow_succ']⟩
  rw [← pow_add, ← pow_add, Nat.add_comm k out]
  exact hout k hk

/-- A successful `KECCAK` extends the memory and keeps it well formed, every write landing. -/
theorem keccak_mem {C : Ctx} {s s' : St} {ins : Array ℕ} {out : ℕ} {f : KeccakFlags}
    (hi : ins.size = 13) (hs : s.Good) (e : runOp C s (.keccak ins out f) = .ok s') :
    ∃ (cells : Fin 13 → E) (output : KeccakState),
      s.mem ≤ s'.mem ∧ s'.Good ∧
      (∀ c : Fin 13, c.val < ins.size → s.mem.get (kCell s.fp ins c) = some (cells c)) ∧
      kOutput cells f = some output ∧
      (∀ x ∈ kWrites s.fp out f output, s'.mem.get x.1 = some x.2) ∧
      s'.pc = s.pc + 1 ∧ s'.fp = s.fp ∧ s'.steps = s.steps := by
  obtain ⟨cells, output, m1, -, hget, hout, -, hm1, rfl⟩ := keccak_ok e
  have hW := Mem.foldlM_ok (fun m (x : ℕ × E) ↦ m.put x.1 x.2)
    (fun x m ↦ m.get x.1 = some x.2) (fun _ _ _ h hle ↦ hle.get _ _ h)
    (fun _ _ _ hm e ↦ Mem.put_ok hm e) _ _ _ hs.wf hm1
  obtain ⟨hle2, hwf2⟩ := Mem.foldl_ensure _ m1 hW.2.1
  exact ⟨cells, output, Mem.le_trans hW.1 hle2, ⟨hwf2, hs.dl⟩, hget, hout hi,
    fun x hx ↦ hle2.get _ _ (hW.2.2 x hx), rfl, rfl, rfl⟩

/-- **A successful `KECCAK` is a step of the ISA.** -/
theorem keccak_spec {C : Ctx} {s s' : St} {out : ℕ} {f : KeccakFlags} {om : Vector K 9}
    {o9 : K} {l : List ℕ}
    (hl : List.Forall₂ (fun c k ↦ g ^ k = keccakInputCellOffset om o9 c)
      (List.finRange 13) l)
    (hs : s.Good) (hfp : s.fp < maxCells) (hpc : s.pc < C.ops.size)
    (e : runOp C s (.keccak l.toArray out f) = .ok s') :
    OpSpec (.keccak om o9 (g ^ out) f) C.ops.size s s' := by
  have hll : l.length = 13 := by rw [← hl.length_eq, List.length_finRange]
  obtain ⟨cells, output, hle, hgood, hget, hout, hw, hpc', hfp', hst⟩ := keccak_mem (by simp [hll]) hs e
  refine ⟨hgood, hle, hst, by omega, by omega, fun M rd hM hF ↦ ?_⟩
  rw [hpc', hfp']
  refine keccak_exec (cells := cells) (fun c ↦ ?_) hout
    (kOut_of_writes fun x hx ↦ hF.get hM (hw x hx))
  have hk := forall₂_getElem hl (i := c.val) (by simp) (by rw [hll]; exact c.isLt)
  simp only [List.getElem_finRange, Fin.cast_mk] at hk
  rw [← hk, ← pow_add]
  have := hF.get (Mem.le_trans hle hM) (hget c (by simp [hll]))
  simpa [kCell, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hll]; exact c.isLt)]
    using this

end

end LeanVM.Prover.Exec

module

public import ProverAsm.Bus.X64.LayoutOf.Tail.FromIter.Sum
import ProverAsm.Heavy

/-!
# The forms of `tables()` in the memory

- `rows_ok`: no tuple is empty, each is short, and `coord` takes each term (`TermOk`);
- `rows_in`: what the code reads of a `Vec<Vec<Form>>`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutTables (Node Buf FormAt FormsAt FormssAt FormssShape FormsShape formBlocks)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk)
open ProverAsm.Model.Layout.Verifier (FormRs TableRs tablesRs)

@[expose] public section

instance (t : Ent) : Decidable (TermOk t) := inferInstanceAs (Decidable (t.2 ≠ 0 → _))

/-- A tuple that the code takes. -/
def RowOk (r : List FormRs) : Prop := (0 < r.length ∧ r.length ≤ 64) ∧ ∀ f ∈ r, f.terms.length ≤ 4096 ∧
  ∀ u ∈ f.terms, TermOk u

instance (r : List FormRs) : Decidable (RowOk r) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the code reads of the form at `a`. -/
def FormIn (D : DataMem) (T : List Blk) (a : BitVec 64) (f : FormRs) : Prop :=
  InT T a 24 ∧ ∃ n, FormAt D a f n ∧ ∀ b ∈ formBlocks n, b ∈ T

/-- What it reads of the tuple at `a`, whose forms are at `p`. -/
def RowIn (D : DataMem) (T : List Blk) (a : BitVec 64) (fs : List FormRs) : Prop :=
  InT T a 24 ∧ ∃ p : BitVec 64, UsizeAt D (off a 8) p.toNat ∧ UsizeAt D (off a 16) fs.length ∧
    ∀ i (h : i < fs.length), FormIn D T (off p (24 * i)) fs[i]

end

public section

/-- **The data of `tables()`.** -/
theorem rows_ok : ∀ t ∈ tablesRs, ∀ fss ∈ [t.flushes.push, t.flushes.pull], fss.length ≤ 64 ∧ ∀ r ∈ fss, RowOk r := by
  decide +kernel

theorem Buf.place {T : List Blk} {b : Buf} (hT : Blks T) (hb : ∀ x ∈ b.block 24, x ∈ T) {i : Nat} (hi : i < b.cap) :
    InT T (off b.ptr (24 * i)) 24 := by
  have hm : (b.ptr, 24 * b.cap) ∈ T := hb _ (by
    unfold Buf.block
    rw [ite_eq_right (by omega)]
    exact List.mem_singleton_self _)
  have hlt : b.ptr.toNat + 24 * b.cap < 2 ^ 64 := (hT _ hm).2
  exact InT.part (m := 24 * b.cap) ⟨by omega, fun x hx ↦ ⟨_, hm, hx⟩⟩ (by omega) (by decide)

/-- **The tuples in the memory.** -/
theorem rows_in {D : DataMem} {a : BitVec 64} {fss : List (List FormRs)} {s : FormssShape} {T : List Blk}
    (hT : Blks T) (hs : ∀ x ∈ s.blocks, x ∈ T) (h : FormssAt D a fss s) : ∀ i (h : i < fss.length),
        RowIn D T (off s.buf.ptr (24 * i)) fss[i] := by
  intro i hi
  obtain ⟨⟨-, -, -, hle, -⟩, hl, hr⟩ := h
  have hi' : i < s.rows.length := by omega
  obtain ⟨⟨-, h2, h3, hle', -⟩, hl', hf⟩ := hr i hi hi'
  have hsub : ∀ x ∈ s.rows[i].blocks, x ∈ T := fun x hx ↦
    hs x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩))
  refine ⟨Buf.place hT (fun x hx ↦ hs x (List.mem_append_left _ hx)) (by omega), _, h2, h3, fun j hj ↦ ?_⟩
  have hj' : j < s.rows[i].forms.length := by omega
  exact ⟨Buf.place hT (fun x hx ↦ hsub x (List.mem_append_left _ hx)) (by omega), _, hf j hj hj', fun b hb ↦
    hsub b (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hj', hb⟩))⟩

end

#guard_axioms rows_ok
#guard_axioms rows_in

end ProverAsm.Bus.X64.LayoutOf.Tail.FromIter

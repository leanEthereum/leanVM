/-
  LeanVM.Guest.Image

  The guest's images: the core IR's and the bytecode's records by global position, tied once to
  the core IR and the bytecode.
-/

module

public import LeanVM.Guest.Image.Read
public import LeanVM.Guest.Image.Gen.CoreOk
public import LeanVM.Guest.Image.Gen.CodeOk

/-!
# The guest's images

A check that reads something at every position of the guest need not walk the inductive core IR or
the bytecode: it reads numbers.

**The core IR's image.** `record g` is the record at global position `g`: function `j` takes
positions `start coreProgram j` (its parameters' record, kind `kParams`, its end in its context's
`e`) to `start coreProgram j + sizeL body` (its body's records, at `Local/Pos`'s pre-order positions
from `1`), and the end record (kind `kEnd`) follows the last function. A record's fields are bit
fields (`Image/Rec.lean`, the layout and its rule: a field never moves); `kind g`, `ctx g`,
`nv g`, `val g m`, `vals g` read them at a position, `Rec.lo`, `Rec.off`, … the per-kind ones of a
record. What they hold:

* `stmt_at`: at body position `q` of function `j`, statement `s` of context `c`, `RecOf`: the
  position, `kindOf s`, `c`, `own s` and `AuxOf`;
* `params_at`, `end_at`: the parameters' and end records (`ParamsOf`, `EndOf`);
* `fn_at`: all of function `j` from its position (`FnOf`).

**The bytecode's image.** `code n` is the record of the instruction at pc `n` (`Image/Code.lean`);
`code_at`: it is that instruction's (`CodeOf`, `instrOf` reads it back).

**How they are tied.** In the encoder's direction: a walk of the core IR (`Image/Walk.lean`) compares
each position's record with its statement, field by field, never building a statement from a record,
and a walk of the blocks does the same for each instruction. Each walk is cut into slices of a few
thousand positions, each slice a `decide +kernel` of its own (`Gen/CoreOk*`, `Gen/CodeOk*`, by
`scripts/image/gen.py`), from a cursor the generator gives to the next slice's, and the slices are
joined (`run_cut`, `codeOk_cut`). A consumer imports this module and reads; it never re-checks the
tie.

**Reading cheaply.** `record` reads a range tree (`Packed.RTree`), a comparison per level. The kernel hashes a number by its
low 64 bits, so a record's first field is its position, and a bit field is read through an
intermediate that keeps the record's low bits (`bits`): records alike in their low bits would share
their hashes and slow every cache lookup. A walk takes its state apart before rebuilding it, so that
its fields are values, not chains of projections the kernel walks back through.
-/

namespace LeanVM.Guest.Image

open LeanVM.Guest.Core LeanVM.Guest.Local LeanVM.Semantics

@[expose] public section

/-- The bytecode's record at pc `n`. -/
noncomputable def code (n : ℕ) : ℕ := Gen.code.getD n 0

/-- **Function `j`'s parameters' record**, at its position. -/
theorem params_at {j : ℕ} {f : Core.Fn} (hf : coreProgram[j]? = some f) :
    ParamsOf (record (start coreProgram j)) (start coreProgram j) f.params (1 + sizeL f.body) :=
  Gen.coreImage.params j f hf

/-- **Body position `q` of function `j`'s record**: its statement's, in its context. -/
theorem stmt_at {j : ℕ} {f : Core.Fn} (hf : coreProgram[j]? = some f) {q : ℕ} {s : Stmt} {c : Ctx}
    (hat : AtL ⟨1 + sizeL f.body, 0, 0⟩ 1 f.body q s c) :
    RecOf (record (start coreProgram j + q)) (start coreProgram j + q) s c :=
  Gen.coreImage.body j f hf q s c hat

/-- **The end record**, after the last function. -/
theorem end_at : EndOf (record (start coreProgram coreProgram.length)) (start coreProgram coreProgram.length) :=
  Gen.coreImage.stop

/-- **Function `j`'s records**, from its position. -/
theorem fn_at {j : ℕ} {f : Core.Fn} (hf : coreProgram[j]? = some f) :
    FnOf (fun q ↦ record (start coreProgram j + q)) (start coreProgram j) f :=
  Gen.coreImage.fnOf hf

/-- **The record at pc `n`** is the instruction's there. -/
theorem code_at {n : ℕ} {i : OffsetInstruction} (h : Data.blocks.flatten[n]? = some i) : CodeOf (code n) n i := by
  obtain ⟨-, -, hc⟩ := codeOk_spec _ _ _ _ Gen.codeImage
  obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have h := hc n hn
  rw [Nat.zero_add] at h
  exact h

end
end LeanVM.Guest.Image

module

public import LeanVM.Cost.DecoderProgram
public import LeanVM.Cost.Decoder.Top
public import LeanVM.Cost.DecoderSize.Places

/-!
# The guest decoder's program: its indices and its size, by evaluation

A firewall (`AGENTS.md`), as `Cost/AS/ProgramSize.lean` is the extractor's: the kernel evaluations
over the decoder program's bodies, in a module of their own that imports only the program's
definition with its facts, the compiled top and the row chunks, none of the proofs that use these
evaluations, so that no edit of those proofs rebuilds them. Through the program's definition and the
compiled top it imports what the compiled chain imports (`Guest/Located/Replay.lean`,
`Guest/B1/Main/Interface.lean`, the extractor's `Cost/Extractor/Top.lean`), not the proofs that use
them. For the program `decoderProgramOf j deps` (`Cost/DecoderProgram.lean`) of a compiled top `j`
with its bodies `deps`:

* the indices increase from the entry's `0` (`increasingFrom 0 (deps.map (·.1))`, by
  `decide +kernel`): the program holds its bodies and its entry (`decoderProgramOf_includes`,
  `decoderProgramOf_entry`);
* its size is exactly the bodies' sizes and two per index without a body (a literal `0`), the
  indices being distinct (`size_ofList_add_length`, `decoderProgramOf_size_le_of_increasing`): at
  most a measured number, then `guestWitnessDecoderSizeBound`. The guest's place codes' literal
  (`guestPlacesTableC`, `515440`: the table's `515439` and one for its `Term.literal` node) is
  measured by chunks of rows, each evaluation in a module of its own (`DecoderSize/Rows*.lean`,
  `Names*.lean`, summed in `DecoderSize/Places.lean`), its body picked out by its index
  (`decoderProgramBodies_filter_places`, by unfolding); the other bodies' sizes by
  `decide +kernel`, which reads the literal's index alone.

For the compiled top `decTopC` (`Decoder/Top.lean`): at most the bodies' sizes (`561449`: the place
codes' `515440` and the others', the entry's among them, `46009`) plus two per index without a body,
the indices up to the top's, `decTopC`'s own (the last index allocated), less the bodies
(`costIdx - costDeps.length`; so the bound names no index, which moves when a module before it in
the chain gains a function): `561803` at index `592` with `415` bodies besides the entry, the
program's size exactly (also checked in `LeanVMTests/Cost/DecoderSize.lean`), of which the guest's
place codes (`guestPlaces`, a literal held once, `guestPlacesTable`) are `515439`. -/

namespace LeanVM.Cost

open LeanVM.Cost.Decoder

public section

/-- The bodies' indices increase from the entry's `0`. -/
theorem decoderProgram_indices_increasing :
    increasingFrom 0 (decTopC.costDeps.map (·.1)) = true := by
  decide +kernel

/-- **The guest's place codes' literal**: its size, its rows' (`guestPlacesList_rowSize`, the
chunks of `DecoderSize/Places.lean`), the array's and `Term.literal`'s. -/
theorem guestPlacesTable_size : guestPlacesTableC.costBody.size = 515440 := by
  have h : guestPlacesTableC.costBody = Term.literal (MachineValue.array
      (guestPlacesList.map fun r ↦ MachineValue.array (r.map encodeValue).toArray).toArray) := rfl
  rw [h, literal_size, guestPlacesList_rowSize]

/-- The sum of a function over a list: over the entries `p` keeps and over the others. -/
theorem sum_map_filter_add {α : Type} (f : α → ℕ) (p : α → Bool) (l : List α) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x ↦ !p x).map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => cases h : p x <;> simp [h, ih] <;> omega

set_option maxRecDepth 100000 in
/-- The literal's body is the bodies' one at its index (by unfolding: no body is evaluated). -/
theorem decoderProgramBodies_filter_places :
    (decoderProgramBodiesOf decTopC.costIdx decTopC.costDeps).filter
        (fun p ↦ p.1 == guestPlacesTableC.costIdx) =
      [(guestPlacesTableC.costIdx, guestPlacesTableC.costBody)] := by
  rfl

/-- The bound of `size_ofList_add_length` on bodies `L`, from one body's size at index `i` and
the others', with `d + 1` bodies up to index `k`: their sizes and two per index without a body.
Stated for any list: on the program's bodies, a ground term, `rw` and `omega` would evaluate
them. -/
theorem bodies_size_bound_of_split (L : List (ℕ × Term)) (i k n r s d : ℕ) (b : Term)
    (hf : L.filter (fun p ↦ p.1 == i) = [(i, b)]) (hb : b.size = n)
    (hrest : ((L.filter fun p ↦ !(p.1 == i)).map fun p ↦ p.2.size).sum ≤ r)
    (hmax : (L.map (·.1)).foldr max 0 = k) (hs : n + r = s) (hd : d ≤ k) :
    (L.map fun p ↦ p.2.size).sum + 2 * ((L.map (·.1)).foldr max 0 + 1) ≤
      s + 2 * (k - d) + 2 * (d + 1) := by
  rw [sum_map_filter_add _ (fun p ↦ p.1 == i), hf, hmax, List.map_singleton, List.sum_singleton,
    hb]
  omega

/-- The bodies' sizes, the frame cells' literal's but. -/
@[expose] def otherBodiesSize : ℕ :=
  (((decoderProgramBodiesOf decTopC.costIdx decTopC.costDeps).filter fun p ↦ !(p.1 == guestLocsTableC.costIdx)).map
    fun p ↦ p.2.size).sum

/-- **The program's size**, evaluated: the bodies' sizes, the frame cells' literal
(`guestPlacesTable_size`) and the others (`decide`, which reads the literal's index alone), and two
per index without a body: the indices up to the top's, `decTopC.costIdx + 1`, less the bodies,
the entry and `decTopC.costDeps`. -/
theorem decoderProgram_size_le_measured :
    (decoderProgramOf decTopC.costIdx decTopC.costDeps).size ≤
      561449 + 2 * (decTopC.costIdx - decTopC.costDeps.length) :=
  decoderProgramOf_size_le_of_increasing decoderProgram_indices_increasing
    (bodies_size_bound_of_split _ guestPlacesTableC.costIdx decTopC.costIdx 515440 46009 561449
      decTopC.costDeps.length _ decoderProgramBodies_filter_places
      guestPlacesTable_size.le
      (by decide +kernel) (by decide +kernel) rfl (by decide +kernel))

end

end LeanVM.Cost

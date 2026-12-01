module

public import X86.Pilot.TableBlocksStep0
public import X86.Pilot.TableBlocksStepA
public import X86.Pilot.TableBlocksStepE
public import X86.Pilot.TableBlocksStepH
public import X86.Pilot.TableBlocksStepM

/-!
# `cpu::layout::table_blocks`: the contract

The entry (`step0`), then the outer loop over the flushes (`outer`, by `Sym.loop` on `fn - i`): the head (`stepH`), an
empty flush straight to the merge, else `__rust_alloc` (`stepA`) and the inner loop over the coordinates (`inner`, by
`Sym.loop` on `hlen - j`: `coord_at` and its store, `stepC`, `stepE`); the merge (`stepM`) and the store (`stepS`), to
the next head or the exit. `spec`: from `Pre` to `PostC`, given the callees' contracts.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Code.F.Layout_table_blocks_c7ee1e7c

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The inner loop**: from coordinate `j` to the padding done. -/
theorem inner {D k : Nat} (hp : Placed code k) (hlc : Spec (Labels.label lcL) LeafCoord.Pre LeafCoord.Post)
    {m : MachineData} (hpre : Pre D m) {ps : Nat → BitVec 64} {i : Nat} {p : BitVec 64} {j : Nat}
    {st : MachineState} (h : CI D k m ps i p j st) :
    Eventually (stepX) (CM D k m (fun k' => if k' = i then p else ps k') i) st := by
  refine X86.Sym.loop (I := fun n s => ∃ j, n = hlen m i - j ∧ CI D k m ps i p j s) (fun n s ⟨j, hn, hI⟩ => ?_)
    ⟨j, rfl, h⟩
  refine Eventually.bind (stepC hp hlc hpre s hI) fun s1 h1 => (stepE hp hpre s1 h1).mono fun s2 h2 => ?_
  rcases h2 with h2 | h2
  · exact .inr ⟨hlen m i - (j + 1), by have := hI.jlt; omega, j + 1, rfl, h2⟩
  · exact .inl h2

/-- **The outer loop**: from flush `i`'s head to the exit. -/
theorem outer {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hlc : Spec (Labels.label lcL) LeafCoord.Pre LeafCoord.Post)
    (hgo : Spec (Labels.label goL) (GrowOne.PreNN 8 80) (GrowOne.Post 8 80))
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre D m)
    {ps : Nat → BitVec 64} {i : Nat} {st : MachineState} (h : HeadC D k m ps i st) :
    Eventually (stepX) (RetC D m) st := by
  refine X86.Sym.loop (I := fun n s => ∃ i ps, n = fn m - i ∧ HeadC D k m ps i s)
    (fun n s ⟨i, ps, hn, hH⟩ => ?_) ⟨i, ps, rfl, h⟩
  have hS : ∀ {ps' : Nat → BitVec 64} s', CM D k m ps' i s' → Eventually (stepX)
      (fun s' => RetC D m s' ∨ ∃ n' < n, ∃ i ps, n' = fn m - i ∧ HeadC D k m ps i s') s' := fun {ps'} s' hM =>
    Eventually.bind (stepM hp hgo hpre s' hM) fun s2 h2 => (stepS hp hfree hpre s2 h2).mono fun s3 h3 => by
      rcases h3 with h3 | h3
      · exact .inr ⟨fn m - (i + 1), by have := hH.lt; omega, i + 1, ps', rfl, h3⟩
      · exact .inl h3
  refine Eventually.bind (stepH hp hra hpre s hH) fun s1 h1 => ?_
  rcases h1 with h1 | ⟨p, h1⟩
  · exact hS s1 h1
  · exact Eventually.bind (stepA hp hpre s1 h1) fun s2 h2 => Eventually.bind (inner hp hlc hpre h2) fun s3 h3 =>
      hS s3 h3

/-- **`layout::table_blocks`' contract**: placed at `k`, given `__rust_alloc`'s (nonnull), `coord_at`'s,
`RawVec<Block>::grow_one`'s and `free`'s contracts. -/
theorem spec {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hlc : Spec (Labels.label lcL) LeafCoord.Pre LeafCoord.Post)
    (hgo : Spec (Labels.label goL) (GrowOne.PreNN 8 80) (GrowOne.Post 8 80))
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) (Pre D) (PostC D) :=
  fun _ hpre => Eventually.bind (step0 hp hfree hpre (fun _ => 0)) fun _ h =>
    h.elim (outer hp hra hlc hgo hfree hpre) (.done _)

end

end X86.Pilot.TableBlocks

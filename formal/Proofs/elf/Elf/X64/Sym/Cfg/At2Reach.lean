module

public import Elf.X64.Sym.Cfg.At2

/-!
# A cut reached by a run, with fewer regions

`At2.reach_drop`: the machine at the end of any run (a loop's proof, a block's) is at cut `B`,
whose regions are the first of `A`'s, given `B`'s template there. The bytes the run may change and
`A`'s dirty ranges are in `B`'s dirty ranges, its heap part or outer memory: a region `B` drops
(an output's bytes, a callee's scratch) is covered by the heap part or by outer memory.
-/

namespace NativeRustcX64.Sym.Cfg

@[expose] public section

variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H H' : (Nat → BitVec 64) → BitVec 64 → Prop} {A B : Cut2}
  {P P' : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st' : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- **A cut with the first of `A`'s regions, reached by a run**: `B` at the run's end, given its
template there, its regions `A`'s first (same bases), its read-only regions `A`'s, the regions it
keeps born where `A`'s are, the fixed ghosts kept, the bytes the run keeps mapped and the bytes it
may change (`R`) in `B`'s dirty ranges, its heap part or outer memory. -/
theorem At2.reach_drop (hA : At2 k m0 fsz Out H A P g st rel) (hpc : st'.pc = Host.addrOf (k + B.i))
    {X : List (Nat × Nat)} (hrs : A.rs = B.rs ++ X) (hro : B.ro = A.ro)
    (hborn : ∀ r < B.rs.length, (r ∈ B.born ↔ r ∈ A.born))
    (hg : ∀ p ∈ B.rs, g' p.1 = g p.1) (hlow : ∀ j < 18, g' j = g j)
    (hkept : Kept st.data.dmem st'.data.dmem) {R : BitVec 64 → Prop}
    (hso : SameOutside st.data.dmem st'.data.dmem R)
    (hcov : ∀ a, InLim (A.envAt k g st.data) A.dirty a ∨ H g a ∨ R a →
      InLim (B.envAt k g' st'.data) B.dirty a ∨ H' g' a ∨ Out a)
    (hm : Match (B.envAt k g' st'.data) B.S st'.data) (hP : P' g' st'.data) :
    At2 k m0 fsz Out H' B P' g' st' rel := by
  have hR : ∀ r x, (B.regions g')[r]? = some x → (A.regions g)[r]? = some x ∧ r < B.rs.length := by
    intro r x h
    rw [Cut.regions_get] at h ⊢
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
    have hlt : r < B.rs.length := (List.getElem?_eq_some_iff.mp hp).1
    rw [hrs, List.getElem?_append_left hlt, hp, Option.map_some, hg p (List.mem_of_getElem? hp)]
    exact ⟨rfl, hlt⟩
  have hroe : (B.envAt k g' st'.data).roRegions = (A.envAt k g st.data).roRegions := hro
  refine ⟨hpc, hA.fixed.of_low hlow, ⟨fun r b n h => hA.wf.noWrap r b n (hR r _ h).1,
    fun r b n h i hi => hkept _ (hA.wf.mapped r b n (hR r _ h).1 i hi),
    fun r r' b b' n n' hr hne h h' => hA.wf.disjointOf r r' b b' n n' (hroe ▸ hr) hne (hR r _ h).1
      (hR r' _ h').1⟩, hm, hA.kept.trans hkept, (hA.frame.trans hso).mono fun a h => ?_,
    fun r b n h hb => hA.outer r b n (hR r _ h).1 fun h' => hb ((hborn r (hR r _ h).2).mpr h'),
    fun r hr b n h => hA.born r ((hborn r (hR r _ h).2).mp hr) b n (hR r _ h).1, hP⟩
  have cov : ∀ a, InLim (A.envAt k g st.data) A.dirty a ∨ H g a ∨ R a →
      InLim (B.envAt k g' st'.data) B.dirty a ∨ H' g' a ∨ Out a ∨ Unm m0 a := fun a h => by
    rcases hcov a h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  rcases h with (h | h | h | h) | h
  · exact cov a (.inl h)
  · exact cov a (.inr (.inl h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))
  · exact cov a (.inr (.inr h))

end

end NativeRustcX64.Sym.Cfg

module

public import X86.Pilot.WitPH259

/-!
# `Witness::prove`'s head: the word weights (219 to 265)

`s219m` (the block), `s236` (the first entry), `s240` (to 259 for one entry, else the loop), the loop `s250` by
induction on the entries left, `s259` (`slot_weights` freed).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.WitPModel X86.Pilot.WitPDefs
  X86.Pilot.WitPCuts X86.Code.F.Prove

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The copy's loop** from turn `t`, `n = c - t` turns left, to cut 259. -/
theorem loop250 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} :
    ∀ n t st, cn m - t = n → L250 C R K k m seg rl p t st → Eventually stepX (M259 C R K k m seg rl p) st := by
  intro n
  induction n with
  | zero => intro t st hn h; have := h.lt; omega
  | succ n ih =>
    intro t st hn h
    refine Eventually.bind (s250 hp hK hpre h) fun st1 h1 => ?_
    rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact ih (t + 1) st1 (by omega) h1
    · exact .done _ h1

/-- **The word weights** (219 to 265). -/
theorem s219 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hml : Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hfree : Spec (Labels.label "free") FreePre FreePost) :
    HStep C R K (H219 C R K k) (H265 C R K k) := by
  intro m hpre seg rl st a
  refine Eventually.bind (s219m hp hK hml hpre a) fun st1 h1 => ?_
  obtain ⟨p, h1⟩ := h1
  refine Eventually.bind (s236 hp hK hpre h1) fun st2 h2 => ?_
  refine Eventually.bind (s240 hp hK hpre h2) fun st3 h3 => ?_
  rcases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
  · exact s259 hp hK hfree hpre h3
  · exact Eventually.bind (loop250 hp hK hpre _ 1 st3 rfl h3) fun st4 h4 => s259 hp hK hfree hpre h4

end

end

end X86.Pilot.WitPHead

module

public import X86.Pilot.WitPH317

/-!
# `Witness::prove`'s head: the output words' sums (265 to 324)

`s265a` (the chunks' count), `s280`, `s281` (the slices' block), `s287` (into the loop), the loop `s308` by
induction on the chunks left, `s317` (`eq_sums`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.WitPModel X86.Pilot.WitPDefs
  X86.Pilot.WitPCuts X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at')

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The slices' loop** from turn `t`, `n = c - t` turns left, to cut 317. -/
theorem loop308 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K) {m : MachineData}
    (hpre : Pre C R K m) {seg rl : List V} {p : BitVec 64} :
    ∀ n t st, cn m - t = n → L308 C R K k m seg rl p t st → Eventually stepX (M317 C R K k m seg rl p) st := by
  intro n
  induction n with
  | zero => intro t st hn h; have := h.lt; omega
  | succ n ih =>
    intro t st hn h
    refine Eventually.bind (s308 hp hK hpre h) fun st1 h1 => ?_
    rcases h1 with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact ih (t + 1) st1 (by omega) h1
    · exact .done _ h1

/-- **The output words' sums** (265 to 324). -/
theorem s265 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hml : Spec (Labels.label "malloc") MallocPre (Success MallocPost)) {D : Nat} (hD : D + 1000 ≤ K)
    (hes : Spec (Labels.label esL) (EqSums.Pre D) (EqSums.Post D))
    (hz32 : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hz39 : (Labels.label EqSumsWalks.taskL).toBitVec.toNat < 2 ^ 32)
    (hargB : ∀ m, Pre C R K m → ∀ q, InRange (at' (rspOf m) 8) 8 q → ¬PsBlocks m q) :
    HStep C R K (H265 C R K k) (H324 C R K k) := by
  intro m hpre seg rl st a
  refine Eventually.bind (s265a hp hK hpre a) fun st1 h1 => ?_
  refine Eventually.bind (s280 hp hK hpre h1) fun st2 h2 => ?_
  refine Eventually.bind (s281 hp hK hml hpre h2) fun st3 h3 => ?_
  obtain ⟨p, h3⟩ := h3
  refine Eventually.bind (s287 hp hK hpre h3) fun st4 h4 => ?_
  refine Eventually.bind (loop308 hp hK hpre _ 0 st4 rfl h4) fun st5 h5 => ?_
  exact s317 hp hK hD hes hz32 hz39 hpre (hargB m hpre) h5

end

end

end X86.Pilot.WitPHead

module

public import X86.Pilot.NC7RgSteps2
public import X86.Pilot.NC7RgSnapC
public import X86.Pilot.NC7Steps22

/-!
# `New_call_7`: a task with the registry's effect

The steps without an allocator call run at `RegSnap.snap` (`inputsS`, `o285S`, `roundS`, `t44S`: the registry
kept), the others are `NC7RgSteps*`'s. A task from its head with memory `d` (its entry's memory) ends with every
entry at a byte of `d` kept and every other entry its output block's (`taskRg`).
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.RegSnap X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Inv1
  X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps6 X86.Pilot.NC7Steps8
  X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps15 X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps19 X86.Pilot.NC7Steps21
  X86.Pilot.NC7Steps22 X86.Pilot.NC7Round1

@[expose] public section

variable [XHostV] [AllocModel] {k : Nat} {M : MachineData} {g : Nat} {sP uP oP : BitVec 64}

/-! ## The steps without an allocator call keep the registry -/

/-- One round's body at every instance. -/
def RoundAll (k : Nat) : Prop := ∀ (I : AllocModel) (m : MachineData), @PreR _ I m → @RoundOk _ I k m

theorem roundS (hR : RoundAll k) (hM : PreR M) {r : Nat} (st : MachineState) (h : H314 k M g sP uP oP r st) :
    Eventually (stepX) (fun st' => N306 k M g sP uP oP r st' ∧ ∀ q, live st'.data.dmem q = live st.data.dmem q)
      st :=
  Eventually.mono (hR (snap st.data.dmem) M (preR_snap hM _) g sP uP oP r st (h314_snap h))
    fun _ h => have r := n306_back h; ⟨r.1, congrFun r.2.live⟩

omit [XHostV] in
/-- A block fresh at the entry is not at a byte of the entry's memory. -/
theorem blk_ne {m : MachineData} {d : DataMem} {p : BitVec 64} {n : Nat} (hb : Blk m d p n) (hn : 0 < n)
    {q : BitVec 64} (hq : (m.dmem.get? q).isSome) : q ≠ p := fun e => by
  have := hb.fresh 0 hn
  rw [BitVec.add_zero, ← e] at this
  rw [this] at hq
  exact absurd hq (by decide)

end

end X86.Pilot.NC7Rg

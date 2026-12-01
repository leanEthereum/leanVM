module

public import X86.Pilot.NC7RgTask
public import X86.Pilot.NC7RgReb2
public import X86.Pilot.Reg0Inv
public import X86.Pilot.DispatchAlloc
public import X86.Pilot.NC7ImgProgram

/-!
# `New_call_7`'s pool task keeping the registry, in the program

Each task runs at its own entry `reb m d g` (`NC7RgReb`), whose frame keeps every byte of the head's memory but the
frame, the slots from `g` and the registry; with `taskRg`'s registry effect, every entry at a byte of the head's
memory is kept and the only other entry is the task's output block, so `RegInv` at the head gives it at the next
(`regInv_step`). `newCall7Rg`: `newCall7Img`'s contract with the entry's entries kept (`DispatchAlloc.RegKept`) and
`RegInv` kept, under `PreRI` and the closure apart from the slots.
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps11 X86.Pilot.NC7Round1

@[expose] public section

section
variable [AllocModel]

/-- `RegInv` from a state's: every entry at its bytes kept, every other entry a block of `N` fresh bytes at `oP`,
data memory kept. -/
theorem regInv_step {d d' : DataMem} (hinv : RegInv d) (hk : Kept d d')
    (R1 : ∀ q, (d.get? q).isSome → live d' q = live d q) {oP : BitVec 64}
    (R2 : ∀ q n, live d' q = some n → live d q = some n ∨ q = oP) {N : Nat} (hN : 0 < N)
    (hmap : Mapped d' oP N) (hfr : ∀ i < N, d.get? (oP + BitVec.ofNat 64 i) = none) (hlv : live d' oP = some N) :
    RegInv d' := by
  intro p n hp
  rcases R2 p n hp with h | e
  · obtain ⟨a, b, c⟩ := hinv p n h
    refine ⟨hk p a, fun i hi => hk _ (b i hi), fun q hq hr => ?_⟩
    rw [R1 q (mapped_in b hr)]
    exact c q hq hr
  · subst e
    rw [hlv] at hp
    obtain rfl := Option.some.inj hp
    refine ⟨by have := hmap 0 hN; rwa [BitVec.add_zero] at this, hmap, fun q hq hr => ?_⟩
    cases e : live d' q with
    | none => rfl
    | some n' =>
      rcases R2 q n' e with h | h
      · obtain ⟨a, -, -⟩ := hinv q n' h
        have hq' : q = p + BitVec.ofNat 64 (q - p).toNat := by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
        rw [hq', hfr _ hr] at a
        exact absurd a (by decide)
      · exact absurd h hq

variable [XHostV]

/-- At a task head: the entry's entries kept, `RegInv` from the entry's. -/
def Rg (m : MachineData) (d : DataMem) : Prop :=
  (∀ q, (m.dmem.get? q).isSome → live d q = live m.dmem q) ∧ (RegInv m.dmem → RegInv d)

variable {k : Nat} {m : MachineData}

end

end

end X86.Pilot.NC7Rg

namespace X86.Pilot

@[expose] public section

end

end X86.Pilot

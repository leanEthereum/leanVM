module

public import X86.Pilot.NC4BodyModel2

/-!
# `skip::sums`' fold body (`New_call_4`): the weights' runs (stage 3)

After the runs of step `z` of row `r` (190): each position's two runs of eight weight words, `words[js[x]..]` and
`words[BITS + js[x]..]` (`wdW`, the closure's `words`, 3200 words), at frame `288 + 128 x` (back from `memcpy`, 251),
then the mixed points' loop (head 254).
-/

namespace X86.Pilot.NC4BodyModel3

open X86.Sym X86.Pilot.NC4Model X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2

@[expose] public section

/-- Word `n` of the weights' words. -/
def wdW (m : MachineData) (n : Nat) : BitVec 64 := word m.dmem (wdP m + BitVec.ofNat 64 (8 * n))

/-- The weights' words: 3200 words, data memory, apart from the stack and the slots. -/
structure BP3 (m : MachineData) : Prop where
  wMap : Mapped m.dmem (wdP m) 25600
  wNw : NoWrap (wdP m) 25600
  wK : Apart (wdP m) 25600 (T0 m) 93896
  wO : Apart (wdP m) 25600 (outS m) (oN m)

/-- The runs at frame 288: position `x`'s run `h`, word `i`. -/
def WtD (m : MachineData) (d : DataMem) (r z : Nat) : Prop :=
  ∀ x < 5, ∀ h < 2, ∀ i < 8, fw m d (288 + 128 * x + 64 * h + 8 * i) = wdW m (jsN r z x + 1600 * h + i)

section
variable [XHostV]

/-- Back from `memcpy` (251): the runs at frame 288, RBX the steps left. -/
structure H251 (k : Nat) (c : Cf) (m : MachineData) (i j r z : Nat) (ra : Nat → Nat → BitVec 64)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 251)
  rz : Rz c m i j r z ra st
  ext : ExtD m st.data.dmem j r z 5
  rbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (7 - z)
  wt : WtD m st.data.dmem r z

end

end

end X86.Pilot.NC4BodyModel3

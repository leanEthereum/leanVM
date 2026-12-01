module

public import X86.Pilot.NC7Steps15
public import X86.Pilot.NC7Inv2
public import X86.Pilot.NC7Facts3

/-!
# `New_call_7`: past the output's `calloc` to the round head

At 285 (`A285`): the output's block `oP` at RAX, zero, apart from the other blocks; its length and the last round in
frame words 32 and 64. Then `g + 1`, the output's pointer and the state's offsets to the frame, to the round head 314
with round 0 (`o285`, `H314`).
-/

namespace X86.Pilot.NC7Steps16

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Facts3

@[expose] public section

variable [XHostV] [AllocModel]

/-- The frame's words past the output's `calloc`: its length and the last round. -/
def ws285 (m : MachineData) (g : Nat) (sP uP : BitVec 64) : List (Nat × BitVec 64) :=
  wsB m g sP uP ++ [(32, BitVec.ofNat 64 (lenOf m)), (64, BitVec.ofNat 64 (if keepOf m then 24 else 24 - depthOf m))]

/-- **After the output's `calloc`** (285): its block at RAX, zero; θ's registers set; the state loaded. -/
structure A285 (k : Nat) (m : MachineData) (g : Nat) (sP uP oP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 285)
  tf : TF m g sP uP (ws285 m g sP uP) st.data
  oB : Blk m st.data.dmem oP (8 * lenOf m)
  oZ : ∀ i < 8 * lenOf m, st.data.dmem.get? (oP + BitVec.ofNat 64 i) = some 0
  os : Apart oP (8 * lenOf m) sP 102400
  ou : Apart oP (8 * lenOf m) uP 102400
  oD : ∀ g', sOf m ≤ g' → g' < g →
    Apart oP (8 * lenOf m) (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)
  rax : reg st.data .rax = oP
  rbx : reg st.data .rbx = 0
  r12 : reg st.data .r12 = sP
  r15 : reg st.data .r15 = BitVec.ofNat 64 NC7Inv2.mag5
  rbp : reg st.data .rbp = G m + BitVec.ofNat 64 21216
  st0 : Loaded m g sP 25 0 st.data.dmem

omit [XHostV] [AllocModel] in
theorem atOf_zero {m : MachineData} (hd : 1 ≤ depthOf m) : atOf m 0 = 0 := by
  unfold atOf
  split
  · rfl
  · rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]

omit [XHostV] [AllocModel] in
theorem wrOf_zero {m : MachineData} (hd : 1 ≤ depthOf m) : wrOf m 0 = 0 := by
  unfold wrOf
  split
  · rfl
  · exact atOf_zero hd

end

end X86.Pilot.NC7Steps16

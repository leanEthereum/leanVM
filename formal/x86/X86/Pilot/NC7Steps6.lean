module

public import X86.Pilot.NC7Steps5
public import X86.Pilot.NC7Facts1

/-!
# `New_call_7`: a task's second `calloc`

From 74 (the state's block at RAX, kept in R15) to `calloc(102400, 1)` for `u`, back at 80 (`A80`).
-/

namespace X86.Pilot.NC7Steps6

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5
  X86.Pilot.NC7Facts1

@[expose] public section

variable [XHostV] [AllocModel]

/-- A frame byte past a range of the frame is not in it. -/
theorem notIn_fr {m : MachineData} (hpre : Pre m) {lo n o : Nat} (h1 : lo + n ≤ o) (h2 : o < 41720) :
    ¬InRange (G m + BitVec.ofNat 64 lo) n (G m + BitVec.ofNat 64 o) := by
  obtain ⟨-, hG, -⟩ := nums hpre
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **After the second `calloc`** (80): `u`'s block at RAX, the state's in R15. -/
structure A80 (k : Nat) (m : MachineData) (g : Nat) (sP uP : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 80)
  lo : sOf m ≤ g
  hi : g < eOf m
  cf : CallFrame m (G m) (ws74 m g) st.data
  rsp : rspOf st.data = G m + BitVec.ofNat 64 8
  rax : reg st.data .rax = uP
  rbx : reg st.data .rbx = BitVec.ofNat 64 (4096 * g)
  r12 : reg st.data .r12 = inW m 3
  r13 : reg st.data .r13 = inW m 0
  r14 : reg st.data .r14 = inW m 2
  r15 : reg st.data .r15 = sP
  done : ∀ g', sOf m ≤ g' → g' < g → Done m g' st.data.dmem
  frame : SameOutside m.dmem st.data.dmem (XT m g)
  keep : st.data.dmem.get? (G m + BitVec.ofNat 64 23) = some (keepB m)
  sB : Blk m st.data.dmem sP 102400
  sZ : ∀ i < 102400, st.data.dmem.get? (sP + BitVec.ofNat 64 i) = some 0
  sD : ∀ g', sOf m ≤ g' → g' < g →
    Apart sP 102400 (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)
  uB : Blk m st.data.dmem uP 102400
  su : Apart sP 102400 uP 102400
  uD : ∀ g', sOf m ≤ g' → g' < g →
    Apart uP 102400 (word st.data.dmem (slot m g' + BitVec.ofNat 64 8)) (8 * lenOf m)

end

end X86.Pilot.NC7Steps6

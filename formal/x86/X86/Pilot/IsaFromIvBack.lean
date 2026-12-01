module

public import X86.Pilot.IsaFromIvTurn

/-!
# `Program::from`: an IV turn's end

From 226 (`AtR`): the IV loop's head at `w + 1`, or after the last word the call `keccak_hash(out + 128, ptr, len)`
(`AtK`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Code.F.From_3aa22174

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **At the call `keccak_hash`**: the vector holding the IV's bytes, its header's words in the arguments. -/
structure AtK (k : Nat) (m : MachineData) (P : BitVec 64) (d2 : MachineData) (st : MachineState) : Prop where
  ip : st.pc = Labels.label khL
  ret : retOf st.data = Host.addrOf (k + 235)
  rsp : rspOf st.data = B G m + BitVec.ofNat 64 8
  rdi : reg st.data .rdi = outOf m + BitVec.ofNat 64 128
  rsi : reg st.data .rsi = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 288)
  rdx : reg st.data .rdx = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 296)
  rbx : reg st.data .rbx = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 280)
  r12 : reg st.data .r12 = _root_.X86.word st.data.dmem (B G m + BitVec.ofNat 64 288)
  full : M1 m P (curF m (nOf m) 0) d2
  mid : Mid G (ws2 m P) (vm m d2) (ivB m (16 * nOf m)) st.data
  lv : ∀ q, (d2.dmem.get? q).isSome → live st.data.dmem q = live d2.dmem q

end

end

end X86.Pilot.IsaFrom

module

public import X86.Pilot.WhirCommitKit

/-!
# `stable_pcs::whir::commit_words`: the cuts of `LeafHasher::new`

`zero_prefix_state(zb)` and the hasher's copy (directives 0 to 50): the keccak loop's head (`K36`, at
`.LWhir_commit_words_41efdcb8_3` with `j` permutations done), back from `keccak_f` (`C40`), back from the `memcpy` of the state
into the hasher at `G + 864` (`H50`). Registers as the walks leave them: RBX the state (`G + 336`), R12 the turns
left, R13 `zb`, R14 `8 row_words`, R15 `8 leaf_words`, RBP `leaf_words`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Model.Keccak

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- The registers both loop points and `H50` keep. -/
structure KRegs (m : MachineData) (d : MachineData) : Prop where
  rsp : rspOf d = G m
  r13 : d.regs.get64 .r13 = BitVec.ofNat 64 (argsOf m).zb
  r14 : d.regs.get64 .r14 = BitVec.ofNat 64 (8 * (argsOf m).rw)
  r15 : d.regs.get64 .r15 = BitVec.ofNat 64 (8 * (argsOf m).lw)
  rbp : d.regs.get64 .rbp = reg m .r8

/-- The state's lanes at `G + o`. -/
def StAt (m : MachineData) (d : DataMem) (o : Nat) (S : KeccakState) : Prop :=
  ∀ l < 25, fw m d (o + 8 * l) = (lane S l).toBitVec

/-- **The keccak loop's head**, `j < zb` permutations done. -/
structure K36 (SX k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 36)
  fx : Fx SX m st.data
  kr : KRegs m st.data
  lt : j < (argsOf m).zb
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 336
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 ((argsOf m).zb - j)
  st : StAt m st.data.dmem 336 (Args.permN j)

/-- **Back from `keccak_f`**, `j + 1` permutations done. -/
structure C40 (SX k : Nat) (m : MachineData) (j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 40)
  fx : Fx SX m st.data
  kr : KRegs m st.data
  lt : j < (argsOf m).zb
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 336
  r12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 ((argsOf m).zb - j)
  st : StAt m st.data.dmem 336 (Args.permN (j + 1))

/-- **Back from the hasher's copy**: its state `hst` at `G + 864`. -/
structure H50 (SX k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 50)
  fx : Fx SX m st.data
  kr : KRegs m st.data
  rbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 864
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 336
  st : StAt m st.data.dmem 864 (argsOf m).hst

end

end

end X86.Pilot.WhirCommit

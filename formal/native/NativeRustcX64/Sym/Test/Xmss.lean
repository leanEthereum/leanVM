module

public import NativeRustcX64.Code.Xmss.LayerRead.Names

public import NativeRustcX64.Sym
public import NativeRustcX64.Code.Xmss.XmssVerify
public meta import NativeRustcX64.Code.Xmss.XmssVerify

/-!
# The executor on `xmss_verify`'s first blocks

Its first block (`NativeRustcX64.Xmss.XmssVerify.b0`: the callee-saved registers pushed, the
3288-byte frame allocated, the key's four words copied from RDI to the frame, a slice descriptor
`(RDX + 4, 2400)` stored, a 32-bit `movl` load of the leaf index, a direct `callq`) and its
second (`b1`: `LayerSignature::read`'s arguments for the top layer). Region 0 is the stack from
the `call`'s return-address slot up to the entry's return address (3352 bytes, RSP at entry at
offset 3344), region 1 the key RDI points to, and region 2 the signature RDX points to; the key
and the signature are read-only regions, which need not be apart from one another.
-/

namespace NativeRustcX64.Sym.Test.Xmss

set_option Elab.async false

open NativeRustcX64.Xmss.XmssVerify

/-- At entry: RSP at offset 3344 of the stack, RDI the key, RDX the signature. -/
def atEntry : SState :=
  initRo [1, 2] [3352, 32, 2404] [(.rsp, .ptr 0 3344), (.rdi, .ptr 1 0), (.rdx, .ptr 2 0)]

sym_block entry_exec := exec b0 atEntry

/-- After the first `LayerSignature::read` returns: RSP 8 bytes into the stack, R15 the slice
descriptor. -/
def atReturn : SState := init [3352] [(.rsp, .ptr 0 8), (.r15, .ptr 0 120)]

sym_block afterRead_exec := exec b1 atReturn

/-- The second block calls the parser again with the output at `2084(%rsp)` and the same slice
descriptor. -/
example : (exec b1 atReturn).map (fun r => (r.1.reg .rdi, r.1.reg .rsi)) =
    some (some (.ptr 0 2092), some (.ptr 0 120)) := by
  rw [afterRead_exec]
  rfl

/-- The prologue calls `LayerSignature::read` with the return address after the block at RSP, RDI
the frame at offset 892 (`884(%rsp)`), RSI the slice descriptor at offset 120 (`112(%rsp)`); RBX
the message pointer, R13 the leaf index loaded from the signature's first four bytes; the entry's
RBX saved below its return address and the entry's return address kept. Nothing is asked of the
key's and the signature's regions against one another (`Env.WFRo`). -/
theorem entry_spec [ElfHost] {sec k : Nat} (hk : b0.IsInfixAt (ElfHost.sectionProg sec) k)
    {env : Env} (hwf : env.WFRo)
    (hret : env.ret = (ElfHost.addrOf sec (k + b0.length)).toBitVec) {m : MachineData}
    (hm : Match env atEntry m) :
    Eventually (elfStep1 ElfHost.exe) (fun st =>
      st.pc = Labels.label NativeRustcX64.Xmss.LayerRead.entryLabel ∧
      retOf st.data = ElfHost.addrOf sec (k + b0.length) ∧
      st.data.regs.get64 .rdi = env.base 0 + 892#64 ∧
      st.data.regs.get64 .rsi = env.base 0 + 120#64 ∧
      st.data.regs.get64 .rsp = env.base 0 ∧
      st.data.regs.get64 .rbx = env.regs .rsi ∧
      st.data.regs.get64 .r13 = env.load 2 0 4)
      ⟨m, ElfHost.addrOf sec k⟩ := by
  refine NativeRustcX64.Eventually.mono_elf
    (exec_sound_elf_ro hk entry_exec hwf (fun _ _ => hret) hm) fun st ⟨hm', hpc⟩ =>
    ⟨hpc.1, hpc.2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm'.regs .rdi _ rfl]
    rfl
  · rw [hm'.regs .rsi _ rfl]
    rfl
  · rw [hm'.regs .rsp _ rfl]
    simp [Sym.eval]
  · rw [hm'.regs .rbx _ rfl]
    rfl
  · rw [hm'.regs .r13 _ rfl]
    rfl

end NativeRustcX64.Sym.Test.Xmss

module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Keep
public meta import NativeRustcVmX64.Bus.VerifyBusBalance.Exec
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyBusBalance
public meta import NativeRustcVm.Bus.Rep

/-! The exact scalar reads, five claims, bytecode share and bytecode-point extension. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVm.Bus

@[expose] public section

/-- The claims' count pointed to by the saved argument at offset 88. -/
def clearClaimS : SState := init [7128, 8] [(.rsp, .ptr 0 88)]
  (aliases := [(.load 0 88 8, 1, 0)])

/-- The bus pointed to by the saved argument at offset 96. -/
def extendByteS : SState := init [7128, busBytes] [(.rsp, .ptr 0 88)]
  (aliases := [(.load 0 96 8, 1, 0)])

end

set_option Elab.async false
sym_block run_b18 := exec b18 (fS 88)
sym_block run_b19 := exec b19 (fS 88)
sym_block run_b20 := exec b20 (fS 88)
sym_block run_b21 := exec b21 (fS 88)
sym_block run_b22 := exec b22 (fS 88)
sym_block run_b23 := exec b23 (fS 88)
sym_block run_b24 := exec b24 clearClaimS
sym_block run_b25 := exec b25 (fS 88)
sym_block run_b26 := exec b26 (fS 88)
sym_block run_b27 := exec b27 (fS 88)
sym_block run_b28 := exec b28 (fS 88)
sym_block run_b29 := exec b29 (fS 88)
sym_block run_b30 := exec b30 (fS 88)
sym_block run_b31 := exec b31 (fS 88)
sym_block run_b32 := exec b32 (fS 88)
sym_block run_b33 := exec b33 (fS 88)
sym_block run_b35 := exec b35 (fS 88)
sym_block run_b36 := exec b36 (fS 88)
sym_block run_b38 := exec b38 (fS 88)

open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Layout
open NativeRustcVm (EWAt EWsAt WordAt)

public section

/-- The spills and live local data at the first scalar read. -/
structure ScalMem (m0 : MachineData) (L : LayoutW) (w pt tv : Array EW) (beta : EW)
    (d : Mem 64) : Prop where
  wordCl : WordAt d (loc m0 88) (UInt64.ofBitVec (reg m0 .rcx))
  wordBus : WordAt d (loc m0 96) (UInt64.ofBitVec (reg m0 .rdx))
  push : BusLayoutWAt d (loc m0 4216) (pushL L)
  pull : BusLayoutWAt d (loc m0 5168) (pullL L)
  count : BusLayoutWAt d (loc m0 6120) (countL L)
  weights : EWsAt d (loc m0 3832) w.toList
  wsz : w.size = 16
  betaAt : EWAt d (loc m0 2144) beta
  gkr : GkrStateWAt d (loc m0 2240) ⟨tv, pt⟩

/-- The GKR walk has succeeded and the count root is nonzero; execution is at `b18`. -/
structure AtScal (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (w pt tv : Array EW) (beta : EW) (s : TState) (d : MachineData) : Prop where
  fr : St m0 88 d
  run : (verifyBusBalance L).run s0 = tailRun L w beta pt tv s
  sm : ScalMem m0 L w pt tv beta d.dmem
  x12 : reg d .r12 = loc m0 2320
  x13 : reg d .r13 = reg m0 .rdi
  x14 : reg d .r14 = reg m0 .rsi
  x15 : reg d .r15 = L.logMemory.toUInt64.toBitVec
  xbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec
  ts : TStateAt d.dmem (reg m0 .rdi) a s

end

end NativeRustcVmX64.Bus.VerifyBusBalance

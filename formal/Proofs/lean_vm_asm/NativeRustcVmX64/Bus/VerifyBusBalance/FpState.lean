module

public import NativeRustcVmX64.Bus.VerifyBusBalance.Keep

/-! Persistent inputs at the start of the bytecode and memory index calculations. -/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm (BufEWAt EWAt EWsAt WordAt)

public section

structure FpMem (m0 : MachineData) (L : LayoutW) (w pt tv mem : Array EW)
    (beta mf bf value : EW) (d : Mem 64) : Prop where
  wordBus : WordAt d (loc m0 104) (UInt64.ofBitVec (reg m0 .rdx))
  pointLen : WordAt d (loc m0 112) pt.size.toUInt64
  pointPtr : WordAt d (loc m0 120) (UInt64.ofBitVec (loc m0 2168))
  valueAt : EWAt d (loc m0 136) value
  mfAt : EWAt d (loc m0 192) mf
  bfAt : EWAt d (loc m0 216) bf
  memory : EWsAt d (loc m0 336) mem.toList
  msz : mem.size = 3
  betaAt : EWAt d (loc m0 2064) beta
  gkr : GkrStateWAt d (loc m0 2088) ⟨tv, pt⟩
  weights : EWsAt d (loc m0 3752) w.toList
  wsz : w.size = 16
  push : BusLayoutWAt d (loc m0 4136) (pushL L)
  pull : BusLayoutWAt d (loc m0 5104) (pullL L)
  count : BusLayoutWAt d (loc m0 6072) (countL L)

theorem FpMem.psz {m0 L w pt tv mem beta mf bf value d} (h : FpMem m0 L w pt tv mem beta mf bf value d) :
    pt.size ≤ 63 := by
  simpa only [Array.length_toList, busPointCap] using h.gkr.point.1

theorem FpMem.ptAt {m0 L w pt tv mem beta mf bf value d} (h : FpMem m0 L w pt tv mem beta mf bf value d) :
    EWsAt d (loc m0 2168) pt.toList := by
  have he := h.gkr.point.2.2
  change EWsAt d (off (off (loc m0 2088) 72) 8) pt.toList at he
  rwa [off_off, off_off] at he

structure AtFp (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (w pt tv mem : Array EW) (beta mf bf value : EW) (bp : Array EW) (s : TState)
    (d : MachineData) : Prop where
  fr : St m0 88 d
  run : (verifyBusBalance L).run s0 = some (resultOf L w beta pt tv mem mf bf value bp, s)
  memAt : FpMem m0 L w pt tv mem beta mf bf value d.dmem
  bpAt : BufEWAt d.dmem (off (reg m0 .rdx) busBytecodePointOff) bytecodePointCap bp.toList
  cl : ClaimsWAt d.dmem (reg m0 .rcx) (claimsOf L pt mem mf bf)
  ts : TStateAt d.dmem (reg m0 .rdi) a s
  rbx : reg d .rbx = (min L.logBytecode pt.size).toUInt64.toBitVec
  r12 : reg d .r12 = loc m0 2168
  r14 : reg d .r14 = reg m0 .rsi
  r15 : reg d .r15 = (min L.logMemory pt.size).toUInt64.toBitVec
  rbp : reg d .rbp = L.logBytecode.toUInt64.toBitVec

abbrev FpCont [Host] (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData) (k : Nat) :=
  ∀ {w pt tv mem beta mf bf value bp s d}, AtFp a s0 L m0 w pt tv mem beta mf bf value bp s d →
    Eventually (step1 Host.exe) (Goal a s0 L m0) ⟨d, Host.addrOf (k + b42Offset)⟩

end

end NativeRustcVmX64.Bus.VerifyBusBalance

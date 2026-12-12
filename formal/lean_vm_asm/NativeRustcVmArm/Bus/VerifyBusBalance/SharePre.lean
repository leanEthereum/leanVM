module

public import NativeRustcVmArm.Code.Vm.VerifyBusBalance.Names
public import NativeRustcVmArm.Bus.VerifyBusBalance.Push
public import NativeRustcVmArm.Bus.VerifyBusBalance.ShareModel

/-!
# `verify_bus_balance`'s bytecode share: what it starts from

- `ShareMem`: the frame's locals at `b32`; `ShareMem.of_keep`, `ShareMem.push`.
- `AtShare`: the state at `b32` (`k + NativeRustcVmArm.Vm.VerifyBusBalance.b32Offset`).
- `fail_at`, `fail_cond`: a branch to `.LVerifyBusBalance_22` on a failed phase.
- `eq_lit_word`, `ult_lit_word`, `okW_eq0`: conditions on words.
-/

namespace NativeRustcVmArm.Bus.VerifyBusBalance

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.VerifyBusBalance
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVm.Layout NativeRustcVmArm.Bus.Gkr

public section

/-- **The frame's locals at `b32`.** -/
structure ShareMem (m0 : MachineData) (L : LayoutW) (w pt tv mem : Array EW)
    (mf bf : EW) (d : Mem 64) : Prop where
  push : BusLayoutWAt d (loc m0 176) (pushL L)
  pull : BusLayoutWAt d (loc m0 1128) (pullL L)
  count : BusLayoutWAt d (loc m0 2080) (countL L)
  hw : NativeRustcVm.EWsAt d (loc m0 3032) w.toList
  wsz : w.size = 16
  t0a : NativeRustcVm.WordAt d (loc m0 3288) (tv.getD 0 0).c0
  t0b : NativeRustcVm.WordAt d (loc m0 3296) (tv.getD 0 0).c1
  t1a : NativeRustcVm.WordAt d (loc m0 3304) (tv.getD 1 0).c0
  t1b : NativeRustcVm.WordAt d (loc m0 3312) (tv.getD 1 0).c1
  t2a : NativeRustcVm.WordAt d (loc m0 3320) (tv.getD 2 0).c0
  t2b : NativeRustcVm.WordAt d (loc m0 3328) (tv.getD 2 0).c1
  hpt : NativeRustcVm.EWsAt d (loc m0 3344) pt.toList
  psz : pt.size ≤ 63
  hmem : NativeRustcVm.EWsAt d (loc m0 4352) mem.toList
  msz : mem.size = 2
  w120 : NativeRustcVm.WordAt d (loc m0 120) bf.c1
  w128 : NativeRustcVm.WordAt d (loc m0 128) bf.c0
  w136 : NativeRustcVm.WordAt d (loc m0 136) mf.c1
  w144 : NativeRustcVm.WordAt d (loc m0 144) mf.c0

/-- `ShareMem`'s intervals. -/
abbrev shareIv : List (Nat × Nat) := [(120, 152), (176, 4384)]

/-- **`ShareMem` through what keeps it.** -/
theorem ShareMem.of_keep {m0 : MachineData} {L : LayoutW} {w pt tv mem : Array EW}
    {mf bf : EW} {d d' : Mem 64} (h : ShareMem m0 L w pt tv mem mf bf d)
    (hk : KeepIv shareIv m0 d d') : ShareMem m0 L w pt tv mem mf bf d' := by
  have i1 : ((120, 152) : Nat × Nat) ∈ shareIv := by simp
  have i3 : ((176, 4384) : Nat × Nat) ∈ shareIv := by simp
  have wd : ∀ {lo hi o : Nat} {v : UInt64}, (lo, hi) ∈ shareIv → lo ≤ o → o + 8 ≤ hi →
      NativeRustcVm.WordAt d (loc m0 o) v → NativeRustcVm.WordAt d' (loc m0 o) v :=
    fun hm h1 h2 hw ↦ NativeRustcVm.Layout.WordAt.of_same hw (hk.sameIn hm h1 h2) le_rfl
  have hb : busLayoutBytes = 952 := rfl
  have hp := h.psz
  refine ⟨BusLayoutWAt.of_same h.push (hk.sameIn i3 (by omega) (by rw [hb]; omega)),
    BusLayoutWAt.of_same h.pull (hk.sameIn i3 (by omega) (by rw [hb]; omega)),
    BusLayoutWAt.of_same h.count (hk.sameIn i3 (by omega) (by rw [hb]; omega)),
    NativeRustcVm.Tables.EWsAt.of_same h.hw (hk.sameIn i3 (o := 3032) (n := 256) (by omega)
      (by omega)) (by rw [Array.length_toList, h.wsz]), h.wsz,
    wd i3 (by omega) (by omega) h.t0a, wd i3 (by omega) (by omega) h.t0b,
    wd i3 (by omega) (by omega) h.t1a, wd i3 (by omega) (by omega) h.t1b,
    wd i3 (by omega) (by omega) h.t2a, wd i3 (by omega) (by omega) h.t2b,
    NativeRustcVm.Tables.EWsAt.of_same h.hpt (hk.sameIn i3 (o := 3344) (n := 1008) (by omega)
      (by omega)) (by rw [Array.length_toList]; omega), h.psz,
    NativeRustcVm.Tables.EWsAt.of_same h.hmem (hk.sameIn i3 (o := 4352) (n := 32) (by omega)
      (by omega)) (by rw [Array.length_toList, h.msz]), h.msz,
    wd i1 (by omega) (by omega) h.w120, wd i1 (by omega) (by omega) h.w128,
    wd i1 (by omega) (by omega) h.w136, wd i1 (by omega) (by omega) h.w144⟩

/-- **The locals at `b37`**, the bus point's address at `112`, the share at `5456`. -/
theorem ShareMem.push' {m0 : MachineData} {L : LayoutW} {w pt tv mem : Array EW}
    {mf bf share : EW} {d : Mem 64} (h : ShareMem m0 L w pt tv mem mf bf d)
    (h112 : NativeRustcVm.WordAt d (loc m0 112)
      (UInt64.ofBitVec (m0.regs.X2.toBitVec + BitVec.ofNat 64 104256)))
    (hs : NativeRustcVm.EWAt d (loc m0 5456) share) :
    PushMem m0 L w pt tv mem mf bf share d :=
  ⟨h.push, h.pull, h.count, h.hw, h.wsz, h.t0a, h.t0b, h.t1a, h.t1b, h.t2a, h.t2b, h.hpt, h.psz,
    h.hmem, h.msz, h112, h.w120, h.w128, h.w136, h.w144, hs⟩

/-- `cmp x, #n` of a word. -/
theorem eq_lit_word (x : UInt64) {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 x.toBitVec (BitVec.ofNat 64 n) = decide (x.toNat = n) := by
  simp only [CmpOp.apply, Sym.low_W64, beq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    UInt64.toNat_toBitVec]

/-- `x < n` of a word. -/
theorem ult_lit_word (x : UInt64) {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .ult .W64 x.toBitVec (BitVec.ofNat 64 n) = decide (x.toNat < n) := by
  simp only [CmpOp.apply, Sym.low_W64, ult_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    UInt64.toNat_toBitVec]

/-- `cmp w, #0` of `okWord b`'s low half: `b` false. -/
theorem okW_eq0 (b : Bool) :
    CmpOp.eq.apply .W32 (okWord b).toBitVec (BitVec.ofNat 64 0) = !b := by
  cases b <;> rfl

end

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {L : LayoutW} {m0 : MachineData} {k : Nat}

/-- `.LVerifyBusBalance_22`'s address. -/
theorem fail_at (hp : Placed code k) :
    Labels.label NativeRustcVmArm.Vm.VerifyBusBalance.label_22 = Host.addrOf (k + NativeRustcVmArm.Vm.VerifyBusBalance.b50Offset) :=
  hp.label (label_of_infix b50_in_code rfl)

/-- **A branch to `.LVerifyBusBalance_22` taken** on a failed phase. -/
theorem fail_cond (hp : Placed code k) (h : VerifyBusBalancePre a s0 L m0) {env : Env}
    {c : SBool} {next : Int64} {st : MachineState}
    (hpc : PcOk env (.cond c NativeRustcVmArm.Vm.VerifyBusBalance.label_22) next st) (hc : c.eval env = true)
    (hfr : Fr m0 5696 verifyBusBalanceStack slots keep (outs m0) st.data)
    (hr : (verifyBusBalance L).run s0 = none) :
    Eventually (step1 Host.exe) (Goal a s0 L m0) st :=
  at_pc (((pc_of_cond hpc).1 hc).trans (fail_at hp)) (fail_spec hp h hfr hr)

/-- A branch to `.LVerifyBusBalance_22` not taken. -/
theorem pass_cond {env : Env} {c : SBool} {next : Int64} {st : MachineState}
    (hpc : PcOk env (.cond c NativeRustcVmArm.Vm.VerifyBusBalance.label_22) next st) (hc : c.eval env = false) :
    st.pc = next :=
  (pc_of_cond hpc).2 hc

end

public section
variable [Labels]

/-- **At `b32`** (`k + NativeRustcVmArm.Vm.VerifyBusBalance.b32Offset`): the claims pushed; the
share to check. -/
structure AtShare (a : NativeRustcVm.Region) (s0 : TState) (L : LayoutW) (m0 : MachineData)
    (w pt tv mem : Array EW) (beta mf bf : EW) (s3 : TState) (m : MachineData) : Prop where
  fr : Fr m0 5696 verifyBusBalanceStack slots keep (outs m0) m
  run : (verifyBusBalance L).run s0 =
    ((bytecodeShare w (pt.extract 0 L.logBytecode)).run s3).bind fun y4 ↦
      some (resultOf L w beta pt tv mem mf bf y4.1.1 y4.1.2.1 y4.1.2.2, y4.2)
  mem' : ShareMem m0 L w pt tv mem mf bf m.dmem
  x20 : m.regs.getXReg .X20 = m0.regs.X2
  x19 : m.regs.getXReg .X19 = m0.regs.X1
  x21 : m.regs.getXReg .X21 = beta.c0
  x22 : m.regs.getXReg .X22 = beta.c1
  x23 : m.regs.getXReg .X23 = m0.regs.X0
  x25 : (m.regs.getXReg .X25).toBitVec = loc m0 3344
  x24 : (m.regs.getXReg .X24).toNat = pt.size
  x27 : m.regs.getXReg .X27 = (min L.logMemory pt.size).toUInt64
  x29 : m.regs.getXReg .X29 = (min L.logBytecode pt.size).toUInt64
  x28 : (m.regs.getXReg .X28).toNat = L.logBytecode
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s3
  cl : ClaimsWAt m.dmem m0.regs.X3.toBitVec (claimsOf L pt mem mf bf)

end

end NativeRustcVmArm.Bus.VerifyBusBalance

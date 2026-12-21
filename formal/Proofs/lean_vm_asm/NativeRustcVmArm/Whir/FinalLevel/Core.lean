module

public import NativeRustcVmArm.Whir.FinalLevel.Keep

/-! Values carried from the final plain sumcheck to the rotated basis and terminal check. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir

public section

structure AfterSum (m0 st : MachineData) (w : WhirStateW) (folded tail : Array EW) (claim : EW) : Prop where
  fr : FFr m0 st
  x19 : st.regs.X19 = m0.regs.X5
  x20 : st.regs.X20.toNat = 2 ^ mu m0
  x21 : st.regs.X21 = m0.regs.X7
  x22 : st.regs.X22 = m0.regs.X6
  x23 : st.regs.X23.toBitVec = off (pA m0) (32 + 24 * w.alphas.size)
  x24 : st.regs.X24.toBitVec = loc m0 1352
  x26 : st.regs.X26.toNat = w.alphas.size + mu m0
  x29 : st.regs.X29.toBitVec = pA m0
  size : folded.size = 2 ^ mu m0
  fold : NativeRustcVm.EWsAt st.dmem (loc m0 32) folded.toList
  point : NativeRustcVm.EWsAt st.dmem (off (pA m0) 32) (w.alphas ++ tail).toList
  point_ptr : NativeRustcVm.WordAt st.dmem (loc m0 16) (UInt64.ofBitVec (off (pA m0) 32))
  tail_size : tail.size = mu m0
  opt : OptEWAt st.dmem (loc m0 1352) (some claim)

theorem ewsAt_same {d d' : Mem 64} {x : BitVec 64} {xs : List EW} {n : Nat}
    (h : NativeRustcVm.EWsAt d x xs) (hs : NativeRustcVm.Layout.Same d d' x n)
    (hn : 24 * xs.length ≤ n) : NativeRustcVm.EWsAt d' x xs :=
  NativeRustcVm.Layout.BytesAt.of_same h hs (by rw [NativeRustcVm.length_ewsBytes]; exact hn)

theorem ewAt_same {d d' : Mem 64} {x : BitVec 64} {e : EW} {n : Nat}
    (h : NativeRustcVm.EWAt d x e) (hs : NativeRustcVm.Layout.Same d d' x n) (hn : 24 ≤ n) :
    NativeRustcVm.EWAt d' x e :=
  NativeRustcVm.Layout.BytesAt.of_same h hs (by rw [NativeRustcVm.length_ewBytes]; exact hn)

section
variable [Kraken.Labels] {a : NativeRustcVm.Region} {s0 : TState} {level : LeanVM.Parameters.Whir.Level}
  {ba : BasisAddrs} {b : BasisW} {w : WhirStateW} {m0 : MachineData}

theorem Ctx.apart_locs (c : Ctx a s0 level ba b w m0) {o n o' n' : Nat}
    (h : o + n ≤ o') (h' : o' + n' ≤ frameBytes) : Apart (loc m0 o) n (loc m0 o') n' := by
  unfold Apart
  rw [c.loc_nat (by omega), c.loc_nat (by omega)]
  omega

end
end

end NativeRustcVmArm.Whir.FinalLevel

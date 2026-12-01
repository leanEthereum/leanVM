module

public import X86.Cfg.PoolRelDEntry

/-!
# The dispatcher's frame across a step that moves bytes

`inWin`: the saved registers' and the return address's bytes lie in the dispatcher's window. `DBase.keep`: the
dispatcher's frame (`DBase`) over a new local state whose memory agrees with the old one on the window and the
`IN_TASK` byte, RSP and `%fs` kept. `locOf_get_eq`: such agreement from the bytes' owner and value kept.
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

theorem inWin {r : BitVec 64} {D o j : Nat} (ho : o ≤ D) (hj : j < 8) :
    InRange (r - BitVec.ofNat 64 D) (D + 8) (r - BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  unfold InRange
  by_cases hD : D < 2 ^ 64
  · have e : r - BitVec.ofNat 64 o + BitVec.ofNat 64 j - (r - BitVec.ofNat 64 D) = BitVec.ofNat 64 (D - o + j) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    rw [e, BitVec.toNat_ofNat]
    omega
  · have := (r - BitVec.ofNat 64 o + BitVec.ofNat 64 j - (r - BitVec.ofNat 64 D)).isLt
    omega

/-- A thread's local state at a byte it owns before and after, its value kept. -/
theorem locOf_get_eq {σ σ' : CState} {g g' : Ghost} {j : Nat} {t t' : Thread} {p : BitVec 64}
    (ho : g.own p = .thread j) (ho' : g'.own p = .thread j) (hm : σ'.mem.get? p = σ.mem.get? p) :
    (locOf σ' g' j t').data.dmem.get? p = (locOf σ g j t).data.dmem.get? p := by
  unfold locOf Thread.view
  show (restrictTo σ'.mem (ownOf g' j)).get? p = (restrictTo σ.mem (ownOf g j)).get? p
  rw [rget_of ho', rget_of ho, hm]

variable [Host]

/-- **The dispatcher's frame carries over** a new local state with the same RSP, `%fs` and DF, agreeing on its
window and `IN_TASK`. -/
theorem DBase.keep {c : Ctx} (hc : CtxOk c) {o : Nat} {v : UInt8} {s s' : MachineState} (hB : DBase c o v s)
    (hrsp : rq s' .rsp = rq s .rsp) (hfs : s'.data.regs.fsBase = s.data.regs.fsBase) (hdf : s'.data.df = s.data.df)
    (hd : ∀ p, InRange (stackWin c.D c.m0) (c.D + 8) p ∨ p = inTaskOf c.m0.regs.fsBase.toBitVec →
      s'.data.dmem.get? p = s.data.dmem.get? p) : DBase c o v s' := by
  have hD := hc.D
  have hld : ∀ o', o' ≤ c.D → Mem.loadInt s'.data.dmem (rspOf c.m0 - BitVec.ofNat 64 o') 8 =
      Mem.loadInt s.data.dmem (rspOf c.m0 - BitVec.ofNat 64 o') 8 := fun o' ho' ↦
    loadInt_congr' fun j hj ↦ hd _ (.inl (inWin ho' hj))
  refine ⟨hrsp.trans hB.rsp, fun k hk ↦ ?_, ?_, hfs.trans hB.fs, by rw [hdf]; exact hB.df, ?_⟩
  · unfold mq
    rw [hld _ (by omega)]
    exact hB.saved k hk
  · unfold mq
    have := hld 0 (by omega)
    rw [BitVec.sub_zero] at this
    rw [this]
    exact hB.ret
  · unfold inTaskIs
    have hfs' : s'.data.regs.fsBase = c.m0.regs.fsBase := hfs.trans hB.fs
    have := hB.inTask
    unfold inTaskIs at this
    rw [hB.fs] at this
    rw [hfs', hd _ (.inr rfl)]
    exact this

end

end X86.Conc.Rel

module

public import X86.Cfg.PoolSegW2
public import X86.Cfg.PoolSegHand

/-!
# The workers' segments: the futex calls

`seg_wInc` (after `sleeping`'s increment, to the wait's call), `seg_wFin` (after `running`'s decrement, to the wake or
the spin).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wW26_ok : (keepsR wW26.S0 [.rbx, .r15] && writesWithin wW26.S0 [(0, 0, 8)] &&
    wW26.S0.reg .rsp == some (.ptr 0 0) && wW26.S0.reg .rdi == some (.lit 202) &&
    wW26.S0.reg .rsi == some (.un .trunc .W32 (.bin .add .W64 (.label SitesW.poolL) (.lit 52))) &&
    wW26.S0.reg .rdx == some (.lit 128) && wW26.S0.reg .rcx == some (.un .trunc .W32 (.reg .rbx)) &&
    wW26.S0.reg .r8 == some (.lit 0)) = true := by decide +kernel

variable [Host]

theorem seg_wInc {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (d : WkD) (pub : Nat) (w : Wk)
    (s : MachineState) (_ : wFr c.toEnv d s) (hpc : s.pc = wA c.toEnv 26) (hW : WBase d (seenOf pub w) 0 s)
    (hmap : Mapped s.data.dmem (d.sp - 80#64) 8) (hnw : NoWrap (d.sp - 80#64) 8)
    (hit : ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs)) (hi : SegImg) :
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w) .wait 32, wW c.toEnv d, wFr c.toEnv d⟩ := by
  letI : XHost := xhOf ‹_›
  have hlow := hi.pool52
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  have hsl := seen_lt pub w
  ok_split wW26_ok with hk hw hrsp hdi hsi hdx hcx hr8
  refine ev_lstep (wsegP (reg := true) hs hp hpc (fun _ ↦ hmap) (fun _ ↦ hnw) hW.rsp hW.fs (L := [])
    (by simp) (wA c.toEnv 33).toBitVec wW26 ⟨rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc', hret⟩ hfs ↦ .done _ ?_, trivial⟩)
  have hsi' := hm.regs .rsi _ hsi
  simp only [Sym.eval, trunc32] at hsi'
  have hpa : (BinOp.add.apply .W64 (Labels.label SitesW.poolL).toBitVec 52#64) = SitesW.poolA 52 := by
    simp [BinOp.apply, SitesW.poolA, low, ext]
  rw [hpa, Nat.mod_eq_of_lt hlow, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hsi'
  have hcx' := hm.regs .rcx _ hcx
  simp only [Sym.eval, trunc32, wEnv, Env.ofMachine] at hcx'
  have hb := hW.rbx
  simp only [rq] at hb
  rw [hb, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by omega), Nat.mod_eq_of_lt hsl] at hcx'
  refine ⟨⟨hpc', hret⟩, WBase.leaf1 hW hm hmap hnw hit hfs hk hw hrsp, ?_, ?_, ?_, ?_, fun _ ↦ rqw_lit hm hr8⟩
  · exact rqw_lit hm hdi
  · exact hsi'
  · exact rqw_lit hm hdx
  · exact hcx'

end

end X86.Conc.Rel

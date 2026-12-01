module

public import X86.Cfg.PoolSegW3

/-!
# The workers' segments: the end of a task

`seg_wFin` (after `running`'s decrement, to the wake or the spin).
-/

namespace X86.Conc.Rel

open Std X86.Sym X86.End X86.Conc.Pool X86.Code.F.Stable_parallel_worker_main_b52f9916

@[expose] public section

theorem wW95_ok0 : (keepsR wW95.S0 [.rbx, .r15] && wW95.S0.mem == [] && wW95.S0.reg .rsp == some (.ptr 0 8) &&
    wW95.S0.reg .rax == some (.lit 4096)) = true := by decide +kernel

theorem wW95_ok1 : (keepsR wW95.S1 [.rbx, .r15] && writesWithin wW95.S1 [(0, 0, 8)] &&
    wW95.S1.reg .rsp == some (.ptr 0 0) && wW95.S1.reg .rdi == some (.lit 202) &&
    wW95.S1.reg .rsi == some (.un .trunc .W32 (.bin .add .W64 (.label SitesW.poolL) (.lit 60))) &&
    wW95.S1.reg .rdx == some (.lit 129) && wW95.S1.reg .rcx == some (.lit 2147483647)) = true := by
  decide +kernel

section
variable [XHost] {d : WkD} {s st' : MachineState} {ret : BitVec 64} {S' : SState}

/-- **`WBase` at a leaf in the call slot's walk, without writes**: RSP at the site depth. -/
theorem WBase.leaf0r {seen : Nat} (hW : WBase d seen 0 s) (hm : Match (wEnv d true s ret) S' st'.data)
    (hmap : Mapped s.data.dmem (d.sp - 80#64) 8) (hnw : NoWrap (d.sp - 80#64) 8)
    (hfs : st'.data.regs.fsBase = s.data.regs.fsBase) (hk : keepsR S' [.rbx, .r15] = true) (hmem : S'.mem = [])
    (hrsp : S'.reg .rsp = some (.ptr 0 8)) : WBase d seen 0 st' := by
  have hd : st'.data.dmem = s.data.dmem :=
    Match.dmem_eq hm (wEnv_wf (s := s) (reg := true) (fun _ ↦ hmap) (fun _ ↦ hnw) ret) hmem
  refine ⟨?_, hfs ▸ hW.fs, hm.df.trans hW.df, ?_, ?_, ?_⟩
  · exact ((hm.regs .rsp _ hrsp).trans (eval_ptr (wR_r0 d) 8)).trans (wSlot_add d)
  · unfold inTaskIs
    rw [hfs, hd]
    exact hW.inTask
  · rw [rqw_keep hm hk (by simp)]; exact hW.r15
  · rw [rqw_keep hm hk (by simp)]; exact hW.rbx

end

variable [Host]

theorem seg_wFin {c : Ctx} (hc : CtxOk c) (hp : Placed code c.kw) (d : WkD) (pub : Nat) (w : Wk) (rn : Nat)
    (s : MachineState) (_ : wFr c.toEnv d s) (hpc : s.pc = wA c.toEnv 95) (hW : WBase d (seenOf pub w) 0 s)
    (hzf : s.data.status.zf = decide (rn ≤ 1)) (hmap : Mapped s.data.dmem (d.sp - 80#64) 8)
    (hnw : NoWrap (d.sp - 80#64) 8) (hit : ¬ InRange (d.sp - 80#64) 8 (inTaskOf d.fs))
    (hi : SegImg) :
    Eventually (lstep c.toEnv) Run.at ⟨s, wGoal c d (seenOf pub w)
      (if rn ≤ 1 then .wakeR else .spin spinLimit) (if rn ≤ 1 then 101 else 16), wW c.toEnv d,
      wFr c.toEnv d⟩ := by
  letI : XHost := xhOf ‹_›
  have hlow := hi.pool60
  have hs : 80 ≤ c.stk := by have := hc.stk; omega
  ok_split wW95_ok0 with hk0 hm0 hrsp0 hax0
  ok_split wW95_ok1 with hk1 hw1 hrsp1 hdi hsi hdx hcx
  refine ev_lstep (wsegP (reg := true) hs hp hpc (fun _ ↦ hmap) (fun _ ↦ hnw) hW.rsp hW.fs (L := [])
    (by simp) (wA c.toEnv 102).toBitVec wW95 ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc'⟩ hfs ↦ .done _ ?_, fun st' ⟨hm, hcs, hpc', hret⟩ hfs ↦ .done _ ?_, trivial⟩)
  · simp only [CondsOk, AllOf, and_true, SBool.eval, wEnv, Env.ofMachine, hzf] at hcs
    have hrn : ¬ rn ≤ 1 := by simpa using hcs
    simp only [hrn, ite_false]
    exact ⟨hpc', WBase.leaf0r hW hm hmap hnw hfs hk0 hm0 hrsp0, rqw_lit hm hax0, le_refl _⟩
  · simp only [CondsOk, AllOf, and_true, SBool.eval, wEnv, Env.ofMachine, hzf] at hcs
    have hrn : rn ≤ 1 := by simpa using hcs
    simp only [hrn, ite_true]
    have hsi' := hm.regs .rsi _ hsi
    simp only [Sym.eval, trunc32] at hsi'
    have hpa : (BinOp.add.apply .W64 (Labels.label SitesW.poolL).toBitVec 60#64) = SitesW.poolA 60 := by
      simp [BinOp.apply, SitesW.poolA, low, ext]
    rw [hpa, Nat.mod_eq_of_lt hlow, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hsi'
    refine ⟨⟨hpc', hret⟩, WBase.leaf1 hW hm hmap hnw hit hfs hk1 hw1 hrsp1, ?_, hsi', ?_, ?_, nofun⟩
    · exact rqw_lit hm hdi
    · exact rqw_lit hm hdx
    · exact rqw_lit hm hcx

end

end X86.Conc.Rel

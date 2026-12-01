module

public import X86.Pilot.RV2Tail
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the drop's two returns

`dropErr`: the drop glue reached with the error word in RBP, then `w192` returns it. `dropFin`: reached with the
replay's final state in memory, then `w150` returns `Ok`.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf spongeOf_congr)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] in
/-- A return's start after the drop: RSP at 8. -/
theorem E1_match' {m : MachineData} {d : MachineData} (hsp : rspOf d = B m + BitVec.ofNat 64 8) (ret : BitVec 64) :
    Match (E1 m d ret) (init [280] [(.rsp, .ptr 0 8)]) d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial

/-- **The drop with an error**, then its return. -/
theorem dropErr {k : Nat} (hp : Placed code k) (hdr : Spec (Labels.label dropL) DropVec2.Pre DropVec2.Post)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {st1 : MachineState} {env : Env}
    (hpc : Stop.Ok env k st1 (.call dropL 192)) (hd : DropIn m c st1) {e : BitVec 64}
    (hbp : reg st1.data .rbp = e) (hrun : runOf m = .error e) : Eventually stepX (Ret m) st1 :=
  dropThen hdr hpre hpc hd fun st2 hpc2 hsp2 hw hdf hfr hko hlv hcs _ => by
    have hwf := E1_wf hpre hko (0 : BitVec 64)
    have hm := E1_match' hsp2 (0 : BitVec 64)
    have hok := r192
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨hret, hax⟩ := hok
    refine walk_then hp w192 hwf (by walk_ret) hpc2 hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    refine exitRet hpre hw hdf hfr hko hlv hm' hret hpc' ?_ fun x hx => by rw [hrun] at hx; cases hx
    rw [show reg st'.data .rax = _ from reg_of hm' hax, hrun]
    show reg st2.data .rbp = e
    rw [hcs .rbp rfl, hbp]

/-- **The drop at the end**, then the return of `Ok`. -/
theorem dropFin {k : Nat} (hp : Placed code k) (hdr : Spec (Labels.label dropL) DropVec2.Pre DropVec2.Post)
    {m : MachineData} (hpre : Pre m) {c : Cfg} {st1 : MachineState} {env : Env}
    (hpc : Stop.Ok env k st1 (.call dropL 150)) (hd : DropIn m c st1) {x : WS} (hrun : runOf m = .ok x)
    (hM : Mem m x.1 x.2.1 x.2.2 st1.data.dmem) (hg : X86.word st1.data.dmem (selfOf m) = 0) :
    Eventually stepX (Ret m) st1 :=
  dropThen hdr hpre hpc hd fun st2 hpc2 hsp2 hw hdf hfr hko hlv _ hself => by
    have hwf := E1_wf hpre hko (0 : BitVec 64)
    have hm := E1_match' hsp2 (0 : BitVec 64)
    have hok := r150
    simp only [Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨hret, hax⟩ := hok
    have hwd : ∀ o, o + 8 ≤ 360 → X86.word st2.data.dmem (selfOf m + BitVec.ofNat 64 o) =
        X86.word st1.data.dmem (selfOf m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hself (o + i) (by omega)
    have hn : (X86.word st1.data.dmem (selfOf m + BitVec.ofNat 64 320)).toNat ≤ 4 := by
      rw [← SpongeModel.len_pending, hM.sp]; exact hM.pend
    refine walk_then hp w150 hwf (by walk_ret) hpc2 hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
    refine exitRet hpre hw hdf hfr hko hlv hm' hret hpc' ?_ fun y hy => ?_
    · rw [show reg st'.data .rax = _ from reg_of hm' hax, hrun]; rfl
    · rw [hrun] at hy
      cases hy
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [spongeOf_congr hn fun i hi => hself i (by omega)]; exact hM.sp
      · rw [hwd 336 (by decide)]; exact hM.off
      · rw [hwd 344 (by decide)]; exact hM.oow
      · have h0 := hwd 0 (by decide)
        rw [BitVec.add_zero] at h0
        rw [h0]; exact hg

end

end X86.Pilot.RV2

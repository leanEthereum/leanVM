module

public import NativeRustcVmArm.Tables.TableTerms.Blocks

/-!
# `table_terms`: the exits

`b14` (`.LTableTerms_7`) restores the registers and returns (`exit14`). `b13` (`.LTableTerms_6`)
writes `None` at `out` (`exit_none`: the model's run fails). `b12` writes `Some` of the running
sum at `out` (`exit_some`: after the sixth table).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf)
open NativeRustcVmArm.Bus (after)
open NativeRustcVm.Tables.TableTerms

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- **The epilogue** (`b14`): the registers restored, `ret`; the memory the block's. -/
theorem exit14 (hp : Placed code k) (h : TableTermsPre a s heights forms m0) {m : MachineData}
    (hfr : Fr m0 272 N slots [] (outs m0) m)
    (hpost : ∀ m' : MachineData, m'.dmem = m.dmem →
      OptEWAt m'.dmem m0.regs.X0.toBitVec ((R heights forms m0 s).map (·.1.1)) ∧
      (∀ x s', R heights forms m0 s = some (x, s') → TableEvalsAt m'.dmem (ev m0) x.2) ∧
      NextAt m'.dmem m0.regs.X1.toBitVec a (R heights forms m0 s)) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b14Offset)⟩ := by
  have hS := Pre.stack h
  have hwf := wf0 hS hfr.kept
  refine exec_then (hb14 hp) run_b14 hwf (match0 hS hfr.sp) fun st hm hpc ↦ ?_
  have hm' : Match (E0 m0 m) (after b14 sF) st.data := by rw [Bus.after_eq run_b14]; exact hm
  obtain ⟨hok, hmem⟩ := ok_b14
  obtain ⟨hret, hsv⟩ := hfr.exit hm' hwf hok
  have hd : st.data.dmem = m.dmem := hm'.dmem_eq hwf hmem
  obtain ⟨p1, p2, p3⟩ := hpost st.data hd
  refine .done _ ⟨by simp only [PcOk] at hpc; rw [hpc, hret], p1, p2, p3, ?_, hsv⟩
  rw [hd]
  exact NativeRustcVm.SameOutside.mono hfr.same fun q hq ↦ hq.elim (fun h ↦ .inr (.inr (.inr h)))
    fun h ↦ h.elim .inl fun h ↦ h.elim (.inr ∘ .inl) (.inr ∘ .inr ∘ .inl)

/-- `out` as region 1 of a block's environment. -/
theorem out_env (h : TableTermsPre a s heights forms m0) {m : MachineData}
    (hfr : Fr m0 272 N slots [] (outs m0) m) (hw : FW m0 m (cws m0)) :
    (E1 m0 m m0.regs.X0.toBitVec 32).WF ∧
      Match (E1 m0 m m0.regs.X0.toBitVec 32) outS m := by
  have hS := Pre.stack h
  have ho := Pre.out h
  refine ⟨wf1 hS hfr.kept ⟨ho.1, ho.2.1⟩ ho.2.2.2.2.1, match1 hS hfr.sp ?_⟩
  rw [ld0, hw (16, rg m0 .X0) (by simp [cws])]
  exact (BitVec.add_zero _).symm

/-- **A failed run** (`b13`): `None` at `out`. -/
theorem exit_none (hp : Placed code k) (h : TableTermsPre a s heights forms m0) {m : MachineData}
    (hfr : Fr m0 272 N slots [] (outs m0) m) (hw : FW m0 m (cws m0))
    (hr : R heights forms m0 s = none) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b13Offset)⟩ := by
  obtain ⟨hwf, hm⟩ := out_env h hfr hw
  refine exec_then (hb13 hp) run_b13 hwf hm fun st hm1 hpc ↦ ?_
  have hm1' : Match (E1 m0 m m0.regs.X0.toBitVec 32) (after b13 outS) st.data := by
    rw [Bus.after_eq run_b13]; exact hm1
  obtain ⟨hsp, hmem⟩ := ok_b13
  have hfr1 := fr_block (szs := [272, 32]) hfr (spN h) hm hm1' hwf hsp rfl (hout_one fun _ hi ↦ out_outs hi)
    (by rw [Bus.after_eq run_b13]; decide)
  have h0 : loadSym (after b13 outS).mem 1 0 8 = .lit 0 := by rw [hmem]; decide
  have hw0 : NativeRustcVm.WordAt st.data.dmem m0.regs.X0.toBitVec 0 := by
    have := wordAt_of_load hm1' hwf (r := 1) (o := 0) rfl (by omega) h0
    rw [NativeRustcVm.addr_add_zero] at this
    exact this
  simp only [PcOk] at hpc
  refine Bus.Gkr.at_pc (hpc.trans (addr_eq (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.TableTerms.b13_next])))
    (exit14 hp h hfr1 fun m' hd ↦ ⟨?_, fun x s' h' ↦ (by rw [hr] at h'; cases h'),
      fun x s' h' ↦ (by rw [hr] at h'; cases h')⟩)
  rw [hr, hd]
  exact hw0

/-- **After the sixth table** (`b12`): `Some` of the running sum at `out`. -/
theorem exit_some (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hh : heights.size = 6) (hf : forms.size = 6) {acc : Acc} {si : TState} {m : MachineData}
    (H : Head a s heights forms m0 6 acc si m) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b12Offset)⟩ := by
  obtain ⟨hwf, hm⟩ := out_env h H.fr H.fw
  refine exec_then (hb12 hp) run_b12 hwf hm fun st hm1 hpc ↦ ?_
  have hm1' : Match (E1 m0 m m0.regs.X0.toBitVec 32) (after b12 outS) st.data := by
    rw [Bus.after_eq run_b12]; exact hm1
  obtain ⟨hsp, hin, l0, l8, l16, l24⟩ := ok_b12
  have hfr1 := fr_block (szs := [272, 32]) H.fr (spN h) hm hm1' hwf hsp rfl (hout_one fun _ hi ↦ out_outs hi)
    (by rw [Bus.after_eq run_b12]; decide)
  have ho := Pre.out h
  have hwr : ∀ q, Written (E1 m0 m m0.regs.X0.toBitVec 32) (after b12 outS) q →
      InRange m0.regs.X0.toBitVec 32 q :=
    fun q hq ↦ Bus.Written.inRange (r := 1) rfl ho.2.1 hin hq
  have hrun : R heights forms m0 s = some (acc, si) := by
    rw [R, run_full hh hf (wts_size m0), H.run]
  simp only [PcOk] at hpc
  refine Bus.Gkr.at_pc (hpc.trans (lbl_7 hp)) (exit14 hp h hfr1 fun m' hd ↦ ?_)
  rw [hrun, hd]
  refine ⟨⟨?_, ?_⟩, fun x s' h' ↦ ?_, fun x s' h' ↦ ?_⟩
  · have := wordAt_of_load hm1' hwf (r := 1) (o := 0) rfl (by omega) l0
    rw [NativeRustcVm.addr_add_zero] at this
    exact this
  · rw [NativeRustcVm.ewAt_iff]
    have e8 := wordAt_of_load hm1' hwf (r := 1) (o := 8) rfl (by omega) l8
    have e16 := wordAt_of_load hm1' hwf (r := 1) (o := 16) rfl (by omega) l16
    have e24 := wordAt_of_load hm1' hwf (r := 1) (o := 24) rfl (by omega) l24
    rw [← NativeRustcVm.addr_add_add _ 8 8] at e16
    rw [← NativeRustcVm.addr_add_add _ 8 16] at e24
    change NativeRustcVm.WordAt _ _ m.regs.X19 at e8
    change NativeRustcVm.WordAt _ _ m.regs.X24 at e16
    change NativeRustcVm.WordAt _ _ m.regs.X29 at e24
    exact ⟨H.x19 ▸ e8, H.x24 ▸ e16, H.x29 ▸ e24⟩
  · cases h'
    refine ⟨by simp only [H.osz, nTables, NativeVm.Math.Tables.tablesW_size], fun j hj ↦ ?_⟩
    refine TableEvalAt.of_same (H.evs j hj) (Same.of_sameOutside (hm1'.sameOutside hwf)
      fun i hi hq ↦ ?_)
    have hj6 : j < 6 := by rw [H.osz] at hj; exact hj
    exact NativeRustcVm.Apart.not_inRange (Pre.out_ev h) ho.2.1 (ev_noWrap h) (hwr _ hq)
      (evi_in h hj6 (NativeRustcVm.inRange_add hi (by norm_num)))
  · cases h'
    exact H.ts.frame (hm1'.kept hwf) (fun q hq ↦ out_not_ts (Pre.ts h) ho q (hwr q hq))
      (hm1'.sameOutside hwf)

end

end NativeRustcVmArm.Tables.TableTerms

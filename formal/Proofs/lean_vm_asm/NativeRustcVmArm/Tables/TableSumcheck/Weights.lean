module

public import Bridge.NativeRustcVmArm.Code.Vm.TableWeights.Names
public import NativeRustcVmArm.Tables.TableSumcheck.Rev

/-!
# `table_sumcheck`: the tables' weights
From the reversed challenges (`Rev (n / 2)`), `b7` keeps all three claim limbs in X25 to X27 and
calls `table_weights` on the heights, the bus's GKR point and the reversed challenges, its six
weights at `736` of the frame (`weights`). What follows reads the state `Wt`.
-/

namespace NativeRustcVmArm.Tables.TableSumcheck

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.TableSumcheck
open NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeVm.Model NativeRustcVm.Tables
open NativeRustcVm.Bus (BusWAt busBytes busPointOff)
open NativeRustcVmArm.Sumcheck (Ctx)
open NativeRustcVm (ewOf ewsOf wordOf)

@[expose] public section

/-- The frame after `table_weights`: reversed challenges at `16`, weights at `736`, and
claim limbs in X25 to X27. -/
structure Wt [Labels] (m0 : MachineData) (a : NativeRustcVm.Region) (n : Nat) (xs : Array EW) (c : EW)
    (s1 : TState) (heights : Array Nat) (bus : BusResultW) (m : MachineData) : Prop where
  fr : Fr m0 1008 tableSumcheckStack slots keep (outs m0) m
  regs : Regs m0 m n
  ts : TStateAt m.dmem m0.regs.X0.toBitVec a s1
  pt : NativeRustcVm.EWsAt m.dmem (fb m0 + BitVec.ofNat 64 16) xs.reverse.toList
  w : NativeRustcVm.EWsAt m.dmem (fb m0 + BitVec.ofNat 64 736)
    (tableWeights heights bus.point xs.reverse).toList
  x25 : m.regs.getXReg .X25 = c.c0
  x26 : m.regs.getXReg .X26 = c.c1
  x27 : m.regs.getXReg .X27 = c.c2

end

public section

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData}

/-- An input of the entry is none of the outputs. -/
theorem in_not_outs (hpre : TableSumcheckPre a s heights bus m0) {x : BitVec 64} {n : Nat}
    (h : ReadIn m0 x n tableSumcheckStack
      [⟨m0.regs.X0.toBitVec, tstateBytes⟩, ⟨m0.regs.X5.toBitVec, tableEvalsBytes⟩,
        ⟨m0.regs.X4.toBitVec, 24⟩]) :
    ∀ j < n, ¬outs m0 (x + BitVec.ofNat 64 j) := by
  obtain ⟨-, -, -, hts, -, he, -, -, -, -, -, -, -, -, hc, -⟩ := hpre
  intro j hj ho
  rcases ho with ht | hv | hp
  · exact Bus.not_inRange_of_apart (h.2.2 ⟨m0.regs.X0.toBitVec, tstateBytes⟩ (by simp))
      h.1.2 hts.footprint.1.2 hj ht
  · exact Bus.not_inRange_of_apart (h.2.2 ⟨m0.regs.X5.toBitVec, tableEvalsBytes⟩ (by simp))
      h.1.2 he.2.1 hj hv
  · exact Bus.not_inRange_of_apart (h.2.2 ⟨m0.regs.X4.toBitVec, 24⟩ (by simp))
      h.1.2 hc.2.1 hj hp

/-- An input's bytes in a state of the frame: the entry's. -/
theorem same_input (hpre : TableSumcheckPre a s heights bus m0) {m : MachineData}
    (hfr : Fr m0 1008 tableSumcheckStack slots keep (outs m0) m) {x : BitVec 64} {n : Nat}
    (h : ReadIn m0 x n tableSumcheckStack
      [⟨m0.regs.X0.toBitVec, tstateBytes⟩, ⟨m0.regs.X5.toBitVec, tableEvalsBytes⟩,
        ⟨m0.regs.X4.toBitVec, 24⟩]) :
    NativeRustcVm.Layout.Same m0.dmem m.dmem x n :=
  same_in hfr hpre.1 h.1.2 h.2.1 (in_not_outs hpre h)

/-- The heights in a state of the frame. -/
theorem heights_fr (hpre : TableSumcheckPre a s heights bus m0) {m : MachineData}
    (hfr : Fr m0 1008 tableSumcheckStack slots keep (outs m0) m) :
    HeightsAt m.dmem m0.regs.X1.toBitVec heights := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, hHin, hH, -⟩ := hpre'
  exact ⟨hH.1, hH.2.1, WordsAt.of_same hH.2.2 (same_input hpre hfr hHin)
    (by simp [hH.1, nTables_eq_six])⟩

/-- The bus's result in a state of the frame. -/
theorem bus_fr (hpre : TableSumcheckPre a s heights bus m0) {m : MachineData}
    (hfr : Fr m0 1008 tableSumcheckStack slots keep (outs m0) m) :
    BusWAt m.dmem m0.regs.X2.toBitVec bus := by
  have hpre' := hpre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hBin, hB, -⟩ := hpre'
  exact BusWAt.of_same hB (same_input hpre hfr hBin)

/-- The reversed challenges, from the frame after the reverse. -/
theorem ewsOf_rev {n : Nat} {xs : List EW} {c : EW} {s1 : TState} {m : MachineData}
    (hR : Rev m0 a n xs c s1 (n / 2) m) (hxs : xs.length = n) :
    ewsOf m.dmem (fb m0 + BitVec.ofNat 64 16) n = xs.reverse := by
  apply List.ext_getElem (by simp [hxs])
  intro i h1 h2
  rw [NativeRustcVm.getElem_ewsOf, NativeRustcVm.addr_add_add, hR.el i (by simpa using h1)]
  subst hxs
  exact rv_half (by simpa using h2)

end

section
variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {bus : BusResultW}
  {m0 : MachineData} {n : Nat} {xs : Array EW} {c : EW} {s1 : TState}

/-- **The weights** (`b7`): `table_weights` on the heights, the bus's point and the reversed
challenges. -/
theorem weights (hp : Placed code k)
    (hw : Spec (Labels.label NativeRustcVmArm.Vm.TableWeights.entryLabel) TableWeightsPre TableWeightsPost)
    (hpre : TableSumcheckPre a s heights bus m0) (hn30 : n ≤ 30) (hxs : xs.size = n)
    {m : MachineData} (hR : Rev m0 a n xs.toList c s1 (n / 2) m)
    (cont : ∀ m2, Wt m0 a n xs c s1 heights bus m2 →
      Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨m2, Host.addrOf (k + NativeRustcVmArm.Vm.TableSumcheck.b8Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights bus m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.TableSumcheck.b7Offset)⟩ := by
  have hpre' := hpre
  obtain ⟨hS, hrc, -, hts0, htok, -, -, -, -, hHin, -, hBin, -⟩ := hpre'
  have hN := hS.2.1
  have hF : 1008 ≤ tableSumcheckStack := N_ge
  have hSP := m0.regs.SP.toNat_lt
  have hfb := fb_toNat hS N_ge
  have cx : Ctx m0 m0.regs.X0.toBitVec a tableSumcheckStack 1008 :=
    Bus.Gkr.ctx_of hS hrc hts0 htok N_ge rfl
  have hof := outs_not_frame hpre cx
  have hor := outs_not_rc hpre cx
  have hlen : xs.toList.length = n := by simp [hxs]
  have hpt := ewsOf_rev hR hlen
  -- `b7`.
  have e21 : (m.regs.getXReg .X21).toBitVec = m0.regs.X2.toBitVec := by rw [hR.regs.x21]
  have hwf : (Env.ofMachine m [(base m0 1008, 1008), ((m.regs.getXReg .X21).toBitVec,
      lit% busBytes)]).WF := by
    rw [e21, ← NativeRustcVm.Bus.busBytes_eq]
    exact Bus.wf_frame2 hS N_ge hR.fr.kept hBin.1 hBin.2.1
  have hm := Bus.match_frame2 hS N_ge rfl hR.fr.sp (r := .X21) (n := lit% busBytes)
  refine exec_then (b7_in_code.trans hp.1 (by simp [b7])) run_b7 hwf hm fun st hm6 hpc ↦ ?_
  have hm6' : Match (Env.ofMachine m [(base m0 1008, 1008), ((m.regs.getXReg .X21).toBitVec,
      lit% busBytes)]) (Bus.after b7 busS) st.data := by
    rw [Bus.after_eq run_b7]; exact hm6
  obtain ⟨hsp6, hmem6, hk6, g21, g0, g1, g2, g3, g4, g5, g25, g26, g27⟩ := ok_b7
  have hd6 : st.data.dmem = m.dmem := hm6'.dmem_eq hwf hmem6
  have hfr6 : Fr m0 1008 tableSumcheckStack slots keep (outs m0) st.data :=
    Fr.ofBlock hR.fr hm hm6' hwf rfl hmem6 hsp6 fun r hr ↦ ⟨.reg r, by
      simp only [keep, List.mem_singleton] at hr; subst hr; rfl, reg_keep hk6 (by
      simp only [keep, List.mem_singleton] at hr; subst hr; simp)⟩
  have rk : ∀ r ∈ [XReg.X19, .X20, .X22, .X23, .X24],
      st.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦ Bus.Gkr.reg_of hm6'
    (reg_keep hk6 (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto))
  have r21 : st.data.regs.getXReg .X21 = m.regs.getXReg .X21 := by
    apply UInt64.toBitVec_inj.mp
    rw [hm6'.regs .X21 _ g21]
    simp [Sym.eval]
  have rg6 : Regs m0 st.data n := hR.regs.of fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | rfl | h
    · exact rk _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact rk _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
    · exact r21
    · exact rk _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hbus := bus_fr hpre hR.fr
  have hpb := hbus.point
  have hpl : bus.point.toList.length ≤ 63 := hpb.1
  have hlw : wordOf m.dmem (m0.regs.X2.toBitVec + BitVec.ofNat 64 lit% busPointOff) =
      bus.point.toList.length.toUInt64 := by
    have hp := hpb.2.1
    rw [off, NativeRustcVm.Bus.busPointOff_eq] at hp
    exact NativeRustcVm.wordOf_of_wordAt hp
  have hld : (Env.ofMachine m [(base m0 1008, 1008), ((m.regs.getXReg .X21).toBitVec,
      lit% busBytes)]).load 1 lit% busPointOff 8 = BitVec.ofNat 64 bus.point.size := by
    rw [load8]
    simp only [Env.base_ofMachine_eq, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, Env.ofMachine_mem0, e21]
    rw [hlw]
    apply BitVec.eq_of_toNat_eq
    simp only [Array.length_toList] at hpl ⊢
    rw [UInt64.toNat_toBitVec, toNat_toUInt64 (by omega), BitVec.toNat_ofNat]
    omega
  have hult : CmpOp.ult.apply .W64 (BitVec.ofNat 64 bus.point.size) (BitVec.ofNat 64 64) = true := by
    simp only [Array.length_toList] at hpl
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [Nat.mod_eq_of_lt (show bus.point.size < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 64 < 2 ^ 64 by decide)]
    omega
  have e0 : st.data.regs.X0.toBitVec = fb m0 + BitVec.ofNat 64 736 := by
    show (st.data.regs.getXReg .X0).toBitVec = _
    rw [hm6'.regs .X0 _ g0]; simp [Sym.eval]
  have e1 : st.data.regs.X1 = m0.regs.X1 := by
    show st.data.regs.getXReg .X1 = _
    rw [Bus.Gkr.reg_of hm6' g1]; exact hR.regs.x20
  have e2 : st.data.regs.X2.toBitVec = m0.regs.X2.toBitVec + BitVec.ofNat 64 lit% (busPointOff + 8) := by
    show (st.data.regs.getXReg .X2).toBitVec = _
    rw [hm6'.regs .X2 _ g2]
    simp only [Sym.eval, SBool.eval, hld, hult, ↓reduceIte]
    simp only [Env.base_ofMachine_eq, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.map_some, Option.getD_some, e21]
    rw [show BitVec.ofInt 64 lit% (busPointOff + 8) = BitVec.ofNat 64 lit% (busPointOff + 8) from rfl]
  have e3 : st.data.regs.X3.toNat = bus.point.size := by
    show (st.data.regs.getXReg .X3).toBitVec.toNat = _
    rw [hm6'.regs .X3 _ g3]
    simp only [Sym.eval, SBool.eval, hld, hult, ↓reduceIte, BitVec.toNat_ofNat]
    simp only [Array.length_toList] at hpl
    omega
  have e4 : st.data.regs.X4.toBitVec = fb m0 + BitVec.ofNat 64 16 := by
    show (st.data.regs.getXReg .X4).toBitVec = _
    rw [hm6'.regs .X4 _ g4]; simp [Sym.eval]
  have e5 : st.data.regs.X5.toNat = n := by
    show (st.data.regs.getXReg .X5).toBitVec.toNat = _
    rw [Bus.Gkr.reg_of hm6' g5]; exact hR.regs.x24
  have e25 : st.data.regs.getXReg .X25 = c.c0 := by
    apply UInt64.toBitVec_inj.mp
    rw [hm6'.regs .X25 _ g25]
    simp only [Sym.eval]
    rw [load8]
    simp only [Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, Env.ofMachine_mem0]
    rw [← hR.claim]; rfl
  have e26 : st.data.regs.getXReg .X26 = c.c1 := by
    apply UInt64.toBitVec_inj.mp
    rw [hm6'.regs .X26 _ g26]
    simp only [Sym.eval]
    rw [load8]
    simp only [Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, Env.ofMachine_mem0]
    rw [← hR.claim]
    show _ = (wordOf m.dmem (fb m0 + BitVec.ofNat 64 744 + BitVec.ofNat 64 8)).toBitVec
    rw [NativeRustcVm.addr_add_add]
  have e27 : st.data.regs.getXReg .X27 = c.c2 := by
    apply UInt64.toBitVec_inj.mp
    rw [hm6'.regs .X27 _ g27]
    simp only [Sym.eval]
    rw [load8]
    simp only [Env.base_ofMachine_eq, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, Env.ofMachine_mem0]
    rw [← hR.claim]
    show _ = (wordOf m.dmem (fb m0 + BitVec.ofNat 64 744 + BitVec.ofNat 64 16)).toBitVec
    rw [NativeRustcVm.addr_add_add]
  -- `table_weights`.
  have hle : 1008 + tableWeightsStack ≤ tableSumcheckStack := by
    unfold tableSumcheckStack; omega
  have hout := Bus.local_ok (o := 736) (n := 144) hS hle (by omega) hfr6.kept hfr6.sp
  have hptk := Bus.local_ok (o := 16) (n := 24 * n) hS hle (by omega) hfr6.kept hfr6.sp
  have hbp := ReadIn.fr hfr6 hS hle (ReadIn.sub hBin (o := lit% (busPointOff + 8)) (k := 24 * bus.point.size)
    (by rw [NativeRustcVm.Bus.busBytes_eq]; decide)
    (by simp only [Array.length_toList] at hpl
        rw [NativeRustcVm.Bus.busBytes_eq]
        omega))
  have hht := ReadIn.fr hfr6 hS hle hHin
  have hpre6 : TableWeightsPre st.data := by
    refine ⟨hfr6.stackOk hS rfl hle, by rw [e0]; exact hout.1, by rw [e0]; exact hout.2,
      by rw [e1]; exact ⟨hht.1, hht.2.1, nofun⟩, ?_, ?_⟩
    · unfold SliceOk; rw [e2, e3]; exact ⟨hbp.1, hbp.2.1⟩
    · unfold SliceOk; rw [e4, e5]; exact hptk
  have hpc' : st.pc = Labels.label NativeRustcVmArm.Vm.TableWeights.entryLabel ∧ retOf st.data = Host.addrOf (k + NativeRustcVmArm.Vm.TableSumcheck.b8Offset) := hpc
  refine Bus.Gkr.Fr.callLocal (o := 736) (n := 144)
    (X := fun q ↦ InRange (fb m0 + BitVec.ofNat 64 736) 144 q) hfr6 hN hle keep_callee
    (fun p hp ↦ ⟨by have := slots_hi p hp; omega, (slots_le p hp)⟩) (by omega) hof
    (fun q hq ↦ .inr hq) hw hpc' hpre6
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q h ↦ ?_, hq.2.2⟩)
    fun m2 hfr2 hq2 hcs2 hs2 ↦ ?_
  · rw [e0] at h
    exact h.elim .inr .inl
  -- After the call.
  have hstk : ∀ q, (InRange (stackBelow st.data tableWeightsStack) tableWeightsStack q ∨
      InRange (fb m0 + BitVec.ofNat 64 736) 144 q) → InRange (stackBelow m0 tableSumcheckStack)
      tableSumcheckStack q := fun q hq ↦ hq.elim
    (cx.inRange_stack (Bus.Gkr.Fr.at_ cx hfr6 hor) hle) (fb_stack hS N_ge (by omega))
  refine cont m2 ⟨hfr2, rg6.of fun r hr ↦ hcs2 r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl),
    tstate_keep cx hstk (by rw [hd6]; exact hR.ts) hq2.2.2.2.2 hs2, ?_, ?_,
    by rw [hcs2 .X25 rfl, e25], by rw [hcs2 .X26 rfl, e26], by rw [hcs2 .X27 rfl, e27]⟩
  · have hmp : NativeRustcVm.Mapped m.dmem (fb m0 + BitVec.ofNat 64 16) (24 * n) := by
      rw [← hd6]; exact hptk.1.1
    have h1 := NativeRustcVm.ewsAt_of_mapped hmp
    rw [hpt] at h1
    rw [← Array.toList_reverse] at h1
    rw [← hd6] at h1
    refine Bus.Gkr.keep_frame (N' := tableWeightsStack) hfr6.sp (by omega) hs2 (o := 16) ?_
      (fun i hi ↦ ?_) h1
    · rw [NativeRustcVm.length_ewsBytes]; simp [hxs]; omega
    · rw [NativeRustcVm.length_ewsBytes] at hi
      simp only [Array.length_toList, Array.size_reverse, hxs] at hi
      exact Bus.Gkr.not_loc (by omega) (by omega) (by omega) (by omega)
  · have hw2 := hq2.1
    have sp1 : slice st.data st.data.regs.X2 st.data.regs.X3 = bus.point := by
      unfold slice
      rw [e2, e3, hd6]
      have := NativeRustcVm.ewsOf_of_ewsAt hpb.2.2
      rw [Array.length_toList] at this
      rw [show m0.regs.X2.toBitVec + BitVec.ofNat 64 lit% (busPointOff + 8) =
          off m0.regs.X2.toBitVec NativeRustcVm.Bus.busPointOff + 8#64 by
        rw [off, NativeRustcVm.Bus.busPointOff_eq, NativeRustcVm.addr_add_add], this]
    have sp2 : slice st.data st.data.regs.X4 st.data.regs.X5 = xs.reverse := by
      unfold slice
      rw [e4, e5, hd6, hpt]
      apply Array.toList_inj.mp
      simp
    have hh : heightsOf st.data.dmem st.data.regs.X1.toBitVec = heights := by
      rw [e1]; exact heightsOf_eq (heights_fr hpre hfr6)
    rw [sp1, sp2, hh, e0] at hw2
    exact hw2

end

end

end NativeRustcVmArm.Tables.TableSumcheck

module

public import NativeRustcVmX64.Whir.BasisWEval.First

/-! Read a column claim's placement, skipping absent placements without consuming a scale. -/

namespace NativeRustcVmX64.Whir.BasisWEval

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Whir NativeRustcVm.Layout
open NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.BasisWEval
open NativeRustcVmX64.KeccakGkr (label_of_infix)
open NativeRustcVm.Transcript (off off_add off_off off_zero)
open LeanVM.Protocol.Verifier (Placement)

@[expose] public section

structure A16 (m0 : MachineData) (ba : BasisAddrs) (b : BasisW) (v : Vals) (i : Nat) (pl : Placement)
    (d : MachineData) : Prop where
  outer : Outer m0 ba 24 d
  ilt : i < v.cs.size
  hpl : (v.L.placements[v.cs[i].column]?).getD none = some pl
  w56 : FW m0 d 56 (dot b.scales (ws v (xpt m0) i)).c0.toBitVec
  r15 : reg d .r15 = (dot b.scales (ws v (xpt m0) i)).c1.toBitVec
  r13 : reg d .r13 = (dot b.scales (ws v (xpt m0) i)).c2.toBitVec
  rbp : reg d .rbp = sA ba (min ((ws v (xpt m0) i).size + 1) ba.count)
  r12 : reg d .r12 = BitVec.ofNat 64 (904 * (v.cs.size - i))
  r14 : reg d .r14 = off (cA ba i) 16
  rsi : reg d .rsi = off ba.layout 128
  rax : reg d .rax = BitVec.ofNat 64 (3 * v.cs[i].column)
  scale : FE m0 d 176 (sAt b.scales (ws v (xpt m0) i).size)

end

public section

variable {k : Nat} {m0 : MachineData} {ba : BasisAddrs} {b : BasisW} {v : Vals}

theorem In.claimIn [Labels] (h : In m0 ba b v) {i : Nat} (hi : i < v.cs.size) :
    WhirIn m0 (cA ba i) 904 basisWEvalStack := by
  have hle := h.claims.len_le
  unfold claimCap at hle
  exact WhirIn.sub h.claimsIn (by unfold claimsBytes columnClaimBytes columnClaimValueOff pointCap claimCap; omega)

theorem In.claimAt [Labels] (h : In m0 ba b v) {o : Nat} {d : MachineData} (hf : Fb m0 o d) {i : Nat}
    (hi : i < v.cs.size) : ColumnClaimAt d.dmem (cA ba i) v.cs[i] :=
  (h.claimsAt hf).claims i hi

theorem In.placeIn [Labels] (h : In m0 ba b v) {c : Nat} (hc : c < columnCountW) :
    WhirIn m0 (pA ba c) 24 basisWEvalStack :=
  WhirIn.sub h.layoutIn (by unfold layoutBytes placementBytes; omega)

theorem In.placeAt [Labels] (h : In m0 ba b v) {o : Nat} {d : MachineData} (hf : Fb m0 o d) {c : Nat}
    (hc : c < columnCountW) : PlacementWAt d.dmem (pA ba c) (v.L.placements[c]'(by
      rw [(h.layoutAt hf).placements_size]; exact hc)) :=
  (h.layoutAt hf).placements c _

theorem getD_lt {L : LayoutW} {c : Nat} (hc : c < L.placements.size) :
    (L.placements[c]?).getD none = L.placements[c] := by
  rw [Array.getElem?_eq_getElem hc, Option.getD_some]

theorem getD_ge {L : LayoutW} {c : Nat} (hc : L.placements.size ≤ c) :
    (L.placements[c]?).getD none = none := by
  rw [Array.getElem?_eq_none hc]; rfl

theorem col3_eval [Labels] {env : Env} {c : Nat} (hr : env.regs .rax = BitVec.ofNat 64 c) :
    col3.eval env = BitVec.ofNat 64 (3 * c) := by
  simp only [col3, Sym.eval, BinOp.apply, low_W64, ext_W64, hr]
  calc
    BitVec.ofNat 64 c + BitVec.ofNat 64 c * 2#64 = BitVec.ofNat 64 c * (1#64 + 2#64) := by
      rw [BitVec.mul_add, BitVec.mul_one]
    _ = _ := by rw [show 1#64 + 2#64 = 3#64 from rfl, BitVec.mul_comm, BitVec.ofNat_mul]

theorem pA_eval (ba : BasisAddrs) (c : Nat) :
    off ba.layout 128 + BitVec.ofNat 64 (3 * c) * 8#64 = pA ba c := by
  rw [← BitVec.ofNat_mul]
  change off (off ba.layout 128) (3 * c * 8) = _
  rw [off_off, pA]
  congr 1; omega
private theorem place_eval [Labels] {env : Env} {c : Nat} (hs : env.regs .rsi = off ba.layout 128)
    (hr : env.regs .rax = BitVec.ofNat 64 c) : placeSym.eval env = pA ba c := by
  change env.regs .rsi + col3.eval env * 8#64 = _
  rw [hs, col3_eval hr]
  exact pA_eval ba c

/-- Skip a claim with no placement, leaving both moment sums and scale cursor unchanged. -/
theorem Mid.skip {i : Nat} {d : MachineData} (hm : Mid m0 ba b v i i d)
    (hn : (v.L.placements[v.cs[i]'hm.ilt |>.column]?).getD none = none) : Mid m0 ba b v i (i + 1) d := by
  have hw : ws v (xpt m0) (i + 1) = ws v (xpt m0) i := by rw [ws_succ _ _ hm.ilt, hn]
  exact ⟨hm.outer, hw ▸ hm.acc, hm.ilt, hm.r12, hm.r14, hm.rsi, hm.rcx⟩

private theorem Mid.nil [Labels] {i j : Nat} {d d' : MachineData} {rest : List (BitVec 64 × Nat)} {S : SState}
    (h : Mid m0 ba b v i j d) (hf : Fb m0 24 d') (hwf : (envB m0 d rest 0).WF)
    (hm : Match (envB m0 d rest 0) S d') (hmem : S.mem = [])
    (hk : ∀ r ∈ [.r15, .r13, .rbp, .r12, .r14, .rsi, .rcx], reg d' r = reg d r) : Mid m0 ba b v i j d' :=
  ⟨h.outer.nil hf hwf hm hmem, ⟨h.acc.w56.nil hwf hm hmem, (hk .r15 (by simp)).trans h.acc.r15,
    (hk .r13 (by simp)).trans h.acc.r13, (hk .rbp (by simp)).trans h.acc.rbp⟩, h.ilt,
    (hk .r12 (by simp)).trans h.r12, (hk .r14 (by simp)).trans h.r14,
    (hk .rsi (by simp)).trans h.rsi, (hk .rcx (by simp)).trans h.rcx⟩

private theorem col_scale [Host] (hp : Placed code k) (h : In m0 ba b v) {i : Nat} {pl : Placement}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b13Offset)) (ha : Mid m0 ba b v i i st.data)
    (hpl : (v.L.placements[v.cs[i]'ha.ilt |>.column]?).getD none = some pl)
    (hax : reg st.data .rax = BitVec.ofNat 64 (3 * (v.cs[i]'ha.ilt).column))
    {R : MachineState → Prop}
    (cont : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b16Offset) → A16 m0 ba b v i pl st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  let j := (ws v (xpt m0) i).size
  have hf := ha.outer.base.fr
  have wf := h.wf0 hf (ret := 0)
  obtain ⟨m, mem, keep⟩ := ok_b13
  refine at_pc hpc (h.block hf wf (inf hp b13_in_code (by simp [b13])) exit_b13 nofun
    (match_body hf ⟨rfl, trivial⟩) m (h0_of_nil mem) fun st1 hm1 hc1 hf1 ↦ ?_)
  have keep1 := ha.nil hf1 wf hm1 mem (fun r hr ↦ keeps_reg hm1 keep (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    tauto))
  have ax1 := (keeps_reg hm1 keep (by simp)).trans hax
  simp only [PcOk, h.cScale ha.acc.rbp ha.rcx] at hc1
  by_cases hj : ba.count ≤ j
  · have hh : ba.count ≤ (ws v (xpt m0) i).size := hj
    simp only [hh, decide_true, ite_true] at hc1
    have wf1 := h.wf0 hf1 (ret := 0)
    obtain ⟨m1, ws1, miss1, hk1, bp1, w0, w1, w2⟩ := ok_b15
    refine at_pc (hc1.trans (label_of_infix hp b15_in_code rfl))
      (h.block hf1 wf1 (inf hp b15_in_code (by simp [b15])) exit_b15 nofun
      (match_body hf1 ⟨rfl, trivial⟩) m1 (fun w hw ↦ (ws1 w hw).1) fun st2 hm2 hc2 hf2 ↦ ?_)
    have base := keep1.outer.base.block hf2 wf1 hm2 m1 miss1 (by simp) (by simp) (by simp)
    have outer := keep1.outer.block base wf1 hm2 m1 miss1 (by simp) (by simp) (by simp)
    have hz : sAt b.scales j = 0 := sAt_ge (by have := h.pre.2.1.scales_size; omega)
    refine cont st2 (hc2.trans (by rw [Nat.add_assoc, b15_next]))
      ⟨outer, ha.ilt, hpl, keep1.acc.w56.block wf1 hm2 m1 (by native_decide) (by native_decide),
        (keeps_reg hm2 hk1 (by simp)).trans keep1.acc.r15, (keeps_reg hm2 hk1 (by simp)).trans keep1.acc.r13,
        (reg_eval hm2 bp1).trans (keep1.rcx.trans (by rw [Nat.min_eq_right (by omega)])),
        (keeps_reg hm2 hk1 (by simp)).trans keep1.r12, (keeps_reg hm2 hk1 (by simp)).trans keep1.r14,
        (keeps_reg hm2 hk1 (by simp)).trans keep1.rsi, (keeps_reg hm2 hk1 (by simp)).trans ax1, ?_⟩
    rw [show (ws v (xpt m0) i).size = j from rfl, hz]
    exact FE.wrote hm2 (by native_decide) w0 w1 w2 rfl rfl rfl
  · have hh : ¬ ba.count ≤ (ws v (xpt m0) i).size := hj
    simp only [hh, decide_false, Bool.false_eq_true, ite_false] at hc1
    have hlt : j < ba.count := Nat.lt_of_not_ge hj
    have bp : reg st1.data .rbp = sA ba j := keep1.acc.rbp.trans (by rw [Nat.min_eq_left hlt.le])
    have wf1 := h.wf1 (ret := 0) hf1.frame.kept (h.scaleIn hlt)
    have mt : Match (envB m0 st1.data [(sA ba j, 24)] 0) (scaleS .rbp) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf1.frame.rsp_eval, known_ptr rfl bp, trivial⟩ trivial trivial trivial
    obtain ⟨m1, ws1, miss1, hk1, bp1, w0, w1, w2⟩ := ok_b14
    refine at_pc (hc1.trans (by rw [Nat.add_assoc, b13_next]))
      (h.block hf1 wf1 (inf hp b14_in_code (by simp [b14])) exit_b14 nofun mt m1
      (fun w hw ↦ (ws1 w hw).1) fun st2 hm2 hc2 hf2 ↦ ?_)
    obtain ⟨s0, s1, s2⟩ := h.scaleAt hf1 hlt
    have base := keep1.outer.base.block hf2 wf1 hm2 m1 miss1 (by simp) (by simp) (by simp)
    have outer := keep1.outer.block base wf1 hm2 m1 miss1 (by simp) (by simp) (by simp)
    refine cont st2 (hc2.trans (label_of_infix hp b16_in_code rfl))
      ⟨outer, ha.ilt, hpl, keep1.acc.w56.block wf1 hm2 m1 (by native_decide) (by native_decide),
        (keeps_reg hm2 hk1 (by simp)).trans keep1.acc.r15, (keeps_reg hm2 hk1 (by simp)).trans keep1.acc.r13,
        (reg_eval hm2 bp1).trans (show off (sA ba j) 24 = _ from ?_),
        (keeps_reg hm2 hk1 (by simp)).trans keep1.r12, (keeps_reg hm2 hk1 (by simp)).trans keep1.r14,
        (keeps_reg hm2 hk1 (by simp)).trans keep1.rsi, (keeps_reg hm2 hk1 (by simp)).trans ax1,
        FE.wrote hm2 (by native_decide) w0 w1 w2 (load_ofMachine (r := 1) (o := 0) rfl s0)
          (load_ofMachine (r := 1) (o := 8) rfl s1) (load_ofMachine (r := 1) (o := 16) rfl s2)⟩
    change off (sA ba j) 24 = sA ba (min (j + 1) ba.count)
    rw [Nat.min_eq_left (by omega), sA, sA, off_off]
    congr 1

/-- Column claim `i` either supplies the chosen placement, or leaves the prefix unchanged. -/
theorem col_head [Host] (hp : Placed code k) (h : In m0 ba b v) {i : Nat} {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b11Offset)) (ha : Mid m0 ba b v i i st.data)
    {R : MachineState → Prop}
    (hskip : ∀ st' : MachineState, st'.pc = Host.addrOf (k + b10Offset) →
      Mid m0 ba b v i (i + 1) st'.data → Eventually (step1 Host.exe) R st')
    (hcol : ∀ st' : MachineState, ∀ pl, st'.pc = Host.addrOf (k + b16Offset) →
      A16 m0 ba b v i pl st'.data → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hf := ha.outer.base.fr
  have hcl := h.claimAt hf ha.ilt
  let col := v.cs[i]'ha.ilt |>.column
  let env := envB m0 st.data [(cA ba i, 904)] 0
  have wf : env.WF := h.wf1 hf.frame.kept (h.claimIn ha.ilt)
  have mt : Match env colS st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hf.frame.rsp_eval, ha.r14, trivial⟩ trivial trivial trivial
  have l0 : env.load 1 0 8 = col.toUInt64.toBitVec :=
    load_ofMachine (r := 1) (o := 0) rfl (by rw [off_zero]; exact hcl.column)
  obtain ⟨m, mem, keep, r14, rax⟩ := ok_b11
  refine at_pc hpc (h.block hf wf (inf hp b11_in_code (by simp [b11])) exit_b11 nofun mt m
    (h0_of_nil mem) fun st1 hm1 hc1 hf1 ↦ ?_)
  have keep1 := ha.nil hf1 wf hm1 mem (fun r hr ↦ by
    rcases List.mem_cons.mp (by simpa only [List.mem_cons, List.not_mem_nil, or_false,
      or_assoc, or_left_comm, or_comm] using hr : r ∈ [.r14, .r15, .r13, .rbp, .r12, .rsi, .rcx]) with rfl | hr
    · exact (reg_eval hm1 r14).trans ha.r14.symm
    · exact keeps_reg hm1 keep (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        tauto))
  have cb : c11.eval env = !(decide (col < columnCountW)) := by
    have hn : col < 2 ^ 64 := hcl.column_lt
    simp only [c11, SBool.eval, Sym.eval, l0, CmpOp.apply, low_W64, ult_ofNat (by decide : 210 < 2 ^ 64),
      toNat_bv_toUInt64 hn, columnCountW]
    rfl
  simp only [PcOk, show c11.eval (envB m0 st.data [(cA ba i, 904)] 0) = _ from cb] at hc1
  by_cases hc : col < columnCountW
  · simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at hc1
    have hsize := (h.layoutAt hf1).placements_size
    have hc' : col < v.L.placements.size := by rw [hsize]; exact hc
    have hpa := h.placeAt hf1 hc
    let env2 := envB m0 st1.data [(pA ba col, 24)] 0
    have wf2 : env2.WF := h.wf1 hf1.frame.kept (h.placeIn hc)
    have erax : reg st1.data .rax = BitVec.ofNat 64 col := (reg_eval hm1 rax).trans l0
    have mt2 : Match env2 placeS st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hf1.frame.rsp_eval, trivial⟩ trivial trivial
      ⟨(place_eval keep1.rsi erax).trans (eval_ptr (i := 1) rfl).symm, trivial⟩
    obtain ⟨m2, mem2, hk2, rax2⟩ := ok_b12
    refine at_pc (hc1.trans (by rw [Nat.add_assoc, b11_next]))
      (h.block hf1 wf2 (inf hp b12_in_code (by simp [b12])) exit_b12 nofun mt2 m2
        (h0_of_nil mem2) fun st2 hm2 hc2 hf2 ↦ ?_)
    have keep2 := keep1.nil hf2 wf2 hm2 mem2 (fun r hr ↦ keeps_reg hm2 hk2 (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      tauto))
    have eax := (reg_eval hm2 rax2).trans (col3_eval erax)
    cases hpl : v.L.placements[col] with
    | none =>
      rw [hpl] at hpa
      have lt : env2.load 1 0 8 = 0#64 := load_ofMachine (r := 1) (o := 0) rfl (by rw [off_zero]; exact hpa)
      have cc : c12.eval (envB m0 st1.data [(pA ba col, 24)] 0) = true := by
        change CmpOp.apply .eq .W64 (env2.load 1 0 8) 0#64 = true
        rw [lt]; native_decide
      simp only [PcOk, cc, ite_true] at hc2
      exact hskip st2 (hc2.trans (label_of_infix hp b10_in_code rfl)) (keep2.skip (by rw [getD_lt hc', hpl]))
    | some pl =>
      rw [hpl] at hpa
      have lt : env2.load 1 0 8 = 1#64 := load_ofMachine (r := 1) (o := 0) rfl (by rw [off_zero]; exact hpa.1)
      have cc : c12.eval (envB m0 st1.data [(pA ba col, 24)] 0) = false := by
        change CmpOp.apply .eq .W64 (env2.load 1 0 8) 0#64 = false
        rw [lt]; native_decide
      simp only [PcOk, cc, Bool.false_eq_true, ite_false] at hc2
      exact col_scale hp h (hc2.trans (by rw [Nat.add_assoc, b12_next])) keep2
        (by rw [getD_lt hc', hpl]) eax (fun st3 hc3 ha3 ↦ hcol st3 pl hc3 ha3)
  · simp only [hc, decide_false, Bool.not_false, ite_true] at hc1
    exact hskip st1 (hc1.trans (label_of_infix hp b10_in_code rfl))
      (keep1.skip (getD_ge (by rw [h.layout.placements_size]; exact Nat.le_of_not_gt hc)))

end

end NativeRustcVmX64.Whir.BasisWEval

module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names
public import NativeRustcVmArm.Whir.InducedWeight.Inv

/-! One factor of the induced product: three base-field products form the factor, then
one extension-field multiplication appends it to the running product. -/

namespace NativeRustcVmArm.Whir.InducedWeight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.InducedWeight NativeVm.Model NativeRustcVm.Whir
open NativeRustcVm (EWAt ewOf length_ewBytes)
open NativeRustcVm.Transcript (off)

public section


theorem inf [Host] {k : Nat} (hp : Placed code k) {b : List Directive} {j : Nat}
    (hb : b.IsInfixAt code j) (hn : b ≠ []) : b.IsInfixAt Host.prog (k + j) := hb.trans hp.1 hn

theorem inside {m : MachineData} {o n : Nat} (h : o + n ≤ 1296)
    (hS : StackOk m inducedWeightStack) : Readable m (a m o) n :=
  Readable.sub ⟨(frame_ok hS stk.1).1, (frame_ok hS stk.1).2.1⟩ h

theorem extApart {m : MachineData} (hS : StackOk m inducedWeightStack)
    {p : BitVec 64} {N o n : Nat} (h : WhirIn m p N inducedWeightStack) (hn : 0 < n)
    (ho : o + n ≤ 1296) : Apart p N (a m o) n := by
  have ha := apart_frame h.2 stk.1 hS.2.1
  have hb : (fb m).toNat + 1296 ≤ 2 ^ 64 := (frame_ok hS stk.1).2.1
  change Apart p N (fb m) 1296 at ha
  unfold Apart at ha ⊢
  change _ ≤ (fb m + BitVec.ofNat 64 o).toNat ∨ _ ≤ _
  rw [toNat_add_ofNat' (by omega)]
  omega

private theorem factorEnv [Labels] {m st : MachineData} (hp : InducedWeightPre m) {j i : Nat} (h : Inner m st j i) :
    let env := Env.ofMachine st [(a m 1088, 112), (pa m i, 24), (wa m i, 8)]
    env.WF ∧ Match env factorS st := by
  let env := Env.ofMachine st [(a m 1088, 112), (pa m i, 24), (wa m i, 8)]
  have hip : i < m.regs.X6.toNat := by
    have := h.hi; simp only [len, point_size, Nat.lt_min] at this; exact this.1
  have hiw : i < 31 := by
    have := h.hi; simp only [len, what_size, Nat.lt_min] at this; have := h.run.fx.size; omega
  have hn := (frame_ok hp.1 stk.1).2.1
  have hpi : WhirIn m (pa m i) 24 inducedWeightStack := WhirIn.sub hp.2.2.2.2.1 (by omega)
  have hfr := h.run.fr
  have hof : 584 + 8 * i + 8 ≤ 1088 := by omega
  have a0 := hfr.readable (inside (o := 1088) (n := 112) (by native_decide) hp.1)
  have a1 := hfr.readable hpi.1
  have a2 := hfr.readable (inside (o := 584 + 8 * i) (n := 8) (by omega) hp.1)
  refine ⟨Env.wf_of ⟨a0, a1, a2, trivial⟩ ?_, ?_⟩
  · have hpw : Apart (pa m i) 24 (wa m i) 8 := extApart hp.1 hpi (by native_decide) (by omega)
    refine .cons ?_ (List.pairwise_pair.mpr hpw)
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact (extApart hp.1 hpi (n := 112) (by native_decide) (by native_decide)).symm
    obtain rfl := List.mem_singleton.mp hb
    exact (NativeRustcVm.apart_of_le hn (hof.trans (by native_decide)) (show 1088 + 112 ≤ 1296 by native_decide) (Or.inl hof)).symm
  · have hb : a m 1088 = m.regs.SP.toBitVec - 208#64 := by unfold a off; bv_omega
    refine match_ofMachine ⟨rfl, fun _ ↦ ?_, rfl, fun h ↦ absurd h (by native_decide), rfl,
      fun h ↦ absurd h (by native_decide), trivial⟩ ?_ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · rw [hb]
      exact frame_aligned hp.1 (show 208 ≤ inducedWeightStack by native_decide) rfl
    · rw [hfr.sp]
      change fb m = a m 1088 + BitVec.ofInt 64 (-1088)
      unfold a off; bv_omega
    · change st.regs.X24.toBitVec = pa m i + 0#64
      rw [h.pt, BitVec.add_zero]
    · change st.regs.X25.toBitVec = wa m i + 0#64
      rw [h.wt, BitVec.add_zero]

private theorem point_eq {m st : MachineData} (hp : InducedWeightPre m) (hf : Fr m st)
    {i : Nat} (hi : i < (point m).size) : ewOf st.dmem (pa m i) = (point m)[i] := by
  have hin := hp.2.2.2.2.1
  have hi' : i < m.regs.X6.toNat := by simpa using hi
  have hpa : WhirIn m (pa m i) 24 inducedWeightStack := WhirIn.sub hin (by omega)
  rw [NativeRustcVm.ewOf_congr (hf.get?_arg hp.1 hpa (by simp))]
  simp [point, slice, pa, off]

private theorem what_eq {m st : MachineData} {j i : Nat} (h : Running m st j)
    (hi : i < (what m j).size) : NativeRustcVm.WordAt st.dmem (wa m i) (what m j)[i] := by
  have hv := NativeRustcVm.wordsAt_getElem h.values.2.2 (i := i) (by simpa using hi)
  rw [show a m 576 + 8#64 = a m 584 from by unfold a off; rw [addr_add], Array.getElem_toList] at hv
  simpa only [wa, off, addr_add] using hv

private theorem frame_kmul {m st st' : MachineData} (hS : StackOk m inducedWeightStack)
    (hf : Fr m st) (hc : SameOutside st.dmem st'.dmem (InRange (stackBelow st kmulStack) kmulStack))
    (hsv : Saved st st') : Fr m st' ∧ Keep m st st' 0 1296 := by
  refine ⟨hf.call hS stk.2.2.2.2 slots_hi hc hsv, ?_⟩
  intro i _ hi
  apply hc
  have hs := hS.2.1
  have hlt := m.regs.SP.toNat_lt
  unfold stackBelow
  rw [hf.sp]
  exact not_inRange_below (by have := stk.2.2.2.2; omega)

private theorem add_addr (p : BitVec 64) (n i : Nat) :
    off p (n * i) + BitVec.ofNat 64 n = off p (n * (i + 1)) := by
  unfold off; rw [addr_add, Nat.mul_succ]

private theorem dec_count (x : UInt64) {n : Nat} (hn : 0 < n) (h : x.toNat = n) :
    (x - 1).toNat = n - 1 := by
  rw [UInt64.toNat_sub, show UInt64.toNat 1 = 1 from rfl]
  have := x.toNat_lt
  omega

theorem sumReg_congr {st st' : MachineData} (h0 : st.regs.X21 = st'.regs.X21)
    (h1 : st.regs.X19 = st'.regs.X19) (h2 : st.regs.X29 = st'.regs.X29) : sumReg st = sumReg st' := by
  unfold sumReg; rw [h0, h1, h2]

variable [Host] {k : Nat}

/-- The factor loop preserves the query, running sum and next-query power. -/
theorem inner_step (hp : Placed code k)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hpre : InducedWeightPre m) {j i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b10Offset)) (h : Inner m s.data j i) :
    Eventually (step1 Host.exe)
      (fun s' ↦ (s'.pc = Host.addrOf (k + b5Offset) ∧ Acc m s'.data j) ∨
        (s'.pc = Host.addrOf (k + b10Offset) ∧ Inner m s'.data j (i + 1))) s := by
  have hS := hpre.1
  have hkm := stk.2.2.2.2
  have hmu := stk.2.2.2.1
  have hi := h.hi
  have hip : i < (point m).size := lt_of_lt_of_le hi (Nat.min_le_left _ _)
  have hiw : i < (what m j).size := lt_of_lt_of_le hi (Nat.min_le_right _ _)
  let c := (point m)[i]'hip
  let v := (what m j)[i]'hiw
  let f := 1 ^^^ v
  obtain ⟨wf, mt⟩ := factorEnv hpre h
  let env := Env.ofMachine s.data [(a m 1088, 112), (pa m i, 24), (wa m i, 8)]
  have hw : env.load 2 0 8 = v.toBitVec := load_word (by
    change NativeRustcVm.WordAt s.data.dmem (wa m i + 0#64) v
    rw [BitVec.add_zero]; exact what_eq h.run hiw)
  have hc : ewOf s.data.dmem (pa m i) = c := point_eq hpre h.run.fr hip
  have hp0 : env.load 1 0 8 = c.c0.toBitVec := by
    rw [← hc, load8_eq, show env.base 1 = pa m i from rfl, NativeRustcVm.addr_add_zero]
    rfl
  have hp1 : env.load 1 8 8 = c.c1.toBitVec := by
    rw [← hc, load8_eq]; rfl
  have hp2 : env.load 1 16 8 = c.c2.toBitVec := by
    rw [← hc, load8_eq]; rfl
  have he : a m 1088 + BitVec.ofNat 64 24 = a m 1112 := by unfold a off; rw [addr_add]
  obtain ⟨hl0, hl1, hl2⟩ := KeccakGkr.load_ew (env := env) (r := 0) (o := 24) (x := prod m j i)
    (by change EWAt s.data.dmem (a m 1088 + BitVec.ofNat 64 24) _; rw [he]; exact h.product)
  refine exec_at (inf hp b10_in_code (by simp [b10])) run_b10 wf hpc mt fun s1 mt1 pc1 ↦ ?_
  have hb10 := after_eq run_b10 ▸ b10_keeps
  have hf1 := block_fr hS h.run.fr mt mt1 wf rfl hb10.1 (o := 1088) rfl (by native_decide) (by native_decide) hb10.2
  have hk1 := block_keep wf mt1 rfl hS (o := 1088) (lo := 8) (hi := 1088) rfl (by native_decide) (by native_decide)
    (fun w hw' ↦ ⟨(hb10.2 w hw').1, .inl (by omega)⟩)
  have hpow1 : C m s1.data 1088 (tot m j).2 := by
    refine (block_keep wf mt1 rfl hS (o := 1088) (lo := 1088) (hi := 1112)
      rfl (by native_decide) (by native_decide) (by native_decide)).ew (by native_decide) (by native_decide) h.run.power
  have hcopy : C m s1.data 1136 (prod m j i) := by
    have h' := KeccakGkr.Match.ewAt_write mt1 (r := 0) (o := 48) rfl (by native_decide)
      (v0 := .load 0 24 8) (v1 := .load 0 32 8) (v2 := .load 0 40 8) (by native_decide) (by native_decide) (by native_decide)
    sym_simp at h'
    rw [hl0, hl1, hl2] at h'
    have he' : a m 1088 + BitVec.ofNat 64 48 = a m 1136 := by unfold a off; rw [addr_add]
    rw [he'] at h'
    exact h'
  have hv1 : s1.data.regs.X20 = v := UInt64.toBitVec_inj.mp ((mt1.regs .X20 _ rfl).trans hw)
  have h01 : s1.data.regs.X0 = f := UInt64.toBitVec_inj.mp <| by
    refine (mt1.regs .X0 _ rfl).trans ?_; sym_simp; rw [hw, BitVec.xor_comm]; rfl
  have h11 : s1.data.regs.X1 = c.c0 := UInt64.toBitVec_inj.mp ((mt1.regs .X1 _ rfl).trans hp0)
  have h261 : s1.data.regs.X26 = c.c1 := UInt64.toBitVec_inj.mp ((mt1.regs .X26 _ rfl).trans hp1)
  have h271 : s1.data.regs.X27 = c.c2 := UInt64.toBitVec_inj.mp ((mt1.regs .X27 _ rfl).trans hp2)
  have h241 : s1.data.regs.X24.toBitVec = pa m i := (mt1.regs .X24 _ rfl).trans (BitVec.add_zero _)
  have h251 : s1.data.regs.X25.toBitVec = wa m (i + 1) := by
    refine (mt1.regs .X25 _ rfl).trans ?_; sym_simp
    change wa m i + 8#64 = wa m (i + 1)
    unfold wa a off; rw [addr_add]; congr 2
  refine call_then pc1 hkmul (hf1.stackOk hS rfl hkm) fun s2 pc2 ⟨hk0, hh2, hs2⟩ ↦ ?_
  rw [h01, h11] at hk0
  obtain ⟨hf2, k2⟩ := frame_kmul hS hf1 hh2 hs2
  refine exec_at (inf hp b11_in_code (by simp [b11])) run_b11 (Env.wf_nil _) pc2 (match_nil _) fun s3 mat3 pc3 ↦ ?_
  have hb11 := after_eq run_b11 ▸ b11_keeps
  have hf3 := hf2.of_regs (match_nil _) mat3 (Env.wf_nil _) rfl hb11.1 hb11.2
  have hd3 : s3.data.dmem = s2.data.dmem := mat3.dmem_eq (Env.wf_nil _) hb11.2
  have hv2 : s2.data.regs.X20 = v := (hs2.1 .X20 rfl).trans hv1
  have hv3 : s3.data.regs.X20 = v := (UInt64.toBitVec_inj.mp (mat3.regs .X20 _ rfl)).trans hv2
  have h03 : s3.data.regs.X0 = f := UInt64.toBitVec_inj.mp <| by
    refine (mat3.regs .X0 _ rfl).trans ?_; sym_simp
    change s2.data.regs.X20.toBitVec ^^^ 1#64 = f.toBitVec
    rw [hv2, BitVec.xor_comm]; rfl
  have h13 : s3.data.regs.X1 = c.c1 := (UInt64.toBitVec_inj.mp (mat3.regs .X1 _ rfl)).trans ((hs2.1 .X26 rfl).trans h261)
  have h283 : s3.data.regs.X28 = kmul f c.c0 := (UInt64.toBitVec_inj.mp (mat3.regs .X28 _ rfl)).trans hk0
  refine call_then pc3 hkmul (hf3.stackOk hS rfl hkm) fun s4 pc4 ⟨hk1', hh4, hs4⟩ ↦ ?_
  rw [h03, h13] at hk1'
  obtain ⟨hf4, k4⟩ := frame_kmul hS hf3 hh4 hs4
  refine exec_at (inf hp b12_in_code (by simp [b12])) run_b12 (Env.wf_nil _) pc4 (match_nil _) fun s5 mat5 pc5 ↦ ?_
  have hb12 := after_eq run_b12 ▸ b12_keeps
  have hf5 := hf4.of_regs (match_nil _) mat5 (Env.wf_nil _) rfl hb12.1 hb12.2
  have hd5 : s5.data.dmem = s4.data.dmem := mat5.dmem_eq (Env.wf_nil _) hb12.2
  have h05 : s5.data.regs.X0 = f := UInt64.toBitVec_inj.mp <| by
    refine (mat5.regs .X0 _ rfl).trans ?_; sym_simp
    change s4.data.regs.X20.toBitVec ^^^ 1#64 = f.toBitVec
    rw [show s4.data.regs.X20 = v from (hs4.1 .X20 rfl).trans hv3, BitVec.xor_comm]; rfl
  have h15 : s5.data.regs.X1 = c.c2 := (UInt64.toBitVec_inj.mp (mat5.regs .X1 _ rfl)).trans
    ((hs4.1 .X27 rfl).trans ((UInt64.toBitVec_inj.mp (mat3.regs .X27 _ rfl)).trans ((hs2.1 .X27 rfl).trans h271)))
  have h265 : s5.data.regs.X26 = kmul f c.c1 := (UInt64.toBitVec_inj.mp (mat5.regs .X26 _ rfl)).trans hk1'
  have h285 : s5.data.regs.X28 = kmul f c.c0 := (UInt64.toBitVec_inj.mp (mat5.regs .X28 _ rfl)).trans ((hs4.1 .X28 rfl).trans h283)
  refine call_then pc5 hkmul (hf5.stackOk hS rfl hkm) fun s6 pc6 ⟨hk2', hh6, hs6⟩ ↦ ?_
  rw [h05, h15] at hk2'
  obtain ⟨hf6, k6⟩ := frame_kmul hS hf5 hh6 hs6
  have k16 : Keep m s1.data s6.data 0 1296 := by
    intro z hlo hhi
    rw [k6 z hlo hhi, hd5, k4 z hlo hhi, hd3, k2 z hlo hhi]
  have regs16 (r : XReg) (hr : calleeSaved r = true) (h0 : regsS.reg r = some (.reg r)) (h11r) (h12r) :
      s6.data.regs.getXReg r = s1.data.regs.getXReg r :=
    (hs6.1 r hr).trans ((Match.reg_eq (match_nil _) mat5 h0 h12r).trans
      ((hs4.1 r hr).trans ((Match.reg_eq (match_nil _) mat3 h0 h11r).trans (hs2.1 r hr))))
  obtain ⟨wf6, mt6⟩ := frame_env hS hf6
  refine exec_at (inf hp b13_in_code (by simp [b13])) run_b13 wf6 pc6 mt6 fun s7 mt7 pc7 ↦ ?_
  have hb13 := after_eq run_b13 ▸ b13_keeps
  have hz : (Env.ofMachine s6.data [(fb m, 1296)]).regions[0]? = some (a m 0, 1296) := by
    change some (fb m, 1296) = some (fb m + 0#64, 1296); rw [BitVec.add_zero]
  have hf7 := block_fr hS hf6 mt6 mt7 wf6 rfl hb13.1 (o := 0) hz (by native_decide) (by native_decide)
    (fun w hw' ↦ ⟨(hb13.2 w hw').1, (hb13.2 w hw').2.2⟩)
  have k67 := block_keep wf6 mt7 rfl hS (o := 0) (lo := 0) (hi := 1176) hz (by native_decide) (by native_decide)
    (fun w hw' ↦ ⟨(hb13.2 w hw').1, .inl (by have := (hb13.2 w hw').2.1; omega)⟩)
  have hfct : C m s7.data 1176 (indFactor c v) := by
    have h' := KeccakGkr.Match.ewAt_write mt7 (r := 0) (o := 1176) rfl (by native_decide)
      (v0 := .bin .eor .W64 (.reg .X28) (.lit 1)) (v1 := .reg .X26) (v2 := .reg .X0)
      (by native_decide) (by native_decide) (by native_decide)
    sym_simp at h'
    change EWAt s7.data.dmem (a m 1176)
      ⟨UInt64.ofBitVec (s6.data.regs.X28.toBitVec ^^^ 1#64), s6.data.regs.X26, s6.data.regs.X0⟩ at h'
    rw [show s6.data.regs.X28 = kmul f c.c0 from (hs6.1 .X28 rfl).trans h285,
      show s6.data.regs.X26 = kmul f c.c1 from (hs6.1 .X26 rfl).trans h265, hk2',
      ← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at h'
    rw [indFactor_eq]; exact h'
  have h07 : s7.data.regs.X0.toBitVec = a m 1112 := by
    refine (mt7.regs .X0 _ rfl).trans ?_; sym_simp; rfl
  have h17 : s7.data.regs.X1.toBitVec = a m 1136 := by
    refine (mt7.regs .X1 _ rfl).trans ?_; sym_simp; rfl
  have h27 : s7.data.regs.X2.toBitVec = a m 1176 := by
    refine (mt7.regs .X2 _ rfl).trans ?_; sym_simp; rfl
  have hp7 : EWMulPre s7.data := by
    refine ⟨hf7.stackOk hS rfl hmu, ?_⟩
    rw [h07, h17, h27]
    have p0 := frameIn hS hf7 (o := 1112) (n := 24) (by native_decide) hmu
    have p1 := frameIn hS hf7 (o := 1136) (n := 24) (by native_decide) hmu
    have p2 := frameIn hS hf7 (o := 1176) (n := 24) (by native_decide) hmu
    exact ⟨p0.1, p0.2, p1.1, p1.2, p2.1, p2.2⟩
  refine call_then pc7 hmul hp7 fun s8 pc8 ⟨hv8, hc8, hs8⟩ ↦ ?_
  have hv8 := hv8 (prod m j i) (indFactor c v)
    (by rw [h17]; exact k67.ew (by native_decide) (by native_decide) (k16.ew (by native_decide) (by native_decide) hcopy))
    (by rw [h27]; exact hfct)
  rw [h07] at hv8 hc8
  have hp8 : C m s8.data 1112 (prod m j (i + 1)) := by
    unfold prod; rw [indProd_succ _ _ _ hip hiw]; exact hv8
  have hc8 := changes_out hc8
  have hf8 := call_out hS hf7 hmu (o := 1112) (n := 24) (by native_decide) hc8 hs8
  have k78 := call_keep hS hf7 hmu (o := 1112) (n := 24) (by native_decide) (lo := 8) (hi := 1112)
    (by native_decide) (by native_decide) hc8
  have hnew : Keep m s.data s8.data 8 1088 := by
    intro z hlo hhi
    rw [k78 z hlo (by omega), k67 z (by omega) (by omega), k16 z (by omega) (by omega), hk1 z hlo hhi]
  have regs18 (r : XReg) (hr : calleeSaved r = true) (h0 : regsS.reg r = some (.reg r))
      (h11r : (after b11 regsS).reg r = some (.reg r)) (h12r : (after b12 regsS).reg r = some (.reg r))
      (h13r : (after b13 frS).reg r = some (.reg r)) :
      s8.data.regs.getXReg r = s1.data.regs.getXReg r :=
    (hs8.1 r hr).trans ((Match.reg_eq mt6 mt7 (show frS.reg r = some (.reg r) from h0)
      (after_eq run_b13 ▸ h13r)).trans (regs16 r hr h0 (after_eq run_b11 ▸ h11r) (after_eq run_b12 ▸ h12r)))
  have hrun : Running m s8.data j :=
    ⟨hf8, h.run.fx.keep (fun z hz h'z ↦ hnew z hz (by omega)), h.run.hj,
      (congrArg UInt64.toBitVec (regs18 .X23 rfl rfl rfl rfl rfl)).trans ((mt1.regs .X23 _ rfl).trans h.run.qp),
      by
        rw [← h.run.sum]
        exact sumReg_congr
          ((regs18 .X21 rfl rfl rfl rfl rfl).trans (UInt64.toBitVec_inj.mp (mt1.regs .X21 _ rfl)))
          ((regs18 .X19 rfl rfl rfl rfl rfl).trans (UInt64.toBitVec_inj.mp (mt1.regs .X19 _ rfl)))
          ((regs18 .X29 rfl rfl rfl rfl rfl).trans (UInt64.toBitVec_inj.mp (mt1.regs .X29 _ rfl))),
      k78.ew (by native_decide) (by native_decide) (k67.ew (by native_decide) (by native_decide) (k16.ew (by native_decide) (by native_decide) hpow1)),
      hnew.what (by native_decide) (by native_decide) h.run.values⟩
  have n8 : s8.data.regs.X22.toNat = len m j - i := by
    rw [show s8.data.regs.X22 = s.data.regs.X22 from (regs18 .X22 rfl rfl rfl rfl rfl).trans (UInt64.toBitVec_inj.mp (mt1.regs .X22 _ rfl))]
    exact h.left
  have p8 : s8.data.regs.X24.toBitVec = pa m i := (congrArg UInt64.toBitVec (regs18 .X24 rfl rfl rfl rfl rfl)).trans h241
  have w8 : s8.data.regs.X25.toBitVec = wa m (i + 1) := (congrArg UInt64.toBitVec (regs18 .X25 rfl rfl rfl rfl rfl)).trans h251
  refine exec_at (inf hp b14_in_code (by simp [b14])) run_b14 (Env.wf_nil _) pc8 (match_nil _) fun s9 mat9 pc9 ↦ ?_
  have hb14 := after_eq run_b14 ▸ b14_keeps
  have hf9 := hf8.of_regs (match_nil _) mat9 (Env.wf_nil _) rfl hb14.1 hb14.2
  have hd9 : s9.data.dmem = s8.data.dmem := mat9.dmem_eq (Env.wf_nil _) hb14.2
  have hrun9 : Running m s9.data j :=
    ⟨hf9, hrun.fx.keep (dmem_keep hd9), hrun.hj, (mat9.regs .X23 _ rfl).trans hrun.qp,
      by
        rw [← hrun.sum]
        exact sumReg_congr (UInt64.toBitVec_inj.mp (mat9.regs .X21 _ rfl))
          (UInt64.toBitVec_inj.mp (mat9.regs .X19 _ rfl)) (UInt64.toBitVec_inj.mp (mat9.regs .X29 _ rfl)),
      (dmem_keep hd9).ew (lo := 1088) (hi := 1112) (by native_decide) (by native_decide) hrun.power,
      by rw [hd9]; exact hrun.values⟩
  have hleft := dec_count s8.data.regs.X22 (by omega) n8
  have h22 : s9.data.regs.X22 = s8.data.regs.X22 - 1 := UInt64.toBitVec_inj.mp <| by
    refine (mat9.regs .X22 _ rfl).trans ?_; sym_simp; rfl
  have hb : (s8.data.regs.X22.toBitVec == 1#64) = decide (i + 1 = len m j) := by
    simp only [beq_eq_decide]
    congr 1
    rw [← UInt64.toBitVec_one, UInt64.toBitVec_inj, ← UInt64.toNat_inj, n8]
    apply propext
    change (len m j - i = 1) ↔ _
    omega
  simp only [PcOk] at pc9
  sym_simp at pc9
  change s9.pc = (if !(s8.data.regs.X22.toBitVec == 1#64) = true then _ else _) at pc9
  rw [hb] at pc9
  by_cases he : i + 1 = len m j
  · have pc15 : s9.pc = Host.addrOf (k + b15Offset) := by
      simpa only [he, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc, b14_next] using pc9
    refine exec_at (inf hp b15_in_code (by simp [b15])) run_b15 (Env.wf_nil _) pc15 (match_nil _) fun s10 mat10 pc10 ↦ ?_
    have hb15 := after_eq run_b15 ▸ b15_keeps
    have hf10 := hf9.of_regs (match_nil _) mat10 (Env.wf_nil _) rfl hb15.1 hb15.2
    have hd10 : s10.data.dmem = s9.data.dmem := mat10.dmem_eq (Env.wf_nil _) hb15.2
    have hrun10 : Running m s10.data j :=
      ⟨hf10, hrun9.fx.keep (dmem_keep hd10), hrun9.hj, (mat10.regs .X23 _ rfl).trans hrun9.qp,
        by
          rw [← hrun9.sum]
          exact sumReg_congr (UInt64.toBitVec_inj.mp (mat10.regs .X21 _ rfl))
            (UInt64.toBitVec_inj.mp (mat10.regs .X19 _ rfl)) (UInt64.toBitVec_inj.mp (mat10.regs .X29 _ rfl)),
        (dmem_keep hd10).ew (lo := 1088) (hi := 1112) (by native_decide) (by native_decide) hrun9.power,
        by rw [hd10]; exact hrun9.values⟩
    have hprod := (dmem_keep hd10).ew (lo := 1112) (hi := 1136) (by native_decide) (by native_decide)
      ((dmem_keep hd9).ew (lo := 1112) (hi := 1136) (by native_decide) (by native_decide) hp8)
    exact Eventually.done _ (.inl ⟨pc10.trans (hp.label label_3_at), hrun10, by rw [← he]; exact hprod⟩)
  · have pc10 : s9.pc = Host.addrOf (k + b10Offset) := by
      simpa only [he, decide_false, show (!decide (false = true)) = true from rfl, ↓reduceIte,
        hp.label (j := b10Offset) label_6_at] using pc9
    refine Eventually.done _ (.inr ⟨pc10, hrun9, by omega, ?_, ?_, ?_, ?_⟩)
    · refine (mat9.regs .X24 _ rfl).trans ?_
      sym_simp
      change s8.data.regs.X24.toBitVec + 24#64 = pa m (i + 1)
      rw [p8]
      exact add_addr _ 24 i
    · exact (mat9.regs .X25 _ rfl).trans w8
    · rw [h22, hleft]; omega
    · exact (dmem_keep hd9).ew (lo := 1112) (hi := 1136) (by native_decide) (by native_decide) hp8

/-- Complete the product for one query. -/
theorem inner_run (hp : Placed code k)
    (hkmul : Spec (label NativeRustcVmArm.Vm.Kmul.entryLabel) KmulPre KmulPost)
    (hmul : Spec (label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {m : MachineData} (hpre : InducedWeightPre m) {j i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b10Offset)) (h : Inner m s.data j i) :
    Eventually (step1 Host.exe) (fun s' ↦ s'.pc = Host.addrOf (k + b5Offset) ∧ Acc m s'.data j) s := by
  obtain ⟨d, hd⟩ : ∃ d, d = len m j - i := ⟨_, rfl⟩
  induction d generalizing i s with
  | zero => have := h.hi; omega
  | succ d ih =>
    refine (inner_step hp hkmul hmul hpre hpc h).bind fun s' hs ↦ ?_
    rcases hs with hs | ⟨hpc', h'⟩
    · exact Eventually.done _ hs
    · exact ih hpc' h' (by have := h.hi; omega)

end
end NativeRustcVmArm.Whir.InducedWeight

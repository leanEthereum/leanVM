module

public import NativeRustcVmArm.Arrays.PaddingWeight.Exec
public import NativeRustcVm.Arrays.Folds
public meta import NativeRustcVmArm.Arrays.PaddingWeight.Exec

/-! `padding_weight` on AArch64: a running word in the frame and two indirect products per
coordinate. The last product writes the result in the caller's slot before the frame is released. -/

namespace NativeRustcVmArm.Arrays.PaddingWeight

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.PaddingWeight NativeVm.Model
open NativeRustcVm (EWAt ewOf ewsOf)
open ArrayFrame
open NativeRustcVmArm.Field (dataEnv dataEnv_wf match_data frameApart Readable.keep)

set_option linter.concreteInstances false

private abbrev out (m : MachineData) := m.regs.X0.toBitVec
private abbrev src (m : MachineData) := m.regs.X1.toBitVec
private abbrev len (m : MachineData) := m.regs.X2.toNat
private abbrev nn (m : MachineData) := m.regs.X3.toNat
private abbrev sc (m : MachineData) (o : Nat) := atOff (fb m 192) o
private abbrev pts (m : MachineData) := ewsOf m.dmem (src m) (len m)
private def bit (m : MachineData) (i : Nat) : EW := 1 + EW.ofNat ((nn m >>> i) % 2)
private def g (m : MachineData) (pad : EW) (p : EW × Nat) : EW :=
  bit m p.2 * p.1 + (bit m p.2 + p.1) * pad
private def pad (m : MachineData) (i : Nat) : EW := (((pts m).zipIdx).take i).foldl (g m) 1
private abbrev coord (m : MachineData) (i : Nat) (hi : i < len m) : EW := (pts m)[i]'(by simpa using hi)

private theorem pad_succ (m : MachineData) {i : Nat} (hi : i < len m) :
    pad m (i + 1) = g m (pad m i) (coord m i hi, i) := by
  unfold pad
  rw [NativeRustcVm.foldl_take_succ _ _ _ (by simpa using hi), List.getElem_zipIdx, Nat.zero_add]

private theorem model (m : MachineData) :
    paddingWeight (slice m m.regs.X1 m.regs.X2) (nn m) = bit m (len m) * pad m (len m) := by
  unfold slice pad paddingWeight
  rw [← Array.foldl_toList, Array.toList_zipIdx, List.take_of_length_le (by simp)]
  simp only [List.size_toArray, NativeRustcVm.length_ewsOf]
  rfl

private abbrev Fr (m0 m : MachineData) :=
  Frame m0 192 paddingWeightStack slots (fun _ ↦ False) m
private abbrev MulSpec [Host] :=
  Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

private theorem frame_le : 192 ≤ paddingWeightStack := by native_decide
private theorem call_le : 192 + ewMulStack ≤ paddingWeightStack := by native_decide

private theorem window [Labels] {m0 m m' : MachineData} {rs : List (BitVec 64 × Nat)} {A B : SState}
    {o n : Nat} (h : Fr m0 m) (hS : StackOk m0 paddingWeightStack)
    (ha : Match (Env.ofMachine m rs) A m) (hb : Match (Env.ofMachine m rs) B m')
    (hwf : (Env.ofMachine m rs).WF) (hbase : rs[0]? = some (fb m0 192, 192)) (ho : o + n ≤ 96)
    (hw : ∀ w ∈ B.mem, w.r = 0 ∧ o ≤ w.off ∧ w.off + w.n ≤ o + n)
    (hk : keepsAll A { B with mem := [] } (calleeRegs.filter fun r ↦ !inSlots slots r) = true) :
    Fr m0 m' ∧ SameOutside m.dmem m'.dmem (InRange (sc m0 o) n) := by
  have hsize : o + n ≤ 192 := by omega
  have hs := window_same hb hwf hbase hsize hw
  exact ⟨h.window hS frame_le ha hb hwf hsize hs hk (fun q hq ↦
    ⟨ho.trans (slots_bounds q hq).1, (slots_bounds q hq).2⟩), hs⟩

private theorem keep_window {m0 : MachineData} {d d' : DataMem} {v : EW} {a o n : Nat}
    (hS : StackOk m0 paddingWeightStack) (ha : a + 24 ≤ 192) (ho : o + n ≤ 192)
    (hd : a + 24 ≤ o ∨ o + n ≤ a) (hv : EWAt d (sc m0 a) v)
    (hs : SameOutside d d' (InRange (sc m0 o) n)) : EWAt d' (sc m0 a) v := by
  refine bytesAt_congr hv fun i hi ↦ hs _ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [NativeRustcVm.addr_add]
  exact frame_disjoint hS frame_le ho (by omega) (by omega)

private theorem keep_call {m0 m m' : MachineData} {v : EW} {a o : Nat}
    (h : Fr m0 m) (hS : StackOk m0 paddingWeightStack) (ha : a + 24 ≤ 192) (ho : o + 24 ≤ 192)
    (hd : a + 24 ≤ o ∨ o + 24 ≤ a) (hv : EWAt m.dmem (sc m0 a) v)
    (hs : Changes m m' ewMulStack (sc m0 o) 24) : EWAt m'.dmem (sc m0 a) v := by
  refine bytesAt_congr hv fun i hi ↦ hs _ ?_
  rw [NativeRustcVm.length_ewBytes] at hi
  rw [NativeRustcVm.addr_add]
  intro hp
  rcases hp with hp | hp
  · exact frame_disjoint hS frame_le ho (by omega) (by omega) hp
  · unfold stackBelow at hp
    rw [h.sp] at hp
    exact not_inRange_below (by unfold ewMulStack; omega) hp

private theorem bit_word (m : MachineData) (i : Nat) :
    bit m i = ⟨UInt64.ofBitVec (BitVec.ofNat 64 (1 - (nn m >>> i) % 2)), 0, 0⟩ :=
  (one_add_bit _ (Nat.mod_lt _ (by native_decide))).symm

private theorem slice_word {m0 m : MachineData} (hpre : PaddingWeightPre m0) (h : Fr m0 m)
    {i : Nat} (hi : i < len m0) :
    Readable m (atOff (src m0) (24 * i)) 24 ∧
      OffStack m0 (atOff (src m0) (24 * i)) 24 paddingWeightStack ∧
      EWAt m.dmem (atOff (src m0) (24 * i)) (coord m0 i hi) := by
  obtain ⟨hs, -, ⟨hp, hpst⟩, ho, -⟩ := hpre
  have hr := elem_mapped hp h.kept hi
  have hpn : (src m0).toNat + 24 * len m0 ≤ 2 ^ 64 := hp.2
  have he := toNat_add_ofNat' (a := src m0) (i := 24*i) (by omega)
  refine ⟨hr, ?_, ?_⟩
  · change Apart (atOff (src m0) (24 * i)) 24 (stackBelow m0 paddingWeightStack) paddingWeightStack
    change Apart (src m0) (24 * len m0) (stackBelow m0 paddingWeightStack) paddingWeightStack at hpst
    unfold Apart at *
    rw [he]
    omega
  · have heq : ewOf m.dmem (atOff (src m0) (24 * i)) = coord m0 i hi := by
      change ewOf m.dmem _ = (ewsOf m0.dmem (src m0) (len m0))[i]'(by simpa using hi)
      rw [NativeRustcVm.getElem_ewsOf]
      apply NativeRustcVm.ewOf_congr
      intro j hj
      rw [NativeRustcVm.addr_add]
      refine h.same _ (fun hq ↦ Field.data_offStack hs hp.2 hpst ?_ (hq.resolve_left id))
      exact inRange_add hp.2 (show 24 * i + j < 24 * len m0 by omega)
    rw [← heq]
    exact NativeRustcVm.ewAt_of_mapped hr.1

private structure Fixed (m0 m : MachineData) : Prop where
  x19 : m.regs.X19.toBitVec = out m0
  x20 : m.regs.X20.toNat = nn m0
  x21 : m.regs.X21.toNat = len m0


private abbrev nbitS (r : XReg) : Sym :=
  .bin .and .W64 (.bin .orn .W32 (.lit 0) (.un .trunc .W32 (.bin .lsrv .W64 (.reg .X20) (.reg r)))) (.lit 1)

private theorem nbitS_eval [Labels] {m0 m : MachineData} {r : XReg} {rs : List (BitVec 64 × Nat)} {i : Nat}
    (hn : m.regs.X20.toNat = nn m0) (hi : (m.regs.getXReg r).toNat = i) (h64 : i < 64) :
    (nbitS r).eval (Env.ofMachine m rs) = BitVec.ofNat 64 (1 - (nn m0 >>> i) % 2) := by
  have hr : (m.regs.getXReg r).toBitVec.toNat < 64 := by simpa only [UInt64.toNat_toBitVec, hi] using h64
  change (m.regs.getXReg .X20).toNat = nn m0 at hn
  simp only [Sym.eval, Env.ofMachine_regs, nbit_eval _ _ hr, UInt64.toNat_toBitVec, hi, hn]
private theorem Fixed.keep {m0 m m' : MachineData} (h : Fixed m0 m)
    (hr : ∀ r ∈ [XReg.X19, .X20, .X21], m'.regs.getXReg r = m.regs.getXReg r) : Fixed m0 m' :=
  ⟨(congrArg UInt64.toBitVec (hr .X19 (by simp))).trans h.x19,
    (congrArg UInt64.toNat (hr .X20 (by simp))).trans h.x20,
    (congrArg UInt64.toNat (hr .X21 (by simp))).trans h.x21⟩

private structure Inv (m0 : MachineData) (i : Nat) (m : MachineData) : Prop where
  frame : Fr m0 m
  fixed : Fixed m0 m
  lt : i < len m0
  x22 : m.regs.X22.toBitVec = atOff (src m0) (24 * i)
  x23 : m.regs.X23.toBitVec = atOff (src m0) (24 * len m0)
  x24 : m.regs.X24.toNat = i
  acc : EWAt m.dmem (sc m0 0) (pad m0 i)

variable [Host] {k : Nat}

private theorem placed (hp : Placed code k) {b : List Directive} {i : Nat}
    (hb : b.IsInfixAt code i) (hne : b ≠ []) : b.IsInfixAt Host.prog (k + i) := hb.trans hp.1 hne

private abbrev Post (m0 : MachineData) (s : MachineState) :=
  s.pc = retOf m0 ∧ PaddingWeightPost m0 s.data

private theorem finish (hp : Placed code k) (hmul : MulSpec) {m0 : MachineData}
    (hpre : PaddingWeightPre m0) {s : MachineState} (hpc : s.pc = Host.addrOf (k + b5Offset))
    (h : Fr m0 s.data) (hf : Fixed m0 s.data) (hv : EWAt s.data.dmem (sc m0 0) (pad m0 (len m0))) :
    Eventually (step1 Host.exe) (Post m0) s := by
  obtain ⟨hS, h64, -, ho, hos⟩ := hpre
  obtain ⟨hwf, hm⟩ := h.body.exit_match hS frame_le rfl
  refine exec_at (placed hp b5_in_code (by native_decide)) run_b5 hwf hpc hm fun s5 hm5 pc5 ↦ ?_
  have ⟨h5, hs5⟩ := window h hS hm hm5 hwf rfl (o := 72) (n := 24) (by native_decide) (by native_decide) (by native_decide)
  have ha0 : s5.data.regs.X0.toBitVec = out m0 := (hm5.regs .X0 _ rfl).trans hf.x19
  have ha1 : s5.data.regs.X1.toBitVec = sc m0 72 := hm5.regs .X1 _ rfl
  have ha2 : s5.data.regs.X2.toBitVec = sc m0 0 := hm5.regs .X2 _ rfl
  have hb : EWAt s5.data.dmem (sc m0 72) (bit m0 (len m0)) := by
    have hw := ewWrite (r := 0) (o := 72) (v0 := nbitS .X21) (v1 := .lit 0) (v2 := .lit 0)
      hm5 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    rw [bit_word]
    rw [nbitS_eval (r := .X21) hf.x20 hf.x21 h64] at hw
    exact hw
  have hp5 := h5.body.stackOk hS rfl call_le
  have hc : EWMulPre s5.data := by
    rw [EWMulPre, ha0, ha1, ha2]
    have h1 := scratch (o := 72) h5 hS call_le (by native_decide) hp5
    have h2 := scratch (o := 0) h5 hS call_le (by native_decide) hp5
    exact ⟨hp5, Readable.keep ho h5.kept, external h5 hS call_le hp5 hos, h1.1, h1.2, h2.1, h2.2⟩
  simp only [b5_length, b5Length] at pc5
  refine call_then pc5 hmul hc fun s6 pc6 q ↦ ?_
  have hres := q.1 (bit m0 (len m0)) (pad m0 (len m0)) (ha1 ▸ hb) (ha2 ▸
    keep_window hS (by native_decide) (by native_decide) (Or.inl (by native_decide)) hv hs5)
  rw [ha0, ← model] at hres
  have hd := q.2.1
  rw [Changes, ha0] at hd
  have h5' : Frame m0 192 paddingWeightStack slots (InRange (out m0) 24) s5.data :=
    ⟨h5.sp, h5.frame, h5.regs, fun p hp ↦ h5.same p (fun hq ↦ hp (Or.inr (hq.resolve_left id))), h5.kept⟩
  have h6 := h5'.afterCall hS call_le hd q.2.2 (fun p hq ↦ (slots_bounds p hq).2)
    (fun _ hp ↦ Or.inl hp) (fun o r hr i hi hq ↦ Field.data_offStack hS ho.2 hos hq
      (frame_range hS frame_le (o := 0) (n := 192) (by native_decide) (by
        have hmem := (slots_bounds (o, r) hr).2
        simpa only [atOff, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
          inRange_add (a := fb m0 192) (frame_ok hS frame_le).2.1 (show o + i < 192 by omega))))
  obtain ⟨hwf6, hm6⟩ := h6.body.exit_match hS frame_le rfl
  refine exec_at (placed hp b6_in_code (by native_decide)) run_b6 hwf6 pc6 hm6 fun s7 hm7 pc7 ↦ .done _ ?_
  obtain ⟨hsv, hret, hdm⟩ := h6.body.saved hm7 hwf6
    (List.mem_map.mpr ⟨(96, .X30), by simp [slots], rfl⟩) (by native_decide) rfl
  refine ⟨?_, ?_, ?_, hsv⟩
  · simpa only [PcOk, retOf, hret] using pc7
  · rw [hdm]; exact hres
  · intro p hp'; rw [hdm]; exact h6.same p hp'

private theorem mul_scratch (hmul : MulSpec) {env : Env} {next : Int64} {m0 : MachineData}
    {s : MachineState} {o a b : Nat} (hpc : PcOk env (.call NativeRustcVmArm.Vm.EWMul.entryLabel) next s)
    (h : Fr m0 s.data) (hS : StackOk m0 paddingWeightStack)
    (ho : o + 24 ≤ 96) (ha : a + 24 ≤ 192) (hb : b + 24 ≤ 192)
    (h0 : s.data.regs.X0.toBitVec = sc m0 o) (h1 : s.data.regs.X1.toBitVec = sc m0 a)
    (h2 : s.data.regs.X2.toBitVec = sc m0 b)
    {x y : EW} (hx : EWAt s.data.dmem (sc m0 a) x) (hy : EWAt s.data.dmem (sc m0 b) y)
    {Q : MachineState → Prop}
    (cont : ∀ s', s'.pc = next → Fr m0 s'.data → EWAt s'.data.dmem (sc m0 o) (x * y) →
      Saved s.data s'.data → Changes s.data s'.data ewMulStack (sc m0 o) 24 →
      Eventually (step1 Host.exe) Q s') : Eventually (step1 Host.exe) Q s := by
  have hs := h.body.stackOk hS rfl call_le
  have ho' : o + 24 ≤ 192 := by omega
  have hr0 := scratch h hS call_le ho' hs
  have hr1 := scratch h hS call_le ha hs
  have hr2 := scratch h hS call_le hb hs
  have hpre : EWMulPre s.data := by
    rw [EWMulPre, h0, h1, h2]
    exact ⟨hs, hr0.1, hr0.2, hr1.1, hr1.2, hr2.1, hr2.2⟩
  refine call_then hpc hmul hpre fun s' pc q ↦ ?_
  have hd := q.2.1
  rw [Changes, h0] at hd
  have hq := q.1 x y (h1 ▸ hx) (h2 ▸ hy)
  rw [h0] at hq
  exact cont s' pc (h.callScratch hS call_le ho' hd q.2.2
    (fun p hp ↦ ⟨ho.trans (slots_bounds p hp).1, (slots_bounds p hp).2⟩)) hq q.2.2 hd

omit [Host] in
private theorem end_eq (a : BitVec 64) {i n : Nat} (hi : i + 1 ≤ n) (hn : n < 64) :
    atOff a (24 * (i+1)) = atOff a (24*n) ↔ i+1 = n := by
  constructor
  · intro he
    change a + BitVec.ofNat 64 (24*(i+1)) = a + BitVec.ofNat 64 (24*n) at he
    have he' := congrArg (fun x : BitVec 64 ↦ x - a) he
    change a + BitVec.ofNat 64 (24*(i+1)) - a = a + BitVec.ofNat 64 (24*n) - a at he'
    rw [BitVec.add_comm a, BitVec.add_comm a, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at he'
    have ht := congrArg BitVec.toNat he'
    have h₁ : 24 * (i+1) < 2 ^ 64 := by omega
    have h₂ : 24 * n < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h₁, Nat.mod_eq_of_lt h₂] at ht
    omega
  · intro he; rw [he]

private theorem step (hp : Placed code k) (hmul : MulSpec) {m0 : MachineData}
    (hpre : PaddingWeightPre m0) {i : Nat} {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + b2Offset)) (h : Inv m0 i s.data) :
    Eventually (step1 Host.exe) (fun s' ↦ Post m0 s' ∨
      (s'.pc = Host.addrOf (k + b2Offset) ∧ Inv m0 (i + 1) s'.data)) s := by
  obtain ⟨hS, h64, hs, -, -⟩ := id hpre
  have hi := h.lt
  have hlen : len m0 < 64 := h64
  obtain ⟨hr, hOff, hv⟩ := slice_word hpre h.frame hi
  let geo : Field.Geo m0 192 paddingWeightStack := ⟨hS, rfl, frame_le⟩
  have wf := dataEnv_wf geo h.frame.kept hr (frameApart geo hOff)
  have hm := match_data (n := 24) (r := .X22) (o := 0) geo (by simpa using h.frame.sp) h.x22
  refine exec_at (placed hp b2_in_code (by native_decide)) run_b2 wf hpc hm fun s2 hm2 pc2 ↦ ?_
  have ⟨h2, hd2⟩ := window h.frame hS hm hm2 wf rfl (o := 48) (n := 48)
    (by native_decide) (by native_decide) (by native_decide)
  have bit2 : (nbitS .X24).eval (dataEnv m0 s.data 192 (atOff (src m0) (24*i)) 24) =
      BitVec.ofNat 64 (1 - (nn m0 >>> i) % 2) := nbitS_eval h.fixed.x20 h.x24 (by omega)
  have lc := loads (r := 1) (o := 0) (e := dataEnv m0 s.data 192 (atOff (src m0) (24*i)) 24)
    (v := coord m0 i hi) (by simpa [dataEnv, Env.base, atOff] using hv)
  have vbit : EWAt s2.data.dmem (sc m0 48) (bit m0 i) := by
    have hw := ewWrite (r := 0) (o := 48) (v0 := nbitS .X24) (v1 := .lit 0) (v2 := .lit 0)
      hm2 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    rw [bit_word, ← bit2]
    exact hw
  have vcoord : EWAt s2.data.dmem (sc m0 72) (coord m0 i hi) := by
    have hw := ewWrite (r := 0) (o := 72) (v0 := .load 1 0 8) (v1 := .load 1 8 8) (v2 := .load 1 16 8)
      hm2 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    simpa only [Sym.eval, lc.1, lc.2.1, lc.2.2, UInt64.ofBitVec_toBitVec] using hw
  have e24 := hm2.regs .X24 _ rfl
  have x24' : s2.data.regs.X24.toNat = i + 1 := by
    have he := congrArg BitVec.toNat e24
    sym_simp at he
    have hx : (s.data.regs.getXReg .X24).toNat = i := h.x24
    change (s2.data.regs.getXReg .X24).toNat = _
    simp only [Env.ofMachine_regs, BitVec.toNat_add, UInt64.toNat_toBitVec, hx] at he
    exact he.trans (Nat.mod_eq_of_lt (by change i + 1 < 2 ^ 64; omega))
  simp only [b2_length, b2Length] at pc2
  refine mul_scratch hmul pc2 h2 hS (o := 24) (a := 48) (b := 72)
    (by native_decide) (by native_decide) (by native_decide) (hm2.regs .X0 _ rfl) (hm2.regs .X1 _ rfl) (hm2.regs .X2 _ rfl)
    vbit vcoord fun s3 pc3 h3 prod1 sv3 hd3 ↦ ?_
  have pad3 := keep_call h2 hS (a := 0) (o := 24) (by native_decide) (by native_decide) (Or.inl (by native_decide))
    (keep_window hS (by native_decide) (by native_decide) (Or.inl (by native_decide)) h.acc hd2) hd3
  obtain ⟨wf3, hm3⟩ := h3.body.exit_match hS frame_le rfl
  refine exec_at (placed hp b3_in_code (by native_decide)) run_b3 wf3 pc3 hm3 fun s4 hm4 pc4 ↦ ?_
  have ⟨h4, hd4⟩ := window h3 hS hm3 hm4 wf3 rfl (o := 72) (n := 24)
    (by native_decide) (by native_decide) (by native_decide)
  have sum4 : EWAt s4.data.dmem (sc m0 72) (bit m0 i + coord m0 i hi) := by
    have hw := ewWrite (r := 0) (o := 72) (v0 := .bin .eor .W64 (.reg .X25) (.reg .X27))
      (v1 := .reg .X26) (v2 := .reg .X28) hm4 rfl (by native_decide)
      (by native_decide) (by native_decide) (by native_decide)
    have hb := hm2.regs .X27 _ rfl
    rw [bit2] at hb
    have c0 := hm2.regs .X25 _ rfl
    have c1 := hm2.regs .X26 _ rfl
    have c2 := hm2.regs .X28 _ rfl
    simp only [Sym.eval, lc.1, lc.2.1, lc.2.2] at c0 c1 c2
    sym_simp at hw
    simp only [Env.ofMachine_regs, sv3.1 .X25 rfl, sv3.1 .X26 rfl, sv3.1 .X27 rfl, sv3.1 .X28 rfl,
      c0, c1, c2, hb, UInt64.ofBitVec_toBitVec] at hw
    rw [bit_word]
    change EWAt _ _ ⟨UInt64.ofBitVec _ ^^^ _, 0 ^^^ _, 0 ^^^ _⟩
    rw [UInt64.zero_xor, UInt64.zero_xor, UInt64.xor_comm]
    have he (u : UInt64) (q : BitVec 64) :
        UInt64.ofBitVec (u.toBitVec ^^^ q) = u ^^^ UInt64.ofBitVec q := rfl
    simp only [he] at hw
    exact hw
  simp only [b3_length, b3Length] at pc4
  refine mul_scratch hmul pc4 h4 hS (o := 48) (a := 72) (b := 0)
    (by native_decide) (by native_decide) (by native_decide) (hm4.regs .X0 _ rfl) (hm4.regs .X1 _ rfl) (hm4.regs .X2 _ rfl)
    sum4 (keep_window hS (by native_decide) (by native_decide) (Or.inl (by native_decide)) pad3 hd4)
    fun s5 pc5 h5 prod2 sv5 hd5 ↦ ?_
  have prod1' := keep_call h4 hS (a := 24) (o := 48) (by native_decide) (by native_decide) (Or.inl (by native_decide))
    (keep_window hS (by native_decide) (by native_decide) (Or.inl (by native_decide)) prod1 hd4) hd5
  obtain ⟨wf5, hm5⟩ := h5.body.exit_match hS frame_le rfl
  refine exec_at (placed hp b4_in_code (by native_decide)) run_b4 wf5 pc5 hm5 fun s6 hm6 pc6 ↦ ?_
  have ⟨h6, _⟩ := window h5 hS hm5 hm6 wf5 rfl (o := 0) (n := 24)
    (by native_decide) (by native_decide) (by native_decide)
  have acc6 : EWAt s6.data.dmem (sc m0 0) (pad m0 (i+1)) := by
    have l1 := loads (e := frameEnv m0 s5.data 192) (r := 0) (o := 24) prod1'
    have l2 := loads (e := frameEnv m0 s5.data 192) (r := 0) (o := 48) prod2
    have hw := ewWrite (r := 0) (o := 0) (v0 := .bin .eor .W64 (.load 0 48 8) (.load 0 24 8))
      (v1 := .bin .eor .W64 (.load 0 56 8) (.load 0 32 8))
      (v2 := .bin .eor .W64 (.load 0 64 8) (.load 0 40 8))
      hm6 rfl (by native_decide) (by native_decide) (by native_decide) (by native_decide)
    rw [pad_succ m0 hi]
    sym_simp at hw
    simp only [l1.1, l1.2.1, l1.2.2, l2.1, l2.2.1, l2.2.2] at hw
    let a := bit m0 i * coord m0 i hi
    let b := (bit m0 i + coord m0 i hi) * pad m0 i
    have he : (⟨b.c0 ^^^ a.c0, b.c1 ^^^ a.c1, b.c2 ^^^ a.c2⟩ : EW) = a + b := by
      change _ = (⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2⟩ : EW)
      congr 1 <;> exact UInt64.xor_comm _ _
    change EWAt _ _ (a + b)
    rw [← he]
    simp only [← UInt64.toBitVec_xor, UInt64.ofBitVec_toBitVec] at hw
    exact hw
  have keep5 : ∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24],
      s5.data.regs.getXReg r = s2.data.regs.getXReg r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact (sv5.1 _ rfl).trans ((Match.reg_eq hm3 hm4 rfl rfl).trans (sv3.1 _ rfl))
  have fx6 := h.fixed.keep (m' := s6.data) (by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact
      (Match.reg_eq hm5 hm6 rfl rfl).trans ((keep5 _ (by simp)).trans (Match.reg_eq hm hm2 rfl rfl)))
  have x22 : s5.data.regs.X22.toBitVec + 24#64 = atOff (src m0) (24 * (i+1)) := by
    have he := hm2.regs .X22 _ rfl
    change (s2.data.regs.getXReg .X22).toBitVec = atOff (src m0) (24*i) + 0#64 at he
    rw [BitVec.add_zero] at he
    change (s5.data.regs.getXReg .X22).toBitVec + 24#64 = _
    rw [keep5 .X22 (by simp), he, NativeRustcVm.addr_add]
    rfl
  have x23 : s5.data.regs.X23.toBitVec = atOff (src m0) (24 * len m0) :=
    (congrArg UInt64.toBitVec ((keep5 .X23 (by simp)).trans (Match.reg_eq hm hm2 rfl rfl))).trans h.x23
  have heq : s5.data.regs.X22.toBitVec + 24#64 = s5.data.regs.X23.toBitVec ↔ i+1 = len m0 := by
    rw [x22, x23]
    exact end_eq _ (by omega) hlen
  simp only [PcOk] at pc6
  sym_simp at pc6
  have hbr := pc_ne pc6
  by_cases hlast : i+1 = len m0
  · have pc' := hbr.2 (heq.mpr hlast)
    simp only [b4_length, b4Length] at pc'
    exact Eventually.mono (finish hp hmul hpre pc' h6 fx6 (hlast ▸ acc6)) fun _ hq ↦ Or.inl hq
  · have pc' := (hbr.1 (fun he ↦ hlast (heq.mp he))).trans
      (hp.label (j := b2Offset) label_2_at)
    refine .done _ (Or.inr ⟨pc', h6, fx6, by omega, ?_, ?_, ?_, acc6⟩)
    · have he := hm6.regs .X22 _ rfl
      sym_simp at he
      change s6.data.regs.X22.toBitVec = s5.data.regs.X22.toBitVec + 24#64 at he
      exact he.trans x22
    · exact (congrArg UInt64.toBitVec (Match.reg_eq (r := .X23) hm5 hm6 rfl rfl)).trans x23
    · exact (congrArg UInt64.toNat ((Match.reg_eq (r := .X24) hm5 hm6 rfl rfl).trans (keep5 .X24 (by simp)))).trans x24'


public theorem paddingWeight_spec (hp : Placed code k)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    Spec (Labels.label entryLabel) PaddingWeightPre PaddingWeightPost := by
  intro m0 hpre
  have hS := hpre.1
  rw [hp.label (j := b0Offset) entry_at]
  obtain ⟨wf0, hm0⟩ := entry_match hS frame_le rfl
  refine exec_at (placed hp b0_in_code (by native_decide)) run_b0 wf0 rfl hm0 fun s0 m0' pc0 ↦ ?_
  have hb : Body m0 192 paddingWeightStack slots 0 0 s0.data :=
    Body.of_entry hS frame_le m0' rfl (by native_decide) (by native_decide) (by native_decide)
  have hf : Fr m0 s0.data :=
    ⟨hb.sp, hb.frame, hb.regs, fun p hp ↦ hb.same p (by simpa only [InRange, Nat.not_lt_zero, false_or] using hp), hb.kept⟩
  have fx : Fixed m0 s0.data :=
    ⟨m0'.regs .X19 _ rfl, congrArg BitVec.toNat (m0'.regs .X20 _ rfl),
      congrArg BitVec.toNat (m0'.regs .X21 _ rfl)⟩
  have hsrc : s0.data.regs.X1.toBitVec = src m0 := m0'.regs .X1 _ rfl
  have hv : EWAt s0.data.dmem (sc m0 0) 1 :=
    ewWrite (r := 0) (o := 0) (v0 := .lit 1) (v1 := .lit 0) (v2 := .lit 0) m0' rfl
      (by native_decide) (by native_decide) (by native_decide) (by native_decide)
  simp only [PcOk] at pc0
  sym_simp at pc0
  change s0.pc = (if (m0.regs.X2.toBitVec == 0#64) = true then _ else _) at pc0
  by_cases hz : len m0 = 0
  · have he : m0.regs.X2.toBitVec = 0#64 := BitVec.eq_of_toNat_eq hz
    rw [ite_eq_left (beq_iff_eq.mpr he)] at pc0
    exact finish hp hmul hpre (pc0.trans (hp.label (j := b5Offset) label_3_at)) hf fx (by
      rw [hz]; exact hv)
  · have hn : m0.regs.X2.toBitVec ≠ 0#64 := fun he ↦ hz (congrArg BitVec.toNat he)
    rw [ite_eq_right (fun he ↦ hn (beq_iff_eq.mp he))] at pc0
    simp only [b0_length, b0Length] at pc0
    refine exec_at (placed hp b1_in_code (by native_decide)) run_b1 (Env.wf_nil _) pc0 (match_nil _)
      fun s1 hm1 pc1 ↦ ?_
    simp only [PcOk, b1_length, b1Length] at pc1
    have hd : s1.data.dmem = s0.data.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
    have hf1 : Fr m0 s1.data := by
      refine hf.advance (W := fun _ ↦ False) (fun _ _ ↦ by rw [hd])
        (hm1.kept (Env.wf_nil _))
        (congrArg UInt64.toBitVec (Match.sp_eq (match_nil _) hm1 rfl)) ?_ nofun (by simp)
      intro r hr hn'
      have he : keepsAll regsS (after b1 regsS) (calleeRegs.filter fun r ↦ !inSlots slots r) = true :=
        by native_decide
      have hB := hf.body.of_block (match_nil _) hm1 (Env.wf_nil _) rfl (after_eq run_b1 ▸ he)
      exact (hB.regs r hr hn').trans (hf.regs r hr hn').symm
    have fx1 := fx.keep (m' := s1.data) (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact Match.reg_eq (match_nil _) hm1 rfl rfl)
    have hI : Inv m0 0 s1.data := by
      refine ⟨hf1, fx1, Nat.pos_of_ne_zero hz, ?_, ?_, hm1.regs .X24 _ rfl |> congrArg BitVec.toNat, ?_⟩
      · change (s1.data.regs.getXReg .X22).toBitVec = _
        simpa only [atOff, Nat.mul_zero, add_ofNat_zero] using (hm1.regs .X22 _ rfl).trans hsrc
      · have he := hm1.regs .X23 _ rfl
        sym_simp at he
        simp only [Env.ofMachine_regs] at he
        change s1.data.regs.X23.toBitVec = s0.data.regs.X21.toBitVec * 24#64 + s0.data.regs.X1.toBitVec at he
        have hlen : s0.data.regs.X21.toBitVec = BitVec.ofNat 64 (len m0) := by
          apply BitVec.eq_of_toNat_eq
          rw [UInt64.toNat_toBitVec, fx.x21, BitVec.toNat_ofNat, Nat.mod_eq_of_lt m0.regs.X2.toNat_lt]
        rw [he, hsrc, BitVec.add_comm, BitVec.mul_comm, hlen, ← BitVec.ofNat_mul]
      · rw [hd]; exact hv
    refine Sym.loop (fun n s ↦ s.pc = Host.addrOf (k + b2Offset) ∧ ∃ i, len m0 - i = n ∧ Inv m0 i s.data)
      (fun n s ⟨hc, i, hn', hi⟩ ↦ ?_) ⟨pc1, 0, rfl, hI⟩
    exact Eventually.mono (step hp hmul hpre hc hi) fun _ hq ↦ hq.elim Or.inl fun ⟨hc', hi'⟩ ↦
      Or.inr ⟨len m0 - (i+1), by have := hi'.lt; omega, hc', i+1, rfl, hi'⟩

end NativeRustcVmArm.Arrays.PaddingWeight

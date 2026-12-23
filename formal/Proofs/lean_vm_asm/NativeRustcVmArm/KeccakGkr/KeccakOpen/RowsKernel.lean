module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.RowsData
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names

/-! Check the claim suffixes and initialize the opening's slot equality kernel. -/

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Arrays
open NativeRustcVmArm.Vm.KeccakOpen
open NativeRustcVmArm.Sumcheck (load_word)
open NativeRustcVm (Region WordAt EWsAt EWAt)
open NativeRustcVm.Transcript (TStateAt)
open NativeRustcVm.KeccakGkr (off ClaimAt KeccakOutAt claimBytes outBytes pointOff)
open LeanVM.Protocol.Verifier

@[expose] public section

/-- The state handed over by the transcript reader, before the packed-coordinate guard. -/
structure RowStart (a : Region) (m : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (st : MachineData) : Prop where
  body : Body m st
  out : KeccakOutAt st.dmem (oA m) p sl
  ts : TStateAt st.dmem (tA m) a t
  pointSize : p.size = m.regs.X2.toNat + qkeccakSlotBits
  w128 : WordAt st.dmem (loc m 128) m.regs.X1
  w136 : WordAt st.dmem (loc m 136) m.regs.X4
  w144 : WordAt st.dmem (loc m 144) m.regs.X3
  gammaAt : EWAt st.dmem (loc m 328) gamma
  x19 : st.regs.X19 = value.c1
  x20 : st.regs.X20 = value.c2
  x21 : st.regs.X21 = value.c0
  x22 : st.regs.X22 = m.regs.X2
  x23 : st.regs.X23.toBitVec = oA m
  x25 : st.regs.X25.toBitVec = off (oA m) 8
  x29 : st.regs.X29.toBitVec = scA m

/-- The words needed by the window update and final check and not written by any row block. -/
abbrev rowKeepWords (m : MachineData) (gamma value : EW) : List (Nat × UInt64) :=
  [(8, value.c2), (16, value.c1), (24, m.regs.X2), (32, UInt64.ofBitVec (off m.regs.X4.toBitVec 424)),
   (40, m.regs.X2 - 4), (48, value.c0), (112, UInt64.ofBitVec (scA m)), (128, m.regs.X1),
   (136, m.regs.X4), (328, gamma.c0), (336, gamma.c1), (344, gamma.c2)]

abbrev RowSpills (m st : MachineData) (ws : List (Nat × UInt64)) : Prop :=
  ∀ p ∈ ws, WordAt st.dmem (loc m p.1) p.2

/-- The shared data and live ABI at the first `slot_weights` call. -/
structure KernelAt (a : Region) (m : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (n : Nat) (st : MachineData) : Prop where
  body : Body m st
  ts : TStateAt st.dmem (tA m) a t
  out : KeccakOutAt st.dmem (oA m) p sl
  pointSize : p.size = m.regs.X2.toNat + qkeccakSlotBits
  words : RowSpills m st (rowKeepWords m gamma value)
  eq : EWsAt st.dmem (eqA m) (slotKernel n p).toList
  x19 : st.regs.X19.toBitVec = off m.regs.X3.toBitVec 424
  x20 : st.regs.X20.toBitVec = scA m
  x22 : st.regs.X22.toBitVec = eqA m
  x23 : st.regs.X23.toBitVec = oA m
  x25 : st.regs.X25.toBitVec = off (oA m) 8
  x28 : st.regs.X28.toNat = 1
  x29 : st.regs.X29.toNat = 1

end

private structure GuardAt (a : Region) (m : MachineData) (t : TState) (p sl : Array EW)
    (gamma value : EW) (n : Nat) (st : MachineData) : Prop where
  body : Body m st
  ts : TStateAt st.dmem (tA m) a t
  out : KeccakOutAt st.dmem (oA m) p sl
  pointSize : p.size = m.regs.X2.toNat + qkeccakSlotBits
  words : RowSpills m st [(128, m.regs.X1), (136, m.regs.X4), (328, gamma.c0), (336, gamma.c1), (344, gamma.c2)]
  w48 : WordAt st.dmem (loc m 48) value.c0
  w112 : WordAt st.dmem (loc m 112) (UInt64.ofBitVec (scA m))
  x8 : st.regs.X8.toBitVec = BitVec.ofNat 64 (n - 4 + 1)
  x10 : st.regs.X10.toBitVec = off m.regs.X4.toBitVec 424
  x11 : st.regs.X11 = m.regs.X2 - 4
  x12 : st.regs.X12.toBitVec = m.regs.X3.toBitVec
  x19 : st.regs.X19 = value.c1
  x20 : st.regs.X20 = value.c2
  x22 : st.regs.X22 = m.regs.X2
  x23 : st.regs.X23.toBitVec = oA m
  x25 : st.regs.X25.toBitVec = off (oA m) 8
  x28 : st.regs.X28.toNat = 1
  x29 : st.regs.X29.toNat = 1

private theorem claim_match [Labels] {m st : MachineData} {r : BitVec 64} {o : Nat} {v : UInt64}
    (hS : StackOk m keccakOpenStack) (hb : Body m st) (hw : WordAt st.dmem (loc m o) v)
    (hv : v.toBitVec = r) :
    Match (Env.ofMachine st [(fbA m, 448), (r, 1144)]) (claimS o) st := by
  refine match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS frame_le rfl, rfl, nofun, trivial⟩
    (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial ⟨?_, trivial⟩
  show (Env.ofMachine st [(fbA m, 448), (r, 1144)]).load 0 o 8 = r + BitVec.ofInt 64 0
  rw [load_word hw, hv, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

public theorem row_frame_match [Labels] {m st : MachineData} (hS : StackOk m keccakOpenStack)
    (hb : Body m st) : (Env.ofMachine st [(fbA m, 448)]).WF ∧
      Match (Env.ofMachine st [(fbA m, 448)]) bodyS st := by
  obtain ⟨hm, hn, _⟩ := frame_ok hS frame_le
  exact ⟨wf_one (Mapped.kept' hm hb.kept) hn,
    match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS frame_le rfl, trivial⟩
      (by rw [hb.sp]; simp [Sym.eval]) trivial trivial trivial trivial⟩

variable [Host] {k : Nat} {a : Region} {s t : TState} {inst iw p sl : Array EW}
  {first claim : KeccakClaimW} {m0 st : MachineData} {gamma value : EW}

private theorem claim_count (h : KeccakOpenPre a s inst first claim iw m0) (hb : Body m0 st)
    {r : Region} {c : KeccakClaimW} (hr : r ∈ rsOf a inst.size m0) (hc : ClaimAt m0.dmem r.addr c)
    (hle : 424 ≤ r.size) : WordAt st.dmem (off r.addr 416) c.point.size.toUInt64 := by
  have hw := hc.2.2.2.1
  rw [Array.length_toList] at hw
  exact read_bytes h hb hr (by rw [NativeRustcVm.length_wordBytes]; exact hle) hw

omit [Host] in
private theorem count_small {n : Nat} (hn : n ≤ 30) : (BitVec.ofNat 64 (n - 4 + 1)).ult 31#64 = true := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

omit [Host] in
private theorem count_fits (n : Nat) (hn : n ≤ 30) :
    (BitVec.ofNat 64 (n - 4 + 1)).ult (BitVec.ofNat 64 (n - 4)) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]
  omega

omit [Host] in
private theorem count_sub (n : Nat) :
    BitVec.ofNat 64 (n - 4 + 1) - BitVec.ofNat 64 (n - 4) = 1#64 := by
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

omit [Host] in
/-- The machine word for the number of packed instance coordinates. -/
public theorem pack_eq (hc : RowPre m0 inst first claim) :
    (m0.regs.X2 - 4).toBitVec = BitVec.ofNat 64 (inst.size - 4) := by
  have hn : m0.regs.X2.toBitVec.toNat = inst.size := hc.instSize.symm
  apply BitVec.eq_of_toNat_eq
  rw [UInt64.toBitVec_sub, show (4 : UInt64).toBitVec = 4#64 from rfl,
    toNat_sub_ofNat (show 4 ≤ m0.regs.X2.toBitVec.toNat by rw [hn]; exact hc.instMin), hn,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hc.instMax; omega)]

private theorem claim_guards (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + b7Offset))
    (I : RowStart a m0 t p sl gamma value u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b10Offset) ∧
      GuardAt a m0 t p sl gamma value inst.size v.data) u := by
  have hh := row_preFacts h
  have hn : m0.regs.X2.toBitVec.toNat = inst.size := hh.instSize.symm
  have x22 : (u.data.regs.getXReg .X22).toBitVec = m0.regs.X2.toBitVec := congrArg UInt64.toBitVec I.x22
  have hn4 : m0.regs.X2.toBitVec.ult 4#64 = false := by
    simp only [BitVec.ult, hn, decide_eq_false_iff_not]
    exact Nat.not_lt_of_ge hh.instMin
  have small := count_small hh.instMax
  have fits := count_fits inst.size hh.instMax
  refine exec_at (b7_in_code.trans hp.1 (by simp [b7])) e7 (Env.wf_nil _) hpc (match_nil _)
    fun v hv pc7 ↦ ?_
  simp only [PcOk, b7_length, b7Length] at pc7
  sym_simp at pc7
  simp only [Env.ofMachine_regs, x22, hn4, Bool.false_eq_true, ite_false] at pc7
  have hb7 := I.body.of_block (match_nil _) hv (Env.wf_nil _) rfl all_slots (by native_decide)
  have hd7 : v.data.dmem = u.data.dmem := hv.dmem_eq (Env.wf_nil _) rfl
  have h11 : v.data.regs.X11 = m0.regs.X2 - 4 := by
    apply UInt64.toBitVec_inj.mp
    change (v.data.regs.getXReg .X11).toBitVec = _
    rw [hv.regs .X11 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, x22, UInt64.toBitVec_sub]
    rfl
  have hv11 : (v.data.regs.getXReg .X11).toBitVec = BitVec.ofNat 64 (inst.size - 4) :=
    (congrArg UInt64.toBitVec h11).trans (pack_eq hh)
  have hcMem : (⟨m0.regs.X4.toBitVec, claimBytes⟩ : Region) ∈ rsOf a inst.size m0 := by simp
  have hfMem : (⟨m0.regs.X3.toBitVec, claimBytes⟩ : Region) ∈ rsOf a inst.size m0 := by simp
  have ha := pre_areas h
  let ec := Env.ofMachine v.data [(fbA m0, 448), (m0.regs.X4.toBitVec, 1144)]
  have wc : ec.WF := wf_frame_extra h hb7 (Areas.ok ha (Or.inr hcMem)) (Areas.stack_rs ha hcMem).symm
  have hcp : WordAt v.data.dmem (loc m0 136) m0.regs.X4 := hd7 ▸ I.w136
  have mc := claim_match h.1 hb7 hcp rfl
  have lc : ec.load 1 416 8 = BitVec.ofNat 64 (inst.size - 4 + 1) := by
    have hcount := claim_count h hb7 (r := ⟨m0.regs.X4.toBitVec, claimBytes⟩)
      (c := claim) hcMem hh.claimAt (by decide : 424 ≤ claimBytes)
    have hl := load_word (env := ec) (r := 1) (off := 416) hcount
    rw [hh.claimSize] at hl
    exact hl
  refine exec_at (b8_in_code.trans hp.1 (by simp [b8])) e8 wc pc7 mc fun w hw pc8 ↦ ?_
  simp only [PcOk, b8_length, b8Length] at pc8
  sym_simp at pc8
  simp only [lc,
    small, ite_true, show ec.regs .X11 = _ from hv11, fits, Bool.false_eq_true, ite_false] at pc8
  obtain ⟨hb8, ch8⟩ := row_local h hb7 mc hw wc (by native_decide) (by native_decide)
  have kc := KeccakGkr.Match.regs_keep mc hw [.X11, .X19, .X20, .X21, .X22, .X23, .X25] (by native_decide)
  have h10 : w.data.regs.X10.toBitVec = off m0.regs.X4.toBitVec 424 := by
    show (w.data.regs.getXReg .X10).toBitVec = _
    rw [hw.regs .X10 _ rfl]
    sym_simp
    simp only [lc, small, ite_true, load_word (env := ec) (r := 0) (off := 136) hcp]
  have s29 : w.data.regs.X29.toNat = 1 := by
    show (w.data.regs.getXReg .X29).toBitVec.toNat = _
    rw [hw.regs .X29 _ rfl]
    sym_simp
    simp only [lc,
      small, ite_true, show ec.regs .X11 = _ from hv11, count_sub]
    rfl
  have keep8 {o : Nat} {x : UInt64} (ho : 120 ≤ o) (ho' : o + 8 ≤ 448)
      (hx : WordAt u.data.dmem (loc m0 o) x) : WordAt w.data.dmem (loc m0 o) x :=
    row_word_keep hw wc (frame_ok h.1 frame_le).2.1 (hd7 ▸ hx) ho' (by
      intro wr hwr
      have hcert : ∀ wr ∈ ([⟨0, 112, 8, .reg .X29⟩] : List Write),
          wr.r = 0 ∧ wr.off + wr.n ≤ 120 := by native_decide
      exact ⟨(hcert wr hwr).1, .inl (le_trans (hcert wr hwr).2 ho)⟩)
  have scratch : WordAt w.data.dmem (loc m0 112) (UInt64.ofBitVec (scA m0)) := by
    have hw' := Sumcheck.Match.wordAt_write hw (r := 0) (o := 112) (v := .reg .X29) rfl
      (by native_decide) (by native_decide)
    have he := (copyReg hv .X29 .X29 rfl)
    change WordAt w.data.dmem (loc m0 112) v.data.regs.X29 at hw'
    rw [show v.data.regs.X29 = UInt64.ofBitVec (scA m0) from UInt64.toBitVec_inj.mp
      (congrArg UInt64.toBitVec he |>.trans I.x29)] at hw'
    exact hw'
  let ef := Env.ofMachine w.data [(fbA m0, 448), (m0.regs.X3.toBitVec, 1144)]
  have wf : ef.WF := wf_frame_extra h hb8 (Areas.ok ha (Or.inr hfMem)) (Areas.stack_rs ha hfMem).symm
  have hfp := keep8 (by simp) (by simp) I.w144
  have mf := claim_match h.1 hb8 hfp rfl
  have lf : ef.load 1 416 8 = BitVec.ofNat 64 (inst.size - 4 + 1) := by
    have hcount := claim_count h hb8 (r := ⟨m0.regs.X3.toBitVec, claimBytes⟩)
      (c := first) hfMem hh.firstAt (by decide : 424 ≤ claimBytes)
    have hl := load_word (env := ef) (r := 1) (off := 416) hcount
    rw [hh.firstSize] at hl
    exact hl
  have w11 : (w.data.regs.getXReg .X11).toBitVec = BitVec.ofNat 64 (inst.size - 4) := by
    rw [kc .X11 (by simp)]; exact hv11
  refine exec_at (b9_in_code.trans hp.1 (by simp [b9])) e9 wf pc8 mf fun z hz pc9 ↦ ?_
  simp only [PcOk, b9_length, b9Length] at pc9
  sym_simp at pc9
  simp only [lf,
    small, ite_true, show ef.regs .X11 = _ from w11, fits, Bool.false_eq_true, ite_false] at pc9
  obtain ⟨hb9, ch9⟩ := row_local h hb8 mf hz wf (by native_decide) (by native_decide)
  have keep9 {o : Nat} {x : UInt64} (ho : 56 ≤ o) (ho' : o + 8 ≤ 448)
      (hx : WordAt w.data.dmem (loc m0 o) x) : WordAt z.data.dmem (loc m0 o) x :=
    row_word_keep hz wf (frame_ok h.1 frame_le).2.1 hx ho' (by
      intro wr hwr
      have hcert : ∀ wr ∈ ([⟨0, 48, 8, .reg .X21⟩] : List Write),
          wr.r = 0 ∧ wr.off + wr.n ≤ 56 := by native_decide
      exact ⟨(hcert wr hwr).1, .inl (le_trans (hcert wr hwr).2 ho)⟩)
  have k7 := KeccakGkr.Match.regs_keep (match_nil _) hv [.X19, .X20, .X21, .X22, .X23, .X25] (by native_decide)
  have k9 := KeccakGkr.Match.regs_keep mf hz
    [.X10, .X11, .X19, .X20, .X21, .X22, .X23, .X25, .X29] (by native_decide)
  have keep (r : XReg) (hr : r ∈ [.X19, .X20, .X21, .X22, .X23, .X25]) :
      z.data.regs.getXReg r = u.data.regs.getXReg r := by
    rw [k9 r (by revert r hr; simp), kc r (by revert r hr; simp), k7 r hr]
  have w48 : WordAt z.data.dmem (loc m0 48) value.c0 := by
    have hw' := Sumcheck.Match.wordAt_write hz (r := 0) (o := 48) (v := .reg .X21) rfl
      (by native_decide) (by native_decide)
    change WordAt z.data.dmem (loc m0 48) w.data.regs.X21 at hw'
    rwa [show w.data.regs.X21 = value.c0 from
      (kc .X21 (by simp)).trans ((k7 .X21 (by simp)).trans I.x21)] at hw'
  obtain ⟨ts', out'⟩ := row_keep_live h (hd7 ▸ I.ts) (hd7 ▸ I.out) (hw.kept wc)
    (fun q hp' ↦ ch8 q fun hq ↦ hp' (Or.inl hq))
  obtain ⟨ts'', out''⟩ := row_keep_live h ts' out' (hz.kept wf)
    (fun q hp' ↦ ch9 q fun hq ↦ hp' (Or.inl hq))
  have gamma' : EWAt u.data.dmem (loc m0 328) gamma := I.gammaAt
  obtain ⟨g0, g1, g2⟩ := NativeRustcVm.ewAt_iff.mp gamma'
  rw [NativeRustcVm.addr_add_add] at g1 g2
  refine .done _ ⟨pc9, hb9, ts'', out'', I.pointSize, ?_, w48,
    keep9 (by native_decide) (by native_decide) scratch,
    (hz.regs .X8 _ rfl).trans lf, (congrArg UInt64.toBitVec (k9 .X10 (by simp))).trans h10,
    ?_, (hz.regs .X12 _ rfl).trans (load_word (env := ef) (r := 0) (off := 144) hfp),
    (keep .X19 (by simp)).trans I.x19, (keep .X20 (by simp)).trans I.x20,
    (keep .X22 (by simp)).trans I.x22,
    (congrArg UInt64.toBitVec (keep .X23 (by simp))).trans I.x23,
    (congrArg UInt64.toBitVec (keep .X25 (by simp))).trans I.x25, ?_,
    (congrArg UInt64.toNat (k9 .X29 (by simp))).trans s29⟩
  · intro pt hpt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
    rcases hpt with rfl | rfl | rfl | rfl | rfl
    · exact keep9 (by simp) (by simp) (keep8 (by simp) (by simp) I.w128)
    · exact keep9 (by simp) (by simp) (keep8 (by simp) (by simp) I.w136)
    · exact keep9 (by simp) (by simp) (keep8 (by simp) (by simp) g0)
    · exact keep9 (by simp) (by simp) (keep8 (by simp) (by simp) g1)
    · exact keep9 (by simp) (by simp) (keep8 (by simp) (by simp) g2)
  · exact (k9 .X11 (by simp)).trans ((kc .X11 (by simp)).trans h11)
  · show (z.data.regs.getXReg .X28).toBitVec.toNat = _
    rw [hz.regs .X28 _ rfl]
    sym_simp
    simp only [lf,
      small, ite_true, show ef.regs .X11 = _ from w11, count_sub]
    rfl

omit [Host] in
/-- The opening's suffix is six coordinates; its equality kernel has 64 weights. -/
public theorem slot_kernel_size {n : Nat} {p : Array EW} (h : p.size = n + qkeccakSlotBits) :
    (slotKernel n p).size = 64 := by
  rw [slotKernel, NativeVm.Math.Keccak.eqKernel_size, Array.size_extract, Nat.min_self,
    h, NativeVm.Math.Keccak.qkeccakSlotBits_eq]
  simp

/-- Validate the two suffixes and populate the 64-element slot kernel. -/
public theorem rows_kernel (hp : Placed code k) (h : KeccakOpenPre a s inst first claim iw m0)
    (heq : Spec (Labels.label NativeRustcVmArm.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    {u : MachineState} (hpc : u.pc = Host.addrOf (k + b7Offset))
    (hread : RowStart a m0 t p sl gamma value u.data) :
    Eventually (step1 Host.exe) (fun v ↦ v.pc = Host.addrOf (k + b12Offset) ∧
      KernelAt a m0 t p sl gamma value inst.size v.data) u := by
  refine (claim_guards hp h hpc hread).bind fun v ⟨pc10, I⟩ ↦ ?_
  have hh := row_preFacts h
  have hn := hh.instSize
  have x22 : (v.data.regs.getXReg .X22).toBitVec = BitVec.ofNat 64 inst.size := by
    rw [show v.data.regs.getXReg .X22 = m0.regs.X2 from I.x22, hn]
    simp [← UInt64.toNat_toBitVec]
  obtain ⟨wf, hm⟩ := row_frame_match h.1 I.body
  have loadSc := load_word (env := Env.ofMachine v.data [(fbA m0, 448)]) (r := 0) (off := 112) I.w112
  refine exec_at (b10_in_code.trans hp.1 (by simp [b10])) e10 wf pc10 hm fun w hw pcw ↦ ?_
  obtain ⟨hbw, ch10⟩ := row_local h I.body hm hw wf (by native_decide) (by native_decide)
  obtain ⟨tsw, outw⟩ := row_keep_live h I.ts I.out (hw.kept wf)
    (fun q hp' ↦ ch10 q fun hq ↦ hp' (Or.inl hq))
  have x0 : w.data.regs.X0.toBitVec = off (oA m0) (8 + 24 * inst.size) := by
    show (w.data.regs.getXReg .X0).toBitVec = _
    rw [hw.regs .X0 _ rfl]
    sym_simp
    rw [Env.ofMachine_regs, Env.ofMachine_regs, x22,
      show (v.data.regs.getXReg .X25).toBitVec = _ from I.x25]
    unfold off
    rw [BitVec.mul_comm, ← BitVec.ofNat_mul, ← NativeRustcVm.addr_add_add, BitVec.add_comm (BitVec.ofNat 64 (24 * inst.size)),
      NativeRustcVm.addr_add_add]
  have x1 : w.data.regs.X1.toNat = 6 := by
    show (w.data.regs.getXReg .X1).toBitVec.toNat = _; rw [hw.regs .X1 _ rfl]; rfl
  have x2 : w.data.regs.X2.toBitVec = eqA m0 := by
    show (w.data.regs.getXReg .X2).toBitVec = _
    rw [hw.regs .X2 _ rfl]; sym_simp; rw [loadSc]; rfl
  have x3 : w.data.regs.X3.toNat = 64 := by
    show (w.data.regs.getXReg .X3).toBitVec.toNat = _; rw [hw.regs .X3 _ rfl]; rfl
  have x19 : w.data.regs.X19.toBitVec = off m0.regs.X3.toBitVec 424 := by
    show (w.data.regs.getXReg .X19).toBitVec = _
    rw [hw.regs .X19 _ rfl]
    sym_simp
    simp only [Env.ofMachine_regs, show (v.data.regs.getXReg .X8).toBitVec = _ from I.x8,
      show (v.data.regs.getXReg .X12).toBitVec = _ from I.x12, count_small hh.instMax, ite_true]
  have x20 : w.data.regs.X20.toBitVec = scA m0 := (hw.regs .X20 _ rfl).trans loadSc
  have x22' : w.data.regs.X22.toBitVec = eqA m0 := by
    show (w.data.regs.getXReg .X22).toBitVec = _
    rw [hw.regs .X22 _ rfl]; sym_simp; rw [loadSc]; rfl
  have ha := pre_areas h
  have eqOk := Areas.ok ha (Or.inl mem_eq)
  have outOk := Areas.ok ha (Or.inl mem_out)
  have hfit : (8 + 24 * inst.size) + 24 * 6 ≤ outBytes := by
    change (8 + 24 * inst.size) + 24 * 6 ≤ 2408
    have := hh.instMax
    omega
  have src := rows_sub_ok outOk hfit
  have hSource : slice w.data w.data.regs.X0 w.data.regs.X1 = p.extract inst.size p.size := by
    have hpt := rows_extract outw.1.2.2 inst.size p.size
    change EWsAt w.data.dmem (oA m0 + BitVec.ofNat 64 8 + BitVec.ofNat 64 (24 * inst.size)) _ at hpt
    rw [NativeRustcVm.addr_add_add] at hpt
    have hlen : (p.extract inst.size p.size).toList.length = 6 := by
      rw [Array.length_toList, Array.size_extract, Nat.min_self, I.pointSize, ← hn,
        NativeVm.Math.Keccak.qkeccakSlotBits_eq]
      omega
    have he := NativeRustcVm.ewsOf_of_ewsAt hpt
    rw [hlen] at he
    unfold slice
    rw [x0, x1, he, Array.toArray_toList]
  have eStack : 448 + eqKernelStack ≤ keccakOpenStack := by native_decide
  have hstack := hbw.stackOk h.1 (by native_decide) (n := eqKernelStack) eStack
  have hnRead := rows_slice_stack h hbw outOk (Areas.apart_stack ha mem_out) hfit (by native_decide) eStack
  have hnWrite := hbw.apart_callee h.1 eStack (Areas.apart_stack ha mem_eq)
  refine call_then pcw heq ⟨hstack, by rw [x1]; native_decide,
    ⟨by rw [x0, x1]; exact ⟨Mapped.kept' src.1 hbw.kept, src.2⟩,
      by rw [x0, x1]; exact hnRead⟩,
    ⟨by rw [x2, x3]; exact ⟨Mapped.kept' eqOk.1 hbw.kept, eqOk.2⟩,
      by rw [x2, x3]; exact hnWrite⟩, ?_⟩ fun z pcz post ↦ ?_
  · rw [x0, x1, x2, x3]
    have hp' := sub_apart_rows (out_eq_apart h) outOk eqOk hfit
      (o' := 0) (n' := 1536) (by show 0 + 1536 ≤ 1536; native_decide) (by native_decide) (by native_decide)
    simpa only [outR, eqR, ewsRegion, off, NativeRustcVm.addr_add_zero,
      show 24 * 64 = 1536 from rfl] using hp'
  obtain ⟨ret, hch, hsv⟩ := post
  rw [x1, x3, ite_eq_left (by native_decide), x2, hSource] at ret
  obtain ⟨hr, -, ker⟩ := ret
  rw [x2, x3] at hch
  obtain ⟨hbz, chz⟩ := row_call_frame h hbw (r := eqR m0) eStack hch hsv (fun _ hw' ↦ Or.inl hw')
  obtain ⟨tsz, outz⟩ := row_keep_live h tsw outw hsv.2.2 chz
  have hr' : (z.data.regs.getXReg .X0).toBitVec = 1#64 := congrArg UInt64.toBitVec hr
  refine exec_at (b11_in_code.trans hp.1 (by simp [b11])) e11 (Env.wf_nil _) pcz (match_nil _)
    fun z' hz' pcz' ↦ ?_
  simp only [PcOk, b11_length, b11Length] at pcz'
  sym_simp at pcz'
  simp only [Env.ofMachine_regs, hr'] at pcz'
  rw [ite_eq_right (by native_decide)] at pcz'
  have hb' := hbz.of_block (match_nil _) hz' (Env.wf_nil _) rfl all_slots (by native_decide)
  have hd' : z'.data.dmem = z.data.dmem := hz'.dmem_eq (Env.wf_nil _) rfl
  have keepCall {o : Nat} {x : UInt64} (ho : o + 8 ≤ 448) (hx : WordAt w.data.dmem (loc m0 o) x) :
      WordAt z'.data.dmem (loc m0 o) x := hd' ▸ local_call_keep hbw hx ho
    (N := eqKernelStack) (by native_decide) hch
    (fun _ hq ↦ hq.elim (fun hq ↦ Or.inr ⟨_, mem_eq, hq⟩) Or.inl) h
  have keepW {o : Nat} {x : UInt64} (ho : 48 ≤ o) (ho' : o + 8 ≤ 448)
      (hx : WordAt v.data.dmem (loc m0 o) x) : WordAt w.data.dmem (loc m0 o) x :=
    row_word_keep hw wf (frame_ok h.1 frame_le).2.1 hx ho' (by
      intro wr hwr
      have hc : ∀ wr ∈ ([⟨0, 24, 8, .reg .X22⟩, ⟨0, 40, 8, .reg .X11⟩, ⟨0, 32, 8, .reg .X10⟩,
          ⟨0, 16, 8, .reg .X19⟩, ⟨0, 8, 8, .reg .X20⟩] : List Write),
          wr.r = 0 ∧ wr.off + wr.n ≤ 48 := by native_decide
      exact ⟨(hc wr hwr).1, .inl (le_trans (hc wr hwr).2 ho)⟩)
  have keep10 := KeccakGkr.Match.regs_keep hm hw [.X23, .X25, .X28, .X29] (by native_decide)
  have keep11 := KeccakGkr.Match.regs_keep (match_nil _) hz'
    [.X19, .X20, .X22, .X23, .X25, .X28, .X29] (by native_decide)
  have keep (r : XReg) (hr : r ∈ [.X19, .X20, .X22, .X23, .X25, .X28, .X29]) :
      z'.data.regs.getXReg r = w.data.regs.getXReg r := by
    rw [keep11 r hr]
    apply hsv.1
    revert r hr; native_decide
  refine .done _ ⟨pcz', hb', hd' ▸ tsz, hd' ▸ outz, I.pointSize, ?_, hd' ▸ ker,
    (congrArg UInt64.toBitVec (keep .X19 (by simp))).trans x19,
    (congrArg UInt64.toBitVec (keep .X20 (by simp))).trans x20,
    (congrArg UInt64.toBitVec (keep .X22 (by simp))).trans x22',
    (congrArg UInt64.toBitVec ((keep .X23 (by simp)).trans (keep10 .X23 (by simp)))).trans I.x23,
    (congrArg UInt64.toBitVec ((keep .X25 (by simp)).trans (keep10 .X25 (by simp)))).trans I.x25,
    (congrArg UInt64.toNat ((keep .X28 (by simp)).trans (keep10 .X28 (by simp)))).trans I.x28,
    (congrArg UInt64.toNat ((keep .X29 (by simp)).trans (keep10 .X29 (by simp)))).trans I.x29⟩
  · intro pt hpt
    simp only [rowKeepWords, List.mem_cons, List.not_mem_nil, or_false] at hpt
    rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply keepCall (by simp)
      have hw' := Sumcheck.Match.wordAt_write hw (r := 0) (o := 8) (v := .reg .X20) rfl
        (by native_decide) (by native_decide)
      change WordAt w.data.dmem (loc m0 8) v.data.regs.X20 at hw'
      rwa [I.x20] at hw'
    · apply keepCall (by simp)
      have hw' := Sumcheck.Match.wordAt_write hw (r := 0) (o := 16) (v := .reg .X19) rfl
        (by native_decide) (by native_decide)
      change WordAt w.data.dmem (loc m0 16) v.data.regs.X19 at hw'
      rwa [I.x19] at hw'
    · apply keepCall (by simp)
      have hw' := Sumcheck.Match.wordAt_write hw (r := 0) (o := 24) (v := .reg .X22) rfl
        (by native_decide) (by native_decide)
      change WordAt w.data.dmem (loc m0 24) v.data.regs.X22 at hw'
      rwa [I.x22] at hw'
    · apply keepCall (by simp)
      have hw' := Sumcheck.Match.wordAt_write hw (r := 0) (o := 32) (v := .reg .X10) rfl
        (by native_decide) (by native_decide)
      change WordAt w.data.dmem (loc m0 32) (UInt64.ofBitVec v.data.regs.X10.toBitVec) at hw'
      rwa [I.x10] at hw'
    · apply keepCall (by simp)
      have hw' := Sumcheck.Match.wordAt_write hw (r := 0) (o := 40) (v := .reg .X11) rfl
        (by native_decide) (by native_decide)
      change WordAt w.data.dmem (loc m0 40) v.data.regs.X11 at hw'
      rwa [I.x11] at hw'
    · exact keepCall (by simp) (keepW (by simp) (by simp) I.w48)
    · exact keepCall (by simp) (keepW (by simp) (by simp) I.w112)
    · exact keepCall (by simp) (keepW (by simp) (by simp) (I.words (128, _) (by simp)))
    · exact keepCall (by simp) (keepW (by simp) (by simp) (I.words (136, _) (by simp)))
    · exact keepCall (by simp) (keepW (by simp) (by simp) (I.words (328, _) (by simp)))
    · exact keepCall (by simp) (keepW (by simp) (by simp) (I.words (336, _) (by simp)))
    · exact keepCall (by simp) (keepW (by simp) (by simp) (I.words (344, _) (by simp)))

end NativeRustcVmArm.KeccakGkr.KeccakOpen

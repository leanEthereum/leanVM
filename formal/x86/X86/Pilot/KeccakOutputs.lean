module

public import X86.Pilot.Memset
public import X86.Pilot.PermuteAvx2
public import X86.Pilot.Permute
public import X86.Code.F.New_call_b9e235f4
public meta import X86.Code.F.New_call_b9e235f4
public meta import X86.Sym

/-!
# Pilot: `tables::keccak_outputs`'s task

The pool task of `keccak_outputs` (`crates/stable_prover/lean_vm_core/src/tables.rs`, `keccak_f_many` on each chunk of
64 states, `crates/keccak256/src/lanes.rs`) permutes four states at a time: it zeroes a 25-lane buffer (`memset`),
gathers lane `j` of the four states into it, runs `lanes::permute::<Avx2>` and scatters the lanes back. A group step
is three walks around the two calls, each callee's contract applied at its call (`group_step`): the four states, 200
bytes apart from R12, become Keccak-f[1600] of themselves. The group loop (`groups`) does it for every group of a
chunk, the remainder loop (`rems`) for its last one to three states, one `keccak_f` call each; the chunk loop
(`chunks`) runs both on every chunk of the task's range, from slots it keeps above RSP.
-/

namespace X86.Pilot.KeccakOutputs

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_b9e235f4
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

def cutsG : List Nat := [53, 114]

/-- A group step's state: the four states (region 0), the frame from 1024 below RSP (region 1), 32-byte aligned;
R14, RBX and R13 as the loop holds them. -/
def SG : SState :=
  (init [800, 2080] [(.rsp, .ptr 1 1024), (.r12, .ptr 0 0), (.r14, .ptr 0 200), (.rbx, .ptr 1 1184),
    (.r13, .ptr 1 1160)]).withAlign 1 5

-- To `memset`'s call: the buffer at RSP + 224, 800 bytes.
sym_walk gA := run code jumps cutsG 53 SG

-- To `permute`'s call: lane `j` of state `s` gathered at RSP + 224 + 32 j + 8 s.
sym_walk gB := run code jumps cutsG 59 SG

-- Back to the head or past the groups: the lanes scattered back.
sym_walk gC := run code jumps cutsG 83 SG

def permL : Label := "_RINvNtCsdMKr2rK1sPb_9keccak2565lanes7permuteNtNtB2_3x864Avx2EB4_"

theorem gA_ok : gA.S0.reg .rdi == some (.ptr 1 1248) && gA.S0.reg .rsi == some (.lit 0) &&
    gA.S0.reg .rdx == some (.lit 800) && gA.S0.reg .rsp == some (.ptr 1 1016) &&
    gA.S0.reg .r12 == some (.ptr 0 0) && gA.S0.reg .r14 == some (.ptr 0 200) &&
    gA.S0.reg .rbx == some (.ptr 1 1184) && gA.S0.reg .r13 == some (.ptr 1 1160) &&
    gA.S0.reg .rbp == some (.reg .rbp) && gA.S0.reg .r15 == some (.reg .r15) &&
    writesBelow gA.S0 [(1, 2080)] = true := by decide +kernel

theorem gB_loads : ((List.range 25).all fun j => (List.range 4).all fun s =>
      loadSym gB.S0.mem 1 (1248 + (32 * j + 8 * s)) 8 == .load 0 (200 * s + 8 * j) 8) = true := by decide +kernel

theorem gB_ok : gB.S0.reg .rdi == some (.ptr 1 1248) && gB.S0.reg .rsp == some (.ptr 1 1016) &&
    gB.S0.reg .r12 == some (.ptr 0 0) && gB.S0.reg .r14 == some (.ptr 0 200) &&
    gB.S0.reg .rbx == some (.ptr 1 1184) && gB.S0.reg .r13 == some (.ptr 1 1160) &&
    gB.S0.reg .rbp == some (.reg .rbp) && gB.S0.reg .r15 == some (.reg .r15) &&
    writesBelow gB.S0 [(1, 2080)] = true := by decide +kernel

theorem gC_loads : ((List.range 25).all fun j => (List.range 4).all fun s =>
      loadSym gC.S0.mem 0 (200 * s + 8 * j) 8 == .load 1 (1248 + (32 * j + 8 * s)) 8) = true := by decide +kernel

theorem gC_ok : (gC.S0.reg .r12 == some (.ptr 0 800) && gC.S0.reg .r14 == some (.ptr 0 1000) &&
    gC.S0.reg .rsp == some (.ptr 1 1024) && gC.S0.reg .rbx == some (.ptr 1 1184) &&
    gC.S0.reg .r13 == some (.ptr 1 1160) && gC.S0.reg .rbp == some (.reg .rbp) &&
    gC.S0.reg .r15 == some (.bin .add .W64 (.lit 18446744073709551612) (.reg .r15))) = true := by decide +kernel

theorem gC_wb : writesBelow gC.S0 [(0, 800), (1, 2080)] = true := by decide +kernel

theorem gA_ww : writesWithin gA.S0 [(1, 1016, 1024)] = true := by decide +kernel
theorem gB_ww : writesWithin gB.S0 [(1, 1016, 1024), (1, 1120, 2080)] = true := by decide +kernel
theorem gC_ww : writesWithin gC.S0 [(0, 0, 800), (1, 1120, 2080)] = true := by decide +kernel

section
variable [XHostV]

/-- What a group step needs of the frame `F`, the group `gp` and the tables, in memory `d`: data memory, apart, not
wrapping; the frame 32-byte aligned; the tables' bytes. -/
structure Mem (F gp : BitVec 64) (d : DataMem) : Prop where
  gMap : Mapped d gp 800
  gNw : NoWrap gp 800
  fMap : Mapped d F 2080
  fNw : NoWrap F 2080
  fAl : F.toNat % 2 ^ 5 = 0
  gF : Apart gp 800 F 2080
  rcAt : BytesAt d (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt d (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt d (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  gRc : Apart gp 800 (tbl rcL) 192
  gM0 : Apart gp 800 (tbl m0L) 32
  gM1 : Apart gp 800 (tbl m1L) 32
  fRc : Apart F 2080 (tbl rcL) 192
  fM0 : Apart F 2080 (tbl m0L) 32
  fM1 : Apart F 2080 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- The registers at a group's head: RSP 1024 above `F`, R12 the group, R14 its second state, RBX and R13 into the
frame. -/
structure Regs (F gp : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = F + BitVec.ofNat 64 1024
  r12 : d.regs.get64 .r12 = gp
  r14 : d.regs.get64 .r14 = gp + BitVec.ofNat 64 200
  rbx : d.regs.get64 .rbx = F + BitVec.ofNat 64 1184
  r13 : d.regs.get64 .r13 = F + BitVec.ofNat 64 1160
  df : d.df = false

/-- The environment of a group step's walk, returning to `ret`. -/
abbrev EG (F gp : BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(gp, 800), (F, 2080)] (fun _ => 0) ret

theorem wf_EG {F gp : BitVec 64} {m : MachineData} (hM : Mem F gp m.dmem) (ret : BitVec 64) : (EG F gp m ret).WF :=
  Env.wf_of ⟨⟨hM.gMap, hM.gNw⟩, ⟨hM.fMap, hM.fNw⟩, trivial⟩ (by simp [hM.gF])

theorem match_SG {F gp : BitVec 64} {m : MachineData} (hM : Mem F gp m.dmem) (hR : Regs F gp m) (ret : BitVec 64) :
    Match (EG F gp m ret) SG m := by
  have h0 : Match (EG F gp m ret) (init [800, 2080] [(.rsp, .ptr 1 1024), (.r12, .ptr 0 0), (.r14, .ptr 0 200),
      (.rbx, .ptr 1 1184), (.r13, .ptr 1 1160)]) m :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hR.rsp.trans (by rfl), hR.r12.trans (BitVec.add_zero _).symm, hR.r14.trans (by rfl), hR.rbx.trans (by rfl),
        hR.r13.trans (by rfl), trivial⟩ trivial trivial trivial
  exact h0.withAlign (r := 1) (k := 5) hM.fAl

theorem mem_of_sameOutside {F gp : BitVec 64} {d d' : DataMem} (hM : Mem F gp d)
    (hs : SameOutside d d' fun p => InRange gp 800 p ∨ InRange F 2080 p) (hk : Kept d d') : Mem F gp d' := by
  have g0 := hM.gNw
  have f0 := hM.fNw
  have r0 := hM.rcNw
  have h0 := hM.m0Nw
  have h1 := hM.m1Nw
  have a1 := hM.gRc
  have a2 := hM.gM0
  have a3 := hM.gM1
  have a4 := hM.fRc
  have a5 := hM.fM0
  have a6 := hM.fM1
  unfold NoWrap at g0 f0 r0 h0 h1
  unfold Apart at a1 a2 a3 a4 a5 a6
  refine { hM with gMap := hM.gMap.of_kept hk, fMap := hM.fMap.of_kept hk, rcAt := ?_, m0At := ?_, m1At := ?_ }
  · exact hM.rcAt.of_sameOutside hs fun i hi => by
      rw [rcBytes_length] at hi; range_omega
  · exact hM.m0At.of_sameOutside hs fun i hi => by
      rw [show (maskBytes 1).length = 32 by decide] at hi; range_omega
  · exact hM.m1At.of_sameOutside hs fun i hi => by
      rw [show (maskBytes 7).length = 32 by decide] at hi; range_omega

omit [XHostV] in
theorem add_ofNat (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- A walk that writes only the frame changes only the frame. -/
theorem frame_of_walk1 {F gp : BitVec 64} {d d' : MachineData} {S : SState} {ret : BitVec 64}
    (hM : Mem F gp d.dmem) (hm : Match (EG F gp d ret) S d') (hw : writesBelow S [(1, 2080)] = true) :
    SameOutside d.dmem d'.dmem (InRange F 2080) := by
  have f0 := hM.fNw
  unfold NoWrap at f0
  refine (hm.sameOutside_below (wf_EG hM ret) hw).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  simp only [EG, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  exact (inRange_iff (by omega)).mpr ⟨h1, h2⟩

/-- The frame's writes of a walk stay in the frame. -/
theorem frame_of_walk {F gp : BitVec 64} {d d' : MachineData} {S : SState} {ret : BitVec 64}
    (hM : Mem F gp d.dmem) (hm : Match (EG F gp d ret) S d') (hw : writesBelow S [(0, 800), (1, 2080)] = true) :
    SameOutside d.dmem d'.dmem fun p => InRange gp 800 p ∨ InRange F 2080 p := by
  have g0 := hM.gNw
  have f0 := hM.fNw
  unfold NoWrap at g0 f0
  refine (hm.sameOutside_below (wf_EG hM ret) hw).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [EG, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact .inl ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)
  · simp only [EG, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact .inr ((inRange_iff (by omega)).mpr ⟨h1, h2⟩)

omit [XHostV] in
theorem writesBelow_mono {S : SState} (h : writesBelow S [(1, 2080)] = true) :
    writesBelow S [(0, 800), (1, 2080)] = true := by
  simp only [writesBelow, List.all_eq_true, List.any_eq_true] at h ⊢
  intro w hw
  obtain ⟨p, hp, hpw⟩ := h w hw
  exact ⟨p, List.mem_cons_of_mem _ hp, hpw⟩

/-- The frame but the slots `[1024, 1120)`, RSP's first 96 bytes, which the group loop leaves to the chunk loop. -/
def Lo (F : BitVec 64) (p : BitVec 64) : Prop := InRange F 1024 p ∨ InRange (F + BitVec.ofNat 64 1120) 960 p

omit [XHostV] in
theorem lo_of {F p : BitVec 64} (hF : NoWrap F 2080) {lo hi : Nat} (h1 : F.toNat + lo ≤ p.toNat)
    (h2 : p.toNat < F.toNat + hi) (hle : hi ≤ 1024 ∨ (1120 ≤ lo ∧ hi ≤ 2080)) : Lo F p := by
  unfold NoWrap at hF
  rcases hle with hle | ⟨hlo, hhi⟩
  · exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · refine .inr ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr ?_)
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

omit [XHostV] in
theorem lo_of_inRange {F p : BitVec 64} (hF : NoWrap F 2080) {o n : Nat} (h : InRange (F + BitVec.ofNat 64 o) n p)
    (hn : 0 < n) (hle : o + n ≤ 1024 ∨ (1120 ≤ o ∧ o + n ≤ 2080)) : Lo F p := by
  have hF' := hF
  unfold NoWrap at hF'
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  exact lo_of (hi := o + n) hF h.1 (by omega) (by omega)

omit [XHostV] in
theorem frame_of_lo {F p : BitVec 64} (hF : NoWrap F 2080) (h : Lo F p) : InRange F 2080 p :=
  h.elim (fun h => h.mono (by omega)) fun h => h.widen (by omega) hF (by omega)

/-- A walk whose writes `writesWithin` places in the frame but the slots changes only that. -/
theorem frame_lo {F gp : BitVec 64} {d d' : MachineData} {S : SState} {ret : BitVec 64} (hM : Mem F gp d.dmem)
    (hm : Match (EG F gp d ret) S d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hlim : lim.all (fun p => p.1 == 1 && (decide (p.2.2 ≤ 1024) || (decide (1120 ≤ p.2.1) && decide (p.2.2 ≤ 2080)))) =
      true) : SameOutside d.dmem d'.dmem (Lo F) := by
  refine (hm.sameOutside_within (wf_EG hM ret) hw).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => ?_
  have h := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hr, hle⟩ := h
  rw [hr] at hbq
  simp only [EG, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  exact lo_of hM.fNw h1 h2 hle

/-- A walk whose writes `writesWithin` places in the group and the frame but the slots changes only those. -/
theorem frame_out {F gp : BitVec 64} {d d' : MachineData} {S : SState} {ret : BitVec 64} (hM : Mem F gp d.dmem)
    (hm : Match (EG F gp d ret) S d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hlim : lim.all (fun p => (p.1 == 0 && decide (p.2.2 ≤ 800)) ||
      (p.1 == 1 && (decide (p.2.2 ≤ 1024) || (decide (1120 ≤ p.2.1) && decide (p.2.2 ≤ 2080))))) = true) :
    SameOutside d.dmem d'.dmem fun p => InRange gp 800 p ∨ Lo F p := by
  have g0 := hM.gNw
  unfold NoWrap at g0
  refine (hm.sameOutside_within (wf_EG hM ret) hw).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => ?_
  have h := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr] at hbq
    simp only [EG, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
  · rw [hr] at hbq
    simp only [EG, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hbq
    obtain ⟨rfl, rfl⟩ := hbq
    exact .inr (lo_of hM.fNw h1 h2 hle)

omit [XHostV] in
theorem gB_wb : writesBelow gB.S0 [(1, 2080)] = true := by decide +kernel

theorem gB_frame {F gp : BitVec 64} {d d' : MachineData} {ret : BitVec 64} (hM : Mem F gp d.dmem)
    (hm : Match (EG F gp d ret) gB.S0 d') : SameOutside d.dmem d'.dmem (InRange F 2080) :=
  frame_of_walk1 hM hm gB_wb

/-- **A group step**: from the group loop's head, the four states 200 bytes apart from R12 become Keccak-f[1600] of
themselves; R12 and R14 move to the next group, R15 four down; only the group and the frame change. -/
theorem group_step {k : Nat} (hp : Placed code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {F gp : BitVec 64} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 53))
    (hM : Mem F gp st.data.dmem) (hR : Regs F gp st.data) :
    Eventually (stepX) (fun st' => ((st'.pc = Host.addrOf (k + 53) ∧ st'.data.regs.get64 .r15 ≠ 0) ∨
      (st'.pc = Host.addrOf (k + 114) ∧ st'.data.regs.get64 .r15 = 0)) ∧
      (∀ s < 4, ∀ j < 25, word st'.data.dmem (gp + BitVec.ofNat 64 (200 * s + 8 * j)) =
        (lane (keccakF1600 (lanesAt st.data.dmem (gp + BitVec.ofNat 64 (200 * s)))) j).toBitVec) ∧
      Regs F (gp + BitVec.ofNat 64 800) st'.data ∧
      st'.data.regs.get64 .r15 = BitVec.ofNat 64 18446744073709551612 + st.data.regs.get64 .r15 ∧
      st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp ∧
      SameOutside st.data.dmem st'.data.dmem (fun p => InRange gp 800 p ∨ Lo F p) ∧
      Kept st.data.dmem st'.data.dmem) st := by
  have g0 := hM.gNw
  have f0 := hM.fNw
  have gF := hM.gF
  have fal := hM.fAl
  unfold NoWrap at g0 f0
  unfold Apart at gF
  -- To `memset`'s call.
  have hwfA := wf_EG hM (Host.addrOf (k + 59)).toBitVec
  have hA := gA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩, hA6⟩, hA7⟩, hA8⟩, hA9⟩, hA15⟩, hA10⟩ := hA
  refine walk_then hp gA hwfA (by walk_ret) hpc (match_SG hM hR _) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwfA
  have hf1 : SameOutside st.data.dmem st1.data.dmem (Lo F) := frame_lo hM hm1 gA_ww (by decide)
  have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hA4).trans (eval_ptr rfl 1016)
  have hpreS : Memset.Pre st1.data := by
    have hd : Memset.dst st1.data = F + BitVec.ofNat 64 1248 := (hm1.regs .rdi _ hA1).trans (eval_ptr rfl 1248)
    have hn : Memset.len st1.data = 800 := by
      unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hA3]; rfl
    have hz : Memset.zone st1.data = F + BitVec.ofNat 64 976 := by
      unfold Memset.zone
      rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
        BitVec.add_sub_cancel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans hR.df⟩ <;> try simp only [hd, hn, hz]
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · range_omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf hpc1 hms hpreS fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨-, -, hf2, hsv2⟩ := hQ
  have hd1 : Memset.dst st1.data = F + BitVec.ofNat 64 1248 := (hm1.regs .rdi _ hA1).trans (eval_ptr rfl 1248)
  have hn1 : Memset.len st1.data = 800 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hA3]; rfl
  have hz1 : Memset.zone st1.data = F + BitVec.ofNat 64 976 := by
    unfold Memset.zone
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  rw [hd1, hn1, hz1] at hf2
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hfA : SameOutside st.data.dmem st2.data.dmem (Lo F) :=
    (hf1.trans hf2).mono fun q h => h.elim id fun h => h.elim
      (fun h => lo_of_inRange hM.fNw h (by decide) (by omega)) (fun h => lo_of_inRange hM.fNw h (by decide) (by omega))
  have hM2 := mem_of_sameOutside hM (hfA.mono fun q h => .inr (frame_of_lo hM.fNw h)) hk2
  have hR2 : Regs F gp st2.data :=
    ⟨hsp2.trans (by rw [hsp1, add_ofNat]),
      (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ hA5).trans (eval_ptr rfl 0) |>.trans
      (BitVec.add_zero _)), (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ hA6).trans (eval_ptr rfl 200)),
      (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hA7).trans (eval_ptr rfl 1184)),
      (hsv2.1 .r13 rfl).trans ((hm1.regs .r13 _ hA8).trans (eval_ptr rfl 1160)), hsv2.2.2.trans (hm1.df.trans hR.df)⟩
  have h15_2 : st2.data.regs.get64 .r15 = st.data.regs.get64 .r15 := (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ hA15)
  have hbp2 : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp := (hsv2.1 .rbp rfl).trans (hm1.regs .rbp _ hA9)
  -- To `permute`'s call.
  have hwfB := wf_EG hM2 (Host.addrOf (k + 83)).toBitVec
  have hB := gB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hB6⟩, hB7⟩, hB15⟩, hB8⟩ := hB
  have hBl := gB_loads
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hBl
  refine walk_then hp gB hwfB (by walk_ret) hpc2 (match_SG hM2 hR2 _) ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  have hk3 : Kept st.data.dmem st3.data.dmem := hk2.trans (hm3.kept hwfB)
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (Lo F) := frame_lo hM2 hm3 gB_ww (by decide)
  have hM3 := mem_of_sameOutside hM2 (hf3.mono fun q h => .inr (frame_of_lo hM.fNw h)) (hm3.kept hwfB)
  have hsp3 : rspOf st3.data = F + BitVec.ofNat 64 1016 := (hm3.regs .rsp _ hB2).trans (eval_ptr rfl 1016)
  have ha3 : X86.Pilot.KeccakF.a st3.data = F + BitVec.ofNat 64 1248 := (hm3.regs .rdi _ hB1).trans (eval_ptr rfl 1248)
  have hG3 : PermuteAvx2.G st3.data = F + BitVec.ofNat 64 176 := by
    unfold PermuteAvx2.G
    rw [hsp3, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 176 + BitVec.ofNat 64 840 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have r0 := hM.rcNw
  have h0n := hM.m0Nw
  have h1n := hM.m1Nw
  have a4 := hM.fRc
  have a5 := hM.fM0
  have a6 := hM.fM1
  unfold NoWrap at r0 h0n h1n
  unfold Apart at a4 a5 a6
  have hpreP : PermuteAvx2.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hM3.rcAt, hM3.rcNw, hM3.m0At, hM3.m0Nw, hM3.m0Al, hM3.m1At, hM3.m1Nw, hM3.m1Al,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hM3.rcM0, hM3.rcM1, hM3.m0M1⟩ <;> try simp only [ha3, hG3]
    · exact hM3.fMap.shift (by omega)
    · exact hM3.fNw.shift (by omega) (by omega)
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp3, toNat_add_ofNat _ _ (by omega)]; omega
    · exact hM3.fMap.shift (by omega)
    · exact hM3.fNw.shift (by omega) (by omega)
    all_goals range_omega
  refine call_leaf hpc3 hpm hpreP fun st4 hpc4 hsp4 hQ => ?_
  obtain ⟨hout, hf4, hsv4⟩ := hQ
  rw [ha3, hG3] at hf4
  simp only [ha3] at hout
  have hAt : ∀ s < 4, PermuteAvx2.At st3.data s = lanesAt st.data.dmem (gp + BitVec.ofNat 64 (200 * s)) := by
    intro s hs
    unfold PermuteAvx2.At lanesAt
    congr 1
    funext j
    congr 1
    rw [ha3, add_ofNat, add_ofNat, hm3.word hwfB (r := 1) rfl rfl (by have := j.isLt; omega),
      hBl j.val j.isLt s hs, show (Sym.load 0 (200 * s + 8 * j.val) 8).eval (EG F gp st2.data _) =
        (EG F gp st2.data (Host.addrOf (k + 83)).toBitVec).load 0 (200 * s + 8 * j.val) 8 from rfl,
      load_eq (r := 0) rfl hM2.gMap (by have := j.isLt; omega)]
    exact hfA.word fun t ht h => absurd (frame_of_lo hM.fNw h) (by have := j.isLt; range_omega)
  have hk4 : Kept st.data.dmem st4.data.dmem := hk3.trans hsv4.2.1
  have hf34 : SameOutside st3.data.dmem st4.data.dmem (Lo F) :=
    hf4.mono fun q h => h.elim (fun h => lo_of_inRange hM.fNw h (by decide) (by omega))
      (fun h => lo_of_inRange hM.fNw h (by decide) (by omega))
  have hM4 := mem_of_sameOutside hM3 (hf34.mono fun q h => .inr (frame_of_lo hM.fNw h)) hsv4.2.1
  have hR4 : Regs F gp st4.data :=
    ⟨hsp4.trans (by rw [hsp3, add_ofNat]),
      (hsv4.1 .r12 rfl).trans ((hm3.regs .r12 _ hB3).trans (eval_ptr rfl 0) |>.trans
      (BitVec.add_zero _)), (hsv4.1 .r14 rfl).trans ((hm3.regs .r14 _ hB4).trans (eval_ptr rfl 200)),
      (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hB5).trans (eval_ptr rfl 1184)),
      (hsv4.1 .r13 rfl).trans ((hm3.regs .r13 _ hB6).trans (eval_ptr rfl 1160)), hsv4.2.2.trans (hm3.df.trans hR2.df)⟩
  have h15_4 : st4.data.regs.get64 .r15 = st.data.regs.get64 .r15 :=
    (hsv4.1 .r15 rfl).trans ((hm3.regs .r15 _ hB15).trans h15_2)
  have hbp4 : st4.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (hsv4.1 .rbp rfl).trans ((hm3.regs .rbp _ hB7).trans hbp2)
  -- Back to the head or past the groups.
  have hwfC := wf_EG hM4 0
  have hC := gC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨hC1, hC2⟩, hC3⟩, hC4⟩, hC5⟩, hC6⟩, hC7⟩ := hC
  have hCl := gC_loads
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hCl
  have fin : ∀ st5 : MachineState, Match (EG F gp st4.data 0) gC.S0 st5.data →
      ((st5.pc = Host.addrOf (k + 53) ∧ BitVec.ofNat 64 18446744073709551612 + st4.data.regs.get64 .r15 ≠ 0) ∨
        (st5.pc = Host.addrOf (k + 114) ∧ BitVec.ofNat 64 18446744073709551612 + st4.data.regs.get64 .r15 = 0)) →
      ((st5.pc = Host.addrOf (k + 53) ∧ st5.data.regs.get64 .r15 ≠ 0) ∨
        (st5.pc = Host.addrOf (k + 114) ∧ st5.data.regs.get64 .r15 = 0)) ∧
      (∀ s < 4, ∀ j < 25, word st5.data.dmem (gp + BitVec.ofNat 64 (200 * s + 8 * j)) =
        (lane (keccakF1600 (lanesAt st.data.dmem (gp + BitVec.ofNat 64 (200 * s)))) j).toBitVec) ∧
      Regs F (gp + BitVec.ofNat 64 800) st5.data ∧
      st5.data.regs.get64 .r15 = BitVec.ofNat 64 18446744073709551612 + st.data.regs.get64 .r15 ∧
      st5.data.regs.get64 .rbp = st.data.regs.get64 .rbp ∧
      SameOutside st.data.dmem st5.data.dmem (fun p => InRange gp 800 p ∨ Lo F p) ∧
      Kept st.data.dmem st5.data.dmem := by
    intro st5 hm5 hpc5
    have hf5 := frame_out hM4 hm5 gC_ww (by decide)
    have h15 : st5.data.regs.get64 .r15 = BitVec.ofNat 64 18446744073709551612 + st4.data.regs.get64 .r15 := by
      rw [hm5.regs .r15 _ hC7]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, EG, Env.ofMachine]
    refine ⟨by rw [h15]; exact hpc5, fun s hs j hj => ?_,
      ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hk4.trans (hm5.kept hwfC)⟩
    · rw [hm5.word hwfC (r := 0) rfl rfl (by omega), hCl j hj s hs,
        show (Sym.load 1 (1248 + (32 * j + 8 * s)) 8).eval (EG F gp st4.data 0) =
          (EG F gp st4.data 0).load 1 (1248 + (32 * j + 8 * s)) 8 from rfl,
        load_eq (r := 1) rfl hM4.fMap (by omega), ← add_ofNat, hout s hs j hj, hAt s hs]
    · exact (hm5.regs .rsp _ hC3).trans (eval_ptr rfl 1024)
    · exact (hm5.regs .r12 _ hC1).trans (eval_ptr rfl 800)
    · exact (hm5.regs .r14 _ hC2).trans ((eval_ptr rfl 1000).trans (by rw [add_ofNat]))
    · exact (hm5.regs .rbx _ hC4).trans (eval_ptr rfl 1184)
    · exact (hm5.regs .r13 _ hC5).trans (eval_ptr rfl 1160)
    · exact hm5.df.trans hR4.df
    · rw [h15, h15_4]
    · exact (hm5.regs .rbp _ hC6).trans hbp4
    · have h4 : SameOutside st.data.dmem st4.data.dmem (Lo F) :=
        ((hfA.trans hf3).trans hf34).mono fun q h => h.elim (fun h => h.elim id id) id
      exact (h4.trans hf5).mono fun q h => h.elim .inr id
  refine walk_then hp gC hwfC (by walk_ret) hpc4 (match_SG hM4 hR4 0)
    ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (fin st5 hm5 (.inl ⟨hpc5, by walk_conds at hc5; exact hc5⟩)),
      fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (fin st5 hm5 (.inr ⟨hpc5, by walk_conds at hc5; exact hc5⟩)), trivial⟩

/-- What the group loop needs of the frame `F`, the `n` groups from `gp` and the tables: `Mem`, for all groups. -/
structure MemN (F gp : BitVec 64) (n : Nat) (d : DataMem) : Prop where
  gMap : Mapped d gp (800 * n)
  gNw : NoWrap gp (800 * n)
  fMap : Mapped d F 2080
  fNw : NoWrap F 2080
  fAl : F.toNat % 2 ^ 5 = 0
  gF : Apart gp (800 * n) F 2080
  rcAt : BytesAt d (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt d (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt d (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  gRc : Apart gp (800 * n) (tbl rcL) 192
  gM0 : Apart gp (800 * n) (tbl m0L) 32
  gM1 : Apart gp (800 * n) (tbl m1L) 32
  fRc : Apart F 2080 (tbl rcL) 192
  fM0 : Apart F 2080 (tbl m0L) 32
  fM1 : Apart F 2080 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- Group `g`'s `Mem`. -/
theorem MemN.group {F gp : BitVec 64} {n : Nat} {d : DataMem} (h : MemN F gp n d) {g : Nat} (hg : g < n) :
    Mem F (gp + BitVec.ofNat 64 (800 * g)) d := by
  have g0 := h.gNw
  have a0 := h.gF
  have a1 := h.gRc
  have a2 := h.gM0
  have a3 := h.gM1
  have r0 := h.rcNw
  have h0 := h.m0Nw
  have h1 := h.m1Nw
  have f0 := h.fNw
  unfold NoWrap at g0 r0 h0 h1 f0
  unfold Apart at a0 a1 a2 a3
  exact { h with
    gMap := h.gMap.shift (by omega)
    gNw := h.gNw.shift (by omega) (by omega)
    gF := by range_omega
    gRc := by range_omega
    gM0 := by range_omega
    gM1 := by range_omega }

theorem MemN.of_sameOutside {F gp : BitVec 64} {n : Nat} {d d' : DataMem} (hM : MemN F gp n d)
    (hs : SameOutside d d' fun p => InRange gp (800 * n) p ∨ InRange F 2080 p) (hk : Kept d d') : MemN F gp n d' := by
  have g0 := hM.gNw
  have f0 := hM.fNw
  have r0 := hM.rcNw
  have h0 := hM.m0Nw
  have h1 := hM.m1Nw
  have a1 := hM.gRc
  have a2 := hM.gM0
  have a3 := hM.gM1
  have a4 := hM.fRc
  have a5 := hM.fM0
  have a6 := hM.fM1
  unfold NoWrap at g0 f0 r0 h0 h1
  unfold Apart at a1 a2 a3 a4 a5 a6
  refine { hM with gMap := hM.gMap.of_kept hk, fMap := hM.fMap.of_kept hk, rcAt := ?_, m0At := ?_, m1At := ?_ }
  · exact hM.rcAt.of_sameOutside hs fun i hi => by rw [rcBytes_length] at hi; range_omega
  · exact hM.m0At.of_sameOutside hs fun i hi => by rw [show (maskBytes 1).length = 32 by decide] at hi; range_omega
  · exact hM.m1At.of_sameOutside hs fun i hi => by rw [show (maskBytes 7).length = 32 by decide] at hi; range_omega

/-- The group loop's head, `g` of the `n` groups from `gp` done, against the machine `m` at its first head: the
states before `4 g` are Keccak-f[1600] of `m`'s, the others `m`'s. -/
structure GHead (k : Nat) (m : MachineData) (F gp : BitVec 64) (n g : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 53)
  lt : g < n
  regs : Regs F (gp + BitVec.ofNat 64 (800 * g)) st.data
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (4 * (n - g))
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  done : ∀ t < 4 * g, ∀ j < 25, word st.data.dmem (gp + BitVec.ofNat 64 (200 * t + 8 * j)) =
    (lane (keccakF1600 (lanesAt m.dmem (gp + BitVec.ofNat 64 (200 * t)))) j).toBitVec
  rest : ∀ t, 4 * g ≤ t → t < 4 * n → ∀ j < 25, word st.data.dmem (gp + BitVec.ofNat 64 (200 * t + 8 * j)) =
    word m.dmem (gp + BitVec.ofNat 64 (200 * t + 8 * j))
  frame : SameOutside m.dmem st.data.dmem fun p => InRange gp (800 * n) p ∨ Lo F p
  kept : Kept m.dmem st.data.dmem

/-- The groups done. -/
structure GDone (k : Nat) (m : MachineData) (F gp : BitVec 64) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 114)
  regs : Regs F (gp + BitVec.ofNat 64 (800 * n)) st.data
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  done : ∀ t < 4 * n, ∀ j < 25, word st.data.dmem (gp + BitVec.ofNat 64 (200 * t + 8 * j)) =
    (lane (keccakF1600 (lanesAt m.dmem (gp + BitVec.ofNat 64 (200 * t)))) j).toBitVec
  frame : SameOutside m.dmem st.data.dmem fun p => InRange gp (800 * n) p ∨ Lo F p
  kept : Kept m.dmem st.data.dmem

/-- **One turn of the group loop.** -/
theorem group_turn {k : Nat} (hp : Placed code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {m : MachineData} {F gp : BitVec 64} {n : Nat} (hn : 4 * n < 2 ^ 64) (hM : MemN F gp n m.dmem) {g : Nat}
    (st : MachineState) (hH : GHead k m F gp n g st) :
    Eventually (stepX) (fun st' => (g + 1 < n ∧ GHead k m F gp n (g + 1) st') ∨
      (g + 1 = n ∧ GDone k m F gp n st')) st := by
  have hlt := hH.lt
  have g0 := hM.gNw
  have f0 := hM.fNw
  have aF := hM.gF
  unfold NoWrap at g0 f0
  unfold Apart at aF
  have hMs : MemN F gp n st.data.dmem :=
    hM.of_sameOutside (hH.frame.mono fun q h => h.elim .inl fun h => .inr (frame_of_lo hM.fNw h)) hH.kept
  refine Eventually.mono (group_step hp hms hpm st hH.pc (hMs.group hlt) hH.regs)
    fun st' ⟨hbr, hw, hR', h15, hbp, hf, hk⟩ => ?_
  have hr15 : st'.data.regs.get64 .r15 = BitVec.ofNat 64 (4 * (n - (g + 1))) := by
    rw [h15, hH.r15]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hlanes : ∀ s < 4, lanesAt st.data.dmem (gp + BitVec.ofNat 64 (800 * g) + BitVec.ofNat 64 (200 * s)) =
      lanesAt m.dmem (gp + BitVec.ofNat 64 (200 * (4 * g + s))) := by
    intro s hs
    unfold lanesAt
    congr 1
    funext j
    congr 1
    rw [add_ofNat, add_ofNat, add_ofNat, show 800 * g + (200 * s + 8 * j.val) = 200 * (4 * g + s) + 8 * j.val by omega]
    exact hH.rest _ (by omega) (by omega) j.val j.isLt
  have hdone : ∀ t < 4 * (g + 1), ∀ j < 25, word st'.data.dmem (gp + BitVec.ofNat 64 (200 * t + 8 * j)) =
      (lane (keccakF1600 (lanesAt m.dmem (gp + BitVec.ofNat 64 (200 * t)))) j).toBitVec := by
    intro t ht j hj
    by_cases hold : t < 4 * g
    · rw [hf.word fun i hi => by unfold Lo; range_omega]
      exact hH.done t hold j hj
    · have hw' := hw (t - 4 * g) (by omega) j hj
      rw [add_ofNat, show 800 * g + (200 * (t - 4 * g) + 8 * j) = 200 * t + 8 * j by omega, hlanes _ (by omega),
        show 4 * g + (t - 4 * g) = t by omega] at hw'
      exact hw'
  have hframe : SameOutside m.dmem st'.data.dmem fun p => InRange gp (800 * n) p ∨ Lo F p :=
    (hH.frame.trans hf).mono fun q h => h.elim id fun h => h.elim
      (fun h => .inl (h.widen (by omega) hM.gNw (by omega))) .inr
  rcases hbr with ⟨hpc', hne⟩ | ⟨hpc', heq⟩
  · have hg1 : g + 1 < n := by
      rcases Nat.lt_or_ge (g + 1) n with h | h
      · exact h
      · exact absurd (by rw [hr15, show n - (g + 1) = 0 by omega]; rfl) hne
    refine .inl ⟨hg1, ⟨hpc', hg1, by rw [show 800 * (g + 1) = 800 * g + 800 by omega, ← add_ofNat]; exact hR',
      hr15, hbp.trans hH.rbp, hdone, fun t ht1 ht2 j hj => ?_, hframe, hH.kept.trans hk⟩⟩
    rw [hf.word fun i hi => by unfold Lo; range_omega]
    exact hH.rest t (by omega) ht2 j hj
  · have hg1 : g + 1 = n := by
      rw [hr15] at heq
      have := congrArg BitVec.toNat heq
      have h4 : 4 * (n - (g + 1)) < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4, show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    refine .inr ⟨hg1, hpc', by rw [← hg1, show 800 * (g + 1) = 800 * g + 800 by omega, ← add_ofNat]; exact hR',
      hbp.trans hH.rbp, hg1 ▸ hdone, hframe, hH.kept.trans hk⟩

/-- **The group loop**: from its head with no group done, the `n` groups' states are Keccak-f[1600] of themselves. -/
theorem groups {k : Nat} (hp : Placed code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {m : MachineData} {F gp : BitVec 64} {n : Nat} (hn : 4 * n < 2 ^ 64) (hM : MemN F gp n m.dmem)
    (st : MachineState) (h0 : GHead k m F gp n 0 st) : Eventually (stepX) (GDone k m F gp n) st :=
  Sym.loop (Q := GDone k m F gp n) (fun j st => ∃ g, j = n - g ∧ GHead k m F gp n g st)
    (fun _ st ⟨g, hj, hH⟩ => Eventually.mono (group_turn hp hms hpm hn hM st hH) fun st' h =>
      h.elim (fun ⟨hg, hH'⟩ => .inr ⟨n - (g + 1), by omega, g + 1, rfl, hH'⟩) fun ⟨_, hD⟩ => .inl hD)
    ⟨0, rfl, h0⟩

/-! ## The remainder: one to three states, one `keccak_f` call each -/

def cutsR : List Nat := [123, 130]

/-- At the remainder loop's head: the current state (region 0), the frame (region 1). -/
def SR : SState := init [200, 2080] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 1024)]

/-- Back from `keccak_f`: R15 the next state. -/
def SR2 : SState := init [200, 2080] [(.r15, .ptr 0 200), (.rsp, .ptr 1 1024)]

-- To `keccak_f`'s call.
sym_walk rA := run code jumps cutsR 123 SR

-- To the next state, or past the last.
sym_walk rB := run code jumps cutsR 127 SR2

def kfL : Label := "_RNvCsdMKr2rK1sPb_9keccak2568keccak_f"

omit [XHostV] in
theorem rA_ok : (rA.S0.reg .rdi == some (.ptr 0 0) && rA.S0.reg .r15 == some (.ptr 0 200) &&
    rA.S0.reg .rsp == some (.ptr 1 1016) && rA.S0.reg .r14 == some (.reg .r14) &&
    rA.S0.reg .rbx == some (.reg .rbx) && rA.S0.reg .r13 == some (.reg .r13) &&
    rA.S0.reg .rbp == some (.reg .rbp)) = true := by decide +kernel

omit [XHostV] in
theorem rA_ww : writesWithin rA.S0 [(1, 1016, 1024)] = true := by decide +kernel

omit [XHostV] in
theorem rB_ok : (rB.S0.reg .rdi == some (.ptr 0 200) && rB.S0.reg .rsp == some (.ptr 1 1024) &&
    rB.S0.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551416) (.reg .r14)) &&
    rB.S0.reg .rbx == some (.reg .rbx) && rB.S0.reg .r13 == some (.reg .r13) &&
    rB.S0.reg .rbp == some (.reg .rbp)) = true := by decide +kernel

omit [XHostV] in
theorem rB_mem : rB.S0.mem = [] := by decide +kernel

/-- What the remainder loop needs of the frame `F`, the `r` states from `rb` and the round constants. -/
structure MemR (F rb : BitVec 64) (r : Nat) (d : DataMem) : Prop where
  sMap : Mapped d rb (200 * r)
  sNw : NoWrap rb (200 * r)
  fMap : Mapped d F 2080
  fNw : NoWrap F 2080
  sF : Apart rb (200 * r) F 2080
  rcAt : BytesAt d (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  sRc : Apart rb (200 * r) (tbl rcL) 192
  fRc : Apart F 2080 (tbl rcL) 192

/-- The remainder loop's head, `q` of the `r` states from `rb` done, against the machine `m` at its first head. -/
structure RHead (k : Nat) (m : MachineData) (F rb : BitVec 64) (r q : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 123)
  lt : q < r
  rdi : st.data.regs.get64 .rdi = rb + BitVec.ofNat 64 (200 * q)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (200 * (r - q))
  rsp : rspOf st.data = F + BitVec.ofNat 64 1024
  rbx : st.data.regs.get64 .rbx = m.regs.get64 .rbx
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .r13
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  df : st.data.df = m.df
  done : ∀ t < q, ∀ j < 25, word st.data.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j)) =
    (lane (keccakF1600 (lanesAt m.dmem (rb + BitVec.ofNat 64 (200 * t)))) j).toBitVec
  rest : ∀ t, q ≤ t → t < r → ∀ j < 25, word st.data.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j)) =
    word m.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j))
  frame : SameOutside m.dmem st.data.dmem fun p => InRange rb (200 * r) p ∨ Lo F p
  kept : Kept m.dmem st.data.dmem

/-- The remainder done. -/
structure RDone (k : Nat) (m : MachineData) (F rb : BitVec 64) (r : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 130)
  rsp : rspOf st.data = F + BitVec.ofNat 64 1024
  rbx : st.data.regs.get64 .rbx = m.regs.get64 .rbx
  r13 : st.data.regs.get64 .r13 = m.regs.get64 .r13
  rbp : st.data.regs.get64 .rbp = m.regs.get64 .rbp
  df : st.data.df = m.df
  done : ∀ t < r, ∀ j < 25, word st.data.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j)) =
    (lane (keccakF1600 (lanesAt m.dmem (rb + BitVec.ofNat 64 (200 * t)))) j).toBitVec
  frame : SameOutside m.dmem st.data.dmem fun p => InRange rb (200 * r) p ∨ Lo F p
  kept : Kept m.dmem st.data.dmem

/-- The environment of a remainder walk: the current state, the frame. -/
abbrev ER (F cur : BitVec 64) (d : MachineData) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(cur, 200), (F, 2080)] (fun _ => 0) ret

/-- **One turn of the remainder loop**: the current state becomes Keccak-f[1600] of itself. -/
theorem rem_turn {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    {m : MachineData} {F rb : BitVec 64} {r : Nat} (hM : MemR F rb r m.dmem) {q : Nat} (st : MachineState)
    (hH : RHead k m F rb r q st) :
    Eventually (stepX) (fun st' => (q + 1 < r ∧ RHead k m F rb r (q + 1) st') ∨
      (q + 1 = r ∧ RDone k m F rb r st')) st := by
  have hlt := hH.lt
  have s0 := hM.sNw
  have f0 := hM.fNw
  have r0 := hM.rcNw
  have aF := hM.sF
  have aR := hM.sRc
  have aFR := hM.fRc
  unfold NoWrap at s0 f0 r0
  unfold Apart at aF aR aFR
  have hk0 : Kept m.dmem st.data.dmem := hH.kept
  obtain ⟨cur, hcur⟩ : ∃ c, c = rb + BitVec.ofNat 64 (200 * q) := ⟨_, rfl⟩
  have hc0 : cur.toNat = rb.toNat + 200 * q := by rw [hcur, toNat_add_ofNat _ _ (by omega)]
  have hcNw : NoWrap cur 200 := by unfold NoWrap; omega
  have hcF : Apart cur 200 F 2080 := by unfold Apart; omega
  have hwf : ∀ (d : MachineData) (ret : BitVec 64), Kept m.dmem d.dmem → (ER F cur d ret).WF := fun d ret hk =>
    Env.wf_of ⟨⟨hcur ▸ (hM.sMap.shift (by omega)).of_kept hk, hcNw⟩, ⟨hM.fMap.of_kept hk, hM.fNw⟩, trivial⟩
      (by simp [hcF])
  have hm0 : Match (ER F cur st.data (Host.addrOf (k + 127)).toBitVec) SR st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hH.rdi.trans (hcur.symm.trans ((BitVec.add_zero _).symm.trans
      (eval_ptr rfl 0).symm)), hH.rsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hA := rA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩, hA6⟩, hA7⟩ := hA
  refine walk_then hp rA (hwf _ _ hk0) (by walk_ret) hH.pc hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans (hm1.kept (hwf _ _ hk0))
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (F + BitVec.ofNat 64 1016) 8) :=
    (hm1.sameOutside_within (hwf _ _ hk0) rA_ww).mono fun q' ⟨p, hp, b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      simp only [ER, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hA3).trans (eval_ptr rfl 1016)
  have ha1 : X86.Pilot.KeccakF.a st1.data = cur :=
    (hm1.regs .rdi _ hA1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
  have hG1 : Permute.G st1.data = F + BitVec.ofNat 64 728 := by
    unfold Permute.G
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 728 + BitVec.ofNat 64 288 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hrc1 : BytesAt st1.data.dmem (tbl rcL) rcBytes :=
    (hM.rcAt.of_sameOutside hH.frame fun i hi => by rw [rcBytes_length] at hi; unfold Lo; range_omega).of_sameOutside
      hf1 fun i hi => by rw [rcBytes_length] at hi; range_omega
  have hpreK : Permute.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hrc1, hM.rcNw, ?_, ?_⟩ <;> try simp only [ha1, hG1]
    · exact hcur ▸ (hM.sMap.shift (by omega)).of_kept hk1
    · exact hcNw
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
    · unfold Apart; omega
    · unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega
  refine call_leaf hpc1 hkf hpreK fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hout, hf2, hsv2⟩ := hQ
  simp only [ha1, hG1] at hf2
  simp only [X86.Pilot.KeccakF.A, ha1] at hout
  have hk2 : Kept m.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hlan : lanesAt st1.data.dmem cur = lanesAt m.dmem (rb + BitVec.ofNat 64 (200 * q)) := by
    unfold lanesAt
    congr 1
    funext j
    congr 1
    rw [hf1.word fun i hi => by have := j.isLt; range_omega, hcur, add_ofNat]
    exact hH.rest q (Nat.le_refl _) hlt j.val j.isLt
  have hsp2' : rspOf st2.data = F + BitVec.ofNat 64 1024 := hsp2.trans (by rw [hsp1, add_ofNat])
  have h15 : st2.data.regs.get64 .r15 = cur + BitVec.ofNat 64 200 :=
    (hsv2.1 .r15 rfl).trans ((hm1.regs .r15 _ hA2).trans (eval_ptr rfl 200))
  have hm2 : Match (ER F cur st2.data 0) SR2 st2.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨h15.trans (eval_ptr rfl 200).symm, hsp2'.trans (eval_ptr rfl 1024).symm, trivial⟩
      trivial trivial trivial
  have hB := rB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hB6⟩ := hB
  have hr14 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 (200 * (r - q)) :=
    (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ hA4).trans hH.r14)
  have fin : ∀ st3 : MachineState, Match (ER F cur st2.data 0) rB.S0 st3.data →
      BitVec.ofNat 64 18446744073709551416 + BitVec.ofNat 64 (200 * (r - q)) = BitVec.ofNat 64 (200 * (r - (q + 1))) ∧
      st3.data.regs.get64 .rdi = rb + BitVec.ofNat 64 (200 * (q + 1)) ∧
      st3.data.regs.get64 .r14 = BitVec.ofNat 64 (200 * (r - (q + 1))) ∧
      rspOf st3.data = F + BitVec.ofNat 64 1024 ∧ st3.data.regs.get64 .rbx = m.regs.get64 .rbx ∧
      st3.data.regs.get64 .r13 = m.regs.get64 .r13 ∧ st3.data.regs.get64 .rbp = m.regs.get64 .rbp ∧
      st3.data.df = m.df ∧
      (∀ t < q + 1, ∀ j < 25, word st3.data.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j)) =
        (lane (keccakF1600 (lanesAt m.dmem (rb + BitVec.ofNat 64 (200 * t)))) j).toBitVec) ∧
      (∀ t, q + 1 ≤ t → t < r → ∀ j < 25, word st3.data.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j)) =
        word m.dmem (rb + BitVec.ofNat 64 (200 * t + 8 * j))) ∧
      (SameOutside m.dmem st3.data.dmem fun p => InRange rb (200 * r) p ∨ Lo F p) ∧ Kept m.dmem st3.data.dmem := by
    intro st3 hm3
    have hd3 : st3.data.dmem = st2.data.dmem := Match.dmem_eq hm3 (hwf _ _ hk2) rB_mem
    have hsub : BitVec.ofNat 64 18446744073709551416 + BitVec.ofNat 64 (200 * (r - q)) =
        BitVec.ofNat 64 (200 * (r - (q + 1))) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hframe : SameOutside m.dmem st3.data.dmem fun p => InRange rb (200 * r) p ∨ Lo F p := by
      intro p hp
      have hn2 : ¬(InRange cur 200 p ∨ InRange (F + BitVec.ofNat 64 728) 288 p) := by
        rintro (h | h)
        · rw [hcur] at h
          exact hp (.inl (h.widen (by omega) hM.sNw (by omega)))
        · exact hp (.inr (lo_of_inRange hM.fNw h (by decide) (by omega)))
      have hn1 : ¬InRange (F + BitVec.ofNat 64 1016) 8 p := fun h =>
        hp (.inr (lo_of_inRange hM.fNw h (by decide) (by omega)))
      rw [hd3, hf2 p hn2, hf1 p hn1, hH.frame p hp]
    refine ⟨hsub, (hm3.regs .rdi _ hB1).trans ((eval_ptr rfl 200).trans (by rw [hcur, add_ofNat]; congr 2)),
      (hm3.regs .r14 _ hB3).trans ?_, (hm3.regs .rsp _ hB2).trans (eval_ptr rfl 1024),
      (hm3.regs .rbx _ hB4).trans ((hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hA5).trans hH.rbx)),
      (hm3.regs .r13 _ hB5).trans ((hsv2.1 .r13 rfl).trans ((hm1.regs .r13 _ hA6).trans hH.r13)),
      (hm3.regs .rbp _ hB6).trans ((hsv2.1 .rbp rfl).trans ((hm1.regs .rbp _ hA7).trans hH.rbp)),
      hm3.df.trans (hsv2.2.2.trans (hm1.df.trans hH.df)), fun t ht j hj => ?_, fun t ht1 ht2 j hj => ?_, hframe,
      hd3 ▸ hk2⟩
    · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ER, Env.ofMachine]
      rw [hr14, hsub]
    · rw [hd3]
      by_cases htq : t < q
      · rw [hf2.word fun i hi h => h.elim (fun h => absurd h (by rw [hcur]; range_omega))
            (fun h => absurd h (by range_omega)),
          hf1.word fun i hi => by range_omega]
        exact hH.done t htq j hj
      · obtain rfl : t = q := by omega
        rw [← add_ofNat, ← hcur, hout j hj, hlan, hcur]
    · rw [hd3, hf2.word fun i hi h => h.elim (fun h => absurd h (by rw [hcur]; range_omega))
          (fun h => absurd h (by range_omega)),
        hf1.word fun i hi => by range_omega]
      exact hH.rest t (by omega) ht2 j hj
  refine walk_then hp rB (hwf _ _ hk2) (by walk_ret) hpc2 hm2
    ⟨fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_, fun st3 ⟨hm3, hc3, hpc3⟩ => .done _ ?_, trivial⟩
  · obtain ⟨hsub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := fin st3 hm3
    walk_conds at hc3
    rw [hr14, hsub] at hc3
    have hq1 : q + 1 < r := by
      rcases Nat.lt_or_ge (q + 1) r with h | h
      · exact h
      · exact absurd (by rw [show r - (q + 1) = 0 by omega]) hc3
    exact .inl ⟨hq1, hpc3, hq1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · obtain ⟨hsub, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := fin st3 hm3
    walk_conds at hc3
    rw [hr14, hsub] at hc3
    have hq1 : q + 1 = r := by
      have := congrArg BitVec.toNat hc3
      have h4' : 200 * (r - (q + 1)) < 2 ^ 64 := by omega
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4', Nat.zero_mod] at this
      omega
    exact .inr ⟨hq1, hpc3, h3, h4, h5, h6, h7, hq1 ▸ h8, h10, h11⟩

/-- **The remainder loop**: from its head with no state done, the `r` states are Keccak-f[1600] of themselves. -/
theorem rems {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    {m : MachineData} {F rb : BitVec 64} {r : Nat} (hM : MemR F rb r m.dmem) (st : MachineState)
    (h0 : RHead k m F rb r 0 st) : Eventually (stepX) (RDone k m F rb r) st :=
  Sym.loop (Q := RDone k m F rb r) (fun j st => ∃ q, j = r - q ∧ RHead k m F rb r q st)
    (fun _ st ⟨q, hj, hH⟩ => Eventually.mono (rem_turn hp hkf hM st hH) fun st' h =>
      h.elim (fun ⟨hq, hH'⟩ => .inr ⟨r - (q + 1), by omega, q + 1, rfl, hH'⟩) fun ⟨_, hD⟩ => .inl hD)
    ⟨0, rfl, h0⟩

/-! ## A chunk: its length, groups and remainder, from the chunk loop's slots -/

omit [XHostV] in
/-- The chunk's states in groups of four: `AND` with `2 ^ 56 - 4`. -/
theorem mask56 {x : Nat} (hx : x < 2 ^ 56) :
    BitVec.ofNat 64 x &&& BitVec.ofNat 64 72057594037927932 = BitVec.ofNat 64 (4 * (x / 4)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by decide), Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (72057594037927932 : Nat) = (2 ^ 56 - 1) ^^^ (2 ^ 2 - 1) by decide, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    show 4 * (x / 4) = (x >>> 2) <<< 2 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h2 : i < 2
  · simp [h2, show i < 56 by omega, show ¬(2 ≤ i) by omega]
  · by_cases h56 : i < 56
    · simp only [h2, h56, decide_true, decide_false, Bool.xor_false, Bool.and_true, ge_iff_le,
        show 2 ≤ i by omega, Bool.true_and]
      congr 1; omega
    · simp only [h2, h56, decide_false, Bool.xor_false, Bool.and_false, ge_iff_le, show 2 ≤ i by omega,
        decide_true, Bool.true_and]
      rw [show 2 + (i - 2) = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx
        (Nat.pow_le_pow_right (by decide) (by omega)))]

def cutsC : List Nat := [30, 53, 114, 140]

/-- The chunk loop's state: the frame (region 0), RSP 1024 into it; the slots are its initial memory. -/
def SC : SState := init [2080] [(.rsp, .ptr 0 1024)]

-- From the chunk loop's head to the group loop, or past it when the chunk has no group.
sym_walk cA := run code jumps cutsC 30 SC

-- The remainder's test: to the remainder loop, or past it.
sym_walk cR := run code jumps [123, 130] 114 SC

-- To the next chunk, or past the last.
sym_walk cZ := run code jumps [30, 140] 130 SC

/-- `RSI * R8`, the chunk's first state. -/
def iwS : Sym := .bin .mul .W64 (.reg .rsi) (.reg .r8)
/-- The states from the chunk's first: the length (slot 32) less `iwS`. -/
def leftS : Sym := .bin .sub .W64 (.load 0 1056 8) iwS
/-- The chunk's length, twice: from RDI, and from `leftS`. -/
def cl1S : Sym := .ite (.cmp .ult .W64 (.reg .r8) (.reg .rdi)) (.reg .r8) (.reg .rdi)
def cl2S : Sym := .ite (.cmp .ult .W64 (.reg .r8) leftS) (.reg .r8) leftS
/-- The chunk's states in groups. -/
def gsS : Sym := .bin .and .W64 cl2S (.lit 72057594037927932)
/-- The chunk's address: the states' (slot 48) and 200 bytes a state. -/
def cbS : Sym := .bin .add .W64 (.load 0 1072 8) (.bin .mul .W64 iwS (.lit 200))

omit [XHostV] in
theorem cA_mem : (cA.S0.mem == cA.S1.mem && (loadSym cA.S0.mem 0 1032 8 == gsS && loadSym cA.S0.mem 0 1040 8 == cbS &&
    loadSym cA.S0.mem 0 1088 8 == cl1S && loadSym cA.S0.mem 0 1096 8 == cl2S &&
    loadSym cA.S0.mem 0 1104 8 == .reg .rdi && loadSym cA.S0.mem 0 1112 8 == .reg .rsi)) = true := by decide +kernel

omit [XHostV] in
theorem cA_ww : (writesWithin cA.S0 [(0, 1032, 1048), (0, 1088, 1120)] &&
    writesWithin cA.S1 [(0, 1032, 1048), (0, 1088, 1120)]) = true := by decide +kernel

omit [XHostV] in
theorem cA_regs : (cA.S1.reg .r12 == some cbS && cA.S1.reg .r14 == some (.load 0 1024 8) &&
    cA.S1.reg .r15 == some gsS && cA.S1.reg .rsp == some (.ptr 0 1024) && cA.S0.reg .rsp == some (.ptr 0 1024) &&
    cA.S0.reg .rbx == some (.reg .rbx) && cA.S1.reg .rbx == some (.reg .rbx) &&
    cA.S0.reg .r13 == some (.reg .r13) && cA.S1.reg .r13 == some (.reg .r13) &&
    cA.S0.reg .rbp == some (.reg .rbp) && cA.S1.reg .rbp == some (.reg .rbp)) = true := by decide +kernel

omit [XHostV] in
theorem ofNat_mul_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

omit [XHostV] in
theorem ofNat_sub_ofNat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [XHostV] in
theorem ite_ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = true then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (min a b) := by
  have hu : BitVec.ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
    simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [hu]
  by_cases h : a < b
  · simp only [h, decide_true, ↓reduceIte, Nat.min_eq_left (Nat.le_of_lt h)]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (Nat.le_of_not_lt h)]

variable {E : Env} in
/-- **The chunk's values**, from RSI the chunk, R8 the width, RDI the states left, slot 32 the length and slot 48 the
states' address. -/
theorem chunk_eval {i w len : Nat} {base : BitVec 64} (hw : 0 < w) (hw64 : w < 2 ^ 64) (hiw : i * w < len)
    (hlen : len < 2 ^ 56)
    (hrsi : E.regs .rsi = BitVec.ofNat 64 i) (hr8 : E.regs .r8 = BitVec.ofNat 64 w)
    (hrdi : E.regs .rdi = BitVec.ofNat 64 (len - i * w)) (hl : E.load 0 1056 8 = BitVec.ofNat 64 len)
    (hb : E.load 0 1072 8 = base) :
    cl1S.eval E = BitVec.ofNat 64 (min w (len - i * w)) ∧ cl2S.eval E = BitVec.ofNat 64 (min w (len - i * w)) ∧
      gsS.eval E = BitVec.ofNat 64 (4 * (min w (len - i * w) / 4)) ∧
      cbS.eval E = base + BitVec.ofNat 64 (200 * (i * w)) := by
  have hi : i ≤ i * w := Nat.le_mul_of_pos_right i hw
  have hw' : w ≤ i * w + w := by omega
  have hiw' : iwS.eval E = BitVec.ofNat 64 (i * w) := by
    simp only [iwS, Sym.eval, BinOp.apply, low_W64, ext_W64, hrsi, hr8]
    exact ofNat_mul_ofNat (by omega) (by omega)
  have hleft : leftS.eval E = BitVec.ofNat 64 (len - i * w) := by
    simp only [leftS, Sym.eval, BinOp.apply, low_W64, ext_W64, hiw', hl]
    exact ofNat_sub_ofNat (by omega) (by omega)
  have hmin : min w (len - i * w) ≤ len - i * w := Nat.min_le_right _ _
  have hc1 : cl1S.eval E = BitVec.ofNat 64 (min w (len - i * w)) := by
    simp only [cl1S, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hr8, hrdi]
    exact ite_ult_ofNat hw64 (by omega)
  have hc2 : cl2S.eval E = BitVec.ofNat 64 (min w (len - i * w)) := by
    simp only [cl2S, Sym.eval, SBool.eval, CmpOp.apply, low_W64, hr8, hleft]
    exact ite_ult_ofNat hw64 (by omega)
  refine ⟨hc1, hc2, ?_, ?_⟩
  · simp only [gsS, Sym.eval, BinOp.apply, low_W64, ext_W64, hc2]
    exact mask56 (by omega)
  · simp only [cbS, Sym.eval, BinOp.apply, low_W64, ext_W64, hiw', hb]
    rw [ofNat_mul_ofNat (by omega) (by decide), Nat.mul_comm (i * w) 200]

/-- States `lo` to `hi` of those from `base`. -/
def Rg (base : BitVec 64) (lo hi : Nat) : BitVec 64 → Prop :=
  InRange (base + BitVec.ofNat 64 (200 * lo)) (200 * (hi - lo))

omit [XHostV] in
/-- A part of states `lo` to `hi` lies in them. -/
theorem rg_of {base p : BitVec 64} {len lo hi a n : Nat} (hnw : NoWrap base (200 * len)) (hhi : hi ≤ len)
    (hla : lo ≤ a) (han : 200 * a + n ≤ 200 * hi) (h : InRange (base + BitVec.ofNat 64 (200 * a)) n p) :
    Rg base lo hi p := by
  unfold Rg
  unfold NoWrap at hnw
  revert h
  range_omega

omit [XHostV] in
/-- States `lo` to `hi` lie in the `len` states. -/
theorem rg_all {base p : BitVec 64} {len lo hi : Nat} (hnw : NoWrap base (200 * len)) (hhi : hi ≤ len)
    (hlo : lo ≤ hi) (h : Rg base lo hi p) : InRange base (200 * len) p := by
  unfold Rg at h
  unfold NoWrap at hnw
  revert h
  range_omega

omit [XHostV] in
/-- A range of chunks, `s < e`, the last one starting before `len`: its first state before its end. -/
theorem rg_lt {w len e s : Nat} (hw : 0 < w) (he : (e - 1) * w < len) (hlt : s < e) : s * w < min (e * w) len := by
  have h1 : s * w ≤ (e - 1) * w := Nat.mul_le_mul_right _ (by omega)
  have h2 : s * w < e * w := Nat.mul_lt_mul_of_pos_right hlt hw
  omega

omit [XHostV] in
/-- States `lo` to `hi` of `len` mapped ones are mapped. -/
theorem mapped_rg {d : DataMem} {base : BitVec 64} {len lo hi : Nat} (h : Mapped d base (200 * len)) (hl : lo ≤ hi)
    (hh : hi ≤ len) : Mapped d (base + BitVec.ofNat 64 (200 * lo)) (200 * (hi - lo)) :=
  h.shift (by omega)

omit [XHostV] in
/-- States `lo` to `hi` of `len` apart from a range are apart from it. -/
theorem apart_rg {base b : BitVec 64} {len lo hi n : Nat} (h : Apart base (200 * len) b n)
    (hnw : NoWrap base (200 * len)) (hl : lo < hi) (hh : hi ≤ len) :
    Apart (base + BitVec.ofNat 64 (200 * lo)) (200 * (hi - lo)) b n := by
  unfold Apart NoWrap at *
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

/-- What the chunk loop needs of the frame `F`, the `len` states from `base` (not wrapping) and the tables: states
`lo` to `hi` data memory apart from the frame. -/
structure MemC (F base : BitVec 64) (len lo hi : Nat) (d : DataMem) : Prop where
  sMap : Mapped d (base + BitVec.ofNat 64 (200 * lo)) (200 * (hi - lo))
  sNw : NoWrap base (200 * len)
  loHi : lo < hi
  hiLe : hi ≤ len
  fMap : Mapped d F 2080
  fNw : NoWrap F 2080
  fAl : F.toNat % 2 ^ 5 = 0
  sF : Apart (base + BitVec.ofNat 64 (200 * lo)) (200 * (hi - lo)) F 2080
  rcAt : BytesAt d (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt d (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt d (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  sRc : Apart base (200 * len) (tbl rcL) 192
  sM0 : Apart base (200 * len) (tbl m0L) 32
  sM1 : Apart base (200 * len) (tbl m1L) 32
  fRc : Apart F 2080 (tbl rcL) 192
  fM0 : Apart F 2080 (tbl m0L) 32
  fM1 : Apart F 2080 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- States `lo` to `hi` apart from the frame, as numbers. -/
theorem MemC.sFn {F base : BitVec 64} {len lo hi : Nat} {d : DataMem} (hM : MemC F base len lo hi d) :
    base.toNat + 200 * hi ≤ F.toNat ∨ F.toNat + 2080 ≤ base.toNat + 200 * lo := by
  have g0 := hM.sNw
  have a0 := hM.sF
  have := hM.loHi
  have := hM.hiLe
  unfold NoWrap at g0
  unfold Apart at a0
  rw [toNat_add_ofNat _ _ (by omega)] at a0
  omega

theorem MemC.of_sameOutside {F base : BitVec 64} {len lo hi : Nat} {d d' : DataMem} (hM : MemC F base len lo hi d)
    (hs : SameOutside d d' fun p => Rg base lo hi p ∨ InRange F 2080 p) (hk : Kept d d') :
    MemC F base len lo hi d' := by
  have g0 := hM.sNw
  have f0 := hM.fNw
  have r0 := hM.rcNw
  have h0 := hM.m0Nw
  have h1 := hM.m1Nw
  have a1 := hM.sRc
  have a2 := hM.sM0
  have a3 := hM.sM1
  have a4 := hM.fRc
  have a5 := hM.fM0
  have a6 := hM.fM1
  have hs' : SameOutside d d' fun p => InRange base (200 * len) p ∨ InRange F 2080 p :=
    hs.mono fun p h => h.elim (fun h => .inl (rg_all hM.sNw hM.hiLe (Nat.le_of_lt hM.loHi) h)) .inr
  unfold NoWrap at g0 f0 r0 h0 h1
  unfold Apart at a1 a2 a3 a4 a5 a6
  refine { hM with sMap := hM.sMap.of_kept hk, fMap := hM.fMap.of_kept hk, rcAt := ?_, m0At := ?_, m1At := ?_ }
  · exact hM.rcAt.of_sameOutside hs' fun i hi => by rw [rcBytes_length] at hi; range_omega
  · exact hM.m0At.of_sameOutside hs' fun i hi => by rw [show (maskBytes 1).length = 32 by decide] at hi; range_omega
  · exact hM.m1At.of_sameOutside hs' fun i hi => by rw [show (maskBytes 7).length = 32 by decide] at hi; range_omega

omit [XHostV] in
/-- State `a` of those from `base`, from state `lo`. -/
theorem rg_addr (base : BitVec 64) {lo a : Nat} (h : lo ≤ a) :
    base + BitVec.ofNat 64 (200 * a) = base + BitVec.ofNat 64 (200 * lo) + BitVec.ofNat 64 (200 * (a - lo)) := by
  rw [add_ofNat]
  congr 2
  omega

/-- The `n` groups from state `a` of the chunk loop's states. -/
theorem MemC.memN {F base : BitVec 64} {len lo hi : Nat} {d : DataMem} (hM : MemC F base len lo hi d) {a n : Nat}
    (hl : lo ≤ a) (h : a + 4 * n ≤ hi) (hn : 0 < n) : MemN F (base + BitVec.ofNat 64 (200 * a)) n d := by
  have g0 := hM.sNw
  have f0 := hM.fNw
  have a0 := hM.sFn
  have a1 := hM.sRc
  have a2 := hM.sM0
  have a3 := hM.sM1
  have := hM.hiLe
  unfold NoWrap at g0 f0
  unfold Apart at a1 a2 a3
  exact { hM with
    gMap := by rw [rg_addr base hl]; exact hM.sMap.shift (by omega)
    gNw := hM.sNw.shift (by omega) (by omega)
    gF := by range_omega
    gRc := by range_omega
    gM0 := by range_omega
    gM1 := by range_omega }

/-- The `r` states from state `a` of the chunk loop's states. -/
theorem MemC.memR {F base : BitVec 64} {len lo hi : Nat} {d : DataMem} (hM : MemC F base len lo hi d) {a r : Nat}
    (hl : lo ≤ a) (h : a + r ≤ hi) (hr : 0 < r) : MemR F (base + BitVec.ofNat 64 (200 * a)) r d := by
  have g0 := hM.sNw
  have f0 := hM.fNw
  have a0 := hM.sFn
  have a1 := hM.sRc
  have := hM.hiLe
  unfold NoWrap at g0 f0
  unfold Apart at a1
  exact { hM with
    sMap := by rw [rg_addr base hl]; exact hM.sMap.shift (by omega)
    sNw := hM.sNw.shift (by omega) (by omega)
    sF := by range_omega
    sRc := by range_omega }

/-- What every point of chunk `i`'s step keeps, against the machine `m` at the chunk loop's first head: the frame's
registers, the slots that do not change, memory but the states and the frame. -/
structure CFix (m : MachineData) (F base : BitVec 64) (w len e s i : Nat) (d : MachineData) : Prop where
  rsp : rspOf d = F + BitVec.ofNat 64 1024
  rbx : d.regs.get64 .rbx = F + BitVec.ofNat 64 1184
  r13 : d.regs.get64 .r13 = F + BitVec.ofNat 64 1160
  rbp : d.regs.get64 .rbp = m.regs.get64 .rbp
  df : d.df = false
  s0 : word d.dmem (F + BitVec.ofNat 64 1024) = base + BitVec.ofNat 64 (200 + 200 * (i * w))
  s24 : word d.dmem (F + BitVec.ofNat 64 1048) = BitVec.ofNat 64 (200 * w)
  s32 : word d.dmem (F + BitVec.ofNat 64 1056) = BitVec.ofNat 64 len
  s40 : word d.dmem (F + BitVec.ofNat 64 1064) = BitVec.ofNat 64 w
  s48 : word d.dmem (F + BitVec.ofNat 64 1072) = base
  s56 : word d.dmem (F + BitVec.ofNat 64 1080) = BitVec.ofNat 64 e
  frame : SameOutside m.dmem d.dmem fun p => Rg base (s * w) (min (e * w) len) p ∨ InRange F 2080 p
  kept : Kept m.dmem d.dmem

/-- The states from `lo` to `b` are Keccak-f[1600] of `m`'s, those from `b` to `hi` are `m`'s. -/
structure CDone (m : MachineData) (base : BitVec 64) (hi lo b : Nat) (d : MachineData) : Prop where
  done : ∀ t, lo ≤ t → t < b → ∀ j < 25, word d.dmem (base + BitVec.ofNat 64 (200 * t + 8 * j)) =
    (lane (keccakF1600 (lanesAt m.dmem (base + BitVec.ofNat 64 (200 * t)))) j).toBitVec
  rest : ∀ t, b ≤ t → t < hi → ∀ j < 25, word d.dmem (base + BitVec.ofNat 64 (200 * t + 8 * j)) =
    word m.dmem (base + BitVec.ofNat 64 (200 * t + 8 * j))

/-- The chunk loop's head, chunk `i` next. -/
structure CHead (k : Nat) (m : MachineData) (F base : BitVec 64) (w len e s i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 30)
  lt : i < e
  ge : s ≤ i
  rsi : st.data.regs.get64 .rsi = BitVec.ofNat 64 i
  r8 : st.data.regs.get64 .r8 = BitVec.ofNat 64 w
  rdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (len - i * w)
  fix : CFix m F base w len e s i st.data
  cdone : CDone m base (min (e * w) len) (s * w) (i * w) st.data

/-- At the remainder's test, chunk `i`'s groups done; the chunk's values in their slots. -/
structure C114 (k : Nat) (m : MachineData) (F base : BitVec 64) (w len e s i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 114)
  lt : i < e
  ge : s ≤ i
  fix : CFix m F base w len e s i st.data
  cdone : CDone m base (min (e * w) len) (s * w) (i * w + 4 * (min w (len - i * w) / 4)) st.data
  s8 : word st.data.dmem (F + BitVec.ofNat 64 1032) = BitVec.ofNat 64 (4 * (min w (len - i * w) / 4))
  s16 : word st.data.dmem (F + BitVec.ofNat 64 1040) = base + BitVec.ofNat 64 (200 * (i * w))
  s64 : word st.data.dmem (F + BitVec.ofNat 64 1088) = BitVec.ofNat 64 (min w (len - i * w))
  s72 : word st.data.dmem (F + BitVec.ofNat 64 1096) = BitVec.ofNat 64 (min w (len - i * w))
  s80 : word st.data.dmem (F + BitVec.ofNat 64 1104) = BitVec.ofNat 64 (len - i * w)
  s88 : word st.data.dmem (F + BitVec.ofNat 64 1112) = BitVec.ofNat 64 i

/-- The environment of a chunk walk: the frame. -/
abbrev EC (F : BitVec 64) (d : MachineData) : Env := Env.ofMachine d [(F, 2080)] (fun _ => 0) 0

/-- A chunk walk's frame: memory outside the frame's ranges `lim` is as it was. -/
theorem frame_EC {F : BitVec 64} {d d' : MachineData} {S : SState} (hwf : (EC F d).WF) (hF : NoWrap F 2080)
    (hm : Match (EC F d) S d') {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hlim : lim.all (fun p => p.1 == 0 && decide (p.2.2 ≤ 2080)) = true) :
    SameOutside d.dmem d'.dmem fun q => ∃ p ∈ lim, InRange (F + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q := by
  have f0 := hF
  unfold NoWrap at f0
  refine (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b, sz, hbq, h1, h2⟩ => ⟨p, hp, ?_⟩
  have h := List.all_eq_true.mp hlim p hp
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨hr, hle⟩ := h
  rw [hr] at hbq
  simp only [EC, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
  obtain ⟨rfl, rfl⟩ := hbq
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- What the chunk walk to the groups leaves: the chunk's values in their slots, the rest of memory as it was. -/
structure CAPost (F base : BitVec 64) (w len i cl : Nat) (d d' : MachineData) : Prop where
  s8 : word d'.dmem (F + BitVec.ofNat 64 1032) = BitVec.ofNat 64 (4 * (cl / 4))
  s16 : word d'.dmem (F + BitVec.ofNat 64 1040) = base + BitVec.ofNat 64 (200 * (i * w))
  s64 : word d'.dmem (F + BitVec.ofNat 64 1088) = BitVec.ofNat 64 cl
  s72 : word d'.dmem (F + BitVec.ofNat 64 1096) = BitVec.ofNat 64 cl
  s80 : word d'.dmem (F + BitVec.ofNat 64 1104) = BitVec.ofNat 64 (len - i * w)
  s88 : word d'.dmem (F + BitVec.ofNat 64 1112) = BitVec.ofNat 64 i
  frame : SameOutside d.dmem d'.dmem fun q =>
    InRange (F + BitVec.ofNat 64 1032) 16 q ∨ InRange (F + BitVec.ofNat 64 1088) 32 q
  kept : Kept d.dmem d'.dmem

theorem cA_post {F base : BitVec 64} {w len i cl : Nat} {d d' : MachineData} {S : SState} (hF : NoWrap F 2080)
    (hwf : (EC F d).WF) (hm : Match (EC F d) S d') (hS : S.mem = cA.S0.mem) (hr : S.regions = [2080])
    (hw : writesWithin S [(0, 1032, 1048), (0, 1088, 1120)] = true)
    (hc1 : cl1S.eval (EC F d) = BitVec.ofNat 64 cl) (hc2 : cl2S.eval (EC F d) = BitVec.ofNat 64 cl)
    (hgs : gsS.eval (EC F d) = BitVec.ofNat 64 (4 * (cl / 4)))
    (hcb : cbS.eval (EC F d) = base + BitVec.ofNat 64 (200 * (i * w)))
    (hrdi : d.regs.get64 .rdi = BitVec.ofNat 64 (len - i * w)) (hrsi : d.regs.get64 .rsi = BitVec.ofNat 64 i) :
    CAPost F base w len i cl d d' := by
  have hmem := cA_mem
  simp only [Bool.and_eq_true, beq_iff_eq] at hmem
  obtain ⟨-, ⟨⟨⟨⟨⟨h1032, h1040⟩, h1088⟩, h1096⟩, h1104⟩, h1112⟩⟩ := hmem
  have hr0 : S.regions[0]? = some 2080 := by rw [hr]; rfl
  have hfr := frame_EC hwf hF hm hw (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hfr.mono fun q ⟨p, hp, h⟩ => ?_, hm.kept hwf⟩
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1032, hgs]
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1040, hcb]
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1088, hc1]
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1096, hc2]
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1104]; exact hrdi
  · rw [hm.word hwf hr0 rfl (by decide), hS, h1112]; exact hrsi
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact .inl h
    · exact .inr h

/-- **A chunk's groups**: from the chunk loop's head to the remainder's test, the chunk's groups done. -/
theorem chunk_a {k : Nat} (hp : Placed code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    {m : MachineData} {F base : BitVec 64} {w len e s i : Nat} (hw : 0 < w) (hw64 : w < 2 ^ 64) (hlen : len < 2 ^ 56)
    (he : (e - 1) * w < len) (hM : MemC F base len (s * w) (min (e * w) len) m.dmem) (st : MachineState)
    (hH : CHead k m F base w len e s i st) : Eventually (stepX) (C114 k m F base w len e s i) st := by
  have hlt := hH.lt
  have hiw : i * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i ≤ e - 1)) he
  have hsw : s * w ≤ i * w := Nat.mul_le_mul_right w hH.ge
  have hiw1 : i * w + w ≤ e * w := by
    have := Nat.mul_le_mul_right w (show i + 1 ≤ e by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  obtain ⟨cl, hcl⟩ : ∃ c, c = min w (len - i * w) := ⟨_, rfl⟩
  have hcl1 : cl ≤ len - i * w := hcl ▸ Nat.min_le_right _ _
  have hfx := hH.fix
  have hMs : MemC F base len (s * w) (min (e * w) len) st.data.dmem := hM.of_sameOutside hfx.frame hfx.kept
  have f0 := hM.fNw
  have s0 := hM.sNw
  have aSF := hM.sFn
  unfold NoWrap at f0 s0
  have hwf : (EC F st.data).WF := Env.wf_of ⟨⟨hMs.fMap, hMs.fNw⟩, trivial⟩ (by simp)
  have hm : Match (EC F st.data) SC st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hev := chunk_eval (E := EC F st.data) hw hw64 hiw hlen hH.rsi hH.r8 hH.rdi
    ((load_eq (r := 0) rfl hMs.fMap (by decide)).trans hfx.s32)
      ((load_eq (r := 0) rfl hMs.fMap (by decide)).trans hfx.s48)
  rw [← hcl] at hev
  obtain ⟨hc1, hc2, hgs, hcb⟩ := hev
  have hww := cA_ww
  simp only [Bool.and_eq_true] at hww
  have hrg := cA_regs
  simp only [Bool.and_eq_true, beq_iff_eq] at hrg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hR12, hR14⟩, hR15⟩, hRsp1⟩, hRsp0⟩, hRbx0⟩, hRbx1⟩, hR130⟩, hR131⟩, hRbp0⟩, hRbp1⟩ := hrg
  have hS01 : cA.S1.mem = cA.S0.mem := by
    have hmem := cA_mem
    simp only [Bool.and_eq_true, beq_iff_eq] at hmem
    exact hmem.1.symm
  -- What the chunk's step keeps, after the walk.
  have hkeep : ∀ d : MachineData, CAPost F base w len i cl st.data d → rspOf d = F + BitVec.ofNat 64 1024 →
      d.regs.get64 .rbx = st.data.regs.get64 .rbx → d.regs.get64 .r13 = st.data.regs.get64 .r13 →
      d.regs.get64 .rbp = st.data.regs.get64 .rbp → d.df = st.data.df → CFix m F base w len e s i d ∧
      CDone m base (min (e * w) len) (s * w) (i * w) d := by
    intro d hP hsp hbx h13 hbp hdf
    have hw' := fun o (ho : o + 8 ≤ 2080 ∧ (o + 8 ≤ 1032 ∨ (1048 ≤ o ∧ o + 8 ≤ 1088) ∨ 1120 ≤ o)) =>
      hP.frame.word (a := F + BitVec.ofNat 64 o)
      fun t ht h => by rcases h with h | h <;> revert h <;> range_omega
    refine ⟨⟨hsp, hbx.trans hfx.rbx, h13.trans hfx.r13, hbp.trans hfx.rbp, hdf.trans hfx.df,
      (hw' 1024 (by omega)).trans hfx.s0, (hw' 1048 (by omega)).trans hfx.s24, (hw' 1056 (by omega)).trans hfx.s32,
      (hw' 1064 (by omega)).trans hfx.s40, (hw' 1072 (by omega)).trans hfx.s48, (hw' 1080 (by omega)).trans hfx.s56,
      fun q hq => (hP.frame q fun h => hq (.inr (h.elim (fun h => h.widen (by omega) hM.fNw (by omega))
        (fun h => h.widen (by omega) hM.fNw (by omega))))).trans (hfx.frame q hq), hfx.kept.trans hP.kept⟩,
      fun t hlo ht j hj => ?_, fun t ht1 ht2 j hj => ?_⟩
    · rw [hP.frame.word fun i hi h => by rcases h with h | h <;> revert h <;> range_omega]
      exact hH.cdone.done t hlo ht j hj
    · rw [hP.frame.word fun i hi h => by rcases h with h | h <;> revert h <;> range_omega]
      exact hH.cdone.rest t ht1 ht2 j hj
  have hgs0 : ∀ d : MachineData, gsS.eval (EC F st.data) = 0 ↔ cl / 4 = 0 := fun _ => by
    rw [hgs]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    · intro h; rw [h]; rfl
  refine walk_then hp cA hwf (by walk_ret) hH.pc hm
    ⟨fun st1 ⟨hm1, hcc, hpc1⟩ => .done _ ?_, fun st1 ⟨hm1, hcc, hpc1⟩ => ?_, trivial⟩
  · -- No group.
    have hc : (SBool.cmp .eq .W64 gsS (.lit 0)).eval (EC F st.data) = true := hcc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq] at hc
    have hn0 : cl / 4 = 0 := (hgs0 st.data).mp (hc.trans rfl)
    have hP := cA_post hM.fNw hwf hm1 rfl rfl hww.1 hc1 hc2 hgs hcb hH.rdi hH.rsi
    obtain ⟨hfix, hcd⟩ := hkeep st1.data hP ((hm1.regs .rsp _ hRsp0).trans (eval_ptr rfl 1024))
      (hm1.regs .rbx _ hRbx0) (hm1.regs .r13 _ hR130) (hm1.regs .rbp _ hRbp0) hm1.df
    subst hcl
    exact ⟨hpc1, hlt, hH.ge, hfix, by rw [hn0, Nat.mul_zero, Nat.add_zero]; exact hcd, hP.s8, hP.s16, hP.s64, hP.s72,
      hP.s80, hP.s88⟩
  · -- The groups.
    have hc : (SBool.cmp .eq .W64 gsS (.lit 0)).eval (EC F st.data) = false := hcc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq] at hc
    have hn0 : cl / 4 ≠ 0 := fun h => hc (((hgs0 st.data).mpr h).trans rfl)
    have hP := cA_post hM.fNw hwf hm1 hS01 rfl hww.2 hc1 hc2 hgs hcb hH.rdi hH.rsi
    have hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx := hm1.regs .rbx _ hRbx1
    have h131 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 := hm1.regs .r13 _ hR131
    have hbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp := hm1.regs .rbp _ hRbp1
    have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1024 := (hm1.regs .rsp _ hRsp1).trans (eval_ptr rfl 1024)
    obtain ⟨hfix, hcd⟩ := hkeep st1.data hP hsp1 hbx1 h131 hbp1 hm1.df
    obtain ⟨n, hn⟩ : ∃ n, n = cl / 4 := ⟨_, rfl⟩
    have hn4 : i * w + 4 * n ≤ min (e * w) len := by omega
    have hnp : 0 < n := by omega
    have hMN : MemN F (base + BitVec.ofNat 64 (200 * (i * w))) n st1.data.dmem :=
      (hM.of_sameOutside hfix.frame hfix.kept).memN hsw hn4 hnp
    have hG0 : GHead k st1.data F (base + BitVec.ofNat 64 (200 * (i * w))) n 0 st1 := by
      refine ⟨hpc1, hnp, ⟨hsp1, ?_, ?_, hbx1.trans hfx.rbx, h131.trans hfx.r13, hm1.df.trans hfx.df⟩, ?_, rfl,
        fun t ht => absurd ht (Nat.not_lt_zero t), fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
      · rw [hm1.regs .r12 _ hR12, hcb, add_ofNat, Nat.mul_zero, Nat.add_zero]
      · rw [hm1.regs .r14 _ hR14, show (Sym.load 0 1024 8).eval (EC F st.data) = (EC F st.data).load 0 1024 8 from rfl,
          load_eq (r := 0) rfl hMs.fMap (by decide), hfx.s0, add_ofNat, add_ofNat]
        congr 2
        omega
      · rw [hm1.regs .r15 _ hR15, hgs, hn, Nat.sub_zero]
    refine Eventually.mono (groups hp hms hpm (by omega) hMN st1 hG0) fun st2 hD => ?_
    have hfr2 := hD.frame
    have hnot : ∀ o, o + 8 ≤ 2080 → 1024 ≤ o → o + 8 ≤ 1120 → word st2.data.dmem (F + BitVec.ofNat 64 o) =
        word st1.data.dmem (F + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
      hfr2.word fun t ht h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega
    subst hcl
    refine ⟨hD.pc, hlt, hH.ge, ⟨hD.regs.rsp, hD.regs.rbx, hD.regs.r13, hD.rbp.trans hfix.rbp, hD.regs.df,
      (hnot 1024 (by omega) (by omega) (by omega)).trans hfix.s0, (hnot 1048 (by omega) (by omega) (by omega)).trans
      hfix.s24, (hnot 1056 (by omega) (by omega) (by omega)).trans hfix.s32,
      (hnot 1064 (by omega) (by omega) (by omega)).trans hfix.s40, (hnot 1072 (by omega) (by omega) (by omega)).trans
      hfix.s48, (hnot 1080 (by omega) (by omega) (by omega)).trans hfix.s56, fun q hq => (hfr2 q fun h => hq (h.elim
        (fun h => .inl (rg_of hM.sNw hM.hiLe hsw (by omega) h))
        (fun h => .inr (frame_of_lo hM.fNw h)))).trans (hfix.frame q hq), hfix.kept.trans hD.kept⟩,
      ⟨fun t hlo ht j hj => ?_, fun t ht1 ht2 j hj => ?_⟩, (hnot 1032 (by omega) (by omega) (by omega)).trans
      (hn ▸ hP.s8), (hnot 1040 (by omega) (by omega) (by omega)).trans hP.s16,
      (hnot 1088 (by omega) (by omega) (by omega)).trans hP.s64, (hnot 1096 (by omega) (by omega) (by omega)).trans
      hP.s72, (hnot 1104 (by omega) (by omega) (by omega)).trans hP.s80,
      (hnot 1112 (by omega) (by omega) (by omega)).trans hP.s88⟩
    · by_cases hti : t < i * w
      · rw [hfr2.word fun i' hi' h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega]
        exact hcd.done t hlo hti j hj
      · have hd := hD.done (t - i * w) (by omega) j hj
        rw [add_ofNat, show 200 * (i * w) + (200 * (t - i * w) + 8 * j) = 200 * t + 8 * j by omega] at hd
        have hl : lanesAt st1.data.dmem (base + BitVec.ofNat 64 (200 * (i * w)) + BitVec.ofNat 64 (200 * (t - i * w))) =
            lanesAt m.dmem (base + BitVec.ofNat 64 (200 * t)) := by
          unfold lanesAt
          congr 1
          funext j'
          congr 1
          rw [add_ofNat, add_ofNat, add_ofNat,
            show 200 * (i * w) + (200 * (t - i * w) + 8 * j'.val) = 200 * t + 8 * j'.val by omega]
          exact hcd.rest t (by omega) (by omega) j'.val j'.isLt
        rw [hd, hl]
    · rw [hfr2.word fun i' hi' h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega]
      exact hcd.rest t (by omega) ht2 j hj

omit [XHostV] in
theorem cR_ok : (cR.S0.mem == [] && cR.S1.mem == [] &&
    cR.S1.reg .rdi == some (.bin .add .W64 (.bin .mul .W64 (.load 0 1032 8) (.lit 200)) (.load 0 1040 8)) &&
    cR.S1.reg .r14 == some (.bin .mul .W64 (.bin .and .W32 (.load 0 1088 8) (.lit 3)) (.lit 200)) &&
    cR.S0.reg .rsp == some (.ptr 0 1024) && cR.S1.reg .rsp == some (.ptr 0 1024) &&
    cR.S0.reg .rbx == some (.reg .rbx) && cR.S1.reg .rbx == some (.reg .rbx) &&
    cR.S0.reg .r13 == some (.reg .r13) && cR.S1.reg .r13 == some (.reg .r13) &&
    cR.S0.reg .rbp == some (.reg .rbp) && cR.S1.reg .rbp == some (.reg .rbp)) = true := by decide +kernel

omit [XHostV] in
/-- The low byte of a one-byte load is the low byte of the word. -/
theorem low8_load1 (env : Env) (r o : Nat) : low .W8 (env.load r o 1) = low .W8 (env.load r o 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [low, Width.bits, BitVec.toNat_setWidth]
  have h1 := byteOf_load (env := env) (r := r) (off := o) (n := 1) (t := 0) (by decide) (by decide)
  have h8 := byteOf_load (env := env) (r := r) (off := o) (n := 8) (t := 0) (by decide) (by decide)
  have := congrArg UInt8.toNat (h1.trans h8.symm)
  simp only [byteOf_mod, UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one] at this
  omega

omit [XHostV] in
theorem and3_ofNat8 (x : Nat) :
    (low .W8 (BitVec.ofNat 64 x) &&& low .W8 (BitVec.ofNat 64 3) = low .W8 (BitVec.ofNat 64 0)) ↔ x % 4 = 0 := by
  rw [← BitVec.toNat_inj]
  simp only [low, Width.bits, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 % 2 ^ 8 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [XHostV] in
theorem and3_ofNat32 (x : Nat) :
    ext .W32 (low .W32 (BitVec.ofNat 64 x) &&& low .W32 (BitVec.ofNat 64 3)) = BitVec.ofNat 64 (x % 4) := by
  apply BitVec.eq_of_toNat_eq
  simp only [ext, low, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (3 : Nat) % 2 ^ 64 % 2 ^ 32 = 2 ^ 2 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

omit [XHostV] in
theorem CDone.of_dmem {m : MachineData} {base : BitVec 64} {hi lo b : Nat} {d d' : MachineData}
    (h : CDone m base hi lo b d) (hd : d'.dmem = d.dmem) : CDone m base hi lo b d' :=
  ⟨fun t hl ht j hj => hd ▸ h.done t hl ht j hj, fun t ht1 ht2 j hj => hd ▸ h.rest t ht1 ht2 j hj⟩

omit [XHostV] in
theorem CFix.of_dmem {m : MachineData} {F base : BitVec 64} {w len e s i : Nat} {d d' : MachineData}
    (h : CFix m F base w len e s i d) (hd : d'.dmem = d.dmem) (hsp : rspOf d' = rspOf d)
    (hbx : d'.regs.get64 .rbx = d.regs.get64 .rbx) (h13 : d'.regs.get64 .r13 = d.regs.get64 .r13)
    (hbp : d'.regs.get64 .rbp = d.regs.get64 .rbp) (hdf : d'.df = d.df) : CFix m F base w len e s i d' :=
  ⟨hsp.trans h.rsp, hbx.trans h.rbx, h13.trans h.r13, hbp.trans h.rbp, hdf.trans h.df, hd ▸ h.s0, hd ▸ h.s24,
    hd ▸ h.s32, hd ▸ h.s40, hd ▸ h.s48, hd ▸ h.s56, hd ▸ h.frame, hd ▸ h.kept⟩

/-- Past the remainder, chunk `i` done. -/
structure C130 (k : Nat) (m : MachineData) (F base : BitVec 64) (w len e s i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 130)
  lt : i < e
  ge : s ≤ i
  fix : CFix m F base w len e s i st.data
  cdone : CDone m base (min (e * w) len) (s * w) (i * w + min w (len - i * w)) st.data
  s80 : word st.data.dmem (F + BitVec.ofNat 64 1104) = BitVec.ofNat 64 (len - i * w)
  s88 : word st.data.dmem (F + BitVec.ofNat 64 1112) = BitVec.ofNat 64 i

/-- **A chunk's remainder**: from the remainder's test past the remainder, the chunk done. -/
theorem chunk_b {k : Nat} (hp : Placed code k) (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    {m : MachineData} {F base : BitVec 64} {w len e s i : Nat} (hlen : len < 2 ^ 56)
    (he : (e - 1) * w < len) (hM : MemC F base len (s * w) (min (e * w) len) m.dmem) (st : MachineState)
    (hH : C114 k m F base w len e s i st) : Eventually (stepX) (C130 k m F base w len e s i) st := by
  have hlt := hH.lt
  have hiw : i * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i ≤ e - 1)) he
  have hsw : s * w ≤ i * w := Nat.mul_le_mul_right w hH.ge
  have hiw1 : i * w + w ≤ e * w := by
    have := Nat.mul_le_mul_right w (show i + 1 ≤ e by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  obtain ⟨cl, hcl⟩ : ∃ c, c = min w (len - i * w) := ⟨_, rfl⟩
  have hcl1 : cl ≤ len - i * w := hcl ▸ Nat.min_le_right _ _
  have hfx := hH.fix
  have hMs : MemC F base len (s * w) (min (e * w) len) st.data.dmem := hM.of_sameOutside hfx.frame hfx.kept
  have f0 := hM.fNw
  have s0 := hM.sNw
  have aSF := hM.sFn
  unfold NoWrap at f0 s0
  have hwf : (EC F st.data).WF := Env.wf_of ⟨⟨hMs.fMap, hMs.fNw⟩, trivial⟩ (by simp)
  have hm : Match (EC F st.data) SC st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hld : ∀ o, o + 8 ≤ 2080 → (EC F st.data).load 0 o 8 = word st.data.dmem (F + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hMs.fMap ho
  have hok := cR_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm0, hm1'⟩, hRdi⟩, hR14⟩, hsp0⟩, hsp1⟩, hbx0⟩, hbx1⟩, h130⟩, h131⟩, hbp0⟩, hbp1⟩ := hok
  have h72 : (EC F st.data).load 0 1096 8 = BitVec.ofNat 64 cl := (hld 1096 (by decide)).trans (hcl ▸ hH.s72)
  have hcd := hH.cdone
  rw [← hcl] at hcd
  refine walk_then hp cR hwf (by walk_ret) hH.pc hm
    ⟨fun st1 ⟨hm1, hcc, hpc1⟩ => .done _ ?_, fun st1 ⟨hm1, hcc, hpc1⟩ => ?_, trivial⟩
  · -- No remainder.
    have hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1096 1) (.lit 3)) (.lit 0)).eval (EC F st.data) = true :=
      hcc.1
    simp only [SBool.eval, CmpOp.apply, beq_iff_eq, Sym.eval, BinOp.apply, low_ext] at hc
    rw [low8_load1, h72] at hc
    have hc' : cl % 4 = 0 := (and3_ofNat8 cl).mp hc
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hm0
    refine ⟨hpc1, hlt, hH.ge, hfx.of_dmem hd ((hm1.regs .rsp _ hsp0).trans ((eval_ptr rfl 1024).trans hfx.rsp.symm))
      (hm1.regs .rbx _ hbx0) (hm1.regs .r13 _ h130) (hm1.regs .rbp _ hbp0) hm1.df,
      by rw [← hcl, show i * w + cl = i * w + 4 * (cl / 4) by omega]; exact hcd.of_dmem hd, hd ▸ hH.s80, hd ▸ hH.s88⟩
  · -- The remainder.
    have hc : (SBool.cmp .eq .W8 (.bin .and .W8 (.load 0 1096 1) (.lit 3)) (.lit 0)).eval (EC F st.data) = false :=
      hcc.1
    simp only [SBool.eval, CmpOp.apply, beq_eq_false_iff_ne, ne_eq, Sym.eval, BinOp.apply, low_ext] at hc
    rw [low8_load1, h72] at hc
    have hc' : cl % 4 ≠ 0 := fun h => hc ((and3_ofNat8 cl).mpr h)
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hm1'
    have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1024 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1024)
    have hfix1 : CFix m F base w len e s i st1.data := hfx.of_dmem hd (hsp1.trans hfx.rsp.symm)
      (hm1.regs .rbx _ hbx1) (hm1.regs .r13 _ h131) (hm1.regs .rbp _ hbp1) hm1.df
    obtain ⟨q, hq⟩ : ∃ q, q = cl / 4 := ⟨_, rfl⟩
    have hr0 : 0 < cl % 4 := Nat.pos_of_ne_zero hc'
    have hMR : MemR F (base + BitVec.ofNat 64 (200 * (i * w + 4 * q))) (cl % 4) st1.data.dmem :=
      (hM.of_sameOutside hfix1.frame hfix1.kept).memR (by omega) (by omega) hr0
    have hR0 : RHead k st1.data F (base + BitVec.ofNat 64 (200 * (i * w + 4 * q))) (cl % 4) 0 st1 := by
      refine ⟨hpc1, hr0, ?_, ?_, hsp1, rfl, rfl, rfl, rfl, fun t ht => absurd ht (Nat.not_lt_zero t),
        fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun _ h => h⟩
      · rw [hm1.regs .rdi _ hRdi]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show (EC F st.data).load 0 1032 8 = _ from (hld 1032 (by decide)).trans hH.s8,
          show (EC F st.data).load 0 1040 8 = _ from (hld 1040 (by decide)).trans hH.s16, ← hcl, ← hq,
          ofNat_mul_ofNat (by omega) (by decide), BitVec.add_comm, add_ofNat, add_ofNat]
        congr 2
        omega
      · rw [hm1.regs .r14 _ hR14]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [show (EC F st.data).load 0 1088 8 = _ from (hld 1088 (by decide)).trans hH.s64, ← hcl, and3_ofNat32,
          ofNat_mul_ofNat (by omega) (by decide), Nat.sub_zero, Nat.mul_comm]
    refine Eventually.mono (rems hp hkf hMR st1 hR0) fun st2 hD => ?_
    have hfr2 := hD.frame
    have hnot : ∀ o, o + 8 ≤ 2080 → 1024 ≤ o → o + 8 ≤ 1120 → word st2.data.dmem (F + BitVec.ofNat 64 o) =
        word st1.data.dmem (F + BitVec.ofNat 64 o) := fun o h1 h2 h3 =>
      hfr2.word fun t ht h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega
    subst hcl
    refine ⟨hD.pc, hlt, hH.ge, ⟨hD.rsp, hD.rbx.trans hfix1.rbx, hD.r13.trans hfix1.r13, hD.rbp.trans hfix1.rbp,
      hD.df.trans hfix1.df, (hnot 1024 (by omega) (by omega) (by omega)).trans hfix1.s0,
      (hnot 1048 (by omega) (by omega) (by omega)).trans hfix1.s24,
      (hnot 1056 (by omega) (by omega) (by omega)).trans hfix1.s32,
      (hnot 1064 (by omega) (by omega) (by omega)).trans hfix1.s40,
      (hnot 1072 (by omega) (by omega) (by omega)).trans hfix1.s48,
      (hnot 1080 (by omega) (by omega) (by omega)).trans hfix1.s56, fun p hp' => (hfr2 p fun h => hp' (h.elim
        (fun h => .inl (rg_of hM.sNw hM.hiLe (by omega) (by omega) h)) (fun h => .inr (frame_of_lo hM.fNw h)))).trans
        (hfix1.frame p hp'), hfix1.kept.trans hD.kept⟩, ⟨fun t hlo ht j hj => ?_, fun t ht1 ht2 j hj => ?_⟩,
      (hnot 1104 (by omega) (by omega) (by omega)).trans (hd ▸ hH.s80),
      (hnot 1112 (by omega) (by omega) (by omega)).trans (hd ▸ hH.s88)⟩
    · by_cases hti : t < i * w + 4 * q
      · rw [hfr2.word fun i' hi' h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega]
        exact (hcd.of_dmem hd).done t hlo (by rw [← hq] at *; omega) j hj
      · have hdn := hD.done (t - (i * w + 4 * q)) (by omega) j hj
        rw [add_ofNat, show 200 * (i * w + 4 * q) + (200 * (t - (i * w + 4 * q)) + 8 * j) = 200 * t + 8 * j by omega]
          at hdn
        have hl : lanesAt st1.data.dmem (base + BitVec.ofNat 64 (200 * (i * w + 4 * q)) +
            BitVec.ofNat 64 (200 * (t - (i * w + 4 * q)))) = lanesAt m.dmem (base + BitVec.ofNat 64 (200 * t)) := by
          unfold lanesAt
          congr 1
          funext j'
          congr 1
          rw [add_ofNat, add_ofNat, add_ofNat,
            show 200 * (i * w + 4 * q) + (200 * (t - (i * w + 4 * q)) + 8 * j'.val) = 200 * t + 8 * j'.val by omega]
          exact (hcd.of_dmem hd).rest t (by omega) (by omega) j'.val j'.isLt
        rw [hdn, hl]
    · rw [hfr2.word fun i' hi' h => by unfold Lo at h; rcases h with h | h | h <;> revert h <;> range_omega]
      exact (hcd.of_dmem hd).rest t (by omega) ht2 j hj

omit [XHostV] in
theorem cZ_ok : (loadSym cZ.S0.mem 0 1024 8 == .bin .add .W64 (.load 0 1048 8) (.load 0 1024 8) &&
    cZ.S0.reg .rdi == some (.bin .sub .W64 (.load 0 1104 8) (.load 0 1064 8)) &&
    cZ.S0.reg .rsi == some (.bin .add .W64 (.load 0 1112 8) (.lit 1)) && cZ.S0.reg .r8 == some (.load 0 1064 8) &&
    cZ.S0.reg .rsp == some (.ptr 0 1024) && cZ.S0.reg .rbx == some (.reg .rbx) &&
    cZ.S0.reg .r13 == some (.reg .r13) && cZ.S0.reg .rbp == some (.reg .rbp)) = true := by decide +kernel

omit [XHostV] in
theorem cZ_ww : writesWithin cZ.S0 [(0, 1024, 1032)] = true := by decide +kernel

/-- Past the chunk loop: the chunks before `e` done. -/
structure CEnd (k : Nat) (m : MachineData) (F base : BitVec 64) (w len e s : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 140)
  fix : CFix m F base w len e s e st.data
  cdone : CDone m base (min (e * w) len) (s * w) (min (e * w) len) st.data

/-- **To the next chunk**: from past chunk `i`'s remainder to the chunk loop's head, chunk `i + 1` next, or past the
loop. -/
theorem chunk_c {k : Nat} (hp : Placed code k) {m : MachineData} {F base : BitVec 64} {w len e s i : Nat}
    (he : (e - 1) * w < len) (he64 : e < 2 ^ 64) (hlen : len < 2 ^ 56)
    (hM : MemC F base len (s * w) (min (e * w) len) m.dmem)
    (st : MachineState) (hH : C130 k m F base w len e s i st) :
    Eventually (stepX) (fun st' => (i + 1 < e ∧ CHead k m F base w len e s (i + 1) st') ∨
      (i + 1 = e ∧ CEnd k m F base w len e s st')) st := by
  have hlt := hH.lt
  have hiw : i * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i ≤ e - 1)) he
  have hiw1 : i * w + w ≤ e * w := by
    have := Nat.mul_le_mul_right w (show i + 1 ≤ e by omega)
    rwa [Nat.add_mul, Nat.one_mul] at this
  have hsw : s * w ≤ i * w := Nat.mul_le_mul_right w hH.ge
  have hfx := hH.fix
  have hMs : MemC F base len (s * w) (min (e * w) len) st.data.dmem := hM.of_sameOutside hfx.frame hfx.kept
  have f0 := hM.fNw
  have s0 := hM.sNw
  have aSF := hM.sFn
  unfold NoWrap at f0 s0
  have hwf : (EC F st.data).WF := Env.wf_of ⟨⟨hMs.fMap, hMs.fNw⟩, trivial⟩ (by simp)
  have hm : Match (EC F st.data) SC st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, trivial⟩ trivial trivial trivial
  have hld : ∀ o, o + 8 ≤ 2080 → (EC F st.data).load 0 o 8 = word st.data.dmem (F + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hMs.fMap ho
  have hok := cZ_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h1024, hRdi⟩, hRsi⟩, hR8⟩, hRsp⟩, hRbx⟩, hR13⟩, hRbp⟩ := hok
  have hrsi : (Sym.bin .add .W64 (.load 0 1112 8) (.lit 1)).eval (EC F st.data) = BitVec.ofNat 64 (i + 1) := by
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [hld 1112 (by decide), hH.s88, BitVec.ofNat_add]
  -- What both leaves keep.
  have post : ∀ d : MachineData, Match (EC F st.data) cZ.S0 d →
      CFix m F base w len e s (i + 1) d ∧ CDone m base (min (e * w) len) (s * w) (i * w + min w (len - i * w)) d ∧
      d.regs.get64 .rsi = BitVec.ofNat 64 (i + 1) ∧ d.regs.get64 .r8 = BitVec.ofNat 64 w ∧
      (i + 1 < e → d.regs.get64 .rdi = BitVec.ofNat 64 (len - (i + 1) * w)) := by
    intro d hm1
    have hfr := frame_EC hwf hM.fNw hm1 cZ_ww (by decide)
    have hfr' : SameOutside st.data.dmem d.dmem (InRange (F + BitVec.ofNat 64 1024) 8) :=
      hfr.mono fun q ⟨p, hp, h⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        exact h
    have hw8 : ∀ o, o + 8 ≤ 2080 → (1032 ≤ o ∨ o + 8 ≤ 1024) → word d.dmem (F + BitVec.ofNat 64 o) =
        word st.data.dmem (F + BitVec.ofNat 64 o) := fun o h1 h2 => hfr'.word fun t ht h => by revert h; range_omega
    refine ⟨⟨(hm1.regs .rsp _ hRsp).trans (eval_ptr rfl 1024), (hm1.regs .rbx _ hRbx).trans hfx.rbx,
      (hm1.regs .r13 _ hR13).trans hfx.r13, (hm1.regs .rbp _ hRbp).trans hfx.rbp, hm1.df.trans hfx.df, ?_,
      (hw8 1048 (by decide) (by decide)).trans hfx.s24, (hw8 1056 (by decide) (by decide)).trans hfx.s32,
      (hw8 1064 (by decide) (by decide)).trans hfx.s40, (hw8 1072 (by decide) (by decide)).trans hfx.s48,
      (hw8 1080 (by decide) (by decide)).trans hfx.s56, fun q hq => (hfr' q fun h => hq (.inr
        (h.widen (by omega) hM.fNw (by omega)))).trans (hfx.frame q hq), hfx.kept.trans (hm1.kept hwf)⟩,
      ⟨fun t hlo ht j hj => ?_, fun t ht1 ht2 j hj => ?_⟩, (hm1.regs .rsi _ hRsi).trans hrsi,
      (hm1.regs .r8 _ hR8).trans ((hld 1064 (by decide)).trans hfx.s40), fun hi1 => ?_⟩
    · rw [hm1.word hwf (r := 0) rfl rfl (by decide), h1024]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hld 1048 (by decide), hld 1024 (by decide), hfx.s24, hfx.s0, BitVec.add_comm (BitVec.ofNat 64 (200 * w)),
        add_ofNat, Nat.add_mul, Nat.one_mul]
      congr 2
      omega
    · rw [hfr'.word fun t' ht' h => by revert h; range_omega]
      exact hH.cdone.done t hlo ht j hj
    · rw [hfr'.word fun t' ht' h => by revert h; range_omega]
      exact hH.cdone.rest t ht1 ht2 j hj
    · have hfull : (i + 1) * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i + 1 ≤ e - 1)) he
      rw [hm1.regs .rdi _ hRdi]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hld 1104 (by decide), hld 1064 (by decide), hH.s80, hfx.s40]
      rw [Nat.add_mul, Nat.one_mul] at hfull ⊢
      rw [ofNat_sub_ofNat (by omega) (by omega)]
      congr 1
      omega
  refine walk_then hp cZ hwf (by walk_ret) hH.pc hm
    ⟨fun st1 ⟨hm1, hcc, hpc1⟩ => .done _ ?_, fun st1 ⟨hm1, hcc, hpc1⟩ => .done _ ?_, trivial⟩
  · obtain ⟨hfix, hcd, hsi, hr8, hdi⟩ := post st1.data hm1
    have hc : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 1112 8) (.lit 1)) (.load 0 1080 8))).eval
        (EC F st.data) = true := hcc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc
    rw [hrsi, show (Sym.load 0 1080 8).eval (EC F st.data) = (EC F st.data).load 0 1080 8 from rfl,
      hld 1080 (by decide), hfx.s56] at hc
    have hi1 : i + 1 < e := by
      rcases Nat.lt_or_ge (i + 1) e with h | h
      · exact h
      · exact absurd (by rw [show i + 1 = e by omega]) hc
    have hcl : i * w + min w (len - i * w) = (i + 1) * w := by
      have hfull : (i + 1) * w < len := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right w (by omega : i + 1 ≤ e - 1)) he
      rw [Nat.add_mul, Nat.one_mul] at hfull ⊢
      omega
    exact .inl ⟨hi1, hpc1, hi1, by have := hH.ge; omega, hsi, hr8, hdi hi1, hfix, hcl ▸ hcd⟩
  · obtain ⟨hfix, hcd, -, -, -⟩ := post st1.data hm1
    have hc : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.load 0 1112 8) (.lit 1)) (.load 0 1080 8))).eval
        (EC F st.data) = false := hcc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc
    rw [hrsi, show (Sym.load 0 1080 8).eval (EC F st.data) = (EC F st.data).load 0 1080 8 from rfl,
      hld 1080 (by decide), hfx.s56] at hc
    have hi1 : i + 1 = e := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt he64] at this
      exact this
    have hcl : i * w + min w (len - i * w) = min (e * w) len := by
      rw [← hi1, Nat.add_mul, Nat.one_mul]
      omega
    subst hi1
    exact .inr ⟨rfl, hpc1, hfix, hcl ▸ hcd⟩

/-- **The chunk loop**: from its head with chunk `s` next, past it with the chunks from `s` to `e` done. -/
theorem chunks {k : Nat} (hp : Placed code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post)
    {m : MachineData} {F base : BitVec 64} {w len e s : Nat} (hw : 0 < w) (hw64 : w < 2 ^ 64) (hlen : len < 2 ^ 56)
    (he : (e - 1) * w < len) (he64 : e < 2 ^ 64) (hM : MemC F base len (s * w) (min (e * w) len) m.dmem)
    (st : MachineState)
    (h0 : CHead k m F base w len e s s st) : Eventually (stepX) (CEnd k m F base w len e s) st :=
  Sym.loop (Q := CEnd k m F base w len e s) (fun j st => ∃ i, j = e - i ∧ CHead k m F base w len e s i st)
    (fun _ st ⟨i, hj, hH⟩ => Eventually.bind (chunk_a hp hms hpm hw hw64 hlen he hM st hH) fun st1 h1 =>
      Eventually.bind (chunk_b hp hkf hlen he hM st1 h1) fun st2 h2 =>
        Eventually.mono (chunk_c hp he he64 hlen hM st2 h2) fun st3 h3 =>
          h3.elim (fun ⟨hi, hH'⟩ => .inr ⟨e - (i + 1), by omega, i + 1, rfl, hH'⟩) fun ⟨_, hE⟩ => .inl hE)
    ⟨s, rfl, h0⟩

/-! ## The task: prologue, chunk loop, epilogue -/

/-- At the entry: the saves' area and the return address, 56 bytes from RSP - 48 (region 0). -/
def SP1 : SState := init [56] [(.rsp, .ptr 0 48)]

/-- After the frame's alignment: the frame (region 0), the closure's data (region 1). -/
def SP2 : SState := init [2080, 24] [(.rsp, .ptr 0 1024), (.rdi, .ptr 1 0)]

/-- At the exit: the saves' area, RBP 40 into it. -/
def SP3 : SState := init [56] [(.rbp, .ptr 0 40)]

-- The pushes and the frame's alignment.
sym_walk pA := run code jumps [10] 0 SP1

-- The slots from the closure's data, to the chunk loop's head or past it.
sym_walk pB := run code jumps [30, 140] 10 SP2

-- The pops and the return.
sym_walk pC := run code jumps [] 140 SP3

/-- RSP after the alignment, from the saves' area. -/
def alS : Sym := .bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1056)

omit [XHostV] in
theorem pA_ok : (pA.S0.reg .rsp == some alS && pA.S0.reg .rbp == some (.ptr 0 40) &&
    pA.S0.reg .rdi == some (.reg .rdi) && pA.S0.reg .rsi == some (.reg .rsi) && pA.S0.reg .rdx == some (.reg .rdx) &&
    loadSym pA.S0.mem 0 0 8 == .reg .rbx && loadSym pA.S0.mem 0 8 8 == .reg .r12 &&
    loadSym pA.S0.mem 0 16 8 == .reg .r13 && loadSym pA.S0.mem 0 24 8 == .reg .r14 &&
    loadSym pA.S0.mem 0 32 8 == .reg .r15 && loadSym pA.S0.mem 0 40 8 == .reg .rbp) = true := by decide +kernel

omit [XHostV] in
theorem pA_ww : writesWithin pA.S0 [(0, 0, 48)] = true := by decide +kernel

/-- The slots the prologue writes. -/
def wsS : Sym := .bin .mul .W64 (.load 1 8 8) (.reg .rsi)

omit [XHostV] in
theorem pB_ok : (pB.S1.reg .rdi == some (.bin .sub .W64 (.load 1 16 8) wsS) && pB.S1.reg .rsi == some (.reg .rsi) &&
    pB.S1.reg .r8 == some (.load 1 8 8) && pB.S1.reg .rsp == some (.ptr 0 1024) &&
    pB.S1.reg .rbx == some (.ptr 0 1184) && pB.S1.reg .r13 == some (.ptr 0 1160) &&
    pB.S1.reg .rbp == some (.reg .rbp) && pB.S0.reg .rbp == some (.reg .rbp) &&
    loadSym pB.S1.mem 0 1024 8 == .bin .add .W64 (.bin .mul .W64 wsS (.lit 200))
      (.bin .add .W64 (.lit 200) (.load 1 0 8)) &&
    loadSym pB.S1.mem 0 1048 8 == .bin .mul .W64 (.load 1 8 8) (.lit 200) &&
    loadSym pB.S1.mem 0 1056 8 == .load 1 16 8 && loadSym pB.S1.mem 0 1064 8 == .load 1 8 8 &&
    loadSym pB.S1.mem 0 1072 8 == .load 1 0 8 && loadSym pB.S1.mem 0 1080 8 == .reg .rdx) = true := by
  decide +kernel

omit [XHostV] in
theorem pB_ww : (writesWithin pB.S0 [(0, 1024, 2080)] && writesWithin pB.S1 [(0, 1024, 2080)]) = true := by
  decide +kernel

omit [XHostV] in
theorem pC_ok : (pC.S0.reg .rsp == some (.ptr 0 56) && pC.S0.reg .rbp == some (.load 0 40 8) &&
    pC.S0.reg .rbx == some (.load 0 0 8) && pC.S0.reg .r12 == some (.load 0 8 8) &&
    pC.S0.reg .r13 == some (.load 0 16 8) && pC.S0.reg .r14 == some (.load 0 24 8) &&
    pC.S0.reg .r15 == some (.load 0 32 8) && pC.S0.mem == []) = true := by decide +kernel

omit [XHostV] in
/-- RSP aligned down to 32 bytes: `AND` with `-32`. -/
theorem and_m32 (x : BitVec 64) : (x &&& BitVec.ofNat 64 18446744073709551584).toNat = 32 * (x.toNat / 32) := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (18446744073709551584 : Nat) = (2 ^ 64 - 1) ^^^ (2 ^ 5 - 1) by decide, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one,
    show 32 * (x.toNat / 32) = (x.toNat >>> 5) <<< 5 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h5 : i < 5
  · simp [h5, show i < 64 by omega, show ¬(5 ≤ i) by omega]
  · by_cases h64 : i < 64
    · simp only [h5, h64, decide_true, decide_false, Bool.xor_false, Bool.and_true, ge_iff_le,
        show 5 ≤ i by omega, Bool.true_and]
      congr 1; omega
    · simp only [h5, h64, decide_false, Bool.xor_false, Bool.and_false, ge_iff_le, show 5 ≤ i by omega,
        decide_true, Bool.true_and]
      rw [show 5 + (i - 5) = i by omega, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt
        (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The closure's address. -/
def clo (m : MachineData) : BitVec 64 := m.regs.get64 .rdi
/-- The states' address, the chunk width and the states' number, from the closure. -/
def baseOf (m : MachineData) : BitVec 64 := word m.dmem (clo m)
def wOf (m : MachineData) : Nat := (word m.dmem (clo m + BitVec.ofNat 64 8)).toNat
def lenOf (m : MachineData) : Nat := (word m.dmem (clo m + BitVec.ofNat 64 16)).toNat
/-- The task's range of chunks. -/
def sOf (m : MachineData) : Nat := (m.regs.get64 .rsi).toNat
def eOf (m : MachineData) : Nat := (m.regs.get64 .rdx).toNat
/-- The saves' area: 48 bytes below the return address. -/
def SA (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 48
/-- The frame: 2080 bytes below the saves' area aligned down to 32 bytes. -/
def FOf (m : MachineData) : BitVec 64 := (SA m &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 2080
/-- The stack the task may use: 2160 bytes below the return address, and it. -/
def TOf (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 2160

/-- The range's states: those of its chunks. -/
def OutR (m : MachineData) : BitVec 64 → Prop :=
  Rg (baseOf m) (sOf m * wOf m) (min (eOf m * wOf m) (lenOf m))

/-- The precondition: the closure's data, the range's states, the stack and the tables data memory, apart, none
wrapping around (nor the states); a non-empty chunk width, chunks before the range's end each with a state; the
direction flag clear. -/
structure Pre (m : MachineData) : Prop where
  cMap : Mapped m.dmem (clo m) 24
  cNw : NoWrap (clo m) 24
  w0 : 0 < wOf m
  lenLt : lenOf m < 2 ^ 56
  eLt : sOf m < eOf m → (eOf m - 1) * wOf m < lenOf m
  sMap : sOf m < eOf m → Mapped m.dmem (baseOf m + BitVec.ofNat 64 (200 * (sOf m * wOf m)))
    (200 * (min (eOf m * wOf m) (lenOf m) - sOf m * wOf m))
  sNw : NoWrap (baseOf m) (200 * lenOf m)
  sp : 2160 ≤ (rspOf m).toNat
  tMap : Mapped m.dmem (TOf m) 2168
  tNw : NoWrap (TOf m) 2168
  df : m.df = false
  sT : sOf m < eOf m → Apart (baseOf m + BitVec.ofNat 64 (200 * (sOf m * wOf m)))
    (200 * (min (eOf m * wOf m) (lenOf m) - sOf m * wOf m)) (TOf m) 2168
  cT : Apart (clo m) 24 (TOf m) 2168
  rcAt : BytesAt m.dmem (tbl rcL) rcBytes
  rcNw : NoWrap (tbl rcL) 192
  m0At : BytesAt m.dmem (tbl m0L) (maskBytes 1)
  m0Nw : NoWrap (tbl m0L) 32
  m0Al : (tbl m0L).toNat % 2 ^ 5 = 0
  m1At : BytesAt m.dmem (tbl m1L) (maskBytes 7)
  m1Nw : NoWrap (tbl m1L) 32
  m1Al : (tbl m1L).toNat % 2 ^ 5 = 0
  sRc : Apart (baseOf m) (200 * lenOf m) (tbl rcL) 192
  sM0 : Apart (baseOf m) (200 * lenOf m) (tbl m0L) 32
  sM1 : Apart (baseOf m) (200 * lenOf m) (tbl m1L) 32
  tRc : Apart (TOf m) 2168 (tbl rcL) 192
  tM0 : Apart (TOf m) 2168 (tbl m0L) 32
  tM1 : Apart (TOf m) 2168 (tbl m1L) 32
  rcM0 : Apart (tbl rcL) 192 (tbl m0L) 32
  rcM1 : Apart (tbl rcL) 192 (tbl m1L) 32
  m0M1 : Apart (tbl m0L) 32 (tbl m1L) 32

/-- The postcondition: the states of the chunks in the range are Keccak-f[1600] of themselves; every other byte as
it was but those states and the stack below the return address; the callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  (∀ t, sOf m * wOf m ≤ t → t < min (eOf m * wOf m) (lenOf m) → ∀ j < 25,
    word m'.dmem (baseOf m + BitVec.ofNat 64 (200 * t + 8 * j)) =
      (lane (keccakF1600 (lanesAt m.dmem (baseOf m + BitVec.ofNat 64 (200 * t)))) j).toBitVec) ∧
    SameOutside m.dmem m'.dmem (fun p => OutR m p ∨ InRange (TOf m) 2160 p) ∧ Saved m m'

/-- The saves' slots, from the saves' area. -/
def saves : List (Reg64 × Nat) := [(.rbx, 0), (.r12, 8), (.r13, 16), (.r14, 24), (.r15, 32), (.rbp, 40)]

/-- At the exit, the saves and the return address in their slots. -/
structure AtEnd (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 140)
  rbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40
  saves : ∀ p ∈ saves, word st.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1
  ret : word st.data.dmem (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m)
  map : Mapped st.data.dmem (SA m) 56
  nw : NoWrap (SA m) 56

/-- **The epilogue**: the saves restored, the machine returns, memory as it was. -/
theorem epilogue {k : Nat} (hp : Placed code k) {m : MachineData} (st : MachineState)
    (hE : AtEnd k m st) :
    Eventually (stepX) (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧ (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) ∧
      st'.data.df = st.data.df) st := by
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hE.map, hE.nw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SP3 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hE.rbp.trans (by show _ = SA m + BitVec.ofInt 64 40; rfl), trivial⟩ trivial trivial trivial
  have hok := pC_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hsp', hbp⟩, hbx⟩, h12⟩, h13⟩, h14⟩, h15⟩, hmem⟩ := hok
  have hld : ∀ o, o + 8 ≤ 56 → E.load 0 o 8 = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hE.map ho
  have hsv : ∀ p ∈ saves, ∀ v : Sym, v = .load 0 p.2 8 → v.eval E = m.regs.get64 p.1 := fun p hp v hv => by
    subst hv
    have h8 : p.2 + 8 ≤ 56 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hld p.2 h8).trans (hE.saves p hp)
  refine walk_then hp pC hwf (by walk_ret) hE.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ⟨?_, ?_, ?_, ?_, hm'.df⟩, trivial⟩
  · simp only [Stop.Ok] at hpc'
    rw [hpc', show (Sym.load 0 48 8).eval E = E.load 0 48 8 from rfl, hld 48 (by decide), hE.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp']
    show SA m + BitVec.ofInt 64 56 = rspOf m + 8#64
    apply BitVec.eq_of_toNat_eq
    simp only [SA, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    omega
  · exact Match.dmem_eq hm' hwf hmem
  · intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact (hm'.regs .rbx _ hbx).trans (hsv (.rbx, 0) (by simp [saves]) _ rfl)
    · exact (hm'.regs .rbp _ hbp).trans (hsv (.rbp, 40) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r12 _ h12).trans (hsv (.r12, 8) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r13 _ h13).trans (hsv (.r13, 16) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r14 _ h14).trans (hsv (.r14, 24) (by simp [saves]) _ rfl)
    · exact (hm'.regs .r15 _ h15).trans (hsv (.r15, 32) (by simp [saves]) _ rfl)

omit [XHostV] in
theorem ofNat_toNat64 (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

/-- Where the saves' area, the frame and the stack lie. -/
theorem Pre.addr {m : MachineData} (hpre : Pre m) :
    (TOf m).toNat = (rspOf m).toNat - 2160 ∧ (SA m).toNat = (rspOf m).toNat - 48 ∧
      (TOf m).toNat < (FOf m).toNat ∧ (FOf m).toNat + 2080 ≤ (SA m).toNat ∧ (FOf m).toNat % 2 ^ 5 = 0 ∧
      SA m = TOf m + BitVec.ofNat 64 2112 ∧ FOf m = TOf m + BitVec.ofNat 64 ((FOf m).toNat - (TOf m).toNat) := by
  have hsp := hpre.sp
  have t0 := hpre.tNw
  unfold NoWrap at t0
  have hT : (TOf m).toNat = (rspOf m).toNat - 2160 := by
    unfold TOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hS : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hal := and_m32 (SA m)
  have hF : (FOf m).toNat = 32 * ((SA m).toNat / 32) - 2080 := by
    unfold FOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal]; simp; omega), hal]
    simp
  refine ⟨hT, hS, by omega, by omega, by omega, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega

/-- The range: its first state before its end, within the states. -/
theorem Pre.rg {m : MachineData} (hpre : Pre m) (hlt : sOf m < eOf m) :
    sOf m * wOf m < min (eOf m * wOf m) (lenOf m) :=
  rg_lt hpre.w0 (hpre.eLt hlt) hlt

/-- The range's states apart from the stack, as numbers. -/
theorem Pre.sTn {m : MachineData} (hpre : Pre m) (hlt : sOf m < eOf m) :
    (baseOf m).toNat + 200 * min (eOf m * wOf m) (lenOf m) ≤ (TOf m).toNat ∨
      (TOf m).toNat + 2168 ≤ (baseOf m).toNat + 200 * (sOf m * wOf m) := by
  have hr := hpre.rg hlt
  have s0 := hpre.sNw
  have a0 := hpre.sT hlt
  unfold NoWrap at s0
  unfold Apart at a0
  rw [toNat_add_ofNat _ _ (by omega)] at a0
  omega

/-- The chunk loop's memory, from the task's precondition. -/
theorem memC_tail {m : MachineData} (hpre : Pre m) (hlt : sOf m < eOf m) {d1 d2 : DataMem} (hk1 : Kept m.dmem d1)
    (hk2 : Kept d1 d2) (hfr : SameOutside m.dmem d2 fun p => OutR m p ∨ InRange (TOf m) 2160 p) :
    MemC (FOf m) (baseOf m) (lenOf m) (sOf m * wOf m) (min (eOf m * wOf m) (lenOf m)) d2 := by
  obtain ⟨hT, hS, hTF, hFS, hFal, -, hFT⟩ := hpre.addr
  have hr := hpre.rg hlt
  have hfr' : SameOutside m.dmem d2 fun p => InRange (baseOf m) (200 * lenOf m) p ∨ InRange (TOf m) 2160 p :=
    hfr.mono fun p h => h.elim (fun h => .inl (rg_all hpre.sNw (Nat.min_le_right _ _) (by omega) h)) .inr
  have t0 := hpre.tNw
  have s0 := hpre.sNw
  have r0 := hpre.rcNw
  have h0n := hpre.m0Nw
  have h1n := hpre.m1Nw
  have aST := hpre.sT hlt
  have a1 := hpre.sRc
  have a2 := hpre.sM0
  have a3 := hpre.sM1
  have a4 := hpre.tRc
  have a5 := hpre.tM0
  have a6 := hpre.tM1
  unfold NoWrap at t0 s0 r0 h0n h1n
  unfold Apart at aST a1 a2 a3 a4 a5 a6
  refine ⟨(hpre.sMap hlt).of_kept (hk1.trans hk2), hpre.sNw, by omega, Nat.min_le_right _ _,
    (hFT ▸ hpre.tMap.shift (by omega)).of_kept (hk1.trans hk2), by unfold NoWrap; omega, hFal, by unfold Apart; omega,
    hpre.rcAt.of_sameOutside hfr' fun i hi => ?_, hpre.rcNw, hpre.m0At.of_sameOutside hfr' fun i hi => ?_, hpre.m0Nw,
    hpre.m0Al, hpre.m1At.of_sameOutside hfr' fun i hi => ?_, hpre.m1Nw, hpre.m1Al, hpre.sRc, hpre.sM0, hpre.sM1,
    by unfold Apart; omega, by unfold Apart; omega, by unfold Apart; omega, hpre.rcM0, hpre.rcM1, hpre.m0M1⟩
  · rw [rcBytes_length] at hi; range_omega
  · rw [show (maskBytes 1).length = 32 by decide] at hi; range_omega
  · rw [show (maskBytes 7).length = 32 by decide] at hi; range_omega

/-- The exit's facts, from the pushes and a frame that leaves the saves' area. -/
theorem atEnd_tail {k : Nat} {m : MachineData} (hpre : Pre m) (hlt : sOf m < eOf m) {d1 : DataMem}
    {st : MachineState} (hf1 : SameOutside m.dmem d1 (InRange (SA m) 48)) (hk1 : Kept m.dmem d1)
    (hsv1 : ∀ p ∈ saves, word d1 (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1)
    (hf : SameOutside d1 st.data.dmem fun p => OutR m p ∨ InRange (FOf m) 2080 p)
    (hk : Kept d1 st.data.dmem) (hpc : st.pc = Host.addrOf (k + 140))
    (hbp : st.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40) : AtEnd k m st := by
  obtain ⟨hT, hS, hTF, hFS, -, hSA, -⟩ := hpre.addr
  have hr := hpre.rg hlt
  have t0 := hpre.tNw
  have s0 := hpre.sNw
  have aST := hpre.sTn hlt
  unfold NoWrap at t0 s0
  refine ⟨hpc, hbp, fun p hp' => ?_, ?_, ((hSA ▸ hpre.tMap.shift (by omega)).of_kept hk1).of_kept hk,
    by unfold NoWrap; omega⟩
  · have h8 : p.2 + 8 ≤ 48 := by
      simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hf.word (a := SA m + BitVec.ofNat 64 p.2) fun t ht h => by
      rcases h with h | h <;> (try unfold OutR Rg at h) <;> revert h <;> range_omega]
    exact hsv1 p hp'
  · rw [hf.word (a := SA m + BitVec.ofNat 64 48) fun t ht h => by
        rcases h with h | h <;> (try unfold OutR Rg at h) <;> revert h <;> range_omega,
      hf1.word (a := SA m + BitVec.ofNat 64 48) fun t ht h => by revert h; range_omega]
    unfold SA
    rw [BitVec.sub_add_cancel]

/-- The range's states as the prologue leaves them: as they were. -/
theorem lanes_tail {m : MachineData} (hpre : Pre m) (hlt : sOf m < eOf m) {d1 d2 : DataMem}
    (hf1 : SameOutside m.dmem d1 (InRange (SA m) 48))
    (hf2 : SameOutside d1 d2 (InRange (FOf m + BitVec.ofNat 64 1024) 1056)) {t : Nat} (ht1 : sOf m * wOf m ≤ t)
    (ht2 : t < min (eOf m * wOf m) (lenOf m)) :
    lanesAt d2 (baseOf m + BitVec.ofNat 64 (200 * t)) = lanesAt m.dmem (baseOf m + BitVec.ofNat 64 (200 * t)) := by
  obtain ⟨hT, hS, hTF, hFS, -, -, -⟩ := hpre.addr
  have t0 := hpre.tNw
  have s0 := hpre.sNw
  have aST := hpre.sTn hlt
  unfold NoWrap at t0 s0
  unfold lanesAt
  congr 1
  funext j'
  congr 1
  have hj' := j'.isLt
  rw [add_ofNat, hf2.word (a := baseOf m + BitVec.ofNat 64 (200 * t + 8 * j'.val)) fun t' ht' h => by
      revert h; range_omega,
    hf1.word (a := baseOf m + BitVec.ofNat 64 (200 * t + 8 * j'.val)) fun t' ht' h => by revert h; range_omega]

/-- The task's frame, from its pieces'. -/
theorem frame_tail {m : MachineData} (hpre : Pre m) {d1 d2 d3 : DataMem}
    (hf1 : SameOutside m.dmem d1 (InRange (SA m) 48))
    (hf2 : SameOutside d1 d2 (InRange (FOf m + BitVec.ofNat 64 1024) 1056))
    (hf3 : SameOutside d2 d3 fun p => OutR m p ∨ InRange (FOf m) 2080 p) :
    SameOutside m.dmem d3 fun p => OutR m p ∨ InRange (TOf m) 2160 p := by
  obtain ⟨hT, hS, hTF, hFS, -, -, -⟩ := hpre.addr
  have t0 := hpre.tNw
  unfold NoWrap at t0
  intro q hq
  rw [hf3 q fun h => hq (h.elim .inl fun h => .inr (by revert h; range_omega)),
    hf2 q fun h => hq (.inr (by revert h; range_omega)), hf1 q fun h => hq (.inr (by revert h; range_omega))]

/-- **The task after its prologue**: from the chunk loop's first head, the chunks, the epilogue, the contract's
postcondition. -/
theorem spec_tail {k : Nat} (hp : Placed code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post) {m : MachineData} (hpre : Pre m)
    {st1 st2 : MachineState} (hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48))
    (hk1 : Kept m.dmem st1.data.dmem)
    (hsv1 : ∀ p ∈ saves, word st1.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1)
    (hf2 : SameOutside st1.data.dmem st2.data.dmem (InRange (FOf m + BitVec.ofNat 64 1024) 1056))
    (hk2 : Kept st1.data.dmem st2.data.dmem) (hbp2 : st2.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40)
    (hlt : sOf m < eOf m)
    (hC : CHead k st2.data (FOf m) (baseOf m) (wOf m) (lenOf m) (eOf m) (sOf m) (sOf m) st2) :
    Eventually (stepX)
      (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧ Post m st'.data) st2 := by
  obtain ⟨hT, hS, hTF, hFS, -, -, -⟩ := hpre.addr
  have hfr2 : SameOutside m.dmem st2.data.dmem fun p => OutR m p ∨ InRange (TOf m) 2160 p :=
    frame_tail hpre hf1 hf2 fun _ _ => rfl
  have hMC := memC_tail hpre hlt hk1 hk2 hfr2
  refine Eventually.bind (chunks hp hms hpm hkf hpre.w0 (word m.dmem (clo m + BitVec.ofNat 64 8)).isLt hpre.lenLt
    (hpre.eLt hlt) (m.regs.get64 .rdx).isLt hMC st2 hC) fun st3 hE => ?_
  have hfx3 := hE.fix
  have hFnw : NoWrap (FOf m) 2080 := by have := hpre.tNw; unfold NoWrap at *; omega
  have hf13 : SameOutside st1.data.dmem st3.data.dmem (fun p => OutR m p ∨ InRange (FOf m) 2080 p) :=
    (hf2.trans hfx3.frame).mono fun q h => h.elim (fun h => .inr (h.widen (by omega) hFnw (by omega))) id
  have hE3 := atEnd_tail hpre hlt hf1 hk1 hsv1 hf13 (hk2.trans hfx3.kept) hE.pc (hfx3.rbp.trans hbp2)
  refine Eventually.mono (epilogue hp st3 hE3)
    fun st4 ⟨hpc4, hsp4, hd4, hcs4, hdf4⟩ => ⟨hpc4, hsp4, fun t ht1 ht2 j hj => ?_,
      hd4 ▸ frame_tail hpre hf1 hf2 hfx3.frame, hcs4, hd4 ▸ (hk1.trans hk2).trans hfx3.kept,
      hdf4.trans (hfx3.df.trans hpre.df.symm)⟩
  rw [hd4, hE.cdone.done t ht1 ht2 j hj, lanes_tail hpre hlt hf1 hf2 ht1 ht2]

/-- **The contract**: placed anywhere, with its callees' contracts, `keccak_outputs`'s pool task returns with every
state of its chunks Keccak-f[1600] of itself, as `formal/` defines it, every other byte as it was but those states
and its stack, the callee-saved registers kept. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    (hpm : Spec (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Post)
    (hkf : Spec (Labels.label kfL) Permute.Pre Permute.Post) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have hsp := hpre.sp
  have t0 := hpre.tNw
  have s0 := hpre.sNw
  have c0 := hpre.cNw
  have aCT := hpre.cT
  unfold NoWrap at t0 s0 c0
  unfold Apart at aCT
  have hT : (TOf m).toNat = (rspOf m).toNat - 2160 := by
    unfold TOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hS : (SA m).toNat = (rspOf m).toNat - 48 := by
    unfold SA
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
  have hal := and_m32 (SA m)
  have hF : (FOf m).toNat = 32 * ((SA m).toNat / 32) - 2080 := by
    unfold FOf
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal]; simp; omega), hal]
    simp
  have hSA : SA m = TOf m + BitVec.ofNat 64 2112 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hFT : FOf m = TOf m + BitVec.ofNat 64 ((FOf m).toNat - (TOf m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  -- The pushes and the alignment.
  have hSmap : Mapped m.dmem (SA m) 56 := hSA ▸ hpre.tMap.shift (by omega)
  have hSnw : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E1 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf1 : E1.WF := Env.wf_of ⟨⟨hSmap, hSnw⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm1 : Match E1 SP1 m := match_ofMachine ⟨rfl, trivial⟩
    ⟨by show rspOf m = SA m + BitVec.ofInt 64 48; unfold SA; rw [show BitVec.ofInt 64 48 = BitVec.ofNat 64 48 from rfl,
      BitVec.sub_add_cancel], trivial⟩ trivial trivial trivial
  have hA := pA_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩, hA6⟩, hA7⟩, hA8⟩, hA9⟩, hA10⟩, hA11⟩ := hA
  refine walk_then hp pA hwf1 (by walk_ret) rfl hm1 ⟨fun st1 ⟨hm1', _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept m.dmem st1.data.dmem := hm1'.kept hwf1
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) :=
    (hm1'.sameOutside_within hwf1 pA_ww).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      simp only [E1, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by omega)).mpr ⟨by omega, by omega⟩
  have hrsp1 : rspOf st1.data = FOf m + BitVec.ofNat 64 1024 := by
    rw [show rspOf st1.data = _ from hm1'.regs .rsp _ hA1]
    simp only [alS, Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (E1.base 0 + BitVec.ofInt 64 0) = SA m by
      rw [Env.base_eq (b := SA m) (n := 56) rfl]; exact BitVec.add_zero _]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega), hF, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hal]; simp; omega), hal]
    simp
    omega
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 :=
    (hm1'.regs .rbp _ hA2).trans (by rw [show (Sym.ptr 0 40).eval E1 = E1.base 0 + BitVec.ofInt 64 40 from rfl,
      Env.base_eq (b := SA m) (n := 56) rfl]; rfl)
  have hsv1 : ∀ p ∈ saves, word st1.data.dmem (SA m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
    intro p hp'
    simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA6]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA7]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA8]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA9]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA10]; rfl
    · rw [hm1'.word hwf1 (r := 0) rfl rfl (by decide), hA11]; rfl
  -- The slots, from the closure's data.
  have hFmap : Mapped st1.data.dmem (FOf m) 2080 := (hFT ▸ hpre.tMap.shift (by omega)).of_kept hk1
  have hFnw : NoWrap (FOf m) 2080 := by unfold NoWrap; omega
  have hCF : Apart (FOf m) 2080 (clo m) 24 := by unfold Apart; omega
  let E2 := Env.ofMachine st1.data [(FOf m, 2080), (clo m, 24)] (fun _ => 0) 0
  have hwf2 : E2.WF := Env.wf_of ⟨⟨hFmap, hFnw⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [E2, hCF])
  have hrdi1 : st1.data.regs.get64 .rdi = clo m := hm1'.regs .rdi _ hA3
  have hm2 : Match E2 SP2 st1.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hrsp1.trans (by rw [show (Sym.ptr 0 1024).eval E2 = E2.base 0 + BitVec.ofInt 64 1024 from rfl,
      Env.base_eq (b := FOf m) (n := 2080) rfl]; rfl), hrdi1.trans (by
      rw [show (Sym.ptr 1 0).eval E2 = E2.base 1 + BitVec.ofInt 64 0 from rfl,
        Env.base_eq (b := clo m) (n := 24) rfl]; exact (BitVec.add_zero _).symm), trivial⟩ trivial trivial trivial
  have hww := pB_ww
  simp only [Bool.and_eq_true] at hww
  have hframe2 : ∀ (S : SState) (d : MachineData), Match E2 S d → writesWithin S [(0, 1024, 2080)] = true →
      SameOutside st1.data.dmem d.dmem (InRange (FOf m + BitVec.ofNat 64 1024) 1056) := fun S d hm hw =>
    (hm.sameOutside_within hwf2 hw).mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      simp only [E2, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact (inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr
        ⟨by rw [toNat_add_ofNat _ _ (by omega)]; omega, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩
  have hB := pB_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hB6⟩, hB7⟩, hBp0⟩, hS0⟩, hS24⟩, hS32⟩, hS40⟩, hS48⟩, hS56⟩ := hB
  -- At the exit: the saves and the return address where the pushes left them.
  have hend : ∀ st' : MachineState, st'.pc = Host.addrOf (k + 140) →
      st'.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 →
      SameOutside st1.data.dmem st'.data.dmem (InRange (FOf m) 2080) → Kept st1.data.dmem st'.data.dmem →
      Eventually (stepX) (fun st'' => st''.pc = retOf m ∧ rspOf st''.data = rspOf m + 8#64 ∧
        st''.data.dmem = st'.data.dmem ∧ (∀ r, calleeSaved r = true → st''.data.regs.get64 r = m.regs.get64 r) ∧
        st''.data.df = st'.data.df) st' := by
    intro st' hpc' hbp' hfr' hk'
    refine epilogue hp st' ⟨hpc', hbp', fun p hp' => ?_, ?_, (hSmap.of_kept hk1).of_kept hk', hSnw⟩
    · have h8 : p.2 + 8 ≤ 48 := by
        simp only [saves, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [hfr'.word fun t ht h => by revert h; range_omega]
      exact hsv1 p hp'
    · rw [hfr'.word fun t ht h => by revert h; range_omega,
        hf1.word fun t ht h => by revert h; range_omega]
      unfold SA
      rw [BitVec.sub_add_cancel]
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1'.regs .rsi _ hA4
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1'.regs .rdx _ hA5
  have hpost : ∀ st' : MachineState, SameOutside m.dmem st'.data.dmem
      (fun p => OutR m p ∨ InRange (TOf m) 2160 p) → Kept m.dmem st'.data.dmem →
      st'.data.df = m.df → (∀ r, calleeSaved r = true → st'.data.regs.get64 r = m.regs.get64 r) →
      (∀ t, sOf m * wOf m ≤ t → t < min (eOf m * wOf m) (lenOf m) → ∀ j < 25,
        word st'.data.dmem (baseOf m + BitVec.ofNat 64 (200 * t + 8 * j)) =
          (lane (keccakF1600 (lanesAt m.dmem (baseOf m + BitVec.ofNat 64 (200 * t)))) j).toBitVec) →
      Post m st'.data := fun st' hfr hk hdf hcs hw => ⟨hw, hfr, hcs, hk, hdf⟩
  have hfr12 : ∀ d : MachineData, SameOutside st1.data.dmem d.dmem (InRange (FOf m + BitVec.ofNat 64 1024) 1056) →
      SameOutside m.dmem d.dmem (fun p => OutR m p ∨ InRange (TOf m) 2160 p) :=
    fun d hf q hq => (hf q fun h => hq (.inr (by revert h; range_omega))).trans
      (hf1 q fun h => hq (.inr (by revert h; range_omega)))
  refine walk_then hp pB hwf2 (by walk_ret) hpc1 hm2
    ⟨fun st2 ⟨hm2', hc2, hpc2⟩ => ?_, fun st2 ⟨hm2', hc2, hpc2⟩ => ?_, trivial⟩
  · -- An empty range: straight to the exit.
    have hc : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E2 = true := hc2.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not] at hc
    have hes : eOf m ≤ sOf m := by
      have : ¬(st1.data.regs.get64 .rsi).toNat < (st1.data.regs.get64 .rdx).toNat := hc
      rw [hrsi1, hrdx1] at this
      unfold sOf eOf
      omega
    have hf2 := hframe2 pB.S0 st2.data hm2' hww.1
    have hk2 : Kept st1.data.dmem st2.data.dmem := hm2'.kept hwf2
    have hbp2 : st2.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm2'.regs .rbp _ hBp0).trans hrbp1
    refine Eventually.mono (hend st2 hpc2 hbp2 (hf2.mono fun q h => h.widen (by omega) hFnw (by omega)) hk2)
      fun st3 ⟨hpc3, hsp3, hd3, hcs3, hdf3⟩ => ⟨hpc3, hsp3, hpost st3 (hd3 ▸ hfr12 st2.data hf2)
        (hd3 ▸ hk1.trans hk2) (hdf3.trans (hm2'.df.trans hm1'.df)) hcs3 fun t ht1 ht2 => ?_⟩
    have hle : eOf m * wOf m ≤ sOf m * wOf m := Nat.mul_le_mul_right _ hes
    omega
  · -- The chunk loop.
    have hc : (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E2 = false := hc2.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_false', BitVec.ult, decide_eq_true_eq] at hc
    have hlt : sOf m < eOf m := by
      have : (st1.data.regs.get64 .rsi).toNat < (st1.data.regs.get64 .rdx).toNat := hc
      rw [hrsi1, hrdx1] at this
      exact this
    have he := hpre.eLt hlt
    have hw := hpre.w0
    have hw64 : wOf m < 2 ^ 64 := (word m.dmem (clo m + BitVec.ofNat 64 8)).isLt
    have hs64 : sOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
    have he64 : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
    have hlen := hpre.lenLt
    have hsw : sOf m * wOf m < lenOf m := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) he
    have hf2 := hframe2 pB.S1 st2.data hm2' hww.2
    have hk2 : Kept st1.data.dmem st2.data.dmem := hm2'.kept hwf2
    have hcl : ∀ o, o + 8 ≤ 24 → E2.load 1 o 8 = word m.dmem (clo m + BitVec.ofNat 64 o) := fun o ho =>
      (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hf1.word fun t ht h => by revert h; range_omega)
    have hbase : E2.load 1 0 8 = baseOf m := (hcl 0 (by decide)).trans (by unfold baseOf; rw [BitVec.add_zero])
    have hw8 : E2.load 1 8 8 = BitVec.ofNat 64 (wOf m) := (hcl 8 (by decide)).trans (ofNat_toNat64 _).symm
    have hl16 : E2.load 1 16 8 = BitVec.ofNat 64 (lenOf m) := (hcl 16 (by decide)).trans (ofNat_toNat64 _).symm
    have hrsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) := hrsi1.trans (ofNat_toNat64 _).symm
    have hws : wsS.eval E2 = BitVec.ofNat 64 (sOf m * wOf m) := by
      simp only [wsS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hw8, show E2.regs .rsi = _ from hrsi, ofNat_mul_ofNat hw64 hs64, Nat.mul_comm]
    have hwd2 : ∀ o, o + 8 ≤ 2080 → word st2.data.dmem (FOf m + BitVec.ofNat 64 o) =
        (loadSym pB.S1.mem 0 o 8).eval E2 := fun o ho => hm2'.word hwf2 (r := 0) rfl rfl ho
    have hC : CHead k st2.data (FOf m) (baseOf m) (wOf m) (lenOf m) (eOf m) (sOf m) (sOf m) st2 := by
      refine ⟨hpc2, hlt, Nat.le_refl _, (hm2'.regs .rsi _ hB2).trans hrsi, (hm2'.regs .r8 _ hB3).trans hw8, ?_,
        ⟨(hm2'.regs .rsp _ hB4).trans ?_, (hm2'.regs .rbx _ hB5).trans ?_, (hm2'.regs .r13 _ hB6).trans ?_, rfl,
          hm2'.df.trans (hm1'.df.trans hpre.df), ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, fun _ h => h⟩,
        ⟨fun t h1 h2 => absurd h2 (by omega), fun _ _ _ _ _ => rfl⟩⟩
      · rw [hm2'.regs .rdi _ hB1]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hl16, hws, ofNat_sub_ofNat (by omega) (by omega)]
      · rw [show (Sym.ptr 0 1024).eval E2 = E2.base 0 + BitVec.ofInt 64 1024 from rfl,
          Env.base_eq (b := FOf m) (n := 2080) rfl]; rfl
      · rw [show (Sym.ptr 0 1184).eval E2 = E2.base 0 + BitVec.ofInt 64 1184 from rfl,
          Env.base_eq (b := FOf m) (n := 2080) rfl]; rfl
      · rw [show (Sym.ptr 0 1160).eval E2 = E2.base 0 + BitVec.ofInt 64 1160 from rfl,
          Env.base_eq (b := FOf m) (n := 2080) rfl]; rfl
      · rw [hwd2 1024 (by decide), hS0]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hws, hbase, ofNat_mul_ofNat (by omega) (by decide),
          show BitVec.ofNat 64 (sOf m * wOf m * 200) + (BitVec.ofNat 64 200 + baseOf m) =
            baseOf m + BitVec.ofNat 64 200 + BitVec.ofNat 64 (sOf m * wOf m * 200) by ac_rfl, add_ofNat]
        congr 2
        omega
      · rw [hwd2 1048 (by decide), hS24]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hw8, ofNat_mul_ofNat hw64 (by decide), Nat.mul_comm]
      · rw [hwd2 1056 (by decide), hS32]; exact hl16
      · rw [hwd2 1064 (by decide), hS40]; exact hw8
      · rw [hwd2 1072 (by decide), hS48]; exact hbase
      · rw [hwd2 1080 (by decide), hS56]; exact hrdx1.trans (ofNat_toNat64 _).symm
    exact spec_tail hp hms hpm hkf hpre hf1 hk1 hsv1 hf2 hk2 ((hm2'.regs .rbp _ hB7).trans hrbp1) hlt hC
end

end

end X86.Pilot.KeccakOutputs

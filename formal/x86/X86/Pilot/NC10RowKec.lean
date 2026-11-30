module

public import X86.Pilot.NC10RowRd3

/-!
# `New_call_10`'s row: `KECCAK`'s free limb's cell (`w232`, `w248`)

Past `prog[pc]`'s tag, the offset operands copied, `FREE_LIMB[in_odd]` and `KECCAK_CELLS[cell]` read, the cell
`fp + offsets[o] + step` (32-bit) and its page lookup: past the pages the zero cell (`At264`), else the page
(`At255`).
-/

namespace X86.Pilot.NC10RowKec

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit X86.Pilot.NC10RowDisp
open X86.Pilot.NC10RowRd

@[expose] public section

/-- The free limb's cell index, its operand and step, its high flag as a byte. -/
abbrev kc (m : MachineData) (R : Nat) : Nat := (freeLimb (inOdd m R)).1
abbrev ko (m : MachineData) (R : Nat) : Nat := (keccakCells (kc m R)).1
abbrev ks (m : MachineData) (R : Nat) : Nat := (keccakCells (kc m R)).2
abbrev hiN (m : MachineData) (R : Nat) : Nat := if (freeLimb (inOdd m R)).2 then 1 else 0

/-- The free limb's operand: 5 or 0. -/
theorem ko_cases {m : MachineData} {R : Nat} (h : inOdd m R < 2) :
    (inOdd m R = 0 ∧ kc m R = 8 ∧ ko m R = 5) ∨ (inOdd m R = 1 ∧ kc m R = 0 ∧ ko m R = 0) := by
  unfold ko kc
  rcases (by omega : inOdd m R = 0 ∨ inOdd m R = 1) with h0 | h0 <;> rw [h0]
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩

variable [AllocModel] [XHost]

/-- What `KECCAK`'s row keeps from 232 to 272: RCX's low byte the high flag, RSI `mem`, RBX the width, RBP the
chunks' end, R12 the rows left; the operands and counts written. -/
structure KB (k : Nat) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  fix : Fix rcv m t j c p i st
  lt : rowOf t j i < nRows m
  tab : tabOf m = 5
  rcx : ∃ x, reg st.data .rcx = BinOp.apply .merge .W8 x (UnOp.apply .trunc .W8 (BitVec.ofNat 64 (hiN m (rowOf t j i))))
  rsi : reg st.data .rsi = fw m 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  rbp : reg st.data .rbp = chE m t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  cf : CallFrame m (G m) (wsP m t c p j i) st.data
  vals : SlotsW rcv m (rowOf t j i) (vP m p i)
    (fun k => k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m))) st.data.dmem

/-- **At 248**: RDI the operand, RAX `fp + step`, its offset copied to the frame. -/
structure At248 (k : Nat) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 248)
  b : KB k m t j c p i st
  rdi : reg st.data .rdi = BitVec.ofNat 64 (ko m (rowOf t j i))
  rax : reg st.data .rax = BitVec.ofNat 64 ((fpOf m (rowOf t j i) + ks m (rowOf t j i)) % 2 ^ 32)
  ofs : wordN st.data.dmem (G m + BitVec.ofNat 64 (276 + 4 * ko m (rowOf t j i))) 4 =
    BitVec.ofNat 64 (offs m (rowOf t j i) (ko m (rowOf t j i)))

/-- **At 255**: the cell's page in `mem`. -/
structure At255 (k : Nat) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 255)
  b : KB k m t j c p i st
  rdi : reg st.data .rdi = BitVec.ofNat 64 (freeCell m (rowOf t j i) / 65536)
  rax : reg st.data .rax = BitVec.ofNat 64 (freeCell m (rowOf t j i))
  r8 : reg st.data .r8 = BitVec.ofNat 64 (rowOf t j i)
  pg : freeCell m (rowOf t j i) / 65536 < pagesN m

/-- **At 264**: the cell's address in RDX. -/
structure At264 (k : Nat) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 264)
  b : KB k m t j c p i st
  rdx : reg st.data .rdx = cellP m (freeCell m (rowOf t j i))
  r8 : reg st.data .r8 = BitVec.ofNat 64 (rowOf t j i)

/-- `KB` through a walk that writes nothing and keeps its registers. -/
theorem KB.keep {k : Nat} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat} {c p : BitVec 64} {i : Nat}
    {st st1 : MachineState} (h : KB k m t j c p i st) {R : List (BitVec 64 × Nat)} {S : SState}
    {B : Nat → BitVec 64} {ret : BitVec 64}
    (hm : Match (Env.ofMachine st.data ((G m, 392) :: R) B ret) S st1.data)
    (hwf : (Env.ofMachine st.data ((G m, 392) :: R) B ret).WF) (hmem : S.mem = [])
    (hsp : rspOf st1.data = G m + BitVec.ofNat 64 8)
    (k1 : st1.data.regs.get64 .rcx = st.data.regs.get64 .rcx) (k2 : st1.data.regs.get64 .rsi = st.data.regs.get64 .rsi)
    (k3 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx) (k4 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (k5 : st1.data.regs.get64 .r12 = st.data.regs.get64 .r12) (k6 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (k7 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14) : KB k m t j c p i st1 := by
  have hdm : st1.data.dmem = st.data.dmem := hm.dmem_eq hwf hmem
  have hF1 := h.fix.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hdm])
    (fun q hq => by rw [hdm]; exact hq) hsp
  obtain ⟨x, hx⟩ := h.rcx
  exact ⟨hF1, h.lt, h.tab, ⟨x, k1.trans hx⟩, k2.trans h.rsi, k3.trans h.rbx, k4.trans h.rbp, k5.trans h.r12,
    k6.trans h.r13, k7.trans h.r14,
    CallFrame.walk1 h.cf hm hwf (lim := []) (by simp only [writesWithin, hmem, List.all_nil]) (r := 0) rfl rfl rfl,
    fun k' hkw hk' => by rw [hdm]; exact h.vals k' hkw hk'⟩

/-- `FREE_LIMB[in_odd]`'s and `KECCAK_CELLS[cell]`'s environment: the frame, `prog[pc]`, the entries' words. -/
abbrev E232 (d m : MachineData) (R : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (opA m R, 40), (anA "36" + BitVec.ofNat 64 (16 * inOdd m R), 8),
    (anA "36" + BitVec.ofNat 64 (16 * inOdd m R + 8), 1), (anA "34" + BitVec.ofNat 64 (16 * kc m R), 8),
    (anA "34" + BitVec.ofNat 64 (16 * kc m R + 8), 4)] (fun _ => 0) 0

section
variable {m : MachineData} (hpre : Pre m) (hr : BPr m) {k t j : Nat} {c p : BitVec 64}
  {i : Nat} {st : MachineState} (h : At232 k rcv m t j c p i st)
include hpre hr h

omit hpre in
/-- The entries' objects. -/
theorem obj232 : RO m (opA m (rowOf t j i)) 40 ∧ RO m (anA "36" + BitVec.ofNat 64 (16 * inOdd m (rowOf t j i))) 8 ∧
    RO m (anA "36" + BitVec.ofNat 64 (16 * inOdd m (rowOf t j i) + 8)) 1 ∧
    RO m (anA "34" + BitVec.ofNat 64 (16 * kc m (rowOf t j i))) 8 ∧
    RO m (anA "34" + BitVec.ofNat 64 (16 * kc m (rowOf t j i) + 8)) 4 := by
  have hpc := hr.pcLt _ h.lt
  have ho := hr.odd h.tab _ h.lt
  have hc : kc m (rowOf t j i) < 26 := (fl_ent _ ho).2.2
  exact ⟨hr.progA.sub (by omega) (by decide), hr.flR.sub (by omega) (by decide), hr.flR.sub (by omega) (by decide),
    hr.kcR.sub (by omega) (by decide), hr.kcR.sub (by omega) (by decide)⟩

theorem wf232 : (E232 st.data m (rowOf t j i)).WF := by
  have hk := h.cf.kept
  have hpc := hr.pcLt _ h.lt
  have ho := hr.odd h.tab _ h.lt
  have hc : kc m (rowOf t j i) < 26 := (fl_ent _ ho).2.2
  obtain ⟨rO, rF1, rF2, rK1, rK2⟩ := obj232 hr h
  have eO := part_nat hr.progA.nw (o := 40 * pcOf m (rowOf t j i)) (by omega)
  have eF1 := part_nat hr.flR.nw (o := 16 * inOdd m (rowOf t j i)) (by omega)
  have eF2 := part_nat hr.flR.nw (o := 16 * inOdd m (rowOf t j i) + 8) (by omega)
  have eK1 := part_nat hr.kcR.nw (o := 16 * kc m (rowOf t j i)) (by omega)
  have eK2 := part_nat hr.kcR.nw (o := 16 * kc m (rowOf t j i) + 8) (by omega)
  have q1 := hr.apart 19 22 (by decide) (by simp [objs])
  have q2 := hr.apart 19 23 (by decide) (by simp [objs])
  have q3 := hr.apart 22 23 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q1 q2 q3
  refine Env.wf_of ?_ ?_
  · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
    exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rO.map.of_kept hk, rO.nw⟩,
      ⟨rF1.map.of_kept hk, rF1.nw⟩, ⟨rF2.map.of_kept hk, rF2.nw⟩, ⟨rK1.map.of_kept hk, rK1.nw⟩,
      ⟨rK2.map.of_kept hk, rK2.nw⟩, trivial⟩
  simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  exact ⟨⟨g_apart hpre rO.win, g_apart hpre rF1.win, g_apart hpre rF2.win, g_apart hpre rK1.win,
      g_apart hpre rK2.win⟩,
    ⟨ap_num eO eF1 (by omega_only [q2, hpc, ho]), ap_num eO eF2 (by omega_only [q2, hpc, ho]),
      ap_num eO eK1 (by omega_only [q1, hpc, hc]), ap_num eO eK2 (by omega_only [q1, hpc, hc])⟩,
    ⟨ap_num eF1 eF2 (by omega_only []), ap_num eF1 eK1 (by omega_only [q3, ho, hc]),
      ap_num eF1 eK2 (by omega_only [q3, ho, hc])⟩,
    ⟨ap_num eF2 eK1 (by omega_only [q3, ho, hc]), ap_num eF2 eK2 (by omega_only [q3, ho, hc])⟩,
    ap_num eK1 eK2 (by omega_only [])⟩

/-- The entries' words. -/
theorem ld232 (hbt : BPt m) : (E232 st.data m (rowOf t j i)).load 1 0 1 = BitVec.ofNat 64 5 ∧
    (E232 st.data m (rowOf t j i)).load 1 2 1 = BitVec.ofNat 64 (inOdd m (rowOf t j i)) ∧
    (E232 st.data m (rowOf t j i)).load 2 0 8 = BitVec.ofNat 64 (kc m (rowOf t j i)) ∧
    (E232 st.data m (rowOf t j i)).load 3 0 1 = BitVec.ofNat 64 (hiN m (rowOf t j i)) ∧
    (E232 st.data m (rowOf t j i)).load 4 0 8 = BitVec.ofNat 64 (ko m (rowOf t j i)) ∧
    (E232 st.data m (rowOf t j i)).load 5 0 4 = BitVec.ofNat 64 (ks m (rowOf t j i)) := by
  have hk := h.cf.kept
  have heo : t + 1 ≤ eOf m := h.fix.hi
  have hfr := h.fix.frame
  have ho := hr.odd h.tab _ h.lt
  have hc : kc m (rowOf t j i) < 26 := (fl_ent _ ho).2.2
  obtain ⟨rO, rF1, rF2, rK1, rK2⟩ := obj232 hr h
  have htg := hr.tag _ h.lt
  unfold TagOk at htg
  simp only [h.tab, ↓reduceIte] at htg
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [load_eqN (r := 1) rfl (rO.map.of_kept hk) (by decide), rO.wordN hpre heo hfr (by decide), BitVec.add_zero,
      wN]
    exact congrArg (BitVec.ofNat 64) htg
  · rw [load_eqN (r := 1) rfl (rO.map.of_kept hk) (by decide), rO.wordN hpre heo hfr (by decide), wN]
    rfl
  · rw [load_eq (r := 2) rfl (rF1.map.of_kept hk) (by decide), BitVec.add_zero]
    rw [show word st.data.dmem (anA "36" + BitVec.ofNat 64 (16 * inOdd m (rowOf t j i))) =
      wordN st.data.dmem (anA "36" + BitVec.ofNat 64 (16 * inOdd m (rowOf t j i) + 0)) 8 from rfl,
      hr.flR.wordN hpre heo hfr (by omega), wordN_bytes hbt.fl (by rw [flB_len]; omega)]
    exact congrArg (BitVec.ofNat 64) (fl_ent _ ho).1
  · rw [load_eqN (r := 3) rfl (rF2.map.of_kept hk) (by decide), BitVec.add_zero, ← Nat.add_zero (16 * _ + 8),
      hr.flR.wordN hpre heo hfr (by omega), wordN_bytes hbt.fl (by rw [flB_len]; omega)]
    exact congrArg (BitVec.ofNat 64) (fl_ent _ ho).2.1
  · rw [load_eq (r := 4) rfl (rK1.map.of_kept hk) (by decide), BitVec.add_zero]
    rw [show word st.data.dmem (anA "34" + BitVec.ofNat 64 (16 * kc m (rowOf t j i))) =
      wordN st.data.dmem (anA "34" + BitVec.ofNat 64 (16 * kc m (rowOf t j i) + 0)) 8 from rfl,
      hr.kcR.wordN hpre heo hfr (by omega), wordN_bytes hbt.kc (by rw [kcB_len]; omega)]
    exact congrArg (BitVec.ofNat 64) (kc_ent _ hc).1
  · rw [load_eqN (r := 5) rfl (rK2.map.of_kept hk) (by decide), BitVec.add_zero, ← Nat.add_zero (16 * _ + 8),
      hr.kcR.wordN hpre heo hfr (by omega), wordN_bytes hbt.kc (by rw [kcB_len]; omega)]
    exact congrArg (BitVec.ofNat 64) (kc_ent _ hc).2.1

end

end

end X86.Pilot.NC10RowKec

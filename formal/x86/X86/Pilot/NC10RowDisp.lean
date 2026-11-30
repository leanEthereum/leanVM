module

public import X86.Pilot.NC10RowDKit

/-!
# `New_call_10`'s row: the dispatch on the table (`w217`)

Past `pc < prog.len`: `SET` to the row's tail (every slot written), `KECCAK` to its own path (`At232`), the others,
past the check of `prog[pc]`'s tag, to their reads loop with the offset operands copied to the frame (`At335`, read
0). `frame_step` carries a row through a walk that writes the frame alone.
-/

namespace X86.Pilot.NC10RowDisp

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowCall X86.Pilot.NC10RowTab X86.Pilot.NC10Stage2Kit
open X86.Pilot.NC10RowTrace X86.Pilot.NC10RowCnt X86.Pilot.NC10RowDWalks X86.Pilot.NC10RowDKit

@[expose] public section

theorem eq32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .eq .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low, Width.bits]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    intro h'
    have := congrArg BitVec.toNat h'
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (a := a) (by omega_only [ha]), Nat.mod_eq_of_lt (a := a) (by omega_only [ha]),
      Nat.mod_eq_of_lt (a := b) (by omega_only [hb]), Nat.mod_eq_of_lt (a := b) (by omega_only [hb])] at this
    omega

theorem ult32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    CmpOp.apply .ult .W32 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) (by omega_only [ha]), Nat.mod_eq_of_lt (a := a) (by omega_only [ha]),
    Nat.mod_eq_of_lt (a := b) (by omega_only [hb]), Nat.mod_eq_of_lt (a := b) (by omega_only [hb])]

theorem rd_len (tab : Nat) : 2 ≤ (readsT tab).length ∧ (readsT tab).length ≤ 3 := by
  unfold readsT
  split
  · decide
  · split <;> decide

/-- A one-byte load's value is below 256. -/
theorem byte_lt {d : DataMem} {a : BitVec 64} {n : Nat} (hm : Mapped d a n) (hn : 0 < n) :
    (wordN d a 1).toNat < 256 := by
  rw [wordN1 fun i hi => hm i (by omega)]
  exact UInt8.toNat_lt _

variable [AllocModel] [XHost]

omit [XHost] in
/-- **A row through a walk writing the frame alone.** -/
theorem frame_step {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat} {c p : BitVec 64} {i : Nat}
    {st st' : MachineState} (h : Fix cv m t j c p i st)
    (hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 384))
    (hkp : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = G m + BitVec.ofNat 64 8) {R : Nat}
    {D : Nat → Prop} (hs : SlotsW cv m R (vP m p i) D st.data.dmem) :
    Fix cv m t j c p i st' ∧ SlotsW cv m R (vP m p i) D st'.data.dmem := by
  have hf' : SameOutside st.data.dmem st'.data.dmem (XS m p i 0 0) := hf.mono fun _ hx => .inl hx
  exact ⟨h.slots hpre hb (k0 := 0) (n := 0) (by omega) hf' hkp hsp,
    SlotsW.keep hpre h hb (k0 := 0) (n := 0) (by omega) hf' (fun k _ => .inr (Nat.zero_le k)) hs⟩

omit [AllocModel] [XHost] in
/-- A frame list's words are `wsP`'s. -/
theorem cf_wsW {m : MachineData} {t : Nat} {c p : BitVec 64} {j i : Nat} {d : MachineData}
    (h : CallFrame m (G m) (wsP m t c p j i) d) : CallFrame m (G m) (wsW m t c p j i) d :=
  ⟨fun q hq => h.words q (by simp only [wsP, List.mem_append]; exact .inl hq), h.df, h.kept⟩

/-- **`KECCAK`'s row at 232**, `cmpb $5, (%rdi)`: RDI `prog[pc]`, RSI `mem`, RAX `fp`, RBX the width, RBP the chunks'
end, R12 the rows left; the operands and counts written. -/
structure At232 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 232)
  fix : Fix cv m t j c p i st
  lt : rowOf t j i < nRows m
  tab : tabOf m = 5
  rdi : reg st.data .rdi = opA m (rowOf t j i)
  rsi : reg st.data .rsi = fw m 8
  rax : reg st.data .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i))
  rbx : reg st.data .rbx = BitVec.ofNat 64 (widthOf m)
  rbp : reg st.data .rbp = chE m t
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  cf : CallFrame m (G m) (wsP m t c p j i) st.data
  vals : SlotsW cv m (rowOf t j i) (vP m p i)
    (fun k => k < tget opEndT (tabOf m) ∨ (csOf (tabOf m) ≤ k ∧ k < csOf (tabOf m) + cntN (tabOf m))) st.data.dmem

/-- The dispatch's environment: the frame, `program`, `self`, `prog[pc]`. -/
abbrev E217 (d m : MachineData) (R : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (fw m 32, 128), (cw m 16, 40), (pw m 8 + BitVec.ofNat 64 (40 * pcOf m R), 40)]
    (fun _ => 0) 0

section
variable {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m) {k t j : Nat} {c p : BitVec 64} {i : Nat}
  {st : MachineState} (h : At217 k rcv m t j c p i st)
include hpre hb hr h

omit hpre hb in
/-- `prog[pc]`, an object the row reads. -/
theorem roOp : RO m (pw m 8 + BitVec.ofNat 64 (40 * pcOf m (rowOf t j i))) 40 :=
  hr.progA.sub (by have := hr.pcLt _ h.lt; omega) (by decide)

omit hb in
theorem wf217 : (E217 st.data m (rowOf t j i)).WF := by
  have hk := h.cf.kept
  have hpc := hr.pcLt _ h.lt
  have rP := hr.prog
  have rS := hr.self
  have rO := roOp hr h
  have eO := part_nat hr.progA.nw (o := 40 * pcOf m (rowOf t j i)) (by omega)
  have q1 := hr.apart 1 10 (by decide) (by simp [objs])
  have q2 := hr.apart 1 19 (by decide) (by simp [objs])
  have q3 := hr.apart 10 19 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q1 q2 q3
  have a01 := g_apart hpre rP.win
  have a02 := g_apart hpre rS.win
  have a03 := g_apart hpre rO.win
  have p12 : Apart (fw m 32) 128 (cw m 16) 40 := by unfold Apart; omega_only [q1]
  have p13 : Apart (fw m 32) 128 (pw m 8 + BitVec.ofNat 64 (40 * pcOf m (rowOf t j i))) 40 :=
    ap_num rfl eO (by omega_only [q3, hpc])
  have p23 : Apart (cw m 16) 40 (pw m 8 + BitVec.ofNat 64 (40 * pcOf m (rowOf t j i))) 40 :=
    ap_num rfl eO (by omega_only [q2, hpc])
  refine Env.wf_of ?_ ?_
  · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
    exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rP.map.of_kept hk, rP.nw⟩,
      ⟨rS.map.of_kept hk, rS.nw⟩, ⟨rO.map.of_kept hk, rO.nw⟩, trivial⟩
  simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  exact ⟨⟨a01, a02, a03⟩, ⟨p12, p13⟩, p23⟩

omit hb hr in
/-- The frame's words the dispatch reads. -/
theorem fr217 : (E217 st.data m (rowOf t j i)).load 0 224 8 = BitVec.ofNat 64 (widthOf m) ∧
    (E217 st.data m (rowOf t j i)).load 0 32 8 = chE m t ∧
    (E217 st.data m (rowOf t j i)).load 0 40 8 = BitVec.ofNat 64 (sl m t j - i) ∧
    (E217 st.data m (rowOf t j i)).load 0 8 8 = cw m 16 := by
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept h.cf.kept
  have hw := h.cf.words
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [load_eq (r := 0) rfl fm (by decide)]
    exact hw (224, BitVec.ofNat 64 (widthOf m)) (by simp [wsP, wsW, wsR])
  · rw [load_eq (r := 0) rfl fm (by decide)]
    exact hw (32, chE m t) (by simp [wsP, wsW, wsJ, wsS, chE])
  · rw [load_eq (r := 0) rfl fm (by decide)]
    exact hw (40, BitVec.ofNat 64 (sl m t j - i)) (by simp [wsP])
  · rw [load_eq (r := 0) rfl fm (by decide)]
    exact hw (8, cw m 16) (by simp [wsP, wsW, wsJ, wsS, wsT, wsE])

omit hb in
/-- `program`'s, `self`'s and `prog[pc]`'s words the dispatch reads. -/
theorem ld217 : (E217 st.data m (rowOf t j i)).load 1 16 8 = BitVec.ofNat 64 (plen m) ∧
    (E217 st.data m (rowOf t j i)).load 1 8 8 = pw m 8 ∧ (E217 st.data m (rowOf t j i)).load 2 8 8 = fw m 8 ∧
    (E217 st.data m (rowOf t j i)).load 3 0 1 = BitVec.ofNat 64 (opTag m (rowOf t j i)) := by
  have hk := h.cf.kept
  have heo : t + 1 ≤ eOf m := h.fix.hi
  have rP := hr.prog
  have rS := hr.self
  have rO := roOp hr h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [load_eq (r := 1) rfl (rP.map.of_kept hk) (by decide), rP.word hpre heo h.fix.frame (by decide)]
    exact wN _ _ _
  · rw [load_eq (r := 1) rfl (rP.map.of_kept hk) (by decide), rP.word hpre heo h.fix.frame (by decide)]
    rfl
  · rw [load_eq (r := 2) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo h.fix.frame (by decide)]
    rfl
  · rw [load_eqN (r := 3) rfl (rO.map.of_kept hk) (by decide), rO.wordN hpre heo h.fix.frame (by decide),
      BitVec.add_zero]
    exact wN _ _ _

omit hb in
theorem m217 : Match (E217 st.data m (rowOf t j i)) S217 st.data := by
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨-, -, -, l08⟩ := fr217 hpre h
  obtain ⟨-, l18, -, -⟩ := ld217 hpre hr h
  have hr10 : st.data.regs.get64 .r10 = fw m 32 := h.r10
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i)) := h.rdi
  match_with using [S217] [h.fix.rsp, l08] [g2]
  show BinOp.apply .add .W64 ((E217 st.data m (rowOf t j i)).load 1 8 8) (BinOp.apply .shl .W64
    (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdi)
      (BitVec.ofNat 64 4))) (BitVec.ofNat 64 3)) = _ + BitVec.ofInt 64 0
  rw [l18, hrdi, op_eval, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 3) rfl]

/-- **A read loop's start** from a leaf of `w217`: the reads table `n` at RDI and its end at RDX, the offset operands
copied, the frame alone written. -/
theorem to335 {S : SState} {st1 : MachineState} (hm1 : Match (E217 st.data m (rowOf t j i)) S st1.data)
    (hpc1 : st1.pc = Host.addrOf (k + 335)) (htab : tabOf m < 5 ∧ tabOf m ≠ 2) {n : String} {L : Nat}
    (hn : anL n = rdL (tabOf m)) (hL : L = 24 * (readsT (tabOf m)).length) (hlab : (anA n).toNat < 2 ^ 32)
    (hk : NC10StageWalks.keeps S [.rax, .rcx, .r13, .r14] = true) (hbx : S.reg .rbx = some (.load 0 224 8))
    (hbp : S.reg .rbp = some (.load 0 32 8)) (h12 : S.reg .r12 = some (.load 0 40 8))
    (hsi : S.reg .rsi = some (.load 2 8 8)) (hdi : S.reg .rdi = some (labS n))
    (hdx : S.reg .rdx = some (.bin .add .W64 (labS n) (.lit L))) (hsp : S.reg .rsp = some (.ptr 0 8))
    (h0 : loadSym S.mem 0 276 4 = .un (.bytes 0 4) .W64 (.load 3 4 8))
    (h1 : loadSym S.mem 0 280 4 = .un (.bytes 4 4) .W64 (.load 3 4 8)) (h2 : loadSym S.mem 0 284 4 = .load 3 12 4)
    (hww : writesWithin S [(0, 276, 288)] = true) (hreg : S.regions = [392, 128, 40, 40]) :
    At335 k rcv m t j c p i 0 st1 := by
  have hwf := wf217 hpre hr h
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  obtain ⟨f224, f32, f40, -⟩ := fr217 hpre h
  obtain ⟨-, -, l28, -⟩ := ld217 hpre hr h
  have hk0 := h.cf.kept
  have heo : t + 1 ≤ eOf m := h.fix.hi
  have rO := roOp hr h
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf hww] [g2]
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := by reg_fast [] []
  obtain ⟨hF1, hv1⟩ := frame_step hpre hb h.fix hf (hm1.kept hwf) hsp1 h.vals
  have hrlen := (rd_len (tabOf m)).1
  have ht32 : UnOp.apply .trunc .W32 (anA n) = anA n := trunc32 hlab
  have hregs : S.regions[0]? = some 392 := by rw [hreg]; rfl
  have ofs : ∀ q < 3, wordN st1.data.dmem (G m + BitVec.ofNat 64 (276 + 4 * q)) 4 =
      BitVec.ofNat 64 (offs m (rowOf t j i) q) := by
    have w48 : (E217 st.data m (rowOf t j i)).load 3 4 8 =
        word st.data.dmem (pw m 8 + BitVec.ofNat 64 (40 * pcOf m (rowOf t j i)) + BitVec.ofNat 64 4) :=
      load_eq (r := 3) rfl (rO.map.of_kept hk0) (by decide)
    have m4 : Mapped st.data.dmem (pw m 8 + BitVec.ofNat 64 (40 * pcOf m (rowOf t j i)) + BitVec.ofNat 64 4) 8 :=
      fun x hx => by rw [← add_ofNat_add]; exact rO.map.of_kept hk0 (4 + x) (by omega)
    intro q hq
    obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = 2 := by omega
    · rw [match_wordN hm1 hwf (r := 0) hregs rfl (o := 276) (by decide) (by decide), h0]
      show UnOp.apply (.bytes 0 4) .W64 ((E217 st.data m (rowOf t j i)).load 3 4 8) = _
      rw [w48, bytes_word m4 (by decide), BitVec.add_zero, rO.wordN hpre heo h.fix.frame (by decide)]
      exact wN _ _ _
    · rw [match_wordN hm1 hwf (r := 0) hregs rfl (o := 280) (by decide) (by decide), h1]
      show UnOp.apply (.bytes 4 4) .W64 ((E217 st.data m (rowOf t j i)).load 3 4 8) = _
      rw [w48, bytes_word m4 (by decide), ← add_ofNat_add, rO.wordN hpre heo h.fix.frame (by decide)]
      exact wN _ _ _
    · rw [match_wordN hm1 hwf (r := 0) hregs rfl (o := 284) (by decide) (by decide), h2]
      show (E217 st.data m (rowOf t j i)).load 3 12 4 = _
      rw [load_eqN (r := 3) rfl (rO.map.of_kept hk0) (by decide), rO.wordN hpre heo h.fix.frame (by decide)]
      exact wN _ _ _
  refine ⟨hpc1, hF1, h.lt, htab, by omega_only [hrlen], ?_, ?_, (reg_of hm1 hsi).trans l28,
    (kreg hm1 hk (by simp)).trans h.rax,
    (kreg hm1 hk (by simp)).trans h.rcx, (reg_of hm1 hbx).trans f224, (reg_of hm1 hbp).trans f32,
    (reg_of hm1 h12).trans f40, (kreg hm1 hk (by simp)).trans h.r13, (kreg hm1 hk (by simp)).trans h.r14,
    CallFrame.walk1 h.cf hm1 hwf hww (r := 0) rfl rfl rfl, ofs, fun k' hkw hk' => hv1 k' hkw ?_⟩
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 hdi]
    show UnOp.apply .trunc .W32 (anA n) = _
    rw [ht32, Nat.mul_zero, BitVec.add_zero, ← hn]
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 hdx]
    show BinOp.apply .add .W64 (UnOp.apply .trunc .W32 (anA n)) (BitVec.ofNat 64 L) = _
    rw [ht32, hL, ← hn]
    simp only [BinOp.apply, low_W64, ext_W64]
  · rcases hk' with hk' | hk' | ⟨e', he', -⟩
    · exact .inl hk'
    · exact .inr hk'
    · exact absurd he' (Nat.not_lt_zero _)

/-- **The dispatch** (217): `SET` to the row's tail, the reads tables to read 0, `KECCAK` to 232. -/
theorem s217 (hp : Placed code k) : Eventually (stepX) (fun st' => (tabOf m = 2 ∧
    At393 k rcv m t j c p i st') ∨ At335 k rcv m t j c p i 0 st' ∨ At232 k rcv m t j c p i st') st := by
  have hF := h.fix
  have hRn := h.lt
  have ht : InT m t := ⟨hF.lo, hF.hi⟩
  have htab := hr.tab
  have hpc := hr.pcLt _ hRn
  have nL : plen m < 2 ^ 64 := BitVec.isLt _
  have nP : pcOf m (rowOf t j i) < 2 ^ 64 := by omega
  have hwf := wf217 hpre hr h
  have hm := m217 hpre hr h
  obtain ⟨f224, f32, f40, -⟩ := fr217 hpre h
  obtain ⟨l116, l18, l28, l30⟩ := ld217 hpre hr h
  have rO := roOp hr h
  have tg : opTag m (rowOf t j i) < 256 := byte_lt rO.map (by decide)
  have zt := zext8 _ tg
  have htg : tabOf m = 5 ∨ tabOf m = 2 ∨ (opTag m (rowOf t j i) ≤ 4 ∧ opTag m (rowOf t j i) ≠ 2) := by
    have := hr.tag _ hRn
    unfold TagOk at this
    split at this <;> omega
  have c5 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tabOf m)) (BitVec.ofNat 64 5) = decide (tabOf m = 5) :=
    eq32 (by omega) (by decide)
  have c4 : CmpOp.apply .ult .W32 (BitVec.ofNat 64 (opTag m (rowOf t j i))) (BitVec.ofNat 64 4) =
      decide (opTag m (rowOf t j i) < 4) := ult32 (by omega) (by decide)
  have c4' : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (opTag m (rowOf t j i))) (BitVec.ofNat 64 4) =
      decide (opTag m (rowOf t j i) = 4) := eq32 (by omega) (by decide)
  have c2 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (opTag m (rowOf t j i))) (BitVec.ofNat 64 2) =
      decide (opTag m (rowOf t j i) = 2) := eq32 (by omega) (by decide)
  have c3 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tabOf m)) (BitVec.ofNat 64 3) = decide (tabOf m = 3) :=
    eq32 (by omega) (by decide)
  have hrdi : st.data.regs.get64 .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i)) := h.rdi
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := h.rcx
  ok_split w217_ok with a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    x11 x12 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 e0 e1 e2 e3 e4 e5 e6 e7 e8
  walk_open hp w217 hwf h.pc hm [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htg, htab]
    as st1 hm1 hc1 hpc1
  · -- SET
    have h2 : tabOf m = 2 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    have hdm : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    have hF1 : Fix rcv m t j c p i st1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hdm])
      (fun q hq => by rw [hdm]; exact hq) (by reg_fast [] [])
    have hs : SlotsW rcv m (rowOf t j i) (vP m p i) (fun _ => True) st1.data.dmem := fun k' hkw _ => by
      rw [hdm]
      refine h.vals k' hkw ?_
      rcases slot_all (tab := tabOf m) (by omega) k' (by rw [← hr.width]; exact hkw) with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr h1
      · exact absurd h2 h1.1
      · omega
    refine .done _ (.inl ⟨h2, hpc1, hF1, (reg_of hm1 a3).trans f40, (kreg hm1 a0 (by simp)).trans h.r13,
      (kreg hm1 a0 (by simp)).trans h.r14, (reg_of hm1 a1).trans f224, (reg_of hm1 a2).trans f32,
      cf_wsW (CallFrame.walk1 h.cf hm1 hwf (lim := []) (by simp only [writesWithin, a5, List.all_nil]) (r := 0) rfl rfl
        rfl), staged_next hb ht hF1.stgd hs⟩)
  · -- JUMP
    have h4 : tabOf m = 4 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    exact .done _ (.inr (.inl (to335 hpre hb hr h hm1 hpc1 (by omega) (n := "38") (by rw [rdL_eq, h4]; rfl)
      (by rw [h4]; decide) (hr.lab "38" (by simp)) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12)))
  · -- XOR, MUL
    have h01 : tabOf m < 2 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    exact .done _ (.inr (.inl (to335 hpre hb hr h hm1 hpc1 (by omega) (n := "39")
      (by rw [rdL_eq]; unfold rdN; simp only [show tabOf m ≠ 3 by omega, show tabOf m ≠ 4 by omega, ↓reduceIte])
      (by unfold readsT; simp only [show tabOf m ≠ 3 by omega, show tabOf m ≠ 4 by omega, ↓reduceIte]; rfl)
      (hr.lab "39" (by simp)) x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12)))
  · -- DEREF
    have h3 : tabOf m = 3 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    exact .done _ (.inr (.inl (to335 hpre hb hr h hm1 hpc1 (by omega) (n := "37") (by rw [rdL_eq, h3]; rfl)
      (by rw [h3]; decide) (hr.lab "37" (by simp)) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12)))
  · -- KECCAK
    have h5 : tabOf m = 5 := by leaf_only hc1 [l116, hrdi, hrcx, l30, zt, c5, c4, c4', c2, c3] [hpc, nL, nP, htab]
    have hdm : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf e7
    have hF1 : Fix rcv m t j c p i st1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (fun _ _ => by rw [hdm])
      (fun q hq => by rw [hdm]; exact hq) (by reg_fast [] [])
    refine .done _ (.inr (.inr ⟨hpc1, hF1, hRn, h5, ?_, (reg_of hm1 e4).trans l28,
      (kreg hm1 e0 (by simp)).trans h.rax, (reg_of hm1 e1).trans f224, (reg_of hm1 e2).trans f32,
      (reg_of hm1 e3).trans f40, (kreg hm1 e0 (by simp)).trans h.r13, (kreg hm1 e0 (by simp)).trans h.r14,
      CallFrame.walk1 h.cf hm1 hwf (lim := []) (by simp only [writesWithin, e7, List.all_nil]) (r := 0) rfl rfl rfl,
      fun k' hkw hk' => by rw [hdm]; exact h.vals k' hkw hk'⟩))
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 e5]
    show BinOp.apply .add .W64 ((E217 st.data m (rowOf t j i)).load 1 8 8) (BinOp.apply .shl .W64
      (BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BinOp.apply .mul .W64 (st.data.regs.get64 .rdi)
        (BitVec.ofNat 64 4))) (BitVec.ofNat 64 3)) = _
    rw [l18, hrdi, op_eval]
    rfl

end

end

end X86.Pilot.NC10RowDisp

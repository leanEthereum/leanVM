module

public import X86.Pilot.NC10RowHead
public import X86.Pilot.NC10RowTab
public import X86.Pilot.NC10RowHeadWalks
public import X86.Pilot.NC10RowCnt

/-!
# `New_call_10`'s row: the trace row's head, its reads (`w129`)

The table, `row_len` (twice, from the switch tables), `trace.rows[table]`, its slice's bounds, `r[0]` (`pc`) and
`r[1]` (`fp`) against `gpow`'s length, `g(pc)`; to 157 (`At157`).
-/

namespace X86.Pilot.NC10RowTrace

open X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_10 X86.Pilot.NC10Model X86.Pilot.NC10StageModel
open X86.Pilot.NC10Entry X86.Pilot.NC10StageKit X86.Pilot.NC10StageCols X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts
open X86.Pilot.NC10RowKit X86.Pilot.NC10RowPre X86.Pilot.NC10RowWalks X86.Pilot.NC10RowCall X86.Pilot.NC10RowHead
open X86.Pilot.NC10RowTab X86.Pilot.NC10RowHeadWalks X86.Pilot.NC10RowLoopWalks
open X86.Pilot.NC10RowCnt X86.Pilot.NC10Stage2Kit

@[expose] public section

/-- Apart, from the places as numbers. -/
theorem ap_num {x y : BitVec 64} {w w' X Y : Nat} (hx : x.toNat = X) (hy : y.toNat = Y)
    (h : X + w ≤ Y ∨ Y + w' ≤ X) : Apart x w y w' := by
  unfold Apart
  rw [hx, hy]
  exact h

variable [AllocModel] [XHost]

/-- **At 157**: past the reads of the row's head, `g(pc)` in R10. -/
structure At157 (k : Nat) (cv : Cv) (m : MachineData) (t j : Nat) (c p : BitVec 64) (i : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 157)
  fix : Fix cv m t j c p i st
  lt : rowOf t j i < nRows m
  rax : reg st.data .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i))
  rcx : reg st.data .rcx = BitVec.ofNat 64 (tabOf m)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (pcOf m (rowOf t j i))
  rsi : reg st.data .rsi = BitVec.ofNat 64 (rl m)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (rl m)
  r8 : reg st.data .r8 = BitVec.ofNat 64 (gpowN m)
  r9 : reg st.data .r9 = gpowP m
  r10 : reg st.data .r10 = g m (pcOf m (rowOf t j i))
  r11 : reg st.data .r11 = rowsP m
  r12 : reg st.data .r12 = BitVec.ofNat 64 (sl m t j - i)
  r13 : reg st.data .r13 = vP m p i
  r14 : reg st.data .r14 = BitVec.ofNat 64 (widthOf m)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (rowOf t j i)
  cf : CallFrame m (G m) (wsW m t c p j i ++ [(40, BitVec.ofNat 64 (sl m t j - i))]) st.data

/-- The reads' environment. -/
abbrev E129 (d m : MachineData) (R : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (cw m 24, 1), (cw m 16, 32), (swA "" + BitVec.ofNat 64 (tabOf m), 1), (rowsE m, 24),
    (swA ".803" + BitVec.ofNat 64 (tabOf m), 1), (rowsP m + BitVec.ofNat 64 (4 * (rl m * R)), 8),
    (gpowP m + BitVec.ofNat 64 (8 * pcOf m R), 8)] (fun _ => 0) 0

/-- **The trace row's reads** (129) to 157. -/
theorem s129 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    (hbt : BPt m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : AtH k rcv m t j c p i 129 st)
    (hR : rowOf t j i < nRows m) : Eventually (stepX) (At157 k rcv m t j c p i) st := by
  have hF := h.fix
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := h.cf.kept
  have hw := h.cf.words
  have htab := hr.tab
  have hrl : rl m = tget rowLenT (tabOf m) := rfl
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  have hrows : rl m * (rowOf t j i + 1) ≤ rowsN m := Nat.le_trans (Nat.mul_le_mul_left _ hR) hr.rowsLen
  rw [Nat.mul_succ] at hrows
  have hrl2 : 2 ≤ rl m := by rw [hrl]; omega_only [o5]
  obtain ⟨hpc, hfp⟩ := hr.pcfp _ hR
  have nN : rowsN m < 2 ^ 64 := BitVec.isLt _
  have nG : gpowN m < 2 ^ 64 := BitVec.isLt _
  -- the objects and their parts
  have rT := hr.tabR
  have rS := hr.self.sub' (o := 0) (w := 32) (by omega) (by omega)
  rw [BitVec.add_zero] at rS
  have rE := hr.rowsER
  have r0 := hr.sw0.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have r1 := hr.sw1.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have r6 := hr.rows.sub' (o := 4 * (rl m * rowOf t j i)) (w := 8) (by omega) (by omega)
  have r7 := hr.gpow.sub' (o := 8 * pcOf m (rowOf t j i)) (w := 8) (by omega) (by omega)
  have e3 := part_nat hr.sw0.nw (o := tabOf m) (by omega)
  have e5 := part_nat hr.sw1.nw (o := tabOf m) (by omega)
  have e6 := part_nat hr.rows.nw (o := 4 * (rl m * rowOf t j i)) (by omega)
  have e7 := part_nat hr.gpow.nw (o := 8 * pcOf m (rowOf t j i)) (by omega)
  have q12 := hr.apart 1 2 (by decide) (by simp [objs])
  have q2c := hr.apart 2 12 (by decide) (by simp [objs])
  have q26 := hr.apart 2 6 (by decide) (by simp [objs])
  have q2d := hr.apart 2 13 (by decide) (by simp [objs])
  have q27 := hr.apart 2 7 (by decide) (by simp [objs])
  have q28 := hr.apart 2 8 (by decide) (by simp [objs])
  have q1c := hr.apart 1 12 (by decide) (by simp [objs])
  have q16 := hr.apart 1 6 (by decide) (by simp [objs])
  have q1d := hr.apart 1 13 (by decide) (by simp [objs])
  have q17 := hr.apart 1 7 (by decide) (by simp [objs])
  have q18 := hr.apart 1 8 (by decide) (by simp [objs])
  have q6c := hr.apart 6 12 (by decide) (by simp [objs])
  have qcd := hr.apart 12 13 (by decide) (by simp [objs])
  have q7c := hr.apart 7 12 (by decide) (by simp [objs])
  have q8c := hr.apart 8 12 (by decide) (by simp [objs])
  have q6d := hr.apart 6 13 (by decide) (by simp [objs])
  have q67 := hr.apart 6 7 (by decide) (by simp [objs])
  have q68 := hr.apart 6 8 (by decide) (by simp [objs])
  have q7d := hr.apart 7 13 (by decide) (by simp [objs])
  have q8d := hr.apart 8 13 (by decide) (by simp [objs])
  have q78 := hr.apart 7 8 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q12 q2c q26 q2d q27 q28 q1c q16
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q1d q17 q18 q6c qcd q7c q8c q6d
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q67 q68 q7d q8d q78
  have hwf : (E129 st.data m (rowOf t j i)).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨rT.map.of_kept hk, rT.nw⟩,
        ⟨rS.map.of_kept hk, rS.nw⟩, ⟨r0.map.of_kept hk, r0.nw⟩, ⟨rE.map.of_kept hk, rE.nw⟩,
        ⟨r1.map.of_kept hk, r1.nw⟩, ⟨r6.map.of_kept hk, r6.nw⟩, ⟨r7.map.of_kept hk, r7.nw⟩, trivial⟩
    have p01 : Apart (G m) 392 (cw m 24) 1 := g_apart hpre rT.win
    have p02 : Apart (G m) 392 (cw m 16) 32 := g_apart hpre rS.win
    have p03 : Apart (G m) 392 (swA "" + BitVec.ofNat 64 (tabOf m)) 1 := g_apart hpre r0.win
    have p04 : Apart (G m) 392 (rowsE m) 24 := g_apart hpre rE.win
    have p05 : Apart (G m) 392 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 := g_apart hpre r1.win
    have p06 : Apart (G m) 392 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 := g_apart hpre r6.win
    have p07 : Apart (G m) 392 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 := g_apart hpre r7.win
    have p12 : Apart (cw m 24) 1 (cw m 16) 32 := ap_num rfl rfl (by omega_only [q12])
    have p13 : Apart (cw m 24) 1 (swA "" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num rfl e3 (by omega_only [q2c, htab])
    have p14 : Apart (cw m 24) 1 (rowsE m) 24 := ap_num rfl rfl (by omega_only [q26])
    have p15 : Apart (cw m 24) 1 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num rfl e5 (by omega_only [q2d, htab])
    have p16 : Apart (cw m 24) 1 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 :=
      ap_num rfl e6 (by omega_only [q27, hrows, hrl2])
    have p17 : Apart (cw m 24) 1 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 :=
      ap_num rfl e7 (by omega_only [q28, hpc])
    have p23 : Apart (cw m 16) 32 (swA "" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num rfl e3 (by omega_only [q1c, htab])
    have p24 : Apart (cw m 16) 32 (rowsE m) 24 := ap_num rfl rfl (by omega_only [q16])
    have p25 : Apart (cw m 16) 32 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num rfl e5 (by omega_only [q1d, htab])
    have p26 : Apart (cw m 16) 32 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 :=
      ap_num rfl e6 (by omega_only [q17, hrows, hrl2])
    have p27 : Apart (cw m 16) 32 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 :=
      ap_num rfl e7 (by omega_only [q18, hpc])
    have p34 : Apart (swA "" + BitVec.ofNat 64 (tabOf m)) 1 (rowsE m) 24 := ap_num e3 rfl (by omega_only [q6c, htab])
    have p35 : Apart (swA "" + BitVec.ofNat 64 (tabOf m)) 1 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num e3 e5 (by omega_only [qcd, htab])
    have p36 : Apart (swA "" + BitVec.ofNat 64 (tabOf m)) 1 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i)))
      8 := ap_num e3 e6 (by omega_only [q7c, htab, hrows, hrl2])
    have p37 : Apart (swA "" + BitVec.ofNat 64 (tabOf m)) 1 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i)))
      8 := ap_num e3 e7 (by omega_only [q8c, htab, hpc])
    have p45 : Apart (rowsE m) 24 (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num rfl e5 (by omega_only [q6d,
        htab])
    have p46 : Apart (rowsE m) 24 (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 :=
      ap_num rfl e6 (by omega_only [q67, hrows, hrl2])
    have p47 : Apart (rowsE m) 24 (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 :=
      ap_num rfl e7 (by omega_only [q68, hpc])
    have p56 : Apart (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1
      (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8 := ap_num e5 e6 (by omega_only [q7d, htab, hrows, hrl2])
    have p57 : Apart (swA ".803" + BitVec.ofNat 64 (tabOf m)) 1
      (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 := ap_num e5 e7 (by omega_only [q8d, htab, hpc])
    have p67 : Apart (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i))) 8
      (gpowP m + BitVec.ofNat 64 (8 * pcOf m (rowOf t j i))) 8 := ap_num e6 e7 (by omega_only [q78, hrows, hrl2, hpc])
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨p01, p02, p03, p04, p05, p06, p07⟩, ⟨p12, p13, p14, p15, p16, p17⟩, ⟨p23, p24, p25, p26, p27⟩,
      ⟨p34, p35, p36, p37⟩, ⟨p45, p46, p47⟩, ⟨p56, p57⟩, p67⟩
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have lT : (E129 st.data m (rowOf t j i)).load 1 0 1 = BitVec.ofNat 64 (tabOf m) := by
    rw [load_eqN (r := 1) rfl (rT.map.of_kept hk) (by decide), rT.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero]
    exact wN _ _ _
  have zT : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (tabOf m)) = BitVec.ofNat 64 (tabOf m) :=
    zext8 _ (by omega)
  have hb6 : tabOf m < rowLenB.length := htab
  have zR : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (rl m)) = BitVec.ofNat 64 (rl m) := zext8 _ (by omega)
  have l3 : (E129 st.data m (rowOf t j i)).load 3 0 1 = BitVec.ofNat 64 (rl m) := by
    rw [load_eqN (r := 3) rfl (r0.map.of_kept hk) (by decide), r0.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw0 hb6, rowLenB_eq _ hb6]
    rfl
  have l5 : (E129 st.data m (rowOf t j i)).load 5 0 1 = BitVec.ofNat 64 (rl m) := by
    rw [load_eqN (r := 5) rfl (r1.map.of_kept hk) (by decide), r1.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw1 hb6, rowLenB_eq _ hb6]
    rfl
  have l20 : (E129 st.data m (rowOf t j i)).load 2 0 8 = fw m 0 := by
    rw [load_eq (r := 2) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo hF.frame (by decide)]
    rfl
  have l216 : (E129 st.data m (rowOf t j i)).load 2 16 8 = gpowP m := by
    rw [load_eq (r := 2) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo hF.frame (by decide)]
    rfl
  have l224 : (E129 st.data m (rowOf t j i)).load 2 24 8 = BitVec.ofNat 64 (gpowN m) := by
    rw [load_eq (r := 2) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l48 : (E129 st.data m (rowOf t j i)).load 4 8 8 = rowsP m := by
    rw [load_eq (r := 4) rfl (rE.map.of_kept hk) (by decide), rE.word hpre heo hF.frame (by decide)]
    rfl
  have l416 : (E129 st.data m (rowOf t j i)).load 4 16 8 = BitVec.ofNat 64 (rowsN m) := by
    rw [load_eq (r := 4) rfl (rE.map.of_kept hk) (by decide), rE.word hpre heo hF.frame (by decide)]
    exact wN _ _ _
  have l60 : (E129 st.data m (rowOf t j i)).load 6 0 4 = BitVec.ofNat 64 (pcOf m (rowOf t j i)) := by
    rw [load_eqN (r := 6) rfl (r6.map.of_kept hk) (by decide), r6.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero]
    show _ = BitVec.ofNat 64 (wordN m.dmem (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + 0))) 4).toNat
    rw [Nat.add_zero]
    exact wN _ _ _
  have l64 : (E129 st.data m (rowOf t j i)).load 6 4 4 = BitVec.ofNat 64 (fpOf m (rowOf t j i)) := by
    rw [load_eqN (r := 6) rfl (r6.map.of_kept hk) (by decide), r6.wordN hpre heo hF.frame (by decide),
      ← add_ofNat_add]
    show _ = BitVec.ofNat 64 (wordN m.dmem (rowsP m + BitVec.ofNat 64 (4 * (rl m * rowOf t j i + 1))) 4).toNat
    rw [show 4 * (rl m * rowOf t j i + 1) = 4 * (rl m * rowOf t j i) + 4 by omega]
    exact wN _ _ _
  have l70 : (E129 st.data m (rowOf t j i)).load 7 0 8 = g m (pcOf m (rowOf t j i)) := by
    rw [load_eq (r := 7) rfl (r7.map.of_kept hk) (by decide), r7.word hpre heo hF.frame (by decide),
      BitVec.add_zero]
    rfl
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (rowOf t j i) := h.r15
  have hm : Match (E129 st.data m (rowOf t j i)) S129 st.data := by
    match_with using [S129] [hF.rsp] [g2]
    · show (E129 st.data m (rowOf t j i)).load 0 208 8 = _
      rw [load_eq (r := 0) rfl fm (by decide), hw (208, cw m 24) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
    · show (E129 st.data m (rowOf t j i)).load 0 8 8 = _
      rw [load_eq (r := 0) rfl fm (by decide), hw (8, cw m 16) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 2) rfl]
    · show BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1))
        (Labels.label (swL "")).toBitVec = _ + BitVec.ofInt 64 0
      rw [lT, zT, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 3) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 ((E129 st.data m (rowOf t j i)).load 2 0 8) (BinOp.apply .mul .W64
        (BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1))
          (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1))
            (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [l20, lT, zT, mulN, addN, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 4) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      show _ = fw m 0 + BitVec.ofNat 64 (24 * tabOf m)
      congr 2
      omega
    · show BinOp.apply .add .W64 (UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1))
        (Labels.label (swL ".803")).toBitVec = _ + BitVec.ofInt 64 0
      rw [lT, zT, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 5) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show BinOp.apply .add .W64 ((E129 st.data m (rowOf t j i)).load 4 8 8) (BinOp.apply .mul .W64
        (BinOp.apply .mul .W64 (st.data.regs.get64 .r15) (UnOp.apply (.zext .W8) .W32
          ((E129 st.data m (rowOf t j i)).load 3 0 1))) (BitVec.ofNat 64 4)) = _ + BitVec.ofInt 64 0
      rw [l48, hr15, l3, zR, mulN, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 6) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2
      rw [Nat.mul_comm, Nat.mul_comm (rowOf t j i)]
    · show BinOp.apply .add .W64 ((E129 st.data m (rowOf t j i)).load 2 16 8) (BinOp.apply .mul .W64
        ((E129 st.data m (rowOf t j i)).load 6 0 4) (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [l216, l60, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 7) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
  have hRr : rowOf t j i * rl m + rl m ≤ rowsN m := by rw [Nat.mul_comm]; exact hrows
  have hrl6 : rl m < 64 := by rw [hrl]; exact o7
  ok_split w129_ok with a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  walk_open hp w129 hwf h.pc hm [hr15, l416, l3, zR, l5, l224, l60, l64] [hRr, nN, nG, hpc, hfp, hrl6]
    as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 384) := by
    frame_only [hm1.sameOutside_within hwf a12] [g2]
  have hF1 := hF.slots hpre hb (k0 := 0) (n := 0) (by omega) (hf.mono fun x hx => .inl hx) (hm1.kept hwf)
    (by reg_fast [] [])
  have h1 := CallFrame.walk1 h.cf hm1 hwf a12 (r := 0) rfl rfl rfl
  refine .done _ ⟨hpc1, hF1, hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, (kreg hm1 a0 (by simp)).trans h.r12,
    (kreg hm1 a0 (by simp)).trans h.r13, (kreg hm1 a0 (by simp)).trans h.r14, (kreg hm1 a0 (by simp)).trans h.r15,
    ⟨WordsAt.append h1.words fun x hx => ?_, h1.df, h1.kept⟩⟩
  · show st1.data.regs.get64 .rax = _
    rw [reg_of hm1 a1]
    exact l64
  · show st1.data.regs.get64 .rcx = _
    rw [reg_of hm1 a2]
    show UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 1 0 1) = _
    rw [lT, zT]
  · show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 a4]
    exact l60
  · show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 a3]
    show UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 3 0 1) = _
    rw [l3, zR]
  · show st1.data.regs.get64 .rbp = _
    rw [reg_of hm1 a5]
    show UnOp.apply (.zext .W8) .W32 ((E129 st.data m (rowOf t j i)).load 5 0 1) = _
    rw [l5, zR]
  · show st1.data.regs.get64 .r8 = _
    rw [reg_of hm1 a7]
    exact l224
  · show st1.data.regs.get64 .r9 = _
    rw [reg_of hm1 a8]
    exact l216
  · show st1.data.regs.get64 .r10 = _
    rw [reg_of hm1 a9]
    exact l70
  · show st1.data.regs.get64 .r11 = _
    rw [reg_of hm1 a10]
    exact l48
  · simp only [List.mem_singleton] at hx
    subst hx
    show word st1.data.dmem (G m + BitVec.ofNat 64 40) = _
    rw [hm1.word hwf (r := 0) (sz := 392) (by rw [a13]; rfl) rfl (by decide), a11]
    exact h.r12

/-- The first slots' environment: `g(fp)`, the slots, the `opEnd` table's entry, `self`. -/
abbrev E157 (d m : MachineData) (p : BitVec 64) (i R : Nat) : Env :=
  Env.ofMachine d [(G m, 392), (gpowP m + BitVec.ofNat 64 (8 * fpOf m R), 8), (vP m p i, 16),
    (swA ".804" + BitVec.ofNat 64 (tabOf m), 1), (cw m 16, 40)] (fun _ => 0) 0

/-- **The first two slots** (157), `g(pc)` and `g(fp)`, to the operands loop. -/
theorem s157 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (hb : BPc m) (hr : BPr m)
    (hbt : BPt m) {t j : Nat} {c p : BitVec 64} {i : Nat} {st : MachineState} (h : At157 k rcv m t j c p i st) :
    Eventually (stepX) (At170 k rcv m t j c p i 0) st := by
  have hF := h.fix
  have hR := h.lt
  obtain ⟨g1, g2, g3⟩ := geoN hpre
  have heo : t + 1 ≤ eOf m := hF.hi
  have hk := h.cf.kept
  have hw := h.cf.words
  have htab := hr.tab
  have hW := hr.width
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := op_cs _ htab
  have hwop : tget opEndT (tabOf m) ≤ widthOf m := by omega
  obtain ⟨-, hfp⟩ := hr.pcfp _ hR
  have hi : i < 64 := by have := hF.ilt; have := sl_le hF.jlt; omega
  have hS := hF.stg
  have hc := stg_c hS hb.wPos
  have wg := win_ge
  obtain ⟨de, dle, dN, dM⟩ := slots_nat hS hc hi (k0 := 0) (n := 2) hb.wPos (by omega)
  have de' : (vP m p i).toNat = p.toNat + 8 * (widthOf m * i) := by
    have := de
    simp only [Nat.mul_zero, BitVec.add_zero, Nat.add_zero] at this
    exact this
  have dM' : Mapped st.data.dmem (vP m p i) 16 := by
    have := dM
    simp only [Nat.mul_zero, BitVec.add_zero] at this
    exact this
  have r1 := hr.gpow.sub' (o := 8 * fpOf m (rowOf t j i)) (w := 8) (by omega) (by omega)
  have r3 := hr.sw2.sub' (o := tabOf m) (w := 1) (by omega) (by omega)
  have rS := hr.self
  have e1 := part_nat hr.gpow.nw (o := 8 * fpOf m (rowOf t j i)) (by omega)
  have e3 := part_nat hr.sw2.nw (o := tabOf m) (by omega)
  have s0 := stg_apart hS hc hpre.fMap (by omega)
  have s1 := stg_apart hS hc hr.gpow.map (by omega)
  have s3 := stg_apart hS hc hr.sw2.map (by omega)
  have s4 := stg_apart hS hc hr.self.map (by omega)
  have q8e := hr.apart 8 14 (by decide) (by simp [objs])
  have q18 := hr.apart 1 8 (by decide) (by simp [objs])
  have q1e := hr.apart 1 14 (by decide) (by simp [objs])
  simp only [objs, List.getElem_cons_succ, List.getElem_cons_zero, Apart] at q8e q18 q1e
  unfold Apart at s0 s1 s3 s4
  have hwf : (E157 st.data m p i (rowOf t j i)).WF := by
    refine Env.wf_of ?_ ?_
    · simp only [Env.ofMachine_regions, Env.ofMachine_mem0, AllOf]
      exact ⟨⟨(frame_ok hpre).1.of_kept hk, (frame_ok hpre).2⟩, ⟨r1.map.of_kept hk, r1.nw⟩,
        ⟨dM', by unfold NoWrap; omega⟩, ⟨r3.map.of_kept hk, r3.nw⟩, ⟨rS.map.of_kept hk, rS.nw⟩, trivial⟩
    have p01 : Apart (G m) 392 (gpowP m + BitVec.ofNat 64 (8 * fpOf m (rowOf t j i))) 8 := g_apart hpre r1.win
    have p02 : Apart (G m) 392 (vP m p i) 16 := ap_num rfl de' (by omega_only [s0, g1, dle, wg])
    have p03 : Apart (G m) 392 (swA ".804" + BitVec.ofNat 64 (tabOf m)) 1 := g_apart hpre r3.win
    have p04 : Apart (G m) 392 (cw m 16) 40 := g_apart hpre rS.win
    have p12 : Apart (gpowP m + BitVec.ofNat 64 (8 * fpOf m (rowOf t j i))) 8 (vP m p i) 16 :=
      ap_num e1 de' (by omega_only [s1, dle, hfp])
    have p13 : Apart (gpowP m + BitVec.ofNat 64 (8 * fpOf m (rowOf t j i))) 8
      (swA ".804" + BitVec.ofNat 64 (tabOf m)) 1 := ap_num e1 e3 (by omega_only [q8e, hfp, htab])
    have p14 : Apart (gpowP m + BitVec.ofNat 64 (8 * fpOf m (rowOf t j i))) 8 (cw m 16) 40 :=
      ap_num e1 rfl (by omega_only [q18, hfp])
    have p23 : Apart (vP m p i) 16 (swA ".804" + BitVec.ofNat 64 (tabOf m)) 1 :=
      ap_num de' e3 (by omega_only [s3, dle, htab])
    have p24 : Apart (vP m p i) 16 (cw m 16) 40 := ap_num de' rfl (by omega_only [s4, dle])
    have p34 : Apart (swA ".804" + BitVec.ofNat 64 (tabOf m)) 1 (cw m 16) 40 :=
      ap_num e3 rfl (by omega_only [q1e, htab])
    simp only [Env.ofMachine_regions, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
    exact ⟨⟨p01, p02, p03, p04⟩, ⟨p12, p13, p14⟩, ⟨p23, p24⟩, p34⟩
  have fm : Mapped st.data.dmem (G m) 392 := (frame_ok hpre).1.of_kept hk
  have hb6 : tabOf m < opEndB.length := htab
  have zO : UnOp.apply (.zext .W8) .W32 (BitVec.ofNat 64 (tget opEndT (tabOf m))) =
      BitVec.ofNat 64 (tget opEndT (tabOf m)) := zext8 _ (by omega)
  have m1 : (E157 st.data m p i (rowOf t j i)).load 1 0 8 = g m (fpOf m (rowOf t j i)) := by
    rw [load_eq (r := 1) rfl (r1.map.of_kept hk) (by decide), r1.word hpre heo hF.frame (by decide),
      BitVec.add_zero]
    rfl
  have m3 : (E157 st.data m p i (rowOf t j i)).load 3 0 1 = BitVec.ofNat 64 (tget opEndT (tabOf m)) := by
    rw [load_eqN (r := 3) rfl (r3.map.of_kept hk) (by decide), r3.wordN hpre heo hF.frame (by decide),
      BitVec.add_zero, tbyte hbt.sw2 hb6, opEndB_eq _ hb6]
  have m432 : (E157 st.data m p i (rowOf t j i)).load 4 32 8 = fw m 32 := by
    rw [load_eq (r := 4) rfl (rS.map.of_kept hk) (by decide), rS.word hpre heo hF.frame (by decide)]
    rfl
  have hr9 : st.data.regs.get64 .r9 = gpowP m := h.r9
  have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 (fpOf m (rowOf t j i)) := h.rax
  have hr13 : st.data.regs.get64 .r13 = vP m p i := h.r13
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 (tabOf m) := h.rcx
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (widthOf m) := h.r14
  have hm : Match (E157 st.data m p i (rowOf t j i)) S157 st.data := by
    match_with using [S157] [hF.rsp] [g2]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r9)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 8)) = _ + BitVec.ofInt 64 0
      rw [hr9, hrax, mulN, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 1) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rcx) (Labels.label (swL ".804")).toBitVec =
        _ + BitVec.ofInt 64 0
      rw [hrcx, BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 3) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    · show (E157 st.data m p i (rowOf t j i)).load 0 8 8 = _
      rw [load_eq (r := 0) rfl fm (by decide), hw (8, cw m 16) (by simp [wsW, wsJ, wsS, wsT, wsE])]
      show _ = _ + BitVec.ofInt 64 0
      rw [BitVec.ofInt_ofNat, BitVec.add_zero, Env.base_eq (r := 4) rfl]
  have nW : widthOf m < 2 ^ 64 := by have := hpre.wBig; omega
  ok_split w157_ok with b0 b1 b2 b3 b4 b5 b6 b7 b8 b9
  walk_open hp w157 hwf h.pc hm [hr14, m3, zO] [hwop, o1, nW] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem (XS m p i 0 2) := by
    have dE1 : (p + BitVec.ofNat 64 (8 * (widthOf m * i))).toNat = p.toNat + 8 * (widthOf m * i) := de'
    have dE2 : (p + BitVec.ofNat 64 (8 * (widthOf m * i) + 8 * 0)).toNat = p.toNat + 8 * (widthOf m * i) := by
      rw [Nat.mul_zero, Nat.add_zero]
      exact de'
    frame_only [hm1.sameOutside_within hwf b8] [de, de', dE1, dE2, dle, dN, g2] using [XS, exists_eq', true_and]
  have hF1 := hF.slots hpre hb (k0 := 0) (n := 2) (by omega) hf (hm1.kept hwf) (by reg_fast [] [])
  have a20 : Apart (vP m p i) 16 (G m) 392 := ap_num de' rfl (by omega_only [s0, g1, dle, wg])
  have h1 := CallFrame.walkA h.cf hm1 hwf b8 (r := 0) rfl rfl (by simp only [AllOf]; exact ⟨.inl trivial, .inr a20,
      trivial⟩)
  have h232 : WordsAt st1.data.dmem (G m) [(232, BitVec.ofNat 64 (rowOf t j i))] := fun x hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    show word st1.data.dmem (G m + BitVec.ofNat 64 232) = _
    rw [hm1.word hwf (r := 0) (sz := 392) (by rw [b9]; rfl) rfl (by decide), b5]
    exact h.r15
  have hws := WordsAt.append h1.words h232
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hws
  refine .done _ ⟨hpc1, hF1, hR, by omega, ?_, ?_, ?_, (kreg hm1 b0 (by simp)).trans h.rdi,
    (kreg hm1 b0 (by simp)).trans h.rax, (kreg hm1 b0 (by simp)).trans h.rcx, (kreg hm1 b0 (by simp)).trans h.rsi,
    (kreg hm1 b0 (by simp)).trans h.rbp, (kreg hm1 b0 (by simp)).trans h.r8, (kreg hm1 b0 (by simp)).trans h.r9,
    (kreg hm1 b0 (by simp)).trans h.r11, (kreg hm1 b0 (by simp)).trans h.r13, (kreg hm1 b0 (by simp)).trans h.r14,
    ⟨hws, h1.df, h1.kept⟩, fun q hq hq2 => ?_⟩
  · show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 b1]
    rfl
  · show st1.data.regs.get64 .r15 = _
    rw [reg_of hm1 b4]
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (UnOp.apply (.zext .W8) .W32
      ((E157 st.data m p i (rowOf t j i)).load 3 0 1)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 18446744073709551600) = _
    rw [m3, zO, mulN, addN]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · show st1.data.regs.get64 .r10 = _
    rw [reg_of hm1 b3]
    exact m432
  · rw [rcv_row hR, slot_op _ htab q (by omega)]
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl
    · show word st1.data.dmem (vP m p i + BitVec.ofNat 64 0) = g m (pcOf m (rowOf t j i))
      rw [hm1.word hwf (r := 2) (sz := 16) (by rw [b9]; rfl) rfl (by decide), b6]
      exact h.r10
    · show word st1.data.dmem (vP m p i + BitVec.ofNat 64 8) = g m (fpOf m (rowOf t j i))
      rw [hm1.word hwf (r := 2) (sz := 16) (by rw [b9]; rfl) rfl (by decide), b7]
      exact m1

end

end X86.Pilot.NC10RowTrace

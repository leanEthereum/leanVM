module

public import X86.Pilot.LeafBalanceSpTurnKit
public import X86.Pilot.LeafBalanceSpTurn0

/-!
# `prove_balance`: the spare buffers' loop, tree 1's turn

`turn1`: from the loop's head at tree 1 (`P911 1`) to tree 2's head: the length test (`wS1`, `skipF`), or the
fresh block (`allocTo934`), the old block dropped (`wT1`: `zeroM`, or `free` and `freeM`), the header (`hdrF`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceSW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- **Tree 1's header after `free`** (938). -/
theorem turnU1 (hK : 32 ≤ K) (hp : Placed code k) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V} {p : BitVec 64}
    {st : MachineState} (h : M938 C I K m al be point ls lam j r L chi 1 p st)
    (hpc : st.pc = Host.addrOf (k + 938)) : Eventually stepX (P911 C I k K m al be point ls lam j r L chi 2) st := by
  have hbd := h.rc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (160 + 24 * 1) := h.r13
  have hm : Match E (SS 1) st.data := by match_with using [SS] [hrsp, hr13] [hal]
  have lw : ∀ o, 32 ≤ o → o + 8 ≤ 2400 → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h2, b0_off m h1]
  ok_split wU1_ok with k0 sp0 bx0 r120 r130 rg0 l0 l8 l16 ww0
  walk_open hp wU1 hwf hpc hm [] [] as st1 hm1 hc1 hpc1
  · have wR : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wU1.S0.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    exact .done _ (SpF.next (hdrF hK hpre h (frR hm1 hwf ww0 (r := 0) rfl rfl) (hm1.kept hwf)
      (hsp1.trans (b0_add m)) (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r130]; rfl)
      (by show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 r120]; rfl)
      (reg_all hm1 k0 (q := .r14) (by simp))
      (by have := wR 600 (by decide) (by decide); rw [l0] at this; exact this)
      (by have := wR 608 (by decide) (by decide); rw [l8] at this; exact this)
      (by have := wR 616 (by decide) (by decide); rw [l16] at this; exact this)) (by decide) hpc1)

/-- **Tree 1's old block dropped** (934). -/
theorem turnT1 (hK : 32 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m)
    {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {p : BitVec 64} {st : MachineState} (h : M934 C I k K m al be point ls lam j r L chi 1 p st) :
    Eventually stepX (P911 C I k K m al be point ls lam j r L chi 2) st := by
  have hbd := h.rc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 938)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (160 + 24 * 1) := h.r13
  have hm : Match E (SS 1) st.data := by match_with using [SS] [hrsp, hr13] [hal]
  have lw : ∀ o, 32 ≤ o → o + 8 ≤ 2400 → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h2, b0_off m h1]
  ok_split wT1_ok with k0 sp0 bx0 r120 r130 rg0 l0 l8 l16 ww0 k1 r131 di1 sp1 m24 ww1
    rg1
  walk_open hp wT1 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- no old block
    have hz : capAt st.data.dmem (fa m (544 + 24 * 1)) = 0 := by
      have := LeafBalanceDrop.cmp0_true hc1.1
      change E.load 0 600 8 = 0#64 at this
      unfold capAt; rw [← lw 600 (by decide) (by decide), this]; rfl
    have h8 := zeroM h hz
    have wR : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wT1.S0.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    exact .done _ (SpF.next (hdrF hK hpre h8 (frR hm1 hwf ww0 (r := 0) rfl rfl) (hm1.kept hwf)
      (hsp1.trans (b0_add m)) (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r130]; rfl)
      (by show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 r120]; rfl)
      (reg_all hm1 k0 (q := .r14) (by simp))
      (by have := wR 600 (by decide) (by decide); rw [l0] at this; exact this)
      (by have := wR 608 (by decide) (by decide); rw [l8] at this; exact this)
      (by have := wR 616 (by decide) (by decide); rw [l16] at this; exact this)) (by decide) hpc1)
  · -- `free` of the old block
    have hnz : capAt st.data.dmem (fa m (544 + 24 * 1)) ≠ 0 := by
      have := LeafBalanceDrop.cmp0_false hc1.1
      change E.load 0 600 8 ≠ 0#64 at this
      unfold capAt; rw [← lw 600 (by decide) (by decide)]
      intro h0; exact this (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hdi : reg st1.data .rdi = ptrAt st.data.dmem (fa m (544 + 24 * 1)) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]
      show E.load 0 608 8 = _
      unfold ptrAt; rw [fa_add]; exact lw 608 (by decide) (by decide)
    have hv := (h.sp 1 (by decide)).1
    have hown := Own.perm h.own (List.Perm.filter _ (own934_perm st.data.dmem m (t := 1) (by decide) p
      (16 * spLen L 1) (rcBlks st.data.dmem m) (eqBlks st.data.dmem m (eqOf point j))))
    have hb2 : (blkR st.data.dmem (fa m (544 + 24 * 1)) 16).2 =
        capAt st.data.dmem (fa m (544 + 24 * 1)) * 16 :=
      blkAt_eq ..
    have hn : (blkR st.data.dmem (fa m (544 + 24 * 1)) 16).2 ≠ 0 := by
      rw [hb2]; exact Nat.mul_ne_zero hnz (by decide)
    have hB : Apart (blkR st.data.dmem (fa m (544 + 24 * 1)) 16).1 (blkR st.data.dmem (fa m (544 + 24 * 1)) 16).2
        base size := by
      rw [hb2]; exact (hv.own hnz).2.2.2.2.1
    refine call_leaf hpc1 hc.fr (LeafBalanceFree.freePre hpre hK hbd hown
      (List.mem_append_right _ (List.mem_cons_self ..)) hn hB (lim := [(0, 24, 32)]) (by decide) hf1 hk1 hs1 hdi
      hm1.df) fun st2 hpc2 hsp2 hq2 => ?_
    exact turnU1 hK hp hpre (freeM hK hpre h hnz hf1 hk1 hs1 hdi (reg_all hm1 k1 (q := .rbp) (by simp)) hm1.df
      (reg_all hm1 k1 (q := .r12) (by simp))
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r131]; exact hr13.symm)
      (reg_all hm1 k1 (q := .r14) (by simp)) (reg_all hm1 k1 (q := .rbx) (by simp))
      (reg_all hm1 k1 (q := .r15) (by simp)) hq2 hsp2) hpc2

/-- **Tree 1's turn** (911). -/
theorem turn1 (hKe : D + 640 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m)
    {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st : MachineState} (h : P911 C I k K m al be point ls lam j r L chi 1 st) :
    Eventually stepX (P911 C I k K m al be point ls lam j r L chi 2) st := by
  have hK : 32 ≤ K := by omega
  have hrc := h.rc
  have hbd := hrc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 924)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (160 + 24 * 1) := h.r13
  have hm : Match E (SS 1) st.data := by match_with using [SS] [hrsp, hr13] [hal]
  have lw : ∀ o, 32 ≤ o → o + 8 ≤ 2400 → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h2, b0_off m h1]
  obtain ⟨hrl, hrb⟩ := rows_len hrc (t := 1) (by decide)
  have hspl := spLen_lt hrc (t := 1) (by decide)
  have hsl : lenAt st.data.dmem (fa m (544 + 24 * 1)) < 2 ^ 64 := BitVec.isLt _
  have hx : E.load 0 496 8 = BitVec.ofNat 64 (lenAt st.data.dmem (fa m (400 + 48 * 1))) := by
    rw [lw 496 (by decide) (by decide)]; unfold lenAt; rw [fa_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hy : E.load 0 616 8 = BitVec.ofNat 64 (lenAt st.data.dmem (fa m (544 + 24 * 1))) := by
    rw [lw 616 (by decide) (by decide)]; unfold lenAt; rw [fa_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hneed : (needS 1).eval E = BitVec.ofNat 64 (spLen L 1) := by
    show BinOp.apply .and .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 127) (BinOp.apply .shr .W64
      (E.load 0 496 8) (BitVec.ofNat 64 1))) (E.regs .r14) = _
    rw [hx, show E.regs .r14 = BitVec.ofNat 64 (2 ^ 59 - 128) from h.r14,
      need_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), ← hrl]
    rfl
  have hyS : (Sym.load 0 616 8).eval E = BitVec.ofNat 64 (lenAt st.data.dmem (fa m (544 + 24 * 1))) := hy
  ok_split wS1_ok with k0 sp0 bx0 r120 r130 rg0 ww0 k1 sp1 bx1 r121 r131 rg1 l1 ww1 k2 r132 bx2 di2 si2 sp2 m24
    ww2 rg2
  walk_open hp wS1 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- long enough, the length already the one needed
    have h1 : (SBool.not (SBool.cmp .ult .W64 (needS 1) (.load 0 616 8))).eval E = true := hc1.1
    have h2 : ((SBool.cmp .ult .W64 (needS 1) (.load 0 616 8)).or
        (SBool.cmp .eq .W64 (needS 1) (.load 0 616 8))).eval E = true :=
      hc1.2.1
    rw [ult_sym hneed hyS (by omega) hsl] at h1
    rw [jbe_sym hneed hyS (by omega) hsl] at h2
    have hle := of_decide_eq_true h2
    have hge : ¬spLen L 1 < lenAt st.data.dmem (fa m (544 + 24 * 1)) := by simpa using h1
    have hk1 := hm1.kept hwf
    have hf0 := frR hm1 hwf ww0 (r := 0) rfl rfl
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 616, 624)]) :=
      hf0.mono fun q hq => by obtain ⟨w, hw, -⟩ := hq; simp at hw
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    have hw : lenAt st1.data.dmem (fa m (544 + 24 * 1)) = spLen L 1 := by
      have e : lenAt st1.data.dmem (fa m (544 + 24 * 1)) = lenAt st.data.dmem (fa m (544 + 24 * 1)) := by
        unfold lenAt
        rw [hf0.word fun i hi hx' => by obtain ⟨w, hw, -⟩ := hx'; simp at hw]
      omega
    exact .done _ (SpF.next (skipF hK hpre h hf1 hk1 (hsp1.trans (b0_add m)) (reg_all hm1 k0 (q := .rbp) (by simp))
      hm1.df (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r130]; rfl)
      (by show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 r120]
          exact grp_next (t := 1) (by decide) (rows_lt hrc) hneed h.r12)
      (reg_all hm1 k0 (q := .r14) (by simp)) hle hw) (by decide) hpc1)
  · -- long enough, truncated
    have h1 : (SBool.not (SBool.cmp .ult .W64 (needS 1) (.load 0 616 8))).eval E = false := hc1.1
    rw [ult_sym hneed hyS (by omega) hsl] at h1
    have hlt : spLen L 1 < lenAt st.data.dmem (fa m (544 + 24 * 1)) := by simpa using h1
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 616, 624)]) :=
      frR hm1 hwf ww1 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    have hw : lenAt st1.data.dmem (fa m (544 + 24 * 1)) = spLen L 1 := by
      have := hm1.word hwf (r := 0) (sz := 2400) (by rw [rg1]; rfl) rfl (o := 616) (by decide)
      rw [l1, hneed, b0_off m (by decide)] at this
      unfold lenAt
      rw [fa_add, show 544 + 24 * 1 + 16 = 616 - 32 from rfl, this, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    exact .done _ (SpF.next (skipF hK hpre h hf1 hk1 (hsp1.trans (b0_add m)) (reg_all hm1 k1 (q := .rbp) (by simp))
      hm1.df (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r131]; rfl)
      (by show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 r121]
          exact grp_next (t := 1) (by decide) (rows_lt hrc) hneed h.r12)
      (reg_all hm1 k1 (q := .r14) (by simp)) (Nat.le_of_lt hlt) hw) (by decide) hpc1)
  · -- `__rust_alloc(16 need, 8)`
    have h1 : ((SBool.cmp .ult .W64 (needS 1) (.load 0 616 8)).or
        (SBool.cmp .eq .W64 (needS 1) (.load 0 616 8))).eval E = false :=
      hc1.1
    rw [jbe_sym hneed hyS (by omega) hsl] at h1
    have hgt : lenAt st.data.dmem (fa m (544 + 24 * 1)) < spLen L 1 := Nat.lt_of_not_le (of_decide_eq_false h1)
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32), (0, 192, 208)]) :=
      frR hm1 hwf ww2 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hsi : st1.data.regs.get64 .rsi = 8#64 := by rw [reg_of hm1 si2]; rfl
    have hdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 (spLen L 1) <<< 4 := by
      rw [reg_of hm1 di2]
      show BinOp.apply .shl .W64 ((needS 1).eval E) (BitVec.ofNat 64 4) = _
      rw [hneed]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    have hsize : RustAlloc.sizeOf st1.data = 16 * spLen L 1 := by
      show (st1.data.regs.get64 .rdi).toNat = _
      rw [hdi, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
      rw [Nat.mod_eq_of_lt (a := spLen L 1) (by omega)]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have hWn : (RustAlloc.W st1.data).toNat = (B m).toNat - 40 - stack := by
      unfold RustAlloc.W; rw [toNat_below (by omega), hs1]; omega
    obtain ⟨wM, wN⟩ := part_ok (stack_mapped hpre hbd) (LeafBalanceStepKit.stack_ok hpre).1 hk1
      (b := RustAlloc.W st1.data) (n := stack + 40) (by rw [hWn, g4]; omega) (by rw [hWn, g4, g5]; omega)
    have hP : RustAlloc.Pre st1.data := by
      refine ⟨by show (st1.data.regs.get64 .rsi).toNat = 2 ^ (st1.data.regs.get64 .rsi).toNat.log2; rw [hsi]; rfl,
        by omega, wM, wN, ?_, hm1.df.trans (hbd.df.trans hpre.stk.df)⟩
      exact apart_in (LeafBalanceStepKit.stack_ok hpre).2.symm (by rw [hWn, g4]; omega)
        (by rw [hWn, g4, g5]; omega) |>.symm
    refine call_leaf hpc1 hc.ra hP fun st2 hpc2 hsp2 hq => ?_
    exact (allocTo934 hKe hp hc hpre h hgt hf1 hk1 hsp1
      (by show st1.data.regs.get64 .rbx = _; rw [reg_of hm1 bx2]; exact hneed)
      (reg_all hm1 k2 (q := .r12) (by simp))
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r132]; exact hr13.symm)
      (reg_all hm1 k2 (q := .r14) (by simp)) (reg_all hm1 k2 (q := .rbp) (by simp)) hm1.df hsize hpc2 hsp2
      hq).bind fun st3 h3 => turnT1 hK hp hc hpre h3

end

end

end X86.Pilot.LeafBalanceRound

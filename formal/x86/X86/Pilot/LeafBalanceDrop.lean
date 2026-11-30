module

public import X86.Pilot.LeafBalanceDropKit
public import X86.Pilot.LeafBalanceDW

/-!
# `prove_balance`: the levels' drop with no layer left, proved (`dropLoop`)

Each tree's turn (`drop0`, `drop1`, `drop2`) by walk `wD t`: an empty levels' vector (its length zero refutes the
visit of its elements), its block freed by `free` when it has one (then walk `wE t`), the next tree's head or, after
the third, the boundary's cut with the claims' empty vector. `dropLoop`: from any tree's head to the boundary's cut.
-/

namespace X86.Pilot.LeafBalanceDrop

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceDW X86.Code.F.Leaf_prove_balance

@[expose] public section

theorem cmp0_true [Labels] {E : Env} {x : Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval E = true) :
    x.eval E = 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_iff_eq] at h
  exact h

theorem cmp0_false [Labels] {E : Env} {x : Sym} (h : (SBool.cmp .eq .W64 x (.lit 0)).eval E = false) :
    x.eval E ≠ 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, beq_eq_false_iff_ne] at h
  exact h

theorem cmp0and_false [Labels] {E : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = false) : x.eval E ≠ 0#64 := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, BinOp.apply, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h
  exact h

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- **Tree 0's turn** of the drop. -/
theorem drop0 (hK : 32 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {zeta : List V} {st : MachineState} (h : CD C I k K m al be zeta 0 st) :
    Eventually stepX (CD C I k K m al be zeta 1) st := by
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1429)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 0 := h.r14
  have hm : Match E (SD 0) st.data := by match_with using [SD] [hrsp, hr14] [hal]
  have lw : ∀ o, o + 8 ≤ 2400 → 32 ≤ o → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h1, b0_off m h2]
  have hlen0 : word st.data.dmem (fa m 1744) = 0#64 := by
    have h0 := (h.dm.lvs 0 (Nat.le_refl _) (by decide)).2
    unfold lenAt at h0
    rw [fa_add] at h0
    exact BitVec.eq_of_toNat_eq h0
  ok_split wD0_ok with k0 sp0 r140 ww0 rg0 k1 sp1 r141 di1 l241 ww1 rg1
  walk_open hp wD0 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hcap : capAt st.data.dmem (fa m 1728) = 0 := by
      have := cmp0_true hc1.1
      change E.load 0 1760 8 = 0#64 at this
      rw [lw 1760 (by decide) (by decide)] at this
      unfold capAt; rw [this]; rfl
    have hk1 := hm1.kept hwf
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 k0 (q := .rbp) (by simp)
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    exact .done _ (eNext hpre (by omega) hbd (h.dm.skip h.lt hcap) (by decide) hpc1 (frR hm1 hwf ww0 (r := 0) rfl rfl)
      hk1 hrsp' hrbp1 hm1.df (by show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 r140]; rfl))
  · have hcap : capAt st.data.dmem (fa m 1728) ≠ 0 := fun h0 => by
      have := cmp0_false hc1.1
      change E.load 0 1760 8 ≠ 0#64 at this
      rw [lw 1760 (by decide) (by decide)] at this
      unfold capAt at h0
      exact this (BitVec.eq_of_toNat_eq h0)
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hdi : reg st1.data .rdi = ptrAt st.data.dmem (fa m 1728) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]
      show E.load 0 1768 8 = _
      rw [lw 1768 (by decide) (by decide)]
      unfold ptrAt; rw [fa_add]
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 k1 (q := .rbp) (by simp)
    have hr14' : reg st1.data .r14 = BitVec.ofNat 64 0 := by
      show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 r141]; rfl
    obtain ⟨hP, hA⟩ := freeAfter hpre (by omega) h hcap hf1 hk1 hs1 hdi hrbp1 hm1.df
    refine call_leaf hpc1 hc.fr hP fun st2 hpc2 hsp2 hq => ?_
    have hrsp2 : rspOf st2.data = B m := by
      rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
    obtain ⟨hb2, hcs2, hdm2⟩ := hA st2 hq hrsp2
    obtain ⟨fM2, fN2⟩ := frame_ok hpre (by omega) hb2
    let E2 := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN2⟩] []
    have hrsp2' : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
    have hr142 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 0 := (hcs2 .r14 rfl).trans hr14'
    have hm2 : Match E2 (SD 0) st2.data := by match_with using [SD] [hrsp2', hr142] [hal]
    ok_split wE0_ok with k3 sp3 r143 ww3 rg3
    walk_open hp wE0 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hk3 := hm3.kept hwf2
    have hrbp3 : reg st3.data .rbp = reg st2.data .rbp := reg_all hm3 k3 (q := .rbp) (by simp)
    have hrsp' : rspOf st3.data = B m := by
      have : rspOf st3.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    exact .done _ (eNext hpre (by omega) hb2 hdm2 (by decide) hpc3 (frR hm3 hwf2 ww3 (r := 0) rfl rfl)
      hk3 hrsp' hrbp3 hm3.df (by show st3.data.regs.get64 .r14 = _; rw [reg_of hm3 r143]; rfl))
  · have := cmp0and_false hc1.1
    change E.load 0 1776 8 ≠ 0#64 at this
    rw [lw 1776 (by decide) (by decide), hlen0] at this
    exact absurd rfl this

/-- **Tree 1's turn** of the drop. -/
theorem drop1 (hK : 32 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {zeta : List V} {st : MachineState} (h : CD C I k K m al be zeta 1 st) :
    Eventually stepX (CD C I k K m al be zeta 2) st := by
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1429)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 1 := h.r14
  have hm : Match E (SD 1) st.data := by match_with using [SD] [hrsp, hr14] [hal]
  have lw : ∀ o, o + 8 ≤ 2400 → 32 ≤ o → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h1, b0_off m h2]
  have hlen0 : word st.data.dmem (fa m 1768) = 0#64 := by
    have h0 := (h.dm.lvs 1 (Nat.le_refl _) (by decide)).2
    unfold lenAt at h0
    rw [fa_add] at h0
    exact BitVec.eq_of_toNat_eq h0
  ok_split wD1_ok with k0 sp0 r140 ww0 rg0 k1 sp1 r141 di1 l241 ww1 rg1
  walk_open hp wD1 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hcap : capAt st.data.dmem (fa m 1752) = 0 := by
      have := cmp0_true hc1.1
      change E.load 0 1784 8 = 0#64 at this
      rw [lw 1784 (by decide) (by decide)] at this
      unfold capAt; rw [this]; rfl
    have hk1 := hm1.kept hwf
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 k0 (q := .rbp) (by simp)
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    exact .done _ (eNext hpre (by omega) hbd (h.dm.skip h.lt hcap) (by decide) hpc1 (frR hm1 hwf ww0 (r := 0) rfl rfl)
      hk1 hrsp' hrbp1 hm1.df (by show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 r140]; rfl))
  · have hcap : capAt st.data.dmem (fa m 1752) ≠ 0 := fun h0 => by
      have := cmp0_false hc1.1
      change E.load 0 1784 8 ≠ 0#64 at this
      rw [lw 1784 (by decide) (by decide)] at this
      unfold capAt at h0
      exact this (BitVec.eq_of_toNat_eq h0)
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hdi : reg st1.data .rdi = ptrAt st.data.dmem (fa m 1752) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]
      show E.load 0 1792 8 = _
      rw [lw 1792 (by decide) (by decide)]
      unfold ptrAt; rw [fa_add]
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 k1 (q := .rbp) (by simp)
    have hr14' : reg st1.data .r14 = BitVec.ofNat 64 1 := by
      show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 r141]; rfl
    obtain ⟨hP, hA⟩ := freeAfter hpre (by omega) h hcap hf1 hk1 hs1 hdi hrbp1 hm1.df
    refine call_leaf hpc1 hc.fr hP fun st2 hpc2 hsp2 hq => ?_
    have hrsp2 : rspOf st2.data = B m := by
      rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
    obtain ⟨hb2, hcs2, hdm2⟩ := hA st2 hq hrsp2
    obtain ⟨fM2, fN2⟩ := frame_ok hpre (by omega) hb2
    let E2 := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN2⟩] []
    have hrsp2' : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
    have hr142 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 1 := (hcs2 .r14 rfl).trans hr14'
    have hm2 : Match E2 (SD 1) st2.data := by match_with using [SD] [hrsp2', hr142] [hal]
    ok_split wE1_ok with k3 sp3 r143 ww3 rg3
    walk_open hp wE1 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hk3 := hm3.kept hwf2
    have hrbp3 : reg st3.data .rbp = reg st2.data .rbp := reg_all hm3 k3 (q := .rbp) (by simp)
    have hrsp' : rspOf st3.data = B m := by
      have : rspOf st3.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    exact .done _ (eNext hpre (by omega) hb2 hdm2 (by decide) hpc3 (frR hm3 hwf2 ww3 (r := 0) rfl rfl)
      hk3 hrsp' hrbp3 hm3.df (by show st3.data.regs.get64 .r14 = _; rw [reg_of hm3 r143]; rfl))
  · have := cmp0and_false hc1.1
    change E.load 0 1800 8 ≠ 0#64 at this
    rw [lw 1800 (by decide) (by decide), hlen0] at this
    exact absurd rfl this

/-- **Tree 2's turn** of the drop. -/
theorem drop2 (hK : 32 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {zeta : List V} {st : MachineState} (h : CD C I k K m al be zeta 2 st) :
    Eventually stepX (CB C I k K m al be zeta 0 []) st := by
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 1429)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hr14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 2 := h.r14
  have hm : Match E (SD 2) st.data := by match_with using [SD] [hrsp, hr14] [hal]
  have lw : ∀ o, o + 8 ≤ 2400 → 32 ≤ o → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h1, b0_off m h2]
  have hlen0 : word st.data.dmem (fa m 1792) = 0#64 := by
    have h0 := (h.dm.lvs 2 (Nat.le_refl _) (by decide)).2
    unfold lenAt at h0
    rw [fa_add] at h0
    exact BitVec.eq_of_toNat_eq h0
  ok_split wD2_ok with k0 sp0 ax0 dx0 r120 m0a m0b m0c ww0 rg0 k1 sp1 r141 di1 l241 ww1 rg1
  walk_open hp wD2 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · have hcap : capAt st.data.dmem (fa m 1776) = 0 := by
      have := cmp0_true hc1.1
      change E.load 0 1808 8 = 0#64 at this
      rw [lw 1808 (by decide) (by decide)] at this
      unfold capAt; rw [this]; rfl
    have hk1 := hm1.kept hwf
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 k0 (q := .rbp) (by simp)
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    have wf : ∀ o, 1440 ≤ o → o + 8 ≤ 1464 → word st1.data.dmem (fa m (o - 32)) =
        (loadSym wD2.S0.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m (by omega), hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl (by omega)]
    exact .done _ (eBdry hpre (by omega) hbd (h.dm.skip h.lt hcap) hpc1 (frR hm1 hwf ww0 (r := 0) rfl rfl) hk1 hrsp'
      hrbp1 hm1.df
      ((wf 1440 (by decide) (by decide)).trans (by rw [m0a]; rfl))
      ((wf 1448 (by decide) (by decide)).trans (by rw [m0b]; rfl))
      ((wf 1456 (by decide) (by decide)).trans (by rw [m0c]; rfl))
      (by show st1.data.regs.get64 .rax = _; rw [reg_of hm1 ax0]; rfl)
      (by show st1.data.regs.get64 .rdx = _; rw [reg_of hm1 dx0]; rfl)
      (by show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 r120]; rfl))
  · have hcap : capAt st.data.dmem (fa m 1776) ≠ 0 := fun h0 => by
      have := cmp0_false hc1.1
      change E.load 0 1808 8 ≠ 0#64 at this
      rw [lw 1808 (by decide) (by decide)] at this
      unfold capAt at h0
      exact this (BitVec.eq_of_toNat_eq h0)
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww1 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hdi : reg st1.data .rdi = ptrAt st.data.dmem (fa m 1776) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]
      show E.load 0 1816 8 = _
      rw [lw 1816 (by decide) (by decide)]
      unfold ptrAt; rw [fa_add]
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 k1 (q := .rbp) (by simp)
    have hr14' : reg st1.data .r14 = BitVec.ofNat 64 2 := by
      show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 r141]; rfl
    obtain ⟨hP, hA⟩ := freeAfter hpre (by omega) h hcap hf1 hk1 hs1 hdi hrbp1 hm1.df
    refine call_leaf hpc1 hc.fr hP fun st2 hpc2 hsp2 hq => ?_
    have hrsp2 : rspOf st2.data = B m := by
      rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
    obtain ⟨hb2, hcs2, hdm2⟩ := hA st2 hq hrsp2
    obtain ⟨fM2, fN2⟩ := frame_ok hpre (by omega) hb2
    let E2 := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN2⟩] []
    have hrsp2' : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
    have hr142 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 2 := (hcs2 .r14 rfl).trans hr14'
    have hm2 : Match E2 (SD 2) st2.data := by match_with using [SD] [hrsp2', hr142] [hal]
    ok_split wE2_ok with k3 sp3 ax3 dx3 r123 m3a m3b m3c ww3 rg3
    walk_open hp wE2 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hk3 := hm3.kept hwf2
    have hrbp3 : reg st3.data .rbp = reg st2.data .rbp := reg_all hm3 k3 (q := .rbp) (by simp)
    have hrsp' : rspOf st3.data = B m := by
      have : rspOf st3.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    have wf : ∀ o, 1440 ≤ o → o + 8 ≤ 1464 → word st3.data.dmem (fa m (o - 32)) =
        (loadSym wE2.S0.mem 0 o 8).eval E2 := fun o h1 h2 => by
      rw [← b0_off m (by omega), hm3.word hwf2 (r := 0) (sz := 2400) (by rw [rg3]; rfl) rfl (by omega)]
    exact .done _ (eBdry hpre (by omega) hb2 hdm2 hpc3 (frR hm3 hwf2 ww3 (r := 0) rfl rfl) hk3 hrsp'
      hrbp3 hm3.df
      ((wf 1440 (by decide) (by decide)).trans (by rw [m3a]; rfl))
      ((wf 1448 (by decide) (by decide)).trans (by rw [m3b]; rfl))
      ((wf 1456 (by decide) (by decide)).trans (by rw [m3c]; rfl))
      (by show st3.data.regs.get64 .rax = _; rw [reg_of hm3 ax3]; rfl)
      (by show st3.data.regs.get64 .rdx = _; rw [reg_of hm3 dx3]; rfl)
      (by show st3.data.regs.get64 .r12 = _; rw [reg_of hm3 r123]; rfl))
  · have := cmp0and_false hc1.1
    change E.load 0 1824 8 ≠ 0#64 at this
    rw [lw 1824 (by decide) (by decide), hlen0] at this
    exact absurd rfl this

/-- **The drop**, from tree `t`'s head to the boundary's cut. -/
theorem dropLoop (hK : 32 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {zeta : List V} {t : Nat} {st : MachineState} (h : CD C I k K m al be zeta t st) :
    Eventually stepX (CB C I k K m al be zeta 0 []) st := by
  have ht := h.lt
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · exact Eventually.bind (drop0 hK hp hc hpre h) fun st1 h1 =>
      Eventually.bind (drop1 hK hp hc hpre h1) fun st2 h2 => drop2 hK hp hc hpre h2
  · exact Eventually.bind (drop1 hK hp hc hpre h) fun st2 h2 => drop2 hK hp hc hpre h2
  · exact drop2 hK hp hc hpre h

end

end

end X86.Pilot.LeafBalanceDrop

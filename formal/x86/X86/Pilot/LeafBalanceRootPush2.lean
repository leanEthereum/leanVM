module

public import X86.Pilot.LeafBalanceRootPush

/-!
# `prove_balance`: trees 1 and 2's pushes (as tree 0's) and `StepPush`
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceRW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- **Tree 1's push.** -/
theorem push1 (hK : 32 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {st : MachineState} (h : P718 C I k K m al be 1 st) : Eventually stepX (R745 C I k K m al be 1) st := by
  have hpop := h.pop
  have hbd := hpop.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  obtain ⟨tM, tN, hsep⟩ := topIn hK hpre hpop
  let E := Env.ofMachine st.data [(b0 m, 2400), (topE st.data.dmem m 1, 48)] (fun _ => 0)
    (Host.addrOf (k + 727)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨tM, tN⟩] [hsep]
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have lw : ∀ o, o + 8 ≤ 2400 → 32 ≤ o → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h1, b0_off m h2]
  have hr14 : st.data.regs.get64 .r14 = topE st.data.dmem m 1 := h.r14
  have h56 : word st.data.dmem (fa m 56) = fa m (1728 + 24 * 1) :=
    hpop.ws (56, fa m (1728 + 24 * 1)) (by simp)
  have hm : Match E (SD 1) st.data := by
    match_with using [SD] [hrsp, hr14] [hal]
    show E.load 0 88 8 = _
    rw [lw 88 (by decide) (by decide), Env.base_eq (show [(b0 m, 2400), (topE st.data.dmem m 1, 48)][0]? =
      some (b0 m, 2400) from rfl), BitVec.ofInt_natCast, b0_off m (by decide)]
    exact h56
  have hmu := muByte E (muLow hK hpre hbd (hpop.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp))
    (vars := fun _ => 0) (ret := (Host.addrOf (k + 727)).toBitVec) rfl)
  have ws16 : word st.data.dmem (fa m 16) = word st.data.dmem (topE st.data.dmem m 1) :=
    hpop.ws (16, word st.data.dmem (topE st.data.dmem m 1)) (by simp)
  have ws32 : word st.data.dmem (fa m 32) = ptrAt st.data.dmem (topE st.data.dmem m 1) :=
    hpop.ws (32, ptrAt st.data.dmem (topE st.data.dmem m 1)) (by simp)
  have hrbx' : E.load 0 40 8 = fa m (400 + 8 * 1) :=
    (lw 40 (by decide) (by decide)).trans (hpop.ws (8, fa m (400 + 8 * 1)) (by simp))
  have hr13' : E.load 0 144 8 = BitVec.ofNat 64 1 :=
    (lw 144 (by decide) (by decide)).trans (hpop.ws (112, BitVec.ofNat 64 1) (by simp))
  ok_split wD1_ok with k0 sp0 bx0 r130 l1800 t0 t8 t16 t24 t32 t40 ww0 rg0 k1 sp1 bx1 r131 ww1 rg1 k2 sp2 bx2 r132
    di2 l242 ww2 rg2
  walk_open hp wD1 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `mu` odd: the top pushed back alone
    have hod : muP I al be % 2 = 1 := mu_odd (hmu ▸ sNot hc1.1)
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun q => FW m [(0, 1776 + 24 * 1, 1784 + 24 * 1)] q ∨
        InRange (topE st.data.dmem m 1) 48 q) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · obtain ⟨rfl, rfl⟩ : b0 m = b' ∧ 2400 = sz' := by simpa [E] using hbq
          exact .inl ⟨_, List.mem_singleton_self _, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ : topE st.data.dmem m 1 = b' ∧ 48 = sz' := by simpa [E] using hbq
          exact .inr ((X86.Sym.inRange_iff tN).mpr ⟨by simpa using h1, by simpa using h2⟩)
    have wR0 : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wD1.S0.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2
    have wR1 : ∀ o, o + 8 ≤ 48 →
        word st1.data.dmem (at' (topE st.data.dmem m 1) o) = (loadSym wD1.S0.mem 1 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 1) (sz := 48) (by rw [rg0]; rfl) rfl ho
    have wl : word st1.data.dmem (fa m (1744 + 24 * 1)) = word st.data.dmem (fa m 40) := by
      have := wR0 1800 (by decide) (by decide); rw [l1800] at this; exact this.trans (lw 72 (by decide) (by decide))
    have w0 : word st1.data.dmem (topE st.data.dmem m 1) = word st.data.dmem (fa m 16) := by
      have := wR1 0 (by decide); rw [at_zero, t0] at this; exact this.trans (lw 48 (by decide) (by decide))
    have w8 : word st1.data.dmem (at' (topE st.data.dmem m 1) 8) = word st.data.dmem (fa m 32) := by
      have := wR1 8 (by decide); rw [t8] at this; exact this.trans (lw 64 (by decide) (by decide))
    have w16 : word st1.data.dmem (at' (topE st.data.dmem m 1) 16) = word st.data.dmem (fa m 24) := by
      have := wR1 16 (by decide); rw [t16] at this; exact this.trans (lw 56 (by decide) (by decide))
    have w24 : word st1.data.dmem (at' (topE st.data.dmem m 1) 24) = 0#64 := by
      have := wR1 24 (by decide); rw [t24] at this; exact this
    have w40 : word st1.data.dmem (at' (topE st.data.dmem m 1) 40) = 0#64 := by
      have := wR1 40 (by decide); rw [t40] at this; exact this
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    exact .done _ (pushOdd hK hpre h hod (by decide) hpc1 hf1 hk1 hrsp' (reg_all hm1 k0 (q := .rbp) (by simp))
      hm1.df (by show st1.data.regs.get64 .rbx = _; rw [reg_of hm1 bx0]; exact hrbx')
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r130]; exact hr13')
      (reg_all hm1 k0 (q := .r15) (by simp)) (reg_all hm1 k0 (q := .r12) (by simp)) wl w0 w8 w16 w24 w40)
  · -- `mu` even, no values' block: nothing written
    have hev : muP I al be % 2 = 0 := mu_even (hmu ▸ sNotF hc1.2.1)
    have hcap : word st.data.dmem (fa m 16) = 0#64 := by
      have := LeafBalanceDrop.cmp0_true hc1.1
      change E.load 0 48 8 = 0#64 at this
      rwa [lw 48 (by decide) (by decide)] at this
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    exact .done _ (pushEven0 hpre h hev hcap hpc1 (frR hm1 hwf ww1 (r := 0) rfl rfl) (hm1.kept hwf) hrsp'
      (reg_all hm1 k1 (q := .rbp) (by simp)) hm1.df
      (by show st1.data.regs.get64 .rbx = _; rw [reg_of hm1 bx1]; exact hrbx')
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r131]; exact hr13')
      (reg_all hm1 k1 (q := .r15) (by simp)) (reg_all hm1 k1 (q := .r12) (by simp)))
  · -- `mu` even, a values' block: `free`, then walk `wE`
    have hev : muP I al be % 2 = 0 := mu_even (hmu ▸ sNotF hc1.2.1)
    have hcap : capAt st.data.dmem (topE st.data.dmem m 1) ≠ 0 := fun h0 => by
      have := LeafBalanceDrop.cmp0_false hc1.1
      change E.load 0 48 8 ≠ 0#64 at this
      rw [lw 48 (by decide) (by decide), ws16] at this
      unfold capAt at h0
      exact this (BitVec.eq_of_toNat_eq h0)
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww2 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hdi : reg st1.data .rdi = ptrAt st.data.dmem (topE st.data.dmem m 1) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di2]
      exact (lw 64 (by decide) (by decide)).trans ws32
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 k2 (q := .rbp) (by simp)
    have hrbx1 : reg st1.data .rbx = fa m (400 + 8 * 1) := by
      show st1.data.regs.get64 .rbx = _; rw [reg_of hm1 bx2]; exact hrbx'
    have hr131 : reg st1.data .r13 = BitVec.ofNat 64 1 := by
      show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r132]; exact hr13'
    have hr151 : reg st1.data .r15 = FieldPowers.lo (rootT I al be 1) :=
      (reg_all hm1 k2 (q := .r15) (by simp)).trans h.r15
    have hr121 : reg st1.data .r12 = FieldPowers.hi (rootT I al be 1) :=
      (reg_all hm1 k2 (q := .r12) (by simp)).trans h.r12
    obtain ⟨hP, hA⟩ := freeVals hpre hK h hev hcap hf1 hk1 hs1 hdi hrbp1 hm1.df
    refine call_leaf hpc1 hc.fr hP fun st2 hpc2 hsp2 hq => ?_
    have hrsp2 : rspOf st2.data = B m := by
      rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
    obtain ⟨hcs2, hM⟩ := hA st2 hq hrsp2
    obtain ⟨fM2, fN2⟩ := frame_ok hpre (by omega) hM.bd
    let E2 := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN2⟩] []
    have hrsp2' : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
    have hm2 : Match E2 SB st2.data := by match_with using [SB] [hrsp2'] [hal]
    ok_split wE_ok with k3 sp3 ww3 rg3
    walk_open hp wE hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hrsp3 : rspOf st3.data = B m := by
      have : rspOf st3.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    have kq : ∀ q, q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15] → calleeSaved q = true →
        reg st3.data q = reg st1.data q := fun q hq hcq =>
      (reg_all hm3 k3 hq).trans (hcs2 q hcq)
    exact .done _ (toR745 hpre hM (by decide) hpc3 (frR hm3 hwf2 ww3 (r := 0) rfl rfl) (hm3.kept hwf2) hrsp3
      (reg_all hm3 k3 (q := .rbp) (by simp)) hm3.df ((kq .rbx (by simp) rfl).trans hrbx1)
      ((kq .r13 (by simp) rfl).trans hr131) ((kq .r15 (by simp) rfl).trans hr151)
      ((kq .r12 (by simp) rfl).trans hr121))


/-- **Tree 2's push.** -/
theorem push2 (hK : 32 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {st : MachineState} (h : P718 C I k K m al be 2 st) : Eventually stepX (R745 C I k K m al be 2) st := by
  have hpop := h.pop
  have hbd := hpop.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  obtain ⟨tM, tN, hsep⟩ := topIn hK hpre hpop
  let E := Env.ofMachine st.data [(b0 m, 2400), (topE st.data.dmem m 2, 48)] (fun _ => 0)
    (Host.addrOf (k + 727)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩, ⟨tM, tN⟩] [hsep]
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have lw : ∀ o, o + 8 ≤ 2400 → 32 ≤ o → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h1, b0_off m h2]
  have hr14 : st.data.regs.get64 .r14 = topE st.data.dmem m 2 := h.r14
  have h56 : word st.data.dmem (fa m 56) = fa m (1728 + 24 * 2) :=
    hpop.ws (56, fa m (1728 + 24 * 2)) (by simp)
  have hm : Match E (SD 2) st.data := by
    match_with using [SD] [hrsp, hr14] [hal]
    show E.load 0 88 8 = _
    rw [lw 88 (by decide) (by decide), Env.base_eq (show [(b0 m, 2400), (topE st.data.dmem m 2, 48)][0]? =
      some (b0 m, 2400) from rfl), BitVec.ofInt_natCast, b0_off m (by decide)]
    exact h56
  have hmu := muByte E (muLow hK hpre hbd (hpop.ws (80, BitVec.ofNat 64 (muP I al be)) (by simp))
    (vars := fun _ => 0) (ret := (Host.addrOf (k + 727)).toBitVec) rfl)
  have ws16 : word st.data.dmem (fa m 16) = word st.data.dmem (topE st.data.dmem m 2) :=
    hpop.ws (16, word st.data.dmem (topE st.data.dmem m 2)) (by simp)
  have ws32 : word st.data.dmem (fa m 32) = ptrAt st.data.dmem (topE st.data.dmem m 2) :=
    hpop.ws (32, ptrAt st.data.dmem (topE st.data.dmem m 2)) (by simp)
  have hrbx' : E.load 0 40 8 = fa m (400 + 8 * 2) :=
    (lw 40 (by decide) (by decide)).trans (hpop.ws (8, fa m (400 + 8 * 2)) (by simp))
  have hr13' : E.load 0 144 8 = BitVec.ofNat 64 2 :=
    (lw 144 (by decide) (by decide)).trans (hpop.ws (112, BitVec.ofNat 64 2) (by simp))
  ok_split wD2_ok with k0 sp0 bx0 r130 l1824 t0 t8 t16 t24 t32 t40 ww0 rg0 k1 sp1 bx1 r131 ww1 rg1 k2 sp2 bx2 r132
    di2 l242 ww2 rg2
  walk_open hp wD2 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- `mu` odd: the top pushed back alone
    have hod : muP I al be % 2 = 1 := mu_odd (hmu ▸ sNot hc1.1)
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (fun q => FW m [(0, 1776 + 24 * 2, 1784 + 24 * 2)] q ∨
        InRange (topE st.data.dmem m 2) 48 q) :=
      (hm1.sameOutside_within hwf ww0).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · obtain ⟨rfl, rfl⟩ : b0 m = b' ∧ 2400 = sz' := by simpa [E] using hbq
          exact .inl ⟨_, List.mem_singleton_self _, h1, h2⟩
        · obtain ⟨rfl, rfl⟩ : topE st.data.dmem m 2 = b' ∧ 48 = sz' := by simpa [E] using hbq
          exact .inr ((X86.Sym.inRange_iff tN).mpr ⟨by simpa using h1, by simpa using h2⟩)
    have wR0 : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wD2.S0.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2
    have wR1 : ∀ o, o + 8 ≤ 48 →
        word st1.data.dmem (at' (topE st.data.dmem m 2) o) = (loadSym wD2.S0.mem 1 o 8).eval E := fun o ho =>
      hm1.word hwf (r := 1) (sz := 48) (by rw [rg0]; rfl) rfl ho
    have wl : word st1.data.dmem (fa m (1744 + 24 * 2)) = word st.data.dmem (fa m 40) := by
      have := wR0 1824 (by decide) (by decide); rw [l1824] at this; exact this.trans (lw 72 (by decide) (by decide))
    have w0 : word st1.data.dmem (topE st.data.dmem m 2) = word st.data.dmem (fa m 16) := by
      have := wR1 0 (by decide); rw [at_zero, t0] at this; exact this.trans (lw 48 (by decide) (by decide))
    have w8 : word st1.data.dmem (at' (topE st.data.dmem m 2) 8) = word st.data.dmem (fa m 32) := by
      have := wR1 8 (by decide); rw [t8] at this; exact this.trans (lw 64 (by decide) (by decide))
    have w16 : word st1.data.dmem (at' (topE st.data.dmem m 2) 16) = word st.data.dmem (fa m 24) := by
      have := wR1 16 (by decide); rw [t16] at this; exact this.trans (lw 56 (by decide) (by decide))
    have w24 : word st1.data.dmem (at' (topE st.data.dmem m 2) 24) = 0#64 := by
      have := wR1 24 (by decide); rw [t24] at this; exact this
    have w40 : word st1.data.dmem (at' (topE st.data.dmem m 2) 40) = 0#64 := by
      have := wR1 40 (by decide); rw [t40] at this; exact this
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    exact .done _ (pushOdd hK hpre h hod (by decide) hpc1 hf1 hk1 hrsp' (reg_all hm1 k0 (q := .rbp) (by simp))
      hm1.df (by show st1.data.regs.get64 .rbx = _; rw [reg_of hm1 bx0]; exact hrbx')
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r130]; exact hr13')
      (reg_all hm1 k0 (q := .r15) (by simp)) (reg_all hm1 k0 (q := .r12) (by simp)) wl w0 w8 w16 w24 w40)
  · -- `mu` even, no values' block: nothing written
    have hev : muP I al be % 2 = 0 := mu_even (hmu ▸ sNotF hc1.2.1)
    have hcap : word st.data.dmem (fa m 16) = 0#64 := by
      have := LeafBalanceDrop.cmp0_true hc1.1
      change E.load 0 48 8 = 0#64 at this
      rwa [lw 48 (by decide) (by decide)] at this
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    exact .done _ (pushEven0 hpre h hev hcap hpc1 (frR hm1 hwf ww1 (r := 0) rfl rfl) (hm1.kept hwf) hrsp'
      (reg_all hm1 k1 (q := .rbp) (by simp)) hm1.df
      (by show st1.data.regs.get64 .rbx = _; rw [reg_of hm1 bx1]; exact hrbx')
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r131]; exact hr13')
      (reg_all hm1 k1 (q := .r15) (by simp)) (reg_all hm1 k1 (q := .r12) (by simp)))
  · -- `mu` even, a values' block: `free`, then walk `wE`
    have hev : muP I al be % 2 = 0 := mu_even (hmu ▸ sNotF hc1.2.1)
    have hcap : capAt st.data.dmem (topE st.data.dmem m 2) ≠ 0 := fun h0 => by
      have := LeafBalanceDrop.cmp0_false hc1.1
      change E.load 0 48 8 ≠ 0#64 at this
      rw [lw 48 (by decide) (by decide), ws16] at this
      unfold capAt at h0
      exact this (BitVec.eq_of_toNat_eq h0)
    have hk1 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m [(0, 24, 32)]) := frR hm1 hwf ww2 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hdi : reg st1.data .rdi = ptrAt st.data.dmem (topE st.data.dmem m 2) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di2]
      exact (lw 64 (by decide) (by decide)).trans ws32
    have hrbp1 : reg st1.data .rbp = reg st.data .rbp := reg_all hm1 k2 (q := .rbp) (by simp)
    have hrbx1 : reg st1.data .rbx = fa m (400 + 8 * 2) := by
      show st1.data.regs.get64 .rbx = _; rw [reg_of hm1 bx2]; exact hrbx'
    have hr131 : reg st1.data .r13 = BitVec.ofNat 64 2 := by
      show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r132]; exact hr13'
    have hr151 : reg st1.data .r15 = FieldPowers.lo (rootT I al be 2) :=
      (reg_all hm1 k2 (q := .r15) (by simp)).trans h.r15
    have hr121 : reg st1.data .r12 = FieldPowers.hi (rootT I al be 2) :=
      (reg_all hm1 k2 (q := .r12) (by simp)).trans h.r12
    obtain ⟨hP, hA⟩ := freeVals hpre hK h hev hcap hf1 hk1 hs1 hdi hrbp1 hm1.df
    refine call_leaf hpc1 hc.fr hP fun st2 hpc2 hsp2 hq => ?_
    have hrsp2 : rspOf st2.data = B m := by
      rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
    obtain ⟨hcs2, hM⟩ := hA st2 hq hrsp2
    obtain ⟨fM2, fN2⟩ := frame_ok hpre (by omega) hM.bd
    let E2 := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN2⟩] []
    have hrsp2' : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
    have hm2 : Match E2 SB st2.data := by match_with using [SB] [hrsp2'] [hal]
    ok_split wE_ok with k3 sp3 ww3 rg3
    walk_open hp wE hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    have hrsp3 : rspOf st3.data = B m := by
      have : rspOf st3.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    have kq : ∀ q, q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15] → calleeSaved q = true →
        reg st3.data q = reg st1.data q := fun q hq hcq =>
      (reg_all hm3 k3 hq).trans (hcs2 q hcq)
    exact .done _ (toR745 hpre hM (by decide) hpc3 (frR hm3 hwf2 ww3 (r := 0) rfl rfl) (hm3.kept hwf2) hrsp3
      (reg_all hm3 k3 (q := .rbp) (by simp)) hm3.df ((kq .rbx (by simp) rfl).trans hrbx1)
      ((kq .r13 (by simp) rfl).trans hr131) ((kq .r15 (by simp) rfl).trans hr151)
      ((kq .r12 (by simp) rfl).trans hr121))


/-- **The push.** -/
theorem stepPush (hK : 32 ≤ K) : StepPush C I k K Kc Kg D := by
  intro hp hc m hpre al be t st h
  rcases (by have := h.pop.lt; omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl
  · exact push0 hK hp hc hpre h
  · exact push1 hK hp hc hpre h
  · exact push2 hK hp hc hpre h

end

end

end X86.Pilot.LeafBalanceRoot

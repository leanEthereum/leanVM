module

public import X86.Pilot.LeafBalanceR872C3
public import X86.Pilot.LeafBalanceR872None
public import X86.Pilot.EqSumsStart

/-!
# `prove_balance`: `SplitEq::new` (872 to 911, `R872`)

Walk `w872` tests `j` against the rounds: past the last, `noneDone`; else `eq_table` of the low half (`pre891`,
`toM891`), walk `w891`, `eq_table` of the high half (`pre898`, `toM898`), walk `w898` (`eqDone`).
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceW5 X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- `p + ((j + 1) << 4)`. -/
theorem add_shl (p : BitVec 64) {j : Nat} (hj : 16 * (j + 1) < 2 ^ 64) :
    BinOp.apply .add .W64 p (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 4)) = p + BitVec.ofNat 64 (16 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  rw [Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt (a := j + 1)
    (by omega)]
  omega

/-- `n - (j + 1)` on 64 bits. -/
theorem sub_succ {n j : Nat} (hj : j < n) (hn : n < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 n) (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) =
      BitVec.ofNat 64 (n - (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  rw [Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (a := 1) (by decide), Nat.mod_eq_of_lt (a := j + 1)
    (by omega), Nat.mod_eq_of_lt (a := n) hn, Nat.mod_eq_of_lt (a := n - (j + 1)) (by omega)]
  omega

/-- `a - b` on 64 bits, `b ≤ a`. -/
theorem sub_le {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 64) :
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl]
  rw [Nat.mod_eq_of_lt (a := a) ha, Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt (a := a - b) (by omega)]
  omega

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat}

/-- **From `M898`**: walk `w898` to the spare buffers' loop. -/
theorem fromM898 (hK : 32 ≤ K) (hp : Placed code k) {m : MachineData} (hpre : Pre C I K m) {al : List V} {be : V}
    {point : List V} {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt}
    {chi : List V} {st : MachineState} (h : M898 C I k K m al be point ls lam j r L chi st) :
    Eventually stepX (P911 C I k K m al be point ls lam j r L chi 0) st := by
  have hbd := h.rc.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  obtain ⟨fM, fN⟩ := frame_ok hpre hK hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hr13 : st.data.regs.get64 .r13 = b0 m + BitVec.ofNat 64 1848 :=
    h.r13.trans (b0_off m (o := 1848) (by decide)).symm
  have hm : Match E S898 st.data := by
    match_with using [S898] [hrsp, hr13] [hal]
    all_goals exact hr13.trans (eval_ptr (env := E) (r := 0) rfl _).symm
  ok_split w898_ok with k0 ax0 sp0 r120 r130 m0a m0b m0c ww0 rg0
  walk_open hp w898 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have wf : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
      word st1.data.dmem (fa m (o - 32)) = (loadSym w898.S0.mem 0 o 8).eval E := fun o h1 h2 => by
    rw [← b0_off m h1, hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2]
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
  have l1816 : E.load 0 1848 8 = word st.data.dmem (fa m 1816) := by
    rw [load_eq (r := 0) rfl fM (by decide), b0_off m (by decide)]
  refine .done _ (eqDone hK hpre h hpc1 (frR hm1 hwf ww0 (r := 0) rfl rfl) (hm1.kept hwf) (hsp1.trans (b0_add m))
    (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df
    (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r130]; rfl)
    (by show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 r120]; rfl)
    (reg_all hm1 k0 (q := .r14) (by simp)) (fun hne => ?_)
    ((wf 672 (by decide) (by decide)).trans (by rw [m0a]; rfl))
    ((wf 1896 (by decide) (by decide)).trans (by rw [m0c]; rfl)))
  rw [wf 664 (by decide) (by decide), m0b]
  show (if (!(CmpOp.apply .eq .W64 (E.load 0 1848 8) (BitVec.ofNat 64 18446744073709551615))) = true then
    (Sym.ptr 0 1848).eval E else BitVec.ofNat 64 0) = _
  have hc : CmpOp.apply .eq .W64 (E.load 0 1848 8) (BitVec.ofNat 64 18446744073709551615) = false := by
    rw [l1816]
    simp only [CmpOp.apply, low_W64, beq_eq_false_iff_ne]
    exact hne
  rw [hc]
  exact (eval_ptr (env := E) (r := 0) rfl 1848).trans (b0_off m (by decide))

/-- **From `M891`**: walk `w891`, `eq_table` of the high half, then `fromM898`. -/
theorem fromM891 (hKe : D + 640 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) {m : MachineData}
    (hpre : Pre C I K m) {al : List V} {be : V} {point : List V} {ls : List (List (List V × Ones))} {lam : V}
    {j : Nat} {r : Option V} {L : LSt} {chi : List V} {st : MachineState}
    (h : M891 C I k K m al be point ls lam j r L chi st) :
    Eventually stepX (P911 C I k K m al be point ls lam j r L chi 0) st := by
  have hbd := h.rc.bd
  have hj := h.lt
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 898)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hr13 : st.data.regs.get64 .r13 = b0 m + BitVec.ofNat 64 1848 :=
    h.r13.trans (b0_off m (o := 1848) (by decide)).symm
  have hm : Match E S891 st.data := by
    match_with using [S891] [hrsp, hr13] [hal]
    all_goals exact hr13.trans (eval_ptr (env := E) (r := 0) rfl _).symm
  have hlt : point.length < 2 ^ 64 := by have := h.rc.pt.2.2; have := h.rc.pt.2.1; omega
  ok_split w891_ok with k0 bx0 dx0 si0 di0 sp0 r130 ret0 ww0 rg0
  walk_open hp w891 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limC2) := frR hm1 hwf ww0 (r := 0) rfl rfl
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hdi : reg st1.data .rdi = fa m 1840 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di0]; exact (eval_ptr (env := E) (r := 0) rfl 1872).trans (b0_off m (by decide))
  have hsi : reg st1.data .rsi = word st.data.dmem (fa m 88) +
      BitVec.ofNat 64 (16 * (j + 1 + min (point.length - (j + 1)) 10)) := by
    show st1.data.regs.get64 .rsi = _
    rw [reg_of hm1 si0]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r15) (BinOp.apply .shl .W32
      (UnOp.apply .trunc .W32 (st.data.regs.get64 .r12)) (BitVec.ofNat 64 4)) = _
    rw [show st.data.regs.get64 .r15 = _ from h.r15, show st.data.regs.get64 .r12 = _ from h.r12]
    have e := EqSums.shl32 (word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)))
      (a := min (point.length - (j + 1)) 10) (Nat.min_le_right _ _)
    unfold EqSums.n64 at e
    rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 (point.length - (j + 1) - min (point.length - (j + 1)) 10) := by
    show st1.data.regs.get64 .rdx = _
    rw [reg_of hm1 dx0]
    show BinOp.apply .sub .W64 (st.data.regs.get64 .rbx) (st.data.regs.get64 .r12) = _
    rw [show st.data.regs.get64 .rbx = _ from h.rbx, show st.data.regs.get64 .r12 = _ from h.r12]
    exact sub_le (by omega) (by omega)
  have hP := pre898 hKe hpre h hf1 (hm1.kept hwf) hsp1 hm1.df hdi hsi hdx
  refine call_leaf hpc1 hc.et hP fun st2 hpc2 hsp2 hq => ?_
  exact fromM898 (by omega) hp hpre (toM898 hKe hpre h hf1 (hm1.kept hwf) hsp1
    (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df hdi hsi hdx (reg_all hm1 k0 (q := .r12) (by simp))
    (by
      show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 r130]
      exact (eval_ptr (env := E) (r := 0) rfl 1848).trans ((b0_off m (by decide)).trans h.r13.symm))
    (reg_all hm1 k0 (q := .r14) (by simp)) hpc2 hsp2 hP hq)

theorem r872 (hKe : D + 640 ≤ K) : R872 C I k K Kc Kg D := by
  intro hp hc m hpre al be point ls lam j r L chi st h
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) (Host.addrOf (k + 891)).toBitVec
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hm : Match E S872 st.data := by match_with using [S872] [hrsp] [hal]
  have hrcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 j := h.rcx
  have hr12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 point.length := h.r12
  have hcap := h.pt.2.2
  have hlen := h.pt.2.1
  have hlt : point.length < 2 ^ 64 := by omega
  have hjl := h.le
  ok_split w872_ok with k0 ax0 sp0 r120 r130 m0a m0b m0c m0d m0e ww0 rg0 k1 ax1 bx1 dx1 si1 di1 sp1 r121 r131
    r151 ret1 m1a m1b ww1 rg1
  walk_open hp w872 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- past the last round
    have hle : point.length ≤ j := by
      have h1 : ((SBool.cmp .ult .W64 (.reg .r12) (.reg .rcx)).or (SBool.cmp .eq .W64 (.reg .r12) (.reg .rcx))).eval E
        = true := hc1.1
      rw [jbe_eval (E := E) (a := .r12) (b := .rcx) hr12 hrcx hlt (by omega)] at h1
      exact of_decide_eq_true h1
    have wf : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym w872.S0.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1, hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2]
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
    exact .done _ (noneDone (by omega) hpre h hle hpc1 (frR hm1 hwf ww0 (r := 0) rfl rfl) (hm1.kept hwf)
      (hsp1.trans (b0_add m)) (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df
      (by show st1.data.regs.get64 .r13 = _; rw [reg_of hm1 r130]; rfl)
      (by show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 r120]; rfl)
      (reg_all hm1 k0 (q := .r14) (by simp))
      ((wf 48 (by decide) (by decide)).trans (by rw [m0e]; exact hrcx))
      ((wf 88 (by decide) (by decide)).trans (by rw [m0d]; rfl))
      ((wf 664 (by decide) (by decide)).trans (by rw [m0b]; rfl))
      ((wf 672 (by decide) (by decide)).trans (by rw [m0a]; rfl))
      ((wf 1848 (by decide) (by decide)).trans (by rw [m0c]; rfl)))
  · -- the first call
    have hj : j < point.length := by
      have h1 : ((SBool.cmp .ult .W64 (.reg .r12) (.reg .rcx)).or (SBool.cmp .eq .W64 (.reg .r12) (.reg .rcx))).eval E
        = false := hc1.1
      rw [jbe_eval (E := E) (a := .r12) (b := .rcx) hr12 hrcx hlt (by omega)] at h1
      exact Nat.lt_of_not_le (of_decide_eq_false h1)
    have wf : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym w872.S1.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1, hm1.word hwf (r := 0) (sz := 2400) (by rw [rg1]; rfl) rfl h2]
    have hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limC1) := frR hm1 hwf ww1 (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hdi : reg st1.data .rdi = fa m 1816 := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 di1]; exact (eval_ptr (env := E) (r := 0) rfl 1848).trans (b0_off m (by decide))
    have h13 : reg st1.data .r13 = fa m 1816 := by
      show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 r131]; exact (eval_ptr (env := E) (r := 0) rfl 1848).trans (b0_off m (by decide))
    have l120 : E.load 0 120 8 = word st.data.dmem (fa m 88) := by
      rw [load_eq (r := 0) rfl fM (by decide), b0_off m (by decide)]
    have hrsi : ∀ x, (Sym.bin .add .W64 (.load 0 120 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rcx) (.lit 1))
        (.lit 4))).eval E = x → x = word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)) := fun x hx => by
      rw [← hx]
      show BinOp.apply .add .W64 (E.load 0 120 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 4)) = _
      rw [l120, hrcx]
      exact add_shl _ (by omega)
    have hsi : reg st1.data .rsi = word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)) :=
      hrsi _ (reg_of hm1 si1).symm
    have h15 : reg st1.data .r15 = word st.data.dmem (fa m 88) + BitVec.ofNat 64 (16 * (j + 1)) :=
      hrsi _ (reg_of hm1 r151).symm
    have hsub : BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BinOp.apply .add .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 1)) = BitVec.ofNat 64 (point.length - (j + 1)) := by
      rw [hr12, hrcx]; exact sub_succ hj hlt
    have hmin : ∀ x, (Sym.ite (.cmp .ult .W64 (.bin .sub .W64 (.reg .r12) (.bin .add .W64 (.reg .rcx) (.lit 1)))
        (.lit 10)) (.bin .sub .W64 (.reg .r12) (.bin .add .W64 (.reg .rcx) (.lit 1))) (.lit 10)).eval E = x →
        x = BitVec.ofNat 64 (min (point.length - (j + 1)) 10) := fun x hx => by
      rw [← hx]
      show (if CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BinOp.apply .add .W64
        (st.data.regs.get64 .rcx) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 10) = true then
        BinOp.apply .sub .W64 (st.data.regs.get64 .r12) (BinOp.apply .add .W64 (st.data.regs.get64 .rcx)
        (BitVec.ofNat 64 1)) else BitVec.ofNat 64 10) = _
      rw [hsub, EqSums.min10, EqSums.n64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hdx : reg st1.data .rdx = BitVec.ofNat 64 (min (point.length - (j + 1)) 10) :=
      hmin _ (reg_of hm1 dx1).symm
    have h12 : reg st1.data .r12 = BitVec.ofNat 64 (min (point.length - (j + 1)) 10) :=
      hmin _ (reg_of hm1 r121).symm
    have hbx : reg st1.data .rbx = BitVec.ofNat 64 (point.length - (j + 1)) := by
      show st1.data.regs.get64 .rbx = _
      rw [reg_of hm1 bx1]
      exact hsub
    have hP := pre891 hKe hpre h hj hf1 (hm1.kept hwf) hsp1 hm1.df hdi hsi hdx
    refine call_leaf hpc1 hc.et hP fun st2 hpc2 hsp2 hq => ?_
    exact fromM891 hKe hp hc hpre (toM891 hKe hpre h hj hf1 (hm1.kept hwf) hsp1
      (reg_all hm1 k1 (q := .rbp) (by simp)) hm1.df hdi hsi hdx hbx h12 h13 (reg_all hm1 k1 (q := .r14) (by simp))
      h15 ((wf 48 (by decide) (by decide)).trans (by rw [m1b]; exact hrcx))
      ((wf 88 (by decide) (by decide)).trans (by rw [m1a]; rfl)) hpc2 hsp2 hP hq)

end

end

end X86.Pilot.LeafBalanceRound

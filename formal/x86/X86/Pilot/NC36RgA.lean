module

public import X86.Pilot.NC36Spec
public import X86.Pilot.BasisEqRgProgram

/-!
# The claim blocks task keeping the registry's invariant: the kit, the entry, the forward scan

`PostRg` is `NC36Model.Post` with `Alloc.RegInv` kept. The steps are `NC36Model`'s, each carrying `RegInv` (when the
entry had it): walks keep the registry and data memory (`regInv_same`, or memory equal: `riEq`), a slot's store
keeps the registry (`stored_lv`), `eq_part` keeps it (`BasisEq.PostRg`).
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3 X86.Pilot.NC36Walks
open X86.Pilot.EqTableSerial (El eqT TblAt ofNatTo)
open X86.Pilot.BasisEq (fresh_out inR_mono midN posN)
open X86.Pilot.FromSums (none_of_kept)

@[expose] public section

theorem andR {A B : Prop} (b : B) (a : A) : A ∧ B := ⟨a, b⟩

section
variable [AllocModel]

/-- `RegInv` through a step that keeps data memory. -/
theorem riEq {m d d' : MachineData} (h : d'.dmem = d.dmem) (r : RegInv m.dmem → RegInv d.dmem) :
    RegInv m.dmem → RegInv d'.dmem := by
  rw [h]
  exact r

variable [XHostV]

/-- `Post`, and `RegInv` kept. -/
def PostRg (m m' : MachineData) : Prop := Post m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

def RetRg (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ PostRg m st.data

/-- A change confined to output slot `i` keeps the registry. -/
theorem stored_lv {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c : Nat} {d d1 : MachineData}
    (hC : Cur m i p c d) (hfr : SameOutside d.dmem d1.dmem (InRange (outE m i) 40)) :
    ∀ q, live d1.dmem q = live d.dmem q := by
  have hi1 := hC.si
  have hi2 := hC.ie
  have eOi : (outE m i).toNat = (outE m (sOf m)).toNat + 40 * (i - sOf m) := outE_nat hpre hi1 hi2
  have hon := hpre.oNw
  unfold NoWrap at hon
  have hie : 40 * (i - sOf m) + 40 ≤ 40 * (eOf m - sOf m) := by
    have := Nat.mul_le_mul_left 40 (show i - sOf m + 1 ≤ eOf m - sOf m by omega)
    omega
  have aOG := hpre.oG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold Apart at aOG
  unfold NoWrap at b0
  exact MallocKit.live_eq hfr fun j hj h => by
    rw [inRange_iff (by omega_only [eOi, hon, hie]), eOi, toNat_add_ofNat _ _ (by omega_only [b0, hj])] at h
    omega_only [h, aOG, hj, hie]

/-- **The entry**: to the first claim's head, or the return for an empty range. -/
theorem toHeadRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (stepX) (fun st => (H18 k m (sOf m) st ∨ Ret m st) ∧ (RegInv m.dmem → RegInv st.data.dmem))
      ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨hFm, hFn⟩ := frame_ok hpre (d := m.dmem) fun _ h => h
  have aC := hpre.cl.w
  have aCR : Apart (R 80 m) 88 (clOf m) 40 := by
    unfold Apart at aC ⊢
    rw [g2]
    rw [g1] at aC
    omega
  let E := Env.ofMachine m [(R 80 m, 88), (clOf m, 40)] (fun _ => 0) (Host.addrOf (k + 18)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hpre.cl.map, hpre.cl.nw⟩, trivial⟩ (List.pairwise_pair.mpr aCR)
  have h0 : Match E (init [88, 40] [(.rsp, .ptr 0 80)]) m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨((eval_ptr rfl 80).trans (r_add 80 m)).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S0 m := h0.withAlias (by
    show m.regs.get64 .rdi = _
    rw [Env.base_eq (b := clOf m) (n := 40) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    rfl)
  have hl : ∀ o, o + 8 ≤ 40 → E.load 1 o 8 = cw m o := fun o ho => load_eq (r := 1) rfl hpre.cl.map ho
  have hse := hpre.se
  have hen := hpre.en
  have hs : E.regs .rsi = BitVec.ofNat 64 (sOf m) := ofNatTo _
  have he : E.regs .rdx = BitVec.ofNat 64 (eOf m) := ofNatTo _
  have hc : ∀ {b : Bool}, (SBool.not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval E = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b h
    simp only [SBool.eval, Sym.eval] at h
    rw [hs, he, BasisEq.ult_ofNat (a := sOf m) (b := eOf m) (reg m .rsi).isLt (reg m .rdx).isLt] at h
    rw [← h]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  walk_open hp w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · ok_split w0_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
      o26 o27
    have hes : eOf m ≤ sOf m := (hc hc1.1).mp rfl
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m + BitVec.ofNat 64 32) 48) :=
      hm1.sameOutside_range hwf o10 (r := 0) (sz := 88) (lo := 32) (hi := 80) rfl
        (hFn.mono (by decide)) (by decide)
    obtain ⟨hx, hlv⟩ := push_xt hpre (eOf m) hf1
    exact .done _ (andR (fun r => Reg0Alloc.regInv_same r hlv (hm1.kept hwf)) <|
      .inr ⟨exit_ret (r := 0) rfl hFm (o := 80) (by decide) (by rw [r_add]) hpc1,
      exit_rsp hm1 rfl o3 (k := 88) (by rw [← r_add 80 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨fun i h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩, hx, fun a _ => hlv a,
      hm1.calleeSaved o1, hm1.kept hwf, hm1.df⟩)
  · ok_split w0_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
      o26 o27
    have hlt : sOf m < eOf m := by
      have h := hc hc1.1
      simp only [Bool.false_eq_true, false_iff] at h
      omega
    have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 80 m + BitVec.ofNat 64 32) 48) :=
      hm1.sameOutside_range hwf o26 (r := 0) (sz := 88) (lo := 32) (hi := 80) rfl
        (hFn.mono (by decide)) (by decide)
    obtain ⟨hx, hlv⟩ := push_xt hpre (sOf m) hf1
    have hW1 : ∀ o, o + 8 ≤ 88 → word st1.data.dmem (R 80 m + BitVec.ofNat 64 o) =
        (loadSym w0.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 88) (by rw [o27]; rfl) rfl ho
    have hcf : CallFrame m (R 80 m) (ws m) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df, hm1.kept hwf⟩
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hW1 32 (by decide)).trans (by rw [o20]; rfl)
      · exact (hW1 40 (by decide)).trans (by rw [o21]; rfl)
      · exact (hW1 48 (by decide)).trans (by rw [o22]; rfl)
      · exact (hW1 56 (by decide)).trans (by rw [o23]; rfl)
      · exact (hW1 64 (by decide)).trans (by rw [o24]; rfl)
      · exact (hW1 72 (by decide)).trans (by rw [o25]; rfl)
      · refine (hf1.word fun j hj h => ?_).trans (by rw [r_add])
        have e32 : (R 80 m + BitVec.ofNat 64 32).toNat = (rspOf m).toNat - 48 := by
          rw [toNat_add_ofNat _ _ (by omega_only [g0, g2, g3]), g2]
          omega_only [g0]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by omega_only [e32, g0, g3]), e32,
          toNat_add_ofNat _ _ (by omega_only [g0, g2, g3, hj]), g2] at h
        omega_only [h, g0]
    have hbp : reg st1.data .rbp = BitVec.ofNat 64 (nC m) := by
      refine (hm1.regs .rbp _ o14).trans ?_
      have h16 : E.load 1 16 8 = BitVec.ofNat 64 (nC m) := (hl 16 (by decide)).trans (ofNatTo _)
      simp only [Sym.eval, SBool.eval, h16, hs, BasisEq.ult_ofNat (a := nC m) (b := sOf m) (cw m 16).isLt
        (reg m .rsi).isLt, BasisEq.eqNat (a := nC m) (b := sOf m) (cw m 16).isLt (reg m .rsi).isLt]
      split
      · rename_i h
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h
        congr 1
        omega
      · rfl
    exact .done _ (andR (fun r => Reg0Alloc.regInv_same r hlv (hm1.kept hwf)) <|
      .inl ⟨hpc1, Nat.le_refl _, hlt, ⟨(hm1.regs .rsp _ o15).trans (eval_ptr rfl 8),
      hm1.regs .rbx _ o13, hbp, (hm1.regs .r12 _ o16).trans (hl 32 (by decide)),
      (hm1.regs .r13 _ o17).trans (hl 8 (by decide)), (hm1.regs .r14 _ o18).trans hs,
      (hm1.regs .r15 _ o19).trans (hl 24 (by decide))⟩,
      ⟨hcf, ⟨fun i h1 h2 => absurd h2 (by omega), fun _ _ h1 h2 h3 => absurd h3 (by omega)⟩, hx,
        fun a _ => hlv a⟩⟩)

/-- **Into the forward scan**: from `eq_part`'s return to entry 0. -/
theorem toScanRg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {c : Nat}
    (st : MachineState) (hpc : st.pc = Host.addrOf (k + 29)) (hC : Cur m i p c st.data)
    (hri : RegInv m.dmem → RegInv st.data.dmem) :
    Eventually (stepX) (fun st' => F37 k m i p c 0 st' ∧ (RegInv m.dmem → RegInv st'.data.dmem)) st := by
  have hk := hC.bs.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hG := G_pos m
  have hGl := G_le hpre
  let E := Env.ofMachine st.data [(R 80 m, 88)] (fun _ => 0) (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E S29 st.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hC.rg.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hl24 : E.load 0 24 8 = BitVec.ofNat 64 (G m) := (load_eq (r := 0) rfl hFm (by decide)).trans hC.w24
  have hl16 : E.load 0 16 8 = p := (load_eq (r := 0) rfl hFm (by decide)).trans hC.w16
  refine walk_then hp w29 hwf ?_ hpc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w29_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_⟩
  · exfalso
    have h : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (E.load 0 24 8) (E.load 0 24 8)) (BitVec.ofNat 64 0) =
      true := hl.2.1.1
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, hl24] at h
    rw [BasisEq.eqNat (by omega_only [hGl]) (by decide), decide_eq_true_eq] at h
    omega
  have hm1 : Match E w29.S1 st1.data := hl.1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf o19
  have hshl : BinOp.apply .shl .W64 (BitVec.ofNat 64 (G m)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * G m) := by
    rw [EqTableSerial.shlB _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hGl])]
    congr 1
    omega
  refine .done _ <| andR (riEq hd hri) ⟨hl.2.2, hC.same hd hm1.df (hm1.calleeSaved o11) ((hm1.regs .rsp _ o18).trans
      ((eval_ptr rfl 8).trans hC.rg.rsp.symm)), hG, ?_, hm1.regs .rcx _ o14, ?_, ?_, ?_,
    fun j hj => absurd hj (by omega)⟩
  · refine (hm1.regs .rdi _ o17).trans ?_
    show E.load 0 16 8 = _
    rw [hl16, Nat.mul_zero, BitVec.add_zero]
  · refine (hm1.regs .rdx _ o15).trans ?_
    show BinOp.apply .add .W64 (E.load 0 16 8) (BinOp.apply .shl .W64 (E.load 0 24 8) (BitVec.ofNat 64 4)) = _
    rw [hl16, hl24, hshl]
    simp only [BinOp.apply, low_W64, ext_W64]
  · refine (hm1.regs .rax _ o13).trans ?_
    show BinOp.apply .shl .W64 (E.load 0 24 8) (BitVec.ofNat 64 4) = _
    rw [hl24, hshl]
  · exact (hm1.regs .rsi _ o16).trans hl24

/-- **A turn of the forward scan.** -/
theorem turn37Rg {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64}
    {c t : Nat} (st : MachineState) (hF : F37 k m i p c t st)
    (hri : RegInv m.dmem → RegInv st.data.dmem) :
    Eventually (stepX) (fun st' => (F37 k m i p c (t + 1) st' ∨ Bk k m i p c (G m) 50 st') ∧
      (RegInv m.dmem → RegInv st'.data.dmem)) st := by
  have hk := hF.cur.bs.cf.kept
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hB := hF.cur.blk
  have hpn := hB.nw
  unfold NoWrap at hpn
  have hcl := hF.cur.cl
  have htG := hF.tG
  have hGl := G_le hpre
  have hc0 : 0 < c * 16 := by have := G_pos m; omega
  have eM : Mapped st.data.dmem (p + BitVec.ofNat 64 (16 * t)) 16 := hB.map.shift (by omega)
  have eN : NoWrap (p + BitVec.ofNat 64 (16 * t)) 16 := NoWrap.shift hB.nw (by omega) (by decide)
  have aRE : Apart (R 80 m) 88 (p + BitVec.ofNat 64 (16 * t)) 16 := by
    have a := AllocZeroed.fresh_apart hB.fr hc0 (frame_ok hpre (d := m.dmem) fun _ h => h).1 (by decide) hFn
    unfold Apart at a ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  let E := Env.ofMachine st.data [(R 80 m, 88), (p + BitVec.ofNat 64 (16 * t), 16)] (fun _ => 0)
    (Host.addrOf (k + 37)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨eM, eN⟩, trivial⟩ (List.pairwise_pair.mpr aRE)
  have h0 : Match E (init [88, 16] [(.rsp, .ptr 0 8)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hF.cur.rg.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E S37 st.data := h0.withAlias (by
    show st.data.regs.get64 .rdi = _
    rw [Env.base_eq (b := p + BitVec.ofNat 64 (16 * t)) (n := 16) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
    exact hF.rdi)
  obtain ⟨t0, t1⟩ := hF.cur.tbl t htG
  have hl0 : E.load 1 0 8 = (gam m i t).1 := (load_eq (r := 1) rfl eM (by decide)).trans (by
    rw [BitVec.add_zero]
    exact t0)
  have hl8 : E.load 1 8 8 = (gam m i t).2 := (load_eq (r := 1) rfl eM (by decide)).trans t1
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8)) (BitVec.ofNat 64 0) =
      decide (gam m i t = (0, 0)) := by rw [hl0, hl8]; exact orZ _
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rdi) = p + BitVec.ofNat 64 (16 * (t + 1)) := by
    rw [show E.regs .rdi = _ from hF.rdi]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * t + 16 = 16 * (t + 1) by omega]
  have hend : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rdi)) (E.regs .rdx) =
      decide (t + 1 = G m) := by
    rw [e1, show E.regs .rdx = _ from hF.rdx]
    simp only [CmpOp.apply, low_W64]
    by_cases h : t + 1 = G m
    · rw [h]
      simp
    · have hne : p + BitVec.ofNat 64 (16 * (t + 1)) ≠ p + BitVec.ofNat 64 (16 * G m) := fun he => h (by
        have e := congrArg BitVec.toNat he
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
        omega_only [e, hpn, hcl, htG, h])
      simp [h, hne]
  have hcs := hF.cur
  have hdi1 : BinOp.apply .add .W64 (E.regs .r14) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := by
    rw [show E.regs .r14 = _ from hcs.rg.r14, addN]
  have hneg : UnOp.apply .neg .W64 (E.regs .rax) = -BitVec.ofNat 64 (16 * G m) := by
    rw [show E.regs .rax = _ from hF.rax]
    simp only [UnOp.apply, low_W64, ext_W64]
  refine walk_then hp w37 hwf ?_ hF.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  ok_split w37_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
  refine ⟨fun st1 hl => .done _ ?_, fun st1 hl => .done _ ?_, fun st1 hl => .done _ ?_⟩
  · have hm1 : Match E w37.S0 st1.data := hl.1
    have hnz : gam m i t ≠ (0, 0) := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8))
        (BitVec.ofNat 64 0)) = true := hl.2.1.1
      rw [hz] at h
      simpa using h
    refine andR (riEq (hm1.dmem_eq hwf o7) hri) (.inr ?_)
    refine ⟨hl.2.2, hcs.same (hm1.dmem_eq hwf o7) hm1.df (hm1.calleeSaved o1) ((hm1.regs .rsp _ o5).trans
      ((eval_ptr rfl 8).trans hcs.rg.rsp.symm)), Nat.le_refl _, ?_, (hm1.regs .rdi _ o4).trans hdi1,
      (hm1.regs .rax _ o3).trans hneg, (reg_all hm1 o2 (q := .rdx) (by simp)).trans hF.rdx,
      (reg_all hm1 o2 (q := .rsi) (by simp)).trans hF.rsi, fun j h1 h2 => absurd h2 (by omega)⟩
    rw [firstNZ_hit hF.z hnz htG]
    exact (reg_all hm1 o2 (q := .rcx) (by simp)).trans hF.rcx
  · have hm1 : Match E w37.S1 st1.data := hl.1
    have hne : t + 1 ≠ G m := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rdi))
        (E.regs .rdx)) = true := hl.2.1.1
      rw [hend] at h
      simpa using h
    have hzt : gam m i t = (0, 0) := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8))
        (BitVec.ofNat 64 0)) = false := hl.2.1.2.1
      rw [hz] at h
      simpa using h
    refine andR (riEq (hm1.dmem_eq hwf o15) hri) (.inl ?_)
    refine ⟨hl.2.2, hcs.same (hm1.dmem_eq hwf o15) hm1.df (hm1.calleeSaved o9) ((hm1.regs .rsp _ o13).trans
      ((eval_ptr rfl 8).trans hcs.rg.rsp.symm)), by omega, (hm1.regs .rdi _ o12).trans e1, ?_,
      (reg_all hm1 o10 (q := .rdx) (by simp)).trans hF.rdx, (reg_all hm1 o10 (q := .rax) (by simp)).trans hF.rax,
      (reg_all hm1 o10 (q := .rsi) (by simp)).trans hF.rsi, fun j hj => ?_⟩
    · refine (hm1.regs .rcx _ o11).trans ?_
      show BinOp.apply .add .W64 (E.regs .rcx) (BitVec.ofNat 64 1) = _
      rw [show E.regs .rcx = _ from hF.rcx, addN]
    · rcases Nat.lt_or_ge j t with h | h
      · exact hF.z j h
      · rw [show j = t by omega]
        exact hzt
  · have hm1 : Match E w37.S2 st1.data := hl.1
    have heq : t + 1 = G m := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rdi))
        (E.regs .rdx)) = false := hl.2.1.1
      rw [hend] at h
      simpa using h
    have hzt : gam m i t = (0, 0) := by
      have h : (!CmpOp.apply .eq .W64 (BinOp.apply .or .W64 (E.load 1 8 8) (E.load 1 0 8))
        (BitVec.ofNat 64 0)) = false := hl.2.1.2.1
      rw [hz] at h
      simpa using h
    have hall : ∀ j < G m, gam m i j = (0, 0) := fun j hj => by
      rcases Nat.lt_or_ge j t with h | h
      · exact hF.z j h
      · rw [show j = t by omega]
        exact hzt
    refine andR (riEq (hm1.dmem_eq hwf o24) hri) (.inr ?_)
    refine ⟨hl.2.2, hcs.same (hm1.dmem_eq hwf o24) hm1.df (hm1.calleeSaved o17) ((hm1.regs .rsp _ o22).trans
      ((eval_ptr rfl 8).trans hcs.rg.rsp.symm)), Nat.le_refl _, ?_, (hm1.regs .rdi _ o21).trans hdi1,
      (hm1.regs .rax _ o19).trans hneg, (reg_all hm1 o18 (q := .rdx) (by simp)).trans hF.rdx,
      (reg_all hm1 o18 (q := .rsi) (by simp)).trans hF.rsi, fun j h1 h2 => absurd h2 (by omega)⟩
    rw [firstNZ_none hall]
    exact hm1.regs .rcx _ o20

end

end

end X86.Pilot.NC36Model

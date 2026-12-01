module

public import X86.Pilot.NC37T1
public import X86.Pilot.NC37S40

/-!
# `induce_basis`' tables task: `novel_basis_at`'s loop

`w52` at step `t`: `what[t] = w * inverse_t` stored, `w = w^2 + root_t w`; the next step, or after the last one
(`t = mu`) the bounds check `lo <= mu + 1` (excluded) and the first `tensor` (`turn52`).
-/

namespace X86.Pilot.NC37Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TensorModel
open X86.Code.F.New_call_ccde8afd X86.Pilot.NC37Walks

@[expose] public section

/-- The loop's write ranges: the call's return slot, `what[t]` (region 2). -/
def lim52 (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => (q.1 == 0 && q.2.1 == 8 && q.2.2 == 16) || (q.1 == 2 && q.2.1 == 0 && q.2.2 == 8)

section
variable [XHostV] [AllocModel]

omit [XHostV] [AllocModel] in
/-- A write of the loop: the return slot or `what[t]`. -/
theorem x52 {d : MachineData} {Bf q : BitVec 64} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hR0 : R[0]? = some (Bf, 384)) (hR2 : R[2]? = some (q, 8))
    (hqn : q.toNat + 8 ≤ 2 ^ 64) {lim : List (Nat × Nat × Nat)} (hl : lim52 lim = true) {a : BitVec 64}
    (h : ∃ p ∈ lim, ∃ b sz, (Env.ofMachine d R vars ret).regions[p.1]? = some (b, sz) ∧
      b.toNat + p.2.1 ≤ a.toNat ∧ a.toNat < b.toNat + p.2.2) :
    (Bf.toNat + 8 ≤ a.toNat ∧ a.toNat < Bf.toNat + 16) ∨ InRange q 8 a := by
  obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := h
  have hq := List.all_eq_true.mp hl p hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hq
  rw [show (Env.ofMachine d R vars ret).regions = R from rfl] at hb
  rcases hq with ⟨⟨h0, h8⟩, h16⟩ | ⟨⟨h0, h8⟩, h16⟩
  · rw [h0, hR0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact .inl ⟨by omega, by omega⟩
  · rw [h0, hR2, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    rw [inRange_iff hqn]
    exact .inr ⟨by omega, by omega⟩

omit [XHostV] [AllocModel] in
theorem ofNat_step (T : BitVec 64) (t : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (T + BitVec.ofNat 64 (16 * t)) = T + BitVec.ofNat 64 (16 * (t + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

/-- **A turn of `novel_basis_at`'s loop**: the next step, or the first `tensor`'s return. -/
theorem turn52 {k : Nat} (hp : Placed code k) (htn : Spec (Labels.label tensorL) Tensor.Pre Tensor.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} {p : BitVec 64} {t : Nat} (st : MachineState)
    (hL : L52 k m i p t st) :
    Eventually (stepX) (fun s => L52 k m i p (t + 1) s ∨ ∃ cL pL, A125 k m i p cL pL s) st := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have hcu := hL.cu
  have hk := hcu.bs.cf.kept
  have htm := hL.tm
  have hm64 := hpre.mu64
  have hlm := hpre.lm
  have hpos : 0 < 8 * (mu m + 1) := by omega
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hk
  have hwb := hcu.wb
  have tn := hpre.tR.nw
  have pn := hwb.nw
  unfold NoWrap at tn pn
  have eT : (XmulXAt.T + BitVec.ofNat 64 (16 * t)).toNat = XmulXAt.T.toNat + 16 * t :=
    toNat_add_ofNat _ _ (by omega_only [tn, htm, hm64])
  have eP : (p + BitVec.ofNat 64 (8 * t)).toNat = p.toNat + 8 * t :=
    toNat_add_ofNat _ _ (by omega_only [pn, htm])
  have tM : Mapped st.data.dmem (XmulXAt.T + BitVec.ofNat 64 (16 * t)) 16 :=
    (hpre.tR.map.shift (by omega_only [htm, hm64])).of_kept hk
  have tN : NoWrap (XmulXAt.T + BitVec.ofNat 64 (16 * t)) 16 :=
    NoWrap.shift hpre.tR.nw (by omega_only [htm, hm64]) (by decide)
  have pM : Mapped st.data.dmem (p + BitVec.ofNat 64 (8 * t)) 8 := hwb.map.shift (by omega_only [htm])
  have pN : NoWrap (p + BitVec.ofNat 64 (8 * t)) 8 := NoWrap.shift hwb.nw (by omega_only [htm]) (by decide)
  have lM : Mapped st.data.dmem (loP m) 8 := hpre.loR.map.of_kept hk
  have a1 := hpre.tR.w
  have a2 := blk_win hpre hwb hpos
  have a3 := hpre.loR.w
  have a4 := blk_apart hwb hpos hpre.tR.map hpre.tR.nw (by decide)
  have a5 := hpre.tl
  have a6 := blk_apart hwb hpos hpre.loR.map hpre.loR.nw (by decide)
  unfold Apart at a1 a2 a3 a4 a5 a6
  rw [g1] at a1 a2 a3
  let E := Env.ofMachine st.data [(B m, 384), (XmulXAt.T + BitVec.ofNat 64 (16 * t), 16),
    (p + BitVec.ofNat 64 (8 * t), 8), (loP m, 8)] (fun _ => 0) (Host.addrOf (k + 125)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hFm, hFn⟩, ⟨tM, tN⟩, ⟨pM, pN⟩, ⟨lM, hpre.loR.nw⟩]
      [g0, g2, g3, eT, eP, a1, a2, a3, a4, a5, a6, htm,
      hm64]
  have hal0 : (E.base 0).toNat % 2 ^ 4 = 0 := by
    rw [Env.base_eq (b := B m) (n := 384) rfl, g2]
    have := hpre.al
    omega_only [this, g0]
  have hbt : sOf m ≤ i ∧ i ≤ eOf m := ⟨hcu.si, Nat.le_of_lt hcu.ie⟩
  have hloW : word st.data.dmem (loP m) = BitVec.ofNat 64 (lo m) := by
    have h : word st.data.dmem (loP m) = word m.dmem (loP m) := by
      have := ro_word hpre hbt.2 hcu.bs.fr hpre.loR (o := 0) (by decide)
      simpa only [add_ofNat_zero] using this
    rw [h]
    unfold lo
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hld3 : E.load 3 0 8 = BitVec.ofNat 64 (lo m) := by
    rw [load_eq (r := 3) rfl lM (by decide), BitVec.add_zero]
    exact hloW
  have hld10 : E.load 1 0 8 = rootW m t := by
    rw [load_eq (r := 1) rfl tM (by decide), BitVec.add_zero]
    unfold rootW
    exact ro_word hpre hbt.2 hcu.bs.fr hpre.tR (by omega_only [htm, hm64])
  have hld18 : E.load 1 8 8 = invW m t := by
    rw [load_eq (r := 1) rfl tM (by decide), BitVec.add_assoc, ← BitVec.ofNat_add]
    unfold invW
    exact ro_word hpre hbt.2 hcu.bs.fr hpre.tR (by omega_only [htm, hm64])
  have h0 : Match E (init [384, 16, 8, 8] [(.r12, .ptr 0 288), (.rsp, .ptr 0 16)]) st.data := match_ofMachine
    ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hcu.r12.trans (eval_ptr rfl 288).symm, hcu.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
    trivial trivial trivial
  have hm : Match E S52 st.data := by
    refine (((h0.withAlign hal0).withAlias ?_).withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .rax = _
      rw [Env.base_eq (b := XmulXAt.T + BitVec.ofNat 64 (16 * t)) (n := 16) rfl, BitVec.ofInt_ofNat,
        BitVec.add_zero]
      exact hL.rax
    · show BinOp.apply .add .W64 (st.data.regs.get64 .rbp)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 8)) = _
      rw [Env.base_eq (b := p + BitVec.ofNat 64 (8 * t)) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        show st.data.regs.get64 .rbp = p from hL.rbp, show st.data.regs.get64 .rbx = BitVec.ofNat 64 t from hL.rbx,
        mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [Nat.mul_comm]
    · show E.load 0 32 8 = _
      rw [Env.base_eq (b := loP m) (n := 8) rfl, BitVec.ofInt_ofNat, BitVec.add_zero,
        load_eq (r := 0) rfl hFm (by decide)]
      exact hcu.bs.fw (32, loP m) (by simp [NC37Model.fw])
  have hr15 : E.regs .r15 = BitVec.ofNat 64 (mu m + 1) := hL.r15
  have hrbx : E.regs .rbx = BitVec.ofNat 64 t := hL.rbx
  have e1 : (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval E = BitVec.ofNat 64 (t + 1) := by
    show BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1) = _
    rw [hrbx, addN]
  have hc15 : ∀ {b : Bool},
      (SBool.not (.cmp .eq .W64 (.reg .r15) (.bin .add .W64 (.reg .rbx) (.lit 1)))).eval E = b →
      (b = false ↔ t = mu m) := fun {b} h => by
    rw [← h]
    show (!(CmpOp.apply .eq .W64 (E.regs .r15) (BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1)))) = false ↔ _
    rw [hr15, hrbx, addN, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hm64]),
      Nat.mod_eq_of_lt (by omega_only [htm, hm64])]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    omega
  ok_split w52_ok with o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 o25
    o26 o27 o28
  ok_split w52_vals with v1 v2 v3
  -- What a leaf's walk keeps, for the writes of the loop.
  have hBn : (B m).toNat + 384 ≤ 2 ^ 64 := by omega_only [g0, g2, g3]
  have hqn : (p + BitVec.ofNat 64 (8 * t)).toNat + 8 ≤ 2 ^ 64 := by rw [eP]; omega_only [pn, htm]
  have hXw : ∀ a, ((B m).toNat + 8 ≤ a.toNat ∧ a.toNat < (B m).toNat + 16) ∨
      InRange (p + BitVec.ofNat 64 (8 * t)) 8 a → Wr m st.data.dmem i a ∧ ¬InRange base size a := fun a h => by
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := wr_nat hpre (lo := 8) (hi := 16) (by decide) (by decide) h.1 h.2
      exact ⟨.inr (.inr (.inl h1)), h2⟩
    · have ha : InRange p (8 * (mu m + 1)) a := by
        rw [inRange_iff hqn, eP] at h
        rw [inRange_iff (by omega_only [pn])]
        omega_only [h, htm]
      refine ⟨.inr (.inr (.inr ⟨blk_none hwb ha, fun i' h1 h2 x hx hx' => ?_⟩)), fun hx => not_both hwb.rg hwb.nw
        base_nw ha hx⟩
      obtain ⟨-, hB, -⟩ := bk_base hcu.bs.done h1 h2 hx
      exact not_both (hcu.wap i' h1 h2 x hx) hB.nw hwb.nw hx' ha
  -- A word of `what` other than `what[t]`.
  have hXo : ∀ a, ((B m).toNat + 8 ≤ a.toNat ∧ a.toNat < (B m).toNat + 16) ∨
      InRange (p + BitVec.ofNat 64 (8 * t)) 8 a → ∀ j < t, ∀ b < 8,
        a ≠ p + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b := fun a h j hj b hb he => by
    have e : (p + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b).toNat = p.toNat + (8 * j + b) := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [pn, hj, htm, hb])]
    rcases h with h | h
    · have ha : InRange p (8 * (mu m + 1)) a := by
        rw [inRange_iff (by omega_only [pn]), he, e]
        omega_only [hj, htm, hb]
      have := win_some hpre (by omega) (inW_sub hpre (L := stack + 664) (by omega) (b := B m + BitVec.ofNat 64 8)
        (a := a)
        (n := 8) (by rw [fr_nat hpre (by decide)]; omega_only [g0, g2])
        (by rw [fr_nat hpre (by decide)]; omega_only [g0, g2]) (by
          rw [inRange_iff (by rw [fr_nat hpre (by decide)]; omega_only [hBn]), fr_nat hpre (by decide)]
          omega_only [h]))
      rw [blk_none hwb ha] at this
      exact absurd this (by decide)
    · rw [inRange_iff hqn, eP, he, e] at h
      omega_only [h, hb, hj]
  have hFm0 := (frame_ok hpre (Kept.refl _)).1
  have hpB : Apart (p + BitVec.ofNat 64 (8 * t)) 8 (B m) 384 := by
    have h := blk_apart hwb hpos hFm0 hFn (by decide)
    unfold Apart at h ⊢
    rw [eP]
    omega_only [h, htm]
  have hap : ∀ lim : List (Nat × Nat × Nat), lim52 lim = true → ∀ q ∈ lim, q.1 ≠ 0 → ∀ b sz',
      ([(B m, 384), (XmulXAt.T + BitVec.ofNat 64 (16 * t), 16), (p + BitVec.ofNat 64 (8 * t), 8),
        (loP m, 8)] : List (BitVec 64 × Nat))[q.1]? = some (b, sz') → Apart b q.2.2 (B m) 384 := by
    intro lim hl q hq hq0 b sz' hb
    have h := List.all_eq_true.mp hl q hq
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨h0, -⟩, -⟩ | ⟨⟨h0, -⟩, h8⟩
    · exact absurd h0 hq0
    · rw [h0] at hb
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, -⟩ := hb
      rw [h8]
      exact hpB
  refine walk_then hp w52 hwf ?_ hL.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · -- The next step.
    have hm1 : Match E w52.S0 st1.data := hl.1
    have hpc1 := hl.2.2
    simp only [Stop.Ok] at hpc1
    have htl : t < mu m := by
      have : t ≠ mu m := fun h => absurd ((hc15 hl.2.1.1).mpr h) (by decide)
      omega
    have hf1 := hm1.sameOutside_within hwf o6
    have hx1 := fun a h => x52 (lim := [(2, 0, 8)]) (d := st.data) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 125)).toBitVec) (R := [(B m, 384), (XmulXAt.T + BitVec.ofNat 64 (16 * t), 16),
        (p + BitVec.ofNat 64 (8 * t), 8), (loP m, 8)]) rfl rfl hqn (by decide) (a := a) h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hlv := live_nreg hf1 fun a h => (hXw a (hx1 a h)).2
    have hcf1 : CallFrame m (B m) (ws m) st1.data :=
      CallFrame.walk hcu.bs.cf hm1 hwf o6 (r := 0) (sz := 384) rfl (by simp [wordsAvoid, ws]) (hap _ (by decide))
    have hbs1 : Bs m i st1.data := hcu.bs.gen hpre hbt.2 hcf1 (keptX_of hk1) hf1 (fun a h => (hXw a (hx1 a h)).1)
      (fun a _ => hlv a) (fun _ _ _ x _ => hlv x.1)
    refine .done _ (.inl ⟨hpc1, ⟨hcu.si, hcu.ie, hbs1, (hm1.regs .rsp _ o4).trans (eval_ptr rfl 16),
      (hm1.regs .r12 _ o5).trans (eval_ptr rfl 288), hwb.keep hk1 (hlv p), fun i' h1 h2 x hx => ?_⟩, htl,
      WordsAt.walk hL.iw hm1 hwf o6 (r := 0) (sz := 384) rfl (by simp [wordsAvoid, iw]) (hap _ (by decide)), ?_,
      (hm1.regs .rbx _ o3).trans e1, ?_, (hm1.regs .r15 (.reg .r15) (keeps_reg o1 (by simp))).trans hL.r15,
      (hm1.regs .rbp (.reg .rbp) (keeps_reg o1 (by simp))).trans hL.rbp, fun j hj => ?_⟩)
    · rw [bk_gen hpre hf1 hbt.2 (fun a ha hx => out_not hpre hbt.2 hk ha (hXw a (hx1 a hx)).1) h1 h2] at hx
      exact hcu.wap i' h1 h2 x hx
    · refine (hm1.regs .rax _ o2).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (E.regs .rax) = _
      rw [show E.regs .rax = _ from hL.rax, ofNat_step]
    · refine (hm1.regs .r14 _ v1).trans ?_
      rw [NC37Lanes.nxW_eval, show E.regs .r14 = wq m i t from hL.r14, hld10]
      rfl
    · rcases Nat.lt_or_ge j t with hjt | hjt
      · exact (hf1.word fun b hb hx => hXo _ (hx1 _ hx) j hjt b hb rfl).trans (hL.wh j hjt)
      · obtain rfl : j = t := by omega
        have h := hm1.word hwf (r := 2) (o := 0) (sz := 8) (sz' := 8) (b := p + BitVec.ofNat 64 (8 * j))
          (by rw [o7]; rfl) rfl (by decide)
        rw [BitVec.add_zero, v2, NC37Lanes.whS_eval, hld18, show E.regs .r14 = wq m i j from hL.r14] at h
        exact h
  · exfalso
    have ht := (hc15 hl.2.1.2.1).mp rfl
    have h : ((!(CmpOp.apply .ult .W64 (E.load 3 0 8) (BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1)))) &&
        (!(CmpOp.apply .eq .W64 (E.load 3 0 8) (BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1))))) = true :=
      hl.2.1.1
    rw [hld3, hrbx, addN, eqN, ultN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega_only [hlm,
      hm64]),
      Nat.mod_eq_of_lt (by omega_only [htm, hm64])] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    omega
  · have hm1 : Match E w52.S2 st1.data := hl.1
    have ht : t = mu m := (hc15 hl.2.1.2.1).mp rfl
    have hf1 := hm1.sameOutside_within hwf o27
    have hx1 := fun a h => x52 (lim := [(0, 8, 16), (2, 0, 8)]) (d := st.data) (vars := fun _ => 0)
      (ret := (Host.addrOf (k + 125)).toBitVec) (R := [(B m, 384), (XmulXAt.T + BitVec.ofNat 64 (16 * t), 16),
        (p + BitVec.ofNat 64 (8 * t), 8), (loP m, 8)]) rfl rfl hqn (by decide) (a := a) h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hlv := live_nreg hf1 fun a h => (hXw a (hx1 a h)).2
    have hcf1 : CallFrame m (B m) (ws m) st1.data :=
      CallFrame.walk hcu.bs.cf hm1 hwf o27 (r := 0) (sz := 384) rfl (by simp [wordsAvoid, ws]) (hap _ (by decide))
    have hbs1 : Bs m i st1.data := hcu.bs.gen hpre hbt.2 hcf1 (keptX_of hk1) hf1 (fun a h => (hXw a (hx1 a h)).1)
      (fun a _ => hlv a) (fun _ _ _ x _ => hlv x.1)
    have hiw1 : WordsAt st1.data.dmem (B m) (iw m i p) :=
      WordsAt.walk hL.iw hm1 hwf o27 (r := 0) (sz := 384) rfl (by simp [wordsAvoid, iw]) (hap _ (by decide))
    have h48 : E.load 0 48 8 = BitVec.ofNat 64 (mu m + 1) := by
      rw [load_eq (r := 0) rfl hFm (by decide)]
      exact hL.iw (48, BitVec.ofNat 64 (mu m + 1)) (by simp [iw])
    refine Eventually.mono (tensor1 htn hpre hl.2.2 hcu.si hcu.ie hbs1 (hwb.keep hk1 (hlv p)) (fun i' h1 h2 x hx =>
      ?_) hiw1
      ((hm1.regs .rsp _ o22).trans (eval_ptr rfl 8)) ((hm1.regs .rdi _ o21).trans (eval_ptr rfl 216))
      ((hm1.regs .rsi _ o20).trans hL.rbp) ((hm1.regs .rdx _ o19).trans hld3)
      ((hm1.regs .rbx _ o18).trans (e1.trans (by rw [ht])))
      ((hm1.regs .r15 _ o25).trans h48) ((hm1.regs .rbp (.reg .rbp) (keeps_reg o16 (by simp))).trans hL.rbp)
      ((hm1.regs .r14 _ o24).trans (eval_ptr rfl 216)) ((hm1.regs .r12 _ o23).trans (eval_ptr rfl 288))
      fun j hj => ?_) fun s h => .inr h
    · rw [bk_gen hpre hf1 hbt.2 (fun a ha hx => out_not hpre hbt.2 hk ha (hXw a (hx1 a hx)).1) h1 h2] at hx
      exact hcu.wap i' h1 h2 x hx
    · rcases Nat.lt_or_ge j t with hjt | hjt
      · exact (hf1.word fun b hb hx => hXo _ (hx1 _ hx) j hjt b hb rfl).trans (hL.wh j hjt)
      · obtain rfl : j = t := by omega
        have h := hm1.word hwf (r := 2) (o := 0) (sz := 8) (sz' := 8) (b := p + BitVec.ofNat 64 (8 * j))
          (by rw [o28]; rfl) rfl (by decide)
        rw [BitVec.add_zero, v3, NC37Lanes.whS_eval, hld18, show E.regs .r14 = wq m i j from hL.r14] at h
        exact h

end

end

end X86.Pilot.NC37Model

module

public import X86.Pilot.LeafBalancePopSteps
public import X86.Pilot.LeafBalanceRootPush2
public import X86.Pilot.LeafBalanceL779a

/-!
# `prove_balance`: the pop (665 to 701 or 718, `StepPop`)

Walk `wA t` in the frame and tree `t`'s top (region 1): its traps refuted (the levels are never empty, the top's values'
capacity is never `usize::MAX`), then with no runs' block `popNoFree`, else `free` (`popFree`) and walk `wB`; the
product loop's head, or its end with the root `1` when the top has no values. Trees 1 and 2
and `stepPop`: LeafBalanceRootPop1, LeafBalanceRootPop2.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceRW X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- Tree `t`'s level `n` in its levels' block. -/
def topN (d : DataMem) (m : MachineData) (t n : Nat) : BitVec 64 := at' (ptrAt d (fa m (1728 + 24 * t))) (48 * n)

theorem lo_one : FieldPowers.lo oneE = 1#64 := by decide
theorem hi_one : FieldPowers.hi oneE = 0#64 := by decide

theorem add_m1 (x : BitVec 64) : x + BitVec.ofNat 64 18446744073709551615 = x - 1#64 := by
  rw [BitVec.sub_eq_add_neg, show -(1#64) = BitVec.ofNat 64 18446744073709551615 by decide]

theorem cmpAnd_true [Labels] {E : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = true) : x.eval E = 0#64 := zeroS_of h

theorem cmpAnd_false [Labels] {E : Env} {x : Sym}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E = false) : x.eval E ≠ 0#64 :=
  LeafBalanceDrop.cmp0and_false h

/-- **A top's offset** (`wA`'s form): `48 (len - 1)`. -/
theorem offR_eval [Labels] (E : Env) (t : Nat) {len : Nat} (hl : E.load 0 (1776 + 24 * t) 8 = BitVec.ofNat 64 len)
    (h1 : 1 ≤ len) (h2 : 48 * len < 2 ^ 64) :
    (LeafBalanceRW.offS t).eval E = BitVec.ofNat 64 (48 * (len - 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, len = j + 1 := ⟨len - 1, by omega⟩
  have hx : (Sym.bin .add .W64 (LeafBalanceRW.lenS t) (.lit 18446744073709551615)).eval E =
      BitVec.ofNat 64 j := by
    show BinOp.apply .add .W64 (E.load 0 (1776 + 24 * t) 8) ((Sym.lit 18446744073709551615).eval E) = _
    rw [hl]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [add_m1, BitVec.ofNat_add, BitVec.add_sub_cancel]
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64
    ((Sym.bin .add .W64 (LeafBalanceRW.lenS t) (.lit 18446744073709551615)).eval E)
    (BinOp.apply .mul .W64 ((Sym.bin .add .W64 (LeafBalanceRW.lenS t) (.lit 18446744073709551615)).eval E)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4) = _
  rw [hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  simp only [show (2 : Nat) ^ Width.W64.bits = 2 ^ 64 from rfl, Nat.add_sub_cancel]
  omega

/-- **The top's address** (`wA`'s forms). -/
theorem elR_eval [Labels] (E : Env) (t : Nat) {p : BitVec 64} {len : Nat}
    (hp : E.load 0 (1768 + 24 * t) 8 = p) (hl : E.load 0 (1776 + 24 * t) 8 = BitVec.ofNat 64 len) (h1 : 1 ≤ len)
    (h2 : 48 * len < 2 ^ 64) :
    (LeafBalanceRW.elA t).eval E = at' p (48 * (len - 1)) ∧
      (LeafBalanceRW.elB t).eval E = at' p (48 * (len - 1)) := by
  have ho := offR_eval E t hl h1 h2
  constructor
  · show BinOp.apply .add .W64 (E.load 0 (1768 + 24 * t) 8) ((LeafBalanceRW.offS t).eval E) = _
    rw [hp, ho]; simp only [BinOp.apply, low_W64, ext_W64]
  · show BinOp.apply .add .W64 ((LeafBalanceRW.offS t).eval E) (E.load 0 (1768 + 24 * t) 8) = _
    rw [hp, ho]; simp only [BinOp.apply, low_W64, ext_W64]; exact BitVec.add_comm _ _

theorem len_ofNat {L : Nat} (hL : L < 2 ^ 64) {x : BitVec 64} (h : x = BitVec.ofNat 64 L) (h0 : x = 0#64) : L = 0 := by
  have := congrArg BitVec.toNat (h.symm.trans h0)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL] at this
  exact this

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K Kc Kg D : Nat} {m : MachineData}

/-- **The top in its levels' block** at the roots' cut: mapped, apart from the frame, its length `n + 1`. -/
theorem crTop (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {t : Nat} {st : MachineState}
    (h : CR C I k K m al be t st) :
    lenAt st.data.dmem (fa m (1728 + 24 * t)) = muP I al be / 2 + 1 ∧
    48 * (muP I al be / 2 + 1) ≤ capAt st.data.dmem (fa m (1728 + 24 * t)) * 48 ∧
    capAt st.data.dmem (fa m (1728 + 24 * t)) * 48 < 2 ^ 63 ∧
    Mapped st.data.dmem (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * (muP I al be / 2))) 48 ∧
    NoWrap (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * (muP I al be / 2))) 48 ∧
    ((at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * (muP I al be / 2))).toNat + 48 ≤ (b0 m).toNat ∨
      (b0 m).toNat + 2400 ≤ (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * (muP I al be / 2))).toNat) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have hSb : (Stack K m).2 ≠ 0 := by simp only [Stack]; omega
  have ht := h.lt
  have hL := h.lvs t ht
  simp only [Nat.lt_irrefl, ↓reduceIte] at hL
  have hn : lenAt st.data.dmem (fa m (1728 + 24 * t)) = muP I al be / 2 + 1 := by
    rw [hL.2.1]; simp [levelsT, levelsOf]
  have hcap := hL.1.le
  have hcO := hL.1.capOk
  have hc0 : capAt st.data.dmem (fa m (1728 + 24 * t)) ≠ 0 := by omega
  obtain ⟨-, -, bM, bN, -, -⟩ := hL.1.own hc0
  have hm : blkR st.data.dmem (fa m (1728 + 24 * t)) 48 ∈ treeBlks st.data.dmem (fa m 2080) ++
      (List.range 3).flatMap fun t' => levBlks st.data.dmem (fa m (1728 + 24 * t')) :=
    List.mem_append_right _ (mem_levs ht (mem_lev_blk _ _))
  have hS := Own.apart h.own hm (by simp only [blkR, blkAt_eq]; omega) (b := Stack K m) (by simp) hSb
  simp only [blkR, blkAt_eq] at hS
  have bN' := bN
  unfold NoWrap at bN'
  have hTn : (at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * (muP I al be / 2))).toNat =
      (ptrAt st.data.dmem (fa m (1728 + 24 * t))).toNat + 48 * (muP I al be / 2) :=
    X86.Sym.toNat_add_ofNat _ _ (by omega)
  obtain ⟨tM, tN⟩ := part_ok bM bN (Kept.refl _)
    (b := at' (ptrAt st.data.dmem (fa m (1728 + 24 * t))) (48 * (muP I al be / 2))) (n := 48) (by omega) (by omega)
  unfold Apart at hS
  exact ⟨hn, by omega, hcO, tM, tN, by omega⟩

/-- **Tree 0's pop.** -/
theorem pop0 (hK : 32 ≤ K) (hp : Placed code k) (hc : Calls C Kc Kg D) (hpre : Pre C I K m) {al : List V}
    {be : V} {st : MachineState} (h : CR C I k K m al be 0 st) :
    Eventually stepX (fun st' => P701 C I k K m al be 0 0 st' ∨ ((valsT I al be 0).length = 0 ∧
      P718 C I k K m al be 0 st')) st := by
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  obtain ⟨hn, hcl, hcO, tM, tN, hsep⟩ := crTop hK hpre h
  let E := Env.ofMachine st.data [(b0 m, 2400),
    (topN st.data.dmem m 0 (muP I al be / 2), 48)] (fun _ => 0)
    (Host.addrOf (k + 689)).toBitVec
  have hwf : E.WF := by
    have tM' : Mapped st.data.dmem (topN st.data.dmem m 0 (muP I al be / 2)) 48 := tM
    have tN' : NoWrap (topN st.data.dmem m 0 (muP I al be / 2)) 48 := tN
    have hsep' : (topN st.data.dmem m 0 (muP I al be / 2)).toNat + 48 ≤ (b0 m).toNat ∨
        (b0 m).toNat + 2400 ≤ (topN st.data.dmem m 0 (muP I al be / 2)).toNat := hsep
    env_with [⟨fM, fN⟩, ⟨tM', tN'⟩] [hsep']
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have lw : ∀ o, o + 8 ≤ 2400 → 32 ≤ o → E.load 0 o 8 = word st.data.dmem (fa m (o - 32)) := fun o h1 h2 => by
    rw [load_eq (r := 0) rfl fM h1, b0_off m h2]
  have l1 : ∀ o, o + 8 ≤ 48 → E.load 1 o 8 =
      word st.data.dmem (at' (topN st.data.dmem m 0 (muP I al be / 2)) o) :=
    fun o ho => load_eq (r := 1) rfl tM ho
  have hrbx : st.data.regs.get64 .rbx = b0 m + BitVec.ofNat 64 432 :=
    h.rbx.trans (b0_off m (o := 432) (by decide)).symm
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 0 := h.r13
  have w400 : word st.data.dmem (fa m 400) = fa m (1728 + 24 * 0) := h.ws (400, fa m 1728) (by simp)
  have hlw := lenWord (m := m) hn
  have hel := elR_eval E 0 (p := ptrAt st.data.dmem (fa m (1728 + 24 * 0))) (len := muP I al be / 2 + 1)
    (by rw [lw _ (by decide) (by decide)]; unfold ptrAt; rw [fa_add]) (by rw [lw _ (by decide) (by decide)]; exact hlw)
    (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hel
  have hb0 : E.base 0 = b0 m := Env.base_eq rfl
  have hb1 : E.base 1 = topN st.data.dmem m 0 (muP I al be / 2) := Env.base_eq rfl
  have hm : Match E (LeafBalanceRW.SA 0) st.data := by
    match_with using [LeafBalanceRW.SA] [hrsp, hrbx, hr13] [hal]
    · exact hrbx.trans (eval_ptr (env := E) (r := 0) rfl _).symm
    · show E.load 0 (432 + 8 * 0) 8 = _
      rw [lw 432 (by decide) (by decide), hb0, BitVec.ofInt_natCast, b0_off m (by decide)]
      exact w400
    · rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hel.1
    · rw [hb1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hel.2
  have hvt := ((h.lvs 0 (by decide)).2.2 (muP I al be / 2) (by rw [← (h.lvs 0 (by decide)).2.1, hn]; omega))
  have hvO := hvt.1.capOk
  have hrO := hvt.2.2.1.capOk
  have hlenE : (Sym.bin .add .W64 (LeafBalanceRW.lenS 0) (.lit 18446744073709551615)).eval E =
      word st.data.dmem (fa m (1744 + 24 * 0)) - 1#64 := by
    show BinOp.apply .add .W64 (E.load 0 1776 8) ((Sym.lit 18446744073709551615).eval E) = _
    rw [lw 1776 (by decide) (by decide)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [add_m1]
  have hp8 : ∀ x : BitVec 64, (Sym.bin .add .W64 (.load 1 8 8) (.lit 8)).eval E = x →
      x = ptrAt st.data.dmem (topN st.data.dmem m 0 (muP I al be / 2)) + BitVec.ofNat 64 (16 * 0 + 8) := fun x hx => by
    rw [← hx]
    show BinOp.apply .add .W64 (E.load 1 8 8) ((Sym.lit 8).eval E) = _
    rw [l1 8 (by decide)]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  ok_split wA0_ok with k2 sp2 a15 a12 a14 a40 a48 a56 a64 a72 a88 a144 a1776 aw ar k3 sp3 b15 b12 b14 b40 b48 b56 b64
    b72 b88 b144 b1776 bw br bbx b13 k4 sp4 cdi cbx c13 c15 c12 c14 c24 c56 c72 c88 c1776 cw cr
  walk_open hp wA0 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd (zeroS_of hc1.1) (by
      change E.load 0 1776 8 ≠ 0
      rw [lw 1776 (by decide) (by decide)]
      intro h0
      exact absurd (len_ofNat (L := muP I al be / 2 + 1) (by omega) hlw h0) (by omega))
  · exact absurd (negS_of hc1.1) (by
      change E.load 1 0 8 ≠ _
      rw [l1 0 (by decide), at_zero]
      intro h0
      have := hvt.1.capOk
      unfold capAt at this
      unfold topN at h0
      rw [h0] at this
      simp at this)
  · -- no runs' block, no values: the root `1`
    have hk1 := hm1.kept hwf
    have wR0 : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wA0.S2.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [ar]; rfl) rfl h2
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    have ww24 : word st1.data.dmem (fa m 24) =
        word st.data.dmem (at' (topN st.data.dmem m 0 (muP I al be / 2)) 16) := by
      have := wR0 56 (by decide) (by decide); rw [a56] at this; exact this.trans (l1 16 (by decide))
    have ww32 : word st1.data.dmem (fa m 32) = ptrAt st.data.dmem (topN st.data.dmem m 0 (muP I al be / 2)) := by
      have := wR0 64 (by decide) (by decide); rw [a64] at this; exact this.trans (l1 8 (by decide))
    obtain ⟨hpop, hTe⟩ := popNoFree hK hpre h hn (by decide) (frR hm1 hwf aw (r := 0) rfl rfl) hk1 hrsp'
      (reg_all hm1 k2 (q := .rbp) (by simp)) hm1.df
      (by have := wR0 1776 (by decide) (by decide); rw [a1776] at this; exact this.trans hlenE)
      (by have := wR0 40 (by decide) (by decide); rw [a40] at this
          exact this.trans ((eval_ptr (env := E) (r := 0) rfl 432).trans (b0_off m (by decide))))
      (by have := wR0 144 (by decide) (by decide); rw [a144] at this; exact this)
      (by have := wR0 72 (by decide) (by decide); rw [a72] at this; exact this.trans (lw 1776 (by decide) (by decide)))
      (by have := wR0 88 (by decide) (by decide); rw [a88] at this
          exact this.trans ((lw 432 (by decide) (by decide)).trans w400))
      (by have := wR0 48 (by decide) (by decide); rw [a48] at this
          exact this.trans ((l1 0 (by decide)).trans (by rw [at_zero]; rfl)))
      ww32 ww24
    obtain ⟨hvT, heT⟩ := hpop.top
    have hLt : (valsT I al be 0).length < 2 ^ 64 := by
      have := hvT.le; have := hvT.capOk; rw [← heT]; unfold vecE esAt; simp only [List.length_map, List.length_range]
      omega
    have h24 : word st1.data.dmem (fa m 24) = BitVec.ofNat 64 (valsT I al be 0).length :=
      hpop.ws (24, BitVec.ofNat 64 (valsT I al be 0).length) (by simp)
    have h32 : word st1.data.dmem (fa m 32) = ptrAt st1.data.dmem (topE st1.data.dmem m 0) :=
      hpop.ws (32, ptrAt st1.data.dmem (topE st1.data.dmem m 0)) (by simp)
    have hL0 : (valsT I al be 0).length = 0 :=
      len_ofNat hLt h24 (ww24.trans ((l1 16 (by decide)).symm.trans (cmpAnd_true hc1.1)))
    have hr : rootT I al be 0 = oneE := by
      show rootOf (valsT I al be 0) = _; rw [List.eq_nil_of_length_eq_zero hL0]; rfl
    refine .done _ (.inr ⟨hL0, hpc1, hpop, ?_, ?_, ?_⟩)
    · show st1.data.regs.get64 .r15 = _; rw [reg_of hm1 a15, hr, lo_one]; rfl
    · show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 a12, hr, hi_one]; rfl
    · show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 a14, hel.2, hTe]
  · -- no runs' block, values: the product loop's head
    have hk1 := hm1.kept hwf
    have wR0 : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wA0.S3.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [br]; rfl) rfl h2
    have hrsp' : rspOf st1.data = B m := by
      have : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
      exact this.trans (b0_add m)
    have ww24 : word st1.data.dmem (fa m 24) =
        word st.data.dmem (at' (topN st.data.dmem m 0 (muP I al be / 2)) 16) := by
      have := wR0 56 (by decide) (by decide); rw [b56] at this; exact this.trans (l1 16 (by decide))
    have ww32 : word st1.data.dmem (fa m 32) = ptrAt st.data.dmem (topN st.data.dmem m 0 (muP I al be / 2)) := by
      have := wR0 64 (by decide) (by decide); rw [b64] at this; exact this.trans (l1 8 (by decide))
    obtain ⟨hpop, hTe⟩ := popNoFree hK hpre h hn (by decide) (frR hm1 hwf bw (r := 0) rfl rfl) hk1 hrsp'
      (reg_all hm1 k3 (q := .rbp) (by simp)) hm1.df
      (by have := wR0 1776 (by decide) (by decide); rw [b1776] at this; exact this.trans hlenE)
      (by have := wR0 40 (by decide) (by decide); rw [b40] at this
          exact this.trans ((eval_ptr (env := E) (r := 0) rfl 432).trans (b0_off m (by decide))))
      (by have := wR0 144 (by decide) (by decide); rw [b144] at this; exact this)
      (by have := wR0 72 (by decide) (by decide); rw [b72] at this; exact this.trans (lw 1776 (by decide) (by decide)))
      (by have := wR0 88 (by decide) (by decide); rw [b88] at this
          exact this.trans ((lw 432 (by decide) (by decide)).trans w400))
      (by have := wR0 48 (by decide) (by decide); rw [b48] at this
          exact this.trans ((l1 0 (by decide)).trans (by rw [at_zero]; rfl)))
      ww32 ww24
    obtain ⟨hvT, heT⟩ := hpop.top
    have hLt : (valsT I al be 0).length < 2 ^ 64 := by
      have := hvT.le; have := hvT.capOk; rw [← heT]; unfold vecE esAt; simp only [List.length_map, List.length_range]
      omega
    have h24 : word st1.data.dmem (fa m 24) = BitVec.ofNat 64 (valsT I al be 0).length :=
      hpop.ws (24, BitVec.ofNat 64 (valsT I al be 0).length) (by simp)
    have h32 : word st1.data.dmem (fa m 32) = ptrAt st1.data.dmem (topE st1.data.dmem m 0) :=
      hpop.ws (32, ptrAt st1.data.dmem (topE st1.data.dmem m 0)) (by simp)
    have hL0 : (valsT I al be 0).length ≠ 0 := fun h0 => cmpAnd_false hc1.1 (by
      rw [show (Sym.load 1 16 8).eval E = E.load 1 16 8 from rfl, l1 16 (by decide), ← ww24, h24, h0])
    refine .done _ (.inl ⟨hpc1, hpop, by omega, ?_, ?_, ?_, ?_, ?_⟩)
    · show st1.data.regs.get64 .rbx = _
      rw [reg_of hm1 bbx, hp8 _ rfl, ← ww32, h32]
    · show st1.data.regs.get64 .r13 = _
      rw [reg_of hm1 b13, Nat.sub_zero, ← h24, ww24]; exact l1 16 (by decide)
    · show st1.data.regs.get64 .r15 = _; rw [reg_of hm1 b15]; exact lo_one.symm
    · show st1.data.regs.get64 .r12 = _; rw [reg_of hm1 b12]; exact hi_one.symm
    · show st1.data.regs.get64 .r14 = _; rw [reg_of hm1 b14, hel.2, hTe]
  · -- a runs' block: `free`, then walk `wB`
    have hk1 := hm1.kept hwf
    have wR0 : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
        word st1.data.dmem (fa m (o - 32)) = (loadSym wA0.S4.mem 0 o 8).eval E := fun o h1 h2 => by
      rw [← b0_off m h1]; exact hm1.word hwf (r := 0) (sz := 2400) (by rw [cr]; rfl) rfl h2
    have hcap : capAt st.data.dmem (at' (topN st.data.dmem m 0 (muP I al be / 2)) 24) ≠ 0 := fun h0 => by
      have := LeafBalanceDrop.cmp0_false hc1.1
      change E.load 1 24 8 ≠ 0#64 at this
      rw [l1 24 (by decide)] at this
      unfold capAt at h0
      exact this (BitVec.eq_of_toNat_eq h0)
    have hf1 := frR hm1 hwf cw (r := 0) rfl rfl
    have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 24 := by reg_fast [] []
    have hs1 : (rspOf st1.data).toNat = (B m).toNat - 8 := by
      rw [hsp1, X86.Sym.toNat_add_ofNat _ _ (by omega), e0]; omega
    have hdi : reg st1.data .rdi = ptrAt st.data.dmem (at' (topN st.data.dmem m 0 (muP I al be / 2)) 24) := by
      show st1.data.regs.get64 .rdi = _
      rw [reg_of hm1 cdi]
      show E.load 1 32 8 = _
      rw [l1 32 (by decide)]
      show word st.data.dmem (at' (topN st.data.dmem m 0 (muP I al be / 2)) 32) =
        word st.data.dmem (at' (at' (topN st.data.dmem m 0 (muP I al be / 2)) 24) 8)
      rw [at_at (topN st.data.dmem m 0 (muP I al be / 2)) 24 8]
    obtain ⟨hP, hA⟩ := popFree hK hpre h hn hcap (by decide) hf1 hk1 hs1 hdi (reg_all hm1 k4 (q := .rbp) (by simp))
      hm1.df (by have := wR0 1776 (by decide) (by decide); rw [c1776] at this; exact this.trans hlenE)
      (by have := wR0 72 (by decide) (by decide); rw [c72] at this; exact this.trans (lw 1776 (by decide) (by decide)))
      (by have := wR0 88 (by decide) (by decide); rw [c88] at this
          exact this.trans ((lw 432 (by decide) (by decide)).trans w400))
      (by have := wR0 56 (by decide) (by decide); rw [c56] at this; exact this.trans (l1 16 (by decide)))
    refine call_leaf hpc1 hc.fr hP fun st2 hpc2 hsp2 hq => ?_
    have hrsp2 : rspOf st2.data = B m := by
      rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + 8 = 32 from rfl, b0_add]
    obtain ⟨hcs, hb2, hB⟩ := hA st2 hq hrsp2
    obtain ⟨fM2, fN2⟩ := frame_ok hpre (by omega) hb2
    let E2 := Env.ofMachine st2.data [(b0 m, 2400)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨fM2, fN2⟩] []
    have hrsp2' : st2.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hrsp2.trans (b0_add m).symm
    have hm2 : Match E2 SB st2.data := by match_with using [SB] [hrsp2'] [hal]
    have cs : ∀ q, calleeSaved q = true → E2.regs q = st1.data.regs.get64 q := fun q hq => hcs q hq
    have rbx2 : E2.regs .rbx = fa m (400 + 8 * 0) := by
      rw [cs .rbx rfl, reg_of hm1 cbx]; exact (eval_ptr (env := E) (r := 0) rfl 432).trans (b0_off m (by decide))
    have r152 : E2.regs .r15 = word st.data.dmem (topN st.data.dmem m 0 (muP I al be / 2)) := by
      rw [cs .r15 rfl, reg_of hm1 c15]; exact (l1 0 (by decide)).trans (by rw [at_zero])
    have r122 : E2.regs .r12 = ptrAt st.data.dmem (topN st.data.dmem m 0 (muP I al be / 2)) := by
      rw [cs .r12 rfl, reg_of hm1 c12]; exact l1 8 (by decide)
    have r132 : E2.regs .r13 = BitVec.ofNat 64 0 := by rw [cs .r13 rfl, reg_of hm1 c13]; rfl
    have r142 : E2.regs .r14 = topN st.data.dmem m 0 (muP I al be / 2) := by
      rw [cs .r14 rfl, reg_of hm1 c14]; exact hel.2
    have l56 : E2.load 0 56 8 = word st2.data.dmem (fa m 24) := by
      rw [load_eq (r := 0) rfl fM2 (by decide), b0_off m (by decide)]
    ok_split wB_ok with d0k d0sp d015 d012 d040 d048 d064 d0144 d0w d0r e1k e1sp e115 e112 e140 e148 e164 e1144 e1w
      e1r e1bx e113
    walk_open hp wB hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    all_goals
      have hrsp3 : rspOf st3.data = B m := by
        have : rspOf st3.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
        exact this.trans (b0_add m)
      have k24 : ∀ {lim : List (Nat × Nat × Nat)}, lim = [(0, 40, 56), (0, 64, 72), (0, 144, 152)] →
          SameOutside st2.data.dmem st3.data.dmem (FW m lim) →
          word st3.data.dmem (fa m 24) = word st2.data.dmem (fa m 24) := fun hl hf => by
        subst hl
        refine hf.word fun i hi ⟨p, hp, q1, q2⟩ => ?_
        rw [fa_add, fa_toNat hpre (by omega)] at q1 q2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp only [] at q1 q2 <;> omega
    · have wR3 : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
          word st3.data.dmem (fa m (o - 32)) = (loadSym wB.S0.mem 0 o 8).eval E2 := fun o h1 h2 => by
        rw [← b0_off m h1]; exact hm3.word hwf2 (r := 0) (sz := 2400) (by rw [d0r]; rfl) rfl h2
      have hf3 := frR hm3 hwf2 d0w (r := 0) rfl rfl
      obtain ⟨hpop, hTe⟩ := hB st3 hf3 (hm3.kept hwf2) hrsp3 (reg_all hm3 d0k (q := .rbp) (by simp)) hm3.df
        (by have := wR3 40 (by decide) (by decide); rw [d040] at this; exact this.trans rbx2)
        (by have := wR3 144 (by decide) (by decide); rw [d0144] at this; exact this.trans r132)
        (by have := wR3 48 (by decide) (by decide); rw [d048] at this; exact this.trans r152)
        (by have := wR3 64 (by decide) (by decide); rw [d064] at this; exact this.trans r122)
      obtain ⟨hvT, heT⟩ := hpop.top
      have hLt : (valsT I al be 0).length < 2 ^ 64 := by
        have := hvT.le; have := hvT.capOk; rw [← heT]; unfold vecE esAt
        simp only [List.length_map, List.length_range]; omega
      have h24 : word st3.data.dmem (fa m 24) = BitVec.ofNat 64 (valsT I al be 0).length :=
        hpop.ws (24, BitVec.ofNat 64 (valsT I al be 0).length) (by simp)
      have hL0 : (valsT I al be 0).length = 0 :=
        len_ofNat hLt h24 ((k24 rfl hf3).trans (l56.symm.trans (cmpAnd_true hc3.1)))
      have hr : rootT I al be 0 = oneE := by
        show rootOf (valsT I al be 0) = _; rw [List.eq_nil_of_length_eq_zero hL0]; rfl
      refine .done _ (.inr ⟨hL0, hpc3, hpop, ?_, ?_, ?_⟩)
      · show st3.data.regs.get64 .r15 = _; rw [reg_of hm3 d015, hr, lo_one]; rfl
      · show st3.data.regs.get64 .r12 = _; rw [reg_of hm3 d012, hr, hi_one]; rfl
      · show st3.data.regs.get64 .r14 = _; rw [reg_all hm3 d0k (q := .r14) (by simp), r142, hTe]; rfl
    · have wR3 : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
          word st3.data.dmem (fa m (o - 32)) = (loadSym wB.S1.mem 0 o 8).eval E2 := fun o h1 h2 => by
        rw [← b0_off m h1]; exact hm3.word hwf2 (r := 0) (sz := 2400) (by rw [e1r]; rfl) rfl h2
      have hf3 := frR hm3 hwf2 e1w (r := 0) rfl rfl
      obtain ⟨hpop, hTe⟩ := hB st3 hf3 (hm3.kept hwf2) hrsp3 (reg_all hm3 e1k (q := .rbp) (by simp)) hm3.df
        (by have := wR3 40 (by decide) (by decide); rw [e140] at this; exact this.trans rbx2)
        (by have := wR3 144 (by decide) (by decide); rw [e1144] at this; exact this.trans r132)
        (by have := wR3 48 (by decide) (by decide); rw [e148] at this; exact this.trans r152)
        (by have := wR3 64 (by decide) (by decide); rw [e164] at this; exact this.trans r122)
      have h24 : word st3.data.dmem (fa m 24) = BitVec.ofNat 64 (valsT I al be 0).length :=
        hpop.ws (24, BitVec.ofNat 64 (valsT I al be 0).length) (by simp)
      have h32 : word st3.data.dmem (fa m 32) = ptrAt st3.data.dmem (topE st3.data.dmem m 0) :=
        hpop.ws (32, ptrAt st3.data.dmem (topE st3.data.dmem m 0)) (by simp)
      have w32 : word st3.data.dmem (fa m 32) = ptrAt st.data.dmem (topN st.data.dmem m 0 (muP I al be / 2)) := by
        have := wR3 64 (by decide) (by decide); rw [e164] at this; exact this.trans r122
      have hL0 : (valsT I al be 0).length ≠ 0 := fun h0 => cmpAnd_false hc3.1 (by
        rw [show (Sym.load 0 56 8).eval E2 = E2.load 0 56 8 from rfl, l56, ← k24 rfl hf3, h24, h0])
      refine .done _ (.inl ⟨hpc3, hpop, by omega, ?_, ?_, ?_, ?_, ?_⟩)
      · show st3.data.regs.get64 .rbx = _
        rw [reg_of hm3 e1bx, ← h32, w32]
        show BinOp.apply .add .W64 (E2.regs .r12) ((Sym.lit 8).eval E2) = _
        rw [r122]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      · show st3.data.regs.get64 .r13 = _
        rw [reg_of hm3 e113, Nat.sub_zero, ← h24, k24 rfl hf3]; exact l56
      · show st3.data.regs.get64 .r15 = _; rw [reg_of hm3 e115]; exact lo_one.symm
      · show st3.data.regs.get64 .r12 = _; rw [reg_of hm3 e112]; exact hi_one.symm
      · show st3.data.regs.get64 .r14 = _; rw [reg_all hm3 e1k (q := .r14) (by simp), r142, hTe]; rfl

end

end

end X86.Pilot.LeafBalanceRoot

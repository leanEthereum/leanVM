module

public import X86.Pilot.TableBlocksStepSX
public meta import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Sym

/-!
# `cpu::layout::table_blocks`: the store

`w85`: the block's ten words and `out`'s length stored (`HeapP.push`), then the next flush (`HeadC`), or after the
last one the tail call to `free` of `flushes`' buffer (`postC_free`); the return without a buffer cannot follow a
flush.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Pilot.TableBlocksWalks X86.Code.F.Layout_table_blocks_c7ee1e7c

@[expose] public section

theorem g216 (m : MachineData) : G m + BitVec.ofNat 64 216 = rspOf m := by
  unfold G
  exact below_add _ _

/-- Every callee-saved register is popped. -/
theorem pops_all : ∀ q, calleeSaved q = true → q ∈ pops.map Prod.fst := by
  intro q hq
  show q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15, .rbp]
  cases q <;> first
    | exact absurd hq (by decide)
    | exact .head _
    | exact .tail _ (.head _)
    | exact .tail _ (.tail _ (.head _))
    | exact .tail _ (.tail _ (.tail _ (.head _)))
    | exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))
    | exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))

/-- The pops read the entry's callee-saved registers from the frame. -/
theorem popW {m : MachineData} {d : DataMem} (hw : WordsAt d (G m) (ws m)) :
    ∀ p ∈ pops, p.2 + 8 ≤ 232 ∧ word d (G m + BitVec.ofNat 64 p.2) = m.regs.get64 p.1 := by
  intro p hp
  simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, hw (168, m.regs.get64 .rbx) (by simp [ws])⟩
  · exact ⟨by decide, hw (176, m.regs.get64 .r12) (by simp [ws])⟩
  · exact ⟨by decide, hw (184, m.regs.get64 .r13) (by simp [ws])⟩
  · exact ⟨by decide, hw (192, m.regs.get64 .r14) (by simp [ws])⟩
  · exact ⟨by decide, hw (200, m.regs.get64 .r15) (by simp [ws])⟩
  · exact ⟨by decide, hw (208, m.regs.get64 .rbp) (by simp [ws])⟩

section
variable [XHostV]

/-- The test of the next flush's header against the flushes' end: equal exactly at the last flush. -/
theorem hd_cmp {E : Env} {a : BitVec 64} {x y : Nat} (h1 : E.load 0 136 8 = a + BitVec.ofNat 64 x)
    (h2 : E.load 0 24 8 = a + BitVec.ofNat 64 y) (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) :
    (SBool.cmp .eq .W64 (.load 0 136 8) (.load 0 24 8)).eval E = true ↔ x = y := by
  show CmpOp.apply .eq .W64 (E.load 0 136 8) (E.load 0 24 8) = true ↔ _
  rw [h1, h2, eqN, decide_eq_true_iff, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have := a.isLt
  simp only [Nat.reducePow] at *
  omega

end

variable [AllocModel] [XHostV]

/-- **The store**: the push, then the next flush or the tail call to `free`. -/
theorem stepS {D k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (hpre : Pre D m) {ps : Nat → BitVec 64} {i : Nat} (st : MachineState)
    (hS : CS D k m ps i st) : Eventually (stepX) (fun st' => HeadC D k m ps (i + 1) st' ∨ RetC D m st') st := by
  obtain ⟨gx, gg, glo, gtop, -, -, gal⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  obtain ⟨hGm, hGn⟩ := frameM hpre hS.fr
  have hGn' := hGn
  unfold NoWrap at hGn'
  have oN := hpre.oNw
  have oW := hpre.oW
  unfold NoWrap at oN
  unfold Apart at oW
  have oM : Mapped st.data.dmem (outOf m) 24 :=
    CallFrameOut.kept_of hS.fr hpre.oMap (oldOut hpre hpre.oNw fun hc => (hpre.vec.own hc).2.2.2.2.2)
  have hlt := hS.lt
  have hfl := hpre.fle
  have hfo := hpre.fcapOk
  have hfc : fcap m ≠ 0 := by omega
  obtain ⟨-, -, -, fN, -⟩ := hpre.fOwn hfc
  have fN' := fN
  unfold NoWrap at fN'
  have hroom := hS.room
  have hle := hS.heap.vec.le
  have hcO := hS.heap.vec.capOk
  rw [hS.heap.len] at hle
  have hc0 : capAt st.data.dmem (outOf m) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, o6⟩ := hS.heap.vec.own hc0
  have bX : Apart (ptrAt st.data.dmem (outOf m)) (capAt st.data.dmem (outOf m) * 80) (X D m) (xlo D + 16) :=
    LeafCoord.apart_of_notIn (by omega) (by omega) o4 fun b hb => cur_notW hpre hS.heap hb
  have o4' := o4
  have o6' := o6
  have bX' := bX
  unfold NoWrap at o4'
  unfold Apart at o6' bX'
  have es : (slot st.data.dmem (outOf m) (lenM m + i)).toNat =
      (ptrAt st.data.dmem (outOf m)).toNat + 80 * (lenM m + i) := by
    unfold slot
    rw [toNat_add_ofNat _ _ (by omega)]
  have sM := part_ok o3 o4 (Kept.refl _) (b := slot st.data.dmem (outOf m) (lenM m + i)) (n := 80) (by omega)
    (by omega)
  let E := Env.ofMachine st.data [(G m, 232), (outOf m, 24), (slot st.data.dmem (outOf m) (lenM m + i), 80)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    env_with [⟨hGm, hGn⟩, ⟨oM, hpre.oNw⟩, sM] [hGn', gx, gg, glo, gtop, h216, oN, oW, es, o4', o6', bX', hroom]
  have hL : ∀ o, o + 8 ≤ 232 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hGm ho
  have hfw := hS.fw
  have hws := hS.fr.words
  have h18 : E.load 1 8 8 = ptrAt st.data.dmem (outOf m) := load_eq (r := 1) rfl oM (by decide)
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 (lenM m + i) := hS.rbx
  have hr14 : st.data.regs.get64 .r14 = outOf m := hS.r14
  have hm : Match E S85 st.data := by
    match_with using [S85] [hS.rsp] [gg, gal, glo]
    all_goals first
      | (refine alias_nat (env := E) (r := 1) (o := 0) rfl ?_
         show (st.data.regs.get64 .r14).toNat = _
         rw [hr14, Nat.add_zero, Nat.mod_eq_of_lt (BitVec.isLt _)])
      | (refine alias_nat (env := E) (r := 2) (o := 0) rfl ?_
         show (BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
           (st.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 4)))
           (BitVec.ofNat 64 4))).toNat = _
         rw [h18, hrbx, es]
         simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl,
           BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
           Nat.add_zero, Nat.reducePow]
         omega)
  have hap : ∀ q ∈ ([(1, 16, 24), (2, 0, 80)] : List (Nat × Nat × Nat)), q.1 ≠ 0 → ∀ b sz',
      [(G m, 232), (outOf m, 24), (slot st.data.dmem (outOf m) (lenM m + i), 80)][q.1]? = some (b, sz') →
      Apart b q.2.2 (G m) 232 := by
    intro q hq _ b sz' hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      unfold Apart
      dsimp only
      omega
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
      unfold Apart
      dsimp only
      omega
  have hpush : ∀ (S : SState) (st1 : MachineState), Match E S st1.data → pushW S = true →
      HeapP D m st1.data.dmem ps (i + 1) (fun _ => False) ∧ Frame m st1.data := by
    intro S st1 hm1 hpw
    simp only [pushW, Bool.and_eq_true, beq_iff_eq] at hpw
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨l16, l72⟩, l64⟩, l56⟩, l48⟩, l40⟩, l32⟩, l24⟩, l16'⟩, l8⟩, l0⟩, hww⟩, hrg⟩ :=
      hpw
    have hk := hm1.kept hwf
    have hf : SameOutside st.data.dmem st1.data.dmem (fun q => InRange (outOf m + BitVec.ofNat 64 16) 8 q ∨
        InRange (slot st.data.dmem (outOf m) (lenM m + i)) 80 q ∨ InRange (X D m) (xlo D) q) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨r, hr, b, sz', hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
          refine .inl ((inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega)).mpr ?_)
          rw [toNat_add_ofNat _ _ (by omega)]
          dsimp only at h1 h2
          omega
        · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
          refine .inr (.inl ((inRange_iff (by omega)).mpr ?_))
          dsimp only at h1 h2
          omega
    have hR : ∀ o, o + 8 ≤ 80 → word st1.data.dmem (slot st.data.dmem (outOf m) (lenM m + i) +
        BitVec.ofNat 64 o) = (loadSym S.mem 2 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 2) (sz := 80) (by rw [hrg]; rfl) rfl ho
    have hl16 : word st1.data.dmem (outOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenM m + i + 1) := by
      rw [hm1.word hwf (r := 1) (sz := 24) (o := 16) (by rw [hrg]; rfl) rfl (by decide), l16]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hrbx, addN]
    have hw : ∀ j, j < 10 → word st1.data.dmem (ptrAt st.data.dmem (outOf m) +
        BitVec.ofNat 64 (8 * (10 * (lenM m + i) + j))) = (loadSym S.mem 2 (8 * j) 8).eval E := fun j hj => by
      rw [show 8 * (10 * (lenM m + i) + j) = 80 * (lenM m + i) + 8 * j by omega, add_ofNat_add]
      exact hR (8 * j) (by omega)
    have hel : elem st1.data.dmem (ptrAt st.data.dmem (outOf m)) 10 (lenM m + i) = blockW m i (ps i) := by
      refine elem_of rfl fun j hj => (hw j hj).trans ?_
      match j, hj with
      | 0, _ => show (loadSym S.mem 2 0 8).eval E = _; rw [l0]; rfl
      | 1, _ =>
        show (loadSym S.mem 2 8 8).eval E = _
        rw [l8]
        exact (hL 32 (by decide)).trans (hws (32, reg m .rsi) (by simp [ws]))
      | 2, _ =>
        show (loadSym S.mem 2 16 8).eval E = _
        rw [l16']
        exact (hL 128 (by decide)).trans (hfw (128, hcap m i) (by simp [storeW, flushW]))
      | 3, _ =>
        show (loadSym S.mem 2 24 8).eval E = _
        rw [l24]
        exact (hL 120 (by decide)).trans (hfw (120, hptr m i) (by simp [storeW, flushW]))
      | 4, _ =>
        show (loadSym S.mem 2 32 8).eval E = _
        rw [l32]
        exact hS.r12
      | 5, _ =>
        show (loadSym S.mem 2 40 8).eval E = _
        rw [l40]
        exact (hL 144 (by decide)).trans (hfw (144, hlenW m i) (by simp [storeW, flushW]))
      | 6, _ =>
        show (loadSym S.mem 2 48 8).eval E = _
        rw [l48]
        exact (hL 152 (by decide)).trans (hfw (152, ps i) (by simp [storeW, flushW]))
      | 7, _ =>
        show (loadSym S.mem 2 56 8).eval E = _
        rw [l56]
        exact (hL 160 (by decide)).trans (hfw (160, hlenW m i) (by simp [storeW, flushW]))
      | 8, _ =>
        show (loadSym S.mem 2 64 8).eval E = _
        rw [l64]
        exact (hL 104 (by decide)).trans (hws (104, reg m .rdx) (by simp [ws]))
      | 9, _ =>
        show (loadSym S.mem 2 72 8).eval E = _
        rw [l72]
        exact (hL 112 (by decide)).trans (hws (112, reg m .rcx) (by simp [ws]))
      | j + 10, h => exact absurd h (by omega)
    exact ⟨HeapP.push hpre hS.heap hS.room hS.e0 hS.blk hS.done hf hk hl16 hel,
      frame_of hS.fr (CallFrame.walk (frame_cf hS.fr) hm1 hwf hww (r := 0) rfl (by simp [wordsAvoid, ws]) hap)⟩
  have h136 : E.load 0 136 8 = fptr m + BitVec.ofNat 64 (24 * (i + 1)) :=
    (hL 136 (by decide)).trans (hfw (136, hd m (i + 1)) (by simp [storeW, flushW]))
  have h24 : E.load 0 24 8 = fptr m + BitVec.ofNat 64 (24 * fn m) :=
    (hL 24 (by decide)).trans (hws (24, fend m) (by simp [ws]))
  have h72 : E.load 0 72 8 = BitVec.ofNat 64 (fcap m) :=
    ((hL 72 (by decide)).trans (hws (72, word m.dmem (flp m)) (by simp [ws]))).trans
      (by unfold fcap; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hcmp := hd_cmp h136 h24 (by omega) (by omega)
  ok_split w85_ok with hpw0 hk0 hax0 hsp0 hpw1 hsp1 hpop1 hpw2 hsp2 hpop2 hdi2
  walk_open hp w85 hwf hS.pc hm [h72] [hfo, hlt, hfl] as st1 hm1 hc1 hpc1
  · have hc : (!(SBool.cmp .eq .W64 (.load 0 136 8) (.load 0 24 8)).eval E) = true := hc1.1
    have hi1 : i + 1 < fn m := by
      refine Nat.lt_of_le_of_ne hlt fun he => ?_
      rw [hcmp.mpr (by rw [he])] at hc
      exact absurd hc (by decide)
    obtain ⟨hh, hfr1⟩ := hpush _ _ hm1 hpw0
    exact .done _ (.inl ⟨hpc1, hi1, (reg_of hm1 hax0).trans ((hL 136 (by decide)).trans
      (hfw (136, hd m (i + 1)) (by simp [storeW, flushW]))), (reg_all hm1 hk0 (by simp)).trans hS.rbp,
      (reg_of hm1 hsp0).trans (eval_ptr rfl 16), hfr1, hh⟩)
  · have hc : (!(SBool.cmp .eq .W64 (.load 0 136 8) (.load 0 24 8)).eval E) = false := hc1.2.1
    have hi1 : i + 1 = fn m := by
      have h' : (SBool.cmp .eq .W64 (.load 0 136 8) (.load 0 24 8)).eval E = true := by
        revert hc
        cases (SBool.cmp .eq .W64 (.load 0 136 8) (.load 0 24 8)).eval E <;> decide
      have := hcmp.mp h'
      omega
    obtain ⟨hh, hfr1⟩ := hpush _ _ hm1 hpw2
    have hh' : HeapP D m st1.data.dmem ps (fn m) (fun _ => False) := by rw [← hi1]; exact hh
    have hcs := exit_saved hm1 (r := 0) rfl hGm hpop2 (popW hS.fr.words) fun q hq hn =>
      absurd (pops_all q hq) hn
    have hrsp : rspOf st1.data = rspOf m := (reg_of hm1 hsp2).trans ((eval_ptr rfl 216).trans (g216 m))
    have hdi : reg st1.data .rdi = fptr m :=
      (reg_of hm1 hdi2).trans ((hL 16 (by decide)).trans (hws (16, fptr m) (by simp [ws])))
    have hret : word st1.data.dmem (rspOf m) = word m.dmem (rspOf m) := by
      have := hfr1.words (216, word m.dmem (rspOf m)) (by simp [ws])
      rwa [g216 m] at this
    have hpc' : st1.pc = Labels.label "free" := hpc1
    rcases st1 with ⟨d1, pc1⟩
    dsimp only at hpc'
    subst hpc'
    exact Eventually.mono (postC_free hfree hpre hh' hfr1.kept hcs hfr1.df hret hfc hrsp hdi) fun _ h => .inr h

end

end X86.Pilot.TableBlocks

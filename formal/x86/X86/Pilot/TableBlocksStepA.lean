module

public import X86.Pilot.TableBlocksStepPts
public meta import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Sym

/-!
# `cpu::layout::table_blocks`: back from `__rust_alloc` to the inner loop

`w42`: the block nonnull, the padding's words in the frame, `GLOBAL_COLUMN_BASES[t]` read into R13.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Pilot.TableBlocksWalks X86.Code.F.Layout_table_blocks_c7ee1e7c

@[expose] public section

variable [AllocModel] [XHostV]

/-- **From `CA` to the inner head**, coordinate 0. -/
theorem stepA {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) {ps : Nat → BitVec 64} {i : Nat}
    {p : BitVec 64} (st : MachineState) (hA : CA D k m ps i p st) :
    Eventually (stepX) (CI D k m ps i p 0) st := by
  obtain ⟨gx, gg, glo, gtop, -, -, gal⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  obtain ⟨hGm, hGn⟩ := frameM hpre hA.fr
  have hGn' := hGn
  unfold NoWrap at hGn'
  have hZ := fresh_old hA.blk.pF
  have tN := hpre.tNw
  have tW := hpre.tW
  unfold NoWrap at tN
  unfold Apart at tW
  have eT : (anonT + BitVec.ofNat 64 (8 * (reg m .rsi).toNat)).toNat = anonT.toNat + 8 * (reg m .rsi).toNat :=
    toNat_add_ofNat _ _ (by omega)
  have tM : Mapped st.data.dmem anonT (8 * ((reg m .rsi).toNat + 1)) :=
    CallFrameOut.kept_of hA.fr hpre.tMap (oldOut hpre hpre.tNw fun hc => (hpre.tB hc).symm)
  have tA := part_ok tM hpre.tNw (Kept.refl _) (b := anonT + BitVec.ofNat 64 (8 * (reg m .rsi).toNat)) (n := 8)
    (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 232), (anonT + BitVec.ofNat 64 (8 * (reg m .rsi).toNat), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hGm, hGn⟩, tA] [hGn', eT, gx, gg, glo, gtop, h216, tW, tN]
  have hL : ∀ o, o + 8 ≤ 232 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hGm ho
  have h32 : E.load 0 32 8 = reg m .rsi := (hL 32 (by decide)).trans (hA.fr.words (32, reg m .rsi) (by simp [ws]))
  have hm : Match E S42 st.data := by
    match_with using [S42] [hA.rsp] [gg, gal, glo]
    refine alias_nat (env := E) (r := 1) (o := 0) rfl ?_
    show (BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.load 0 32 8) (BitVec.ofNat 64 8))
      (Labels.label anonL).toBitVec).toNat = _
    rw [h32]
    simp only [BinOp.apply, low_W64, ext_W64, Nat.add_zero]
    rw [show (Labels.label anonL).toBitVec = anonT from rfl, eT, BitVec.toNat_add, BitVec.toNat_mul,
      BitVec.toNat_ofNat]
    omega
  have hp0 : p.toNat ≠ 0 := fun h => hA.blk.p0 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  have hrax : st.data.regs.get64 .rax = p := hA.rax
  ok_split w42_ok with hk1 hax1 h121 h131 h151 hsp1 hw64 hw56 hw48 hw40 hww1 hrg1
  walk_open hp w42 hwf hA.pc hm [hrax] [hp0] as st1 hm1 hc1 hpc1
  have hk := hm1.kept hwf
  have hfW : SameOutside st.data.dmem st1.data.dmem (InRange (X D m) (xlo D)) :=
    (frR hm1 hwf hww1 (r := 0) rfl (by decide)).mono fun q hq => by
      have h := inLim (lo := 0) (hi := 216) (by decide) hq
      exact inXG hpre (by omega) (by omega)
  have hW : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym w42.S1.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 232) (by rw [hrg1]; rfl) rfl ho
  have hl1 := load_eq (r := 1) (m := st.data) (vars := fun _ => 0) (ret := 0)
    (R := [(G m, 232), (anonT + BitVec.ofNat 64 (8 * (reg m .rsi).toNat), 8)]) rfl tA.1 (off := 0) (by decide)
  rw [add_ofNat_zero, rng_keep hpre hA.heap hZ (o := 8 * (reg m .rsi).toNat) hpre.tMap hpre.tNw hpre.tO hpre.tB hpre.tG
    hpre.tW (by omega)] at hl1
  refine .done _ ⟨hpc1, hA.lt, Nat.pos_of_ne_zero hA.ne, (reg_all hm1 hk1 (by simp)).trans ?_,
    (reg_all hm1 hk1 (by simp)).trans hA.rbp, ?_, (reg_of hm1 h131).trans hl1, (reg_all hm1 hk1 (by simp)).trans hA.r14,
    reg_of hm1 h151, (reg_of hm1 hsp1).trans (eval_ptr rfl 16),
    frame_of hA.fr (CallFrame.walk1 (frame_cf hA.fr) hm1 hwf hww1 (r := 0) rfl (by simp [wordsAvoid, ws]) (by decide)),
    ?_, hA.heap.keepW hpre hfW hk, hA.blk.keepW hpre hfW hk, fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩
  · exact hA.rbx.trans (by rw [cp, Nat.mul_zero, add_ofNat_zero])
  · exact (reg_of hm1 h121).trans ((hL 88 (by decide)).trans (hA.fr.words (88, reg m .r9) (by simp [ws])))
  · refine wordsAt_cons ((hW 40 (by decide)).trans ?_) (wordsAt_cons ((hW 48 (by decide)).trans ?_)
      (wordsAt_cons ((hW 56 (by decide)).trans ?_) (wordsAt_cons ((hW 64 (by decide)).trans ?_)
      (WordsAt.walk1 hA.fw hm1 hwf hww1 (r := 0) rfl (by simp [wordsAvoid, flushW]) (by decide)))))
    · rw [hw40]; exact hrax
    · rw [hw48]; exact hA.r14
    · rw [hw56]; exact hrax
    · rw [hw64]; rfl

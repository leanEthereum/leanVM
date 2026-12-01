module

public import X86.Pilot.TableBlocksStepHA
public import X86.Pilot.TableBlocksStepC
public meta import X86.Code.F.Layout_table_blocks_c7ee1e7c
public meta import X86.Sym
public meta import X86.Pilot.TableBlocksWalks

/-!
# `cpu::layout::table_blocks`: the outer head

`w27`: flush `i`'s header read (its capacity below `2 ^ 63`, so not the `None` niche), then an empty flush to `CM`
(the padding dangling) or `__rust_alloc(8 n, 8)` and back to `CA`.
-/

namespace X86.Pilot.TableBlocks

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.CoordModel X86.Cfg
  X86.Pilot.TableBlocksWalks X86.Code.F.Layout_table_blocks_c7ee1e7c

@[expose] public section

/-- `__rust_alloc`'s label. -/
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

/-- `w27` with the niche's drop loop cut at its head (118), so its only call is `__rust_alloc`'s. -/
def cutsH : List Nat := [27, 53, 77, 85, 118]

sym_walk w27c := run code jumps cutsH 27 S27

theorem w27c_ok : (keeps w27c.S3 [.rbp] && w27c.S3.reg .rax == some (.lit 8) &&
    w27c.S3.reg .rbx == some (.load 1 8 8) && w27c.S3.reg .r12 == some (.load 1 16 8) &&
    w27c.S3.reg .r15 == some (.lit 0) && w27c.S3.reg .rsp == some (.ptr 0 16) &&
    loadSym w27c.S3.mem 0 144 8 == .lit 0 && loadSym w27c.S3.mem 0 64 8 == .lit 0 &&
    loadSym w27c.S3.mem 0 56 8 == .lit 8 && loadSym w27c.S3.mem 0 48 8 == .lit 0 &&
    loadSym w27c.S3.mem 0 120 8 == .load 1 8 8 && loadSym w27c.S3.mem 0 136 8 == .bin .add .W64 (.reg .rax) (.lit 24) &&
    loadSym w27c.S3.mem 0 128 8 == .load 1 0 8 && writesWithin w27c.S3 [(0, 48, 72), (0, 120, 152)] &&
    w27c.S3.regions == [232, 24, 24] &&
    keeps w27c.S4 [.rbp] && w27c.S4.reg .rbx == some (.load 1 8 8) && w27c.S4.reg .r14 == some (.load 1 16 8) &&
    w27c.S4.reg .rdi == some (.bin .mul .W64 (.load 1 16 8) (.lit 8)) && w27c.S4.reg .rsi == some (.lit 8) &&
    w27c.S4.reg .rsp == some (.ptr 0 8) && loadSym w27c.S4.mem 0 8 8 == .retAddr &&
    loadSym w27c.S4.mem 0 120 8 == .load 1 8 8 && loadSym w27c.S4.mem 0 136 8 == .bin .add .W64 (.reg .rax) (.lit 24) &&
    loadSym w27c.S4.mem 0 128 8 == .load 1 0 8 && writesWithin w27c.S4 [(0, 8, 16), (0, 120, 144)] &&
    w27c.S4.regions == [232, 24, 24]) = true := by
  decide +kernel

variable [AllocModel] [XHostV]

omit [AllocModel] in
/-- The niche test (`cap == -1`) fails on a capacity below `2 ^ 63`. -/
theorem niche_false {E : Env} {c : BitVec 64} (h : E.load 1 0 8 = c) (hb : c.toNat < 2 ^ 63) :
    (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)).eval E = false := by
  show CmpOp.apply .eq .W64 (E.load 1 0 8) (BitVec.ofNat 64 18446744073709551615) = false
  rw [h, eqN]
  simp only [decide_eq_false_iff_not, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

omit [AllocModel] [XHostV] in
theorem hd_succ (m : MachineData) (i : Nat) :
    BinOp.apply .add .W64 (hd m i) (BitVec.ofNat 64 24) = hd m (i + 1) := by
  unfold hd
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

/-- **The outer head**: an empty flush to `CM`, or `__rust_alloc` to `CA`. -/
theorem stepH {D k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (hpre : Pre D m)
    {ps : Nat → BitVec 64} {i : Nat} (st : MachineState) (hH : HeadC D k m ps i st) :
    Eventually (stepX) (fun st' => CM D k m (fun k' => if k' = i then 8 else ps k') i st' ∨
      ∃ p, CA D k m ps i p st') st := by
  obtain ⟨gx, gg, glo, gtop, -, -, gal⟩ := hpre.geo
  have h216 : 216 ≤ xlo D := by unfold xlo; omega
  obtain ⟨hGm, hGn⟩ := frameM hpre hH.fr
  have hGn' := hGn
  unfold NoWrap at hGn'
  have hlt := hH.lt
  have hfl := hpre.fle
  have hfc : fcap m ≠ 0 := by omega
  obtain ⟨-, -, fM, fN, fG, fW, fO, -, fB⟩ := hpre.fOwn hfc
  have fN' := fN
  have fW' := fW
  have fO' := fO
  have oN := hpre.oNw
  have oW := hpre.oW
  unfold NoWrap at fN' oN
  unfold Apart at fW' fO' oW
  have eH : (hd m i).toNat = (fptr m).toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have hdM := part_ok (CallFrameOut.kept_of hH.fr fM (oldOut hpre fN fun hc => (fB hc).symm)) fN (Kept.refl _)
    (b := hd m i) (n := 24) (by omega) (by omega)
  have oM : Mapped st.data.dmem (outOf m) 24 :=
    CallFrameOut.kept_of hH.fr hpre.oMap (oldOut hpre hpre.oNw fun hc => (hpre.vec.own hc).2.2.2.2.2)
  have hZ : ∀ q, (fun _ => False) q → (m.dmem.get? q).isSome → InRange (ptrM m) (blkM m) q :=
    fun _ h _ => h.elim
  let E := Env.ofMachine st.data [(G m, 232), (hd m i, 24), (outOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 42)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hGm, hGn⟩, hdM, ⟨oM, hpre.oNw⟩] [hGn', eH, gx, gg, glo, gtop, h216, fN', fW', fO', oN, oW, hlt, hfl]
  have hL : ∀ o, o + 8 ≤ 232 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hGm ho
  have hF : ∀ o, o + 8 ≤ 24 → E.load 1 o 8 = word m.dmem (hd m i + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl hdM.1 ho]
    unfold hd
    rw [← add_ofNat_add]
    exact rng_keep hpre hH.heap hZ fM fN fO fB fG fW (by omega)
  have hl0 : E.load 1 0 8 = hcap m i := by rw [hF 0 (by decide), add_ofNat_zero]; rfl
  have hl8 : E.load 1 8 8 = hptr m i := hF 8 (by decide)
  have hl16 : E.load 1 16 8 = BitVec.ofNat 64 (hlen m i) :=
    (hF 16 (by decide)).trans (by unfold hlen hlenW; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hl16' : E.load 1 16 8 = hlenW m i := hF 16 (by decide)
  have hcap := hpre.capOk i hlt
  have hn := hpre.lenOk i hlt
  have hrax : st.data.regs.get64 .rax = hd m i := hH.rax
  have hm : Match E S27 st.data := by
    match_with using [S27] [hH.rsp] [gg, gal, glo]
    all_goals first
      | (refine alias_nat (env := E) (r := 1) (o := 0) rfl ?_
         show (st.data.regs.get64 .rax).toNat = _
         rw [hrax, Nat.add_zero, Nat.mod_eq_of_lt (BitVec.isLt _)])
      | (refine alias_nat (env := E) (r := 2) (o := 0) rfl ?_
         show (E.load 0 96 8).toNat = _
         rw [(hL 96 (by decide)).trans (hH.fr.words (96, outOf m) (by simp [ws])), Nat.add_zero,
           Nat.mod_eq_of_lt (BitVec.isLt _)])
  ok_split w27c_ok with hk3 hax3 hbx3 h123 h153 hsp3 h1443 h643 h563 h483 h1203 h1363 h1283 hww3 hrg3 hk4 hbx4 h144
    hdi4 hsi4 hsp4 hra4 h1204 h1364 h1284 hww4 hrg4
  refine walk_then hp w27c hwf ?_ hH.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  refine ⟨fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_, fun st1 hl => ?_⟩
  · have h : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)).eval E = true := hl.2.1.2.2.1
    rw [niche_false hl0 hcap] at h
    exact absurd h (by decide)
  · have h : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)).eval E = true := hl.2.1.2.2.1
    rw [niche_false hl0 hcap] at h
    exact absurd h (by decide)
  · have h : (SBool.cmp .eq .W64 (.load 1 0 8) (.lit 18446744073709551615)).eval E = true := hl.2.1.2.1
    rw [niche_false hl0 hcap] at h
    exact absurd h (by decide)
  all_goals obtain ⟨hm1, hc1, hpc1⟩ := hl
  all_goals dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · -- an empty flush
    have hz : hlen m i = 0 := by leaf_only hc1 [hl0, hl16] [hcap, hn]
    have hk := hm1.kept hwf
    have hfW : SameOutside st.data.dmem st1.data.dmem (InRange (X D m) (xlo D)) :=
      (frR hm1 hwf hww3 (r := 0) rfl (by decide)).mono fun q hq => by
        have h := inLim (lo := 0) (hi := 216) (by decide) hq
        exact inXG hpre (by omega) (by omega)
    have hW : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w27c.S3.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 232) (by rw [hrg3]; rfl) rfl ho
    have hz' : hlenW m i = 0 := by
      apply BitVec.eq_of_toNat_eq
      exact hz
    have hpi : (if i = i then (8 : BitVec 64) else ps i) = 8 := by simp
    have he : ∀ k' < i, (fun k' => if k' = i then (8 : BitVec 64) else ps k') k' = ps k' := fun k' hk' => by
      simp [Nat.ne_of_lt hk']
    refine .done _ (.inl ⟨hpc1, hlt, by rw [hpi]; exact (reg_of hm1 hax3), (reg_of hm1 h123).trans hl16',
      (reg_of hm1 h153).trans hz'.symm, (reg_all hm1 hk3 (by simp)).trans hH.rbp,
      (reg_of hm1 hsp3).trans (eval_ptr rfl 16),
      frame_of hH.fr (CallFrame.walk1 (frame_cf hH.fr) hm1 hwf hww3 (r := 0) rfl (by simp [wordsAvoid, ws])
        (by decide)), ?_, by rw [hpi]; exact ((hH.heap.keepW hpre hfW hk).ps_congr he).monoZ fun _ h => h.elim,
      fun _ => hpi, fun h0 => absurd hz h0, fun j hj => absurd hj (by omega)⟩)
    refine wordsAt_cons ((hW 144 (by decide)).trans ?_) (wordsAt_cons ((hW 120 (by decide)).trans ?_)
      (wordsAt_cons ((hW 128 (by decide)).trans ?_) (wordsAt_cons ((hW 136 (by decide)).trans ?_)
      (wordsAt_nil _ _))))
    · rw [h1443, hz']; rfl
    · rw [h1203]; exact hl8
    · rw [h1283]; exact hl0
    · rw [h1363]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 24) = _
      rw [hrax, hd_succ]
  · -- `__rust_alloc(8 n, 8)`
    have hz : hlen m i ≠ 0 := by leaf_only hc1 [hl0, hl16] [hcap, hn]
    have hk := hm1.kept hwf
    have hfW : SameOutside st.data.dmem st1.data.dmem (InRange (X D m) (xlo D)) :=
      (frR hm1 hwf hww4 (r := 0) rfl (by decide)).mono fun q hq => by
        have h := inLim (lo := 0) (hi := 216) (by decide) hq
        exact inXG hpre (by omega) (by omega)
    have hW : ∀ o, o + 8 ≤ 232 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym w27c.S4.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 232) (by rw [hrg4]; rfl) rfl ho
    have hfr1 : Frame m st1.data :=
      frame_of hH.fr (CallFrame.walk1 (frame_cf hH.fr) hm1 hwf hww4 (r := 0) rfl (by simp [wordsAvoid, ws])
        (by decide))
    have hfw1 : WordsAt st1.data.dmem (G m) (flushW m i) := by
      refine wordsAt_cons ((hW 120 (by decide)).trans ?_) (wordsAt_cons ((hW 128 (by decide)).trans ?_)
        (wordsAt_cons ((hW 136 (by decide)).trans ?_) (wordsAt_nil _ _)))
      · rw [h1204]; exact hl8
      · rw [h1284]; exact hl0
      · rw [h1364]
        show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 24) = _
        rw [hrax, hd_succ]
    have hh1 := hH.heap.keepW hpre hfW hk
    have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (reg_of hm1 hsp4).trans (eval_ptr rfl 8)
    have hsi : (reg st1.data .rsi).toNat = 8 := by rw [reg, reg_of hm1 hsi4]; rfl
    have hdi : (reg st1.data .rdi).toNat = 8 * hlen m i := by
      rw [reg, reg_of hm1 hdi4]
      show (BinOp.apply .mul .W64 (E.load 1 16 8) (BitVec.ofNat 64 8)).toNat = _
      rw [hl16, mulN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
    obtain ⟨hs, hWn⟩ := allocW hpre hrsp1
    have hn8 : 0 < 8 * hlen m i := by omega
    let Xa : BitVec 64 → Prop := fun q => st1.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (RustAlloc.W st1.data) (stack + 32) q
    have hWin : ∀ q, InRange (RustAlloc.W st1.data) (stack + 32) q → InRange (X D m) (xlo D) q := fun q h =>
      inRange_part (by have := hpre.wNw; unfold NoWrap at this ⊢; omega) (by unfold NoWrap; omega)
        (by rw [hWn, gx]; unfold xlo; omega) (by rw [hWn, gx]; unfold xlo at glo ⊢; omega) h
    have hXw : ∀ o j, 16 ≤ o → o + j < 232 → ¬Xa (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
      intro o j ho hoj hx
      have ea : (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (G m).toNat + (o + j) := by
        rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
      rcases hx with hx | hx | hx
      · have := (frameM hpre hfr1).1 (o + j) hoj
        rw [add_ofNat_add, hx] at this
        exact absurd this (by decide)
      · have g2 := hpre.wG
        unfold Apart at g2
        rw [inRange_iff base_nw, ea] at hx
        omega
      · rw [inRange_iff (by omega), ea, hWn] at hx
        unfold xlo at glo
        omega
    refine CallFrame.step (frame_cf hfr1) hpc1 hra (allocPre hpre hfr1 hrsp1 hsi) (X := Xa)
      (fun d' hq => ?_) (fun q hq b hb => hXw q.1 b (ws_off q hq).1 (by have := ws_off q hq; omega))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ (.inr ⟨reg st2.data .rax, ?_⟩)
    · obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
      obtain ⟨hF', -, -, hfr⟩ := hok h0
      refine ⟨hfr.mono fun q hq => ?_, hsv⟩
      rcases hq with hq | hq | hq
      · obtain ⟨hl, he⟩ := off_of_in hq
        rw [← he]
        exact .inl (hF'.2.1 _ hl)
      · exact .inr (.inl hq)
      · exact .inr (.inr hq)
    obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hq
    obtain ⟨hF', -, hadd, hfr⟩ := hok h0
    unfold RustAlloc.sizeOf at hF' hadd hfr
    rw [hdi] at hF' hadd hfr
    have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
    have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r14], st2.data.regs.get64 r = st1.data.regs.get64 r :=
      fun r hrm => hcs2 r (by simp at hrm; rcases hrm with rfl | rfl | rfl <;> rfl)
    have hfrX : SameOutside st1.data.dmem st2.data.dmem (fun q => InRange (reg st2.data .rax) (8 * hlen m i) q ∨
        InRange base size q ∨ InRange (X D m) (xlo D) q) :=
      hfr.mono fun q hq => hq.elim .inl fun hq => hq.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (hWin q h))
    have hh2 := (hh1.alloc hpre hF' hn8 hadd hfrX hk2).monoZ fun q hq => hq.elim (fun h => h.elim) id
    obtain ⟨hc2, hp2, -⟩ := hdr_alloc hpre hh1 hF' hfrX
    have hsame : ∀ q, (m.dmem.get? q).isSome → ¬InRange (ptrM m) (blkM m) q → (st1.data.dmem.get? q).isSome :=
      fun q a b => hh1.ko q b a
    have wM : Mapped st1.data.dmem (X D m) (xlo D + 16) :=
      CallFrameOut.kept_of hfr1 hpre.wMap (oldOut hpre hpre.wNw fun hc => hpre.bW hc)
    refine ⟨hpc2, hlt, hz, rfl, (hr .rbx (by simp)).trans ((reg_of hm1 hbx4).trans hl8),
      (hr .r14 (by simp)).trans ((reg_of hm1 h144).trans hl16'),
      (hr .rbp (by simp)).trans ((reg_all hm1 hk4 (by simp)).trans hH.rbp), rsp_back (o := 8) hrsp1 hsp2,
      frame_of hfr1 hcf2, hfw1.keep (X := Xa) ?_ fun q hq b hb => ?_, hh2, ⟨h0, ⟨hF'.1, fun b hb hb' => ?_, hF'.2.2.1,
        hF'.2.2.2⟩, hadd.1, fun k' hk' hz' => ?_, fun hc => ?_, fresh_apart' hF' hn8 wM (by omega)⟩⟩
    · exact hfr.mono fun q hq => by
        rcases hq with hq | hq | hq
        · obtain ⟨hl, he⟩ := off_of_in hq
          rw [← he]
          exact .inl (hF'.2.1 _ hl)
        · exact .inr (.inl hq)
        · exact .inr (.inr hq)
    · have ho : 120 ≤ q.1 ∧ q.1 ≤ 136 := by
        simp only [flushW, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> simp
      exact hXw q.1 b (by omega) (by omega)
    · rcases hm' : m.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 b) with _ | x
      · rfl
      · have := hsame _ (by rw [hm']; rfl) hb'
        rw [hF'.2.1 b hb] at this
        exact absurd this (by decide)
    · obtain ⟨-, hFk, -, -⟩ := (hh1.pads.1 k' hk').2 hz'
      exact fresh_apart' hF' hn8 hFk.2.2.1 (by omega)
    · rw [hc2] at hc
      rw [hc2, hp2]
      exact fresh_apart' hF' hn8 (hh1.vec.own hc).2.2.1 (by omega)

end

end X86.Pilot.TableBlocks

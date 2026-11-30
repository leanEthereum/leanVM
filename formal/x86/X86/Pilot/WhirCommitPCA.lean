module

public import X86.Pilot.WhirCommitPCC
public import X86.Pilot.F64Inv
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: `s[i]`'s inverse

`pcInv`: from the outer head (`T120 i`), `v120` reads `s[i]` and calls `F64::inv` (its red zone below `G - 8`, in
the window), to `B125 i` (the inverse in RAX). `belowKeep`: a change below `G` keeps the outer loop's data.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPCWalks

@[expose] public section

/-- `F64::inv`'s label. -/
def invL : Label := "_RNvMNtNtCskB3gjX9qNab_17stable_primitives5field6gf2_64NtB2_3F643inv"

section
variable [XHost] [AllocModel]

/-- **Back from `F64::inv`** in step `i`. -/
structure B125 (SX k : Nat) (m : MachineData) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 125)
  fx : Fx SX m st.data
  nf : NFix m st.data.dmem
  lt : i < (argsOf m).ld
  rsp : rspOf st.data = G m
  rp : fw m st.data.dmem 40 = fw m st.data.dmem 24
  rn : fw m st.data.dmem 104 = BitVec.ofNat 64 (nRows (argsOf m).ld)
  s : ∀ j < 63, fw m st.data.dmem (336 + 8 * j) = sSt (argsOf m).ld i j
  rows : ∀ i' < i, RowsAt (argsOf m).ld st.data.dmem (fw m st.data.dmem 24) i'
  rax : st.data.regs.get64 .rax = F64Inv.invM (sSt (argsOf m).ld i i)
  rbx : st.data.regs.get64 .rbx = sSt (argsOf m).ld i i
  r13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 (i + 1)
  r12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 (344 + 8 * i)
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).ld - BitVec.ofNat 64 (2 + i)
  r14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 ((argsOf m).ld - 1 - i)
  r15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (rowAt (argsOf m).ld i)

/-- **A change below `G`** keeps `NFix`, the rows written, the frame words and the registry. -/
theorem belowKeep {SX : Nat} {m : MachineData} (hpre : Pre SX m) (h16 : 16 ≤ SX) {d d' : DataMem}
    (hn : NFix m d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hk : Kept d d')
    (hX : ∀ q, X q → (W SX m).toNat ≤ q.toNat ∧ q.toNat < (B0 m).toNat + 16) :
    NFix m d' ∧ (∀ i, i < (argsOf m).ld → RowsAt (argsOf m).ld d (fw m d 24) i →
      RowsAt (argsOf m).ld d' (fw m d' 24) i) ∧ (∀ o, o + 8 ≤ 1152 → fw m d' o = fw m d o) ∧
      ∀ q, live d' q = live d q := by
  have g := geo hpre h16
  obtain ⟨-, hBn⟩ := frame_ok hpre h16 (Kept.refl m.dmem)
  have hlv : ∀ q, live d' q = live d q := MallocKit.live_eq hf fun i hi hx => by
    have e : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega_only [g.b0, hi])
    have := hX _ hx
    rw [e] at this
    omega_only [this, hi, g.w0, g.wG, g.hB, g.hW, g.sp, h16]
  have blkX : ∀ (p : BitVec 64) (n : Nat), Blk m.dmem d p n → 0 < n → ∀ i < n, ¬X (p + BitVec.ofNat 64 i) :=
    fun p n hb hn0 i hi hx => by
      have ho := blk_out hpre hb hn0
      have hnw := hb.nw
      unfold NoWrap at hnw
      have := hX _ hx
      rw [toNat_add_ofNat _ _ (by omega)] at this
      omega_only [this, ho, hi, g.hB, g.hW, g.sp, h16]
  have hw : ∀ o, o + 8 ≤ 1152 → ∀ j < 8, ¬X (G m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho j hj hx => by
    have := hX _ hx
    rw [frame_word_nat hBn ho hj] at this
    omega
  have hfw : ∀ o, o + 8 ≤ 1152 → fw m d' o = fw m d o := fun o ho => fw_keep hf (hw o ho)
  refine ⟨hn.keep hf hk hlv (fun o ho => hw o (by unfold nfO at ho; omega))
    (fun i hi => blkX _ _ hn.lb (by have := Nat.two_pow_pos (argsOf m).ld; omega) i hi), fun i hi hr => ?_, hfw, hlv⟩
  rw [hfw 24 (by omega)]
  refine hr.keep hf (fun o ho j hj hx => ?_) hi
  have h0 : nRows (argsOf m).ld ≠ 0 := by omega
  obtain ⟨hR, hle, -⟩ := hn.rows h0
  exact blkX _ _ hR (by omega) (o + j) (by omega) (by simpa only [add_ofNat_add] using hx)

/-- `F64::inv`'s table kept. -/
theorem iv_keep {SX : Nat} {m d : MachineData} (hpre : Pre SX m) (hfx : Fx SX m d) :
    BytesAt d.dmem F64Inv.T F64Inv.stepBytes := by
  have hl := F64Inv.stepBytes_length
  refine HashManyCall.BytesAt.keep hpre.ivAt hfx.fr fun i hi hx => ?_
  rw [hl] at hi
  rcases hx with hx | hx | hx
  · exact hpre.ivW.symm.notIn0 hpre.wNw hpre.ivNw (by omega) hi hx
  · exact hpre.ivG.symm.notIn0 base_nw hpre.ivNw (Nat.le_refl _) hi hx
  · have := hpre.ivAt i (by rw [hl]; exact hi)
    rw [hx] at this
    cases this

/-- **`s[i]`'s inverse**: `v120` and `F64::inv`. -/
theorem pcInv {SX k : Nat} (hp : Placed code k) (hinv : Spec (Labels.label invL) F64Inv.Pre F64Inv.Post)
    (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {i : Nat} {st : MachineState} (hT : T120 SX k m i st) :
    Eventually stepX (B125 SX k m i) st := by
  have g := geo hpre (by omega)
  have hk := hT.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hT.rsp.trans (G_B0 m)
  have hld := (ld_le hpre).1
  have hlt := hT.lt
  have hr13n : (st.data.regs.get64 .r13).toNat = i := by
    rw [hT.r13, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by show i < 2 ^ 64; omega)
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 125)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm0 : Match E ((init [1168] [(.rsp, .ptr 0 16)]).withAlign 0 4) st.data := by match_with [hrsp] [hz0]
  have hm : Match E S120 st.data := hm0.withBound (show (st.data.regs.get64 .r13).toNat < 64 by omega)
  have hsI : sI.eval E = sSt (argsOf m).ld i i := by
    have h8 : (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 8)).toNat = 8 * i := by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      rw [hr13n]
      omega
    show E.load 0 (352 + (BinOp.apply .mul .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 8)).toNat) 8 = _
    rw [h8, load_eq rfl hBm (by omega), show 352 + 8 * i = 336 + 8 * i + 16 by omega, ← fwB]
    exact hT.s i (by omega)
  ok_split v120_ok with kp rbx1 rdi1 rsp1 r131 ret1 ww1 rg1
  wc_open hp v120 hwf hT.pc hm [] as st1 hm1 hc1 hpc1
  obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hT.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
  obtain ⟨hn1, hrw1, -⟩ := frameKeep hpre (by omega) hT.nf hf1 (hm1.kept hwf) rfl
  have kw1 : ∀ o, 8 ≤ o → o + 8 ≤ 1152 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o h1 ho =>
    fw_lim hBn hf1 ho (by simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true,
      decide_eq_true_eq]; omega)
  have hs1 : rspOf st1.data = B0 m + BitVec.ofNat 64 8 := (reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8)
  have hrs : (rspOf st1.data).toNat = (B0 m).toNat + 8 := by rw [hs1]; exact frame_nat hBn (by decide)
  have eF : F64Inv.Fk st1.data = B0 m - BitVec.ofNat 64 64 := by
    unfold F64Inv.Fk; rw [hs1]; bv_omega
  have hfn : (B0 m - BitVec.ofNat 64 64).toNat = (B0 m).toNat - 64 := toNat_below (by omega_only [g.hB, g.sp, hSX])
  obtain ⟨fM, fN⟩ := part_ok hpre.wMap hpre.wNw hfx1.cf.kept (b := B0 m - BitVec.ofNat 64 64) (n := 80)
    (by omega_only [hfn, g.hB, g.hW, g.sp, hSX]) (by omega_only [hfn, g.hB, g.hW, g.sp, hSX])
  have ivW := hpre.ivW
  have ivN := hpre.ivNw
  unfold Apart at ivW
  unfold NoWrap at ivN
  have hP : F64Inv.Pre st1.data := by
    refine ⟨by rw [eF]; exact fM, by rw [eF]; exact fN, iv_keep hpre hfx1, hpre.ivNw, ?_⟩
    rw [eF]; unfold Apart; omega_only [ivW, ivN, hfn, g.hB, g.hW, g.sp, hSX]
  have hX : ∀ q, InRange (B0 m - BitVec.ofNat 64 64) 72 q → CalleeW SX m q := fun q h => by
    unfold CalleeW
    rw [inRange_iff (by omega_only [hfn, g.hB, g.sp, hSX, g.w0, g.hW]), hfn] at h
    omega_only [h, g.hB, g.hW, g.sp, hSX]
  refine CallFrame.step hfx1.cf hpc1 hinv hP (X := InRange (B0 m - BitVec.ofNat 64 64) 72)
    (fun d' hq => ⟨hq.2.1.mono fun q h => by rw [eF] at h; exact h, hq.2.2⟩) (ws_notX hBn hX)
    fun st' hpc' hsp' hq hcf' hcs => .done _ ?_
  obtain ⟨hax, hf0, hsv⟩ := hq
  have hf' : SameOutside st1.data.dmem st'.data.dmem (InRange (B0 m - BitVec.ofNat 64 64) 72) :=
    hf0.mono fun q h => by rw [eF] at h; exact h
  have hfx' := hfx1.callW hpre (by omega) hcf' hf' hX
  obtain ⟨hn2, hrw2, kw2, -⟩ := belowKeep hpre (by omega) hn1 hf' hsv.2.1 fun q h => by
    have := hX q h
    unfold CalleeW at this
    rw [inRange_iff (by omega_only [hfn, g.hB, g.sp, hSX, g.w0, g.hW]), hfn] at h
    exact ⟨this.1, by omega_only [h, g.hB, g.sp, hSX]⟩
  have kw : ∀ o, 8 ≤ o → o + 8 ≤ 1152 → fw m st'.data.dmem o = fw m st.data.dmem o := fun o h1 ho =>
    (kw2 o ho).trans (kw1 o h1 ho)
  have hkp : ∀ r, r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] →
      calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r := fun r hr hc =>
    (hcs r hc).trans (reg_all hm1 kp hr)
  refine ⟨hpc', hfx', hn2, hlt, ?_, ?_, ?_, fun j hj => ?_, fun i' hi' => hrw2 i' (by omega) (hrw1 i' (by omega)
    (hT.rows i' hi')), ?_, ?_, ?_, (hkp .r12 (by simp) rfl).trans hT.r12, (hkp .rbp (by simp) rfl).trans hT.rbp,
    (hkp .r14 (by simp) rfl).trans hT.r14, (hkp .r15 (by simp) rfl).trans hT.r15⟩
  · rw [hsp', hs1, G_B0, BitVec.add_assoc]; rfl
  · rw [kw 40 (by omega) (by omega), kw 24 (by omega) (by omega)]; exact hT.rp
  · rw [kw 104 (by omega) (by omega)]; exact hT.rn
  · rw [kw _ (by omega) (by omega)]; exact hT.s j hj
  · rw [hax]; unfold F64Inv.xOf; rw [reg_of hm1 rdi1, hsI]
  · rw [hcs .rbx rfl, reg_of hm1 rbx1, hsI]
  · rw [hcs .r13 rfl, reg_of hm1 r131]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show st.data.regs.get64 .r13 + _ = _
    rw [hT.r13, ← BitVec.ofNat_add]

end

end

end X86.Pilot.WhirCommit

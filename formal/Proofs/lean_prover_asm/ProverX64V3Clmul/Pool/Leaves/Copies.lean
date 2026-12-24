module

public import ProverX64V3Clmul.Pool.Leaves.CopyP

/-!
# `build_leaves`' trampoline: a copy's parts, in memory

Copy `l` of block `j` writes the `cN` bytes of its stage (frame offset `cSo l`) to `cDst`, in level
`l`'s buffer of the block's side, in parts: a head, 64-byte blocks, a tail.

- `Ok.copyFit`: the chunk's slots fit in level `l` of its side (`TasksFit`);
- `Ok.dstOut`, `Ok.dstApart`: the destination's bytes are output bytes, 8-aligned, apart from the
  stage and from the return slot of a call from the frame's base;
- `CopyW`: the bytes a part's run may write besides the destination (the frame's words below the
  stages, the outer stack);
- `Ok.pcbStep`: `n` more bytes copied keeps `PCb`;
- `Ok.pcbDone`: the whole part copied, the levels with it written (`lvAt_of_copy`).
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Sym.Lin ProverAsm.Runtime
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0
open ProverAsm.Model.Bus.Leaves (Levels Stages LeafBlock)
open ProverAsm.Witness.X64.Tramp (Copied toNat_add_ofNat_of eq_add_of_inRange)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The bytes a copy's part may write besides its destination**: the frame's words below the
stages and the outer stack (a callee's). -/
def CopyW (x : Ctx) (p : BitVec 64) : Prop :=
  InRange x.fb 192 p ∨ InRange x.lo (x.fb - x.lo).toNat p

end

public section

/-- Two ranges of `n` bytes, not wrapping and sharing no byte, are apart. -/
theorem apart_same {a b : BitVec 64} {n : Nat} (ha : NoWrap a n) (hb : NoWrap b n)
    (h : ∀ i < n, ∀ j < n, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j) : Apart a n b n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold Apart; omega
  · exact ProverAsm.Runtime.LibcWitness.apart_of_disjoint ha hb hn fun i hi j hj ↦
      h i (by rw [Nat.max_eq_left hn] at hi; exact hi) j hj

theorem div_add_div_le (a b c q : Nat) (h : a + b ≤ c) : a / q + b / q ≤ c / q :=
  Nat.div_add_div_le_add_div.trans (Nat.div_le_div_right h)

section
variable [Host] {x : Ctx}

/-- **The chunk's slots fit in level `l` of the block's side.** -/
theorem Ok.copyFit (hx : Ok x) {g : Nat → BitVec 64} {ci j : Nat} (hC : BlockCtx x g ci j) {l : Nat} :
    cPos x.y (tk g) ci j l + lenOf x.y (tk g) / 4 ^ l ≤ x.y.levelLen l (blkOf x.y (tk g) j).side := by
  obtain ⟨-, ⟨ht1, ht2, -, -⟩, ⟨-, -, -, -, -, -, -, -, -, hci⟩, -, -, ⟨hj, -, -, -⟩⟩ := hC
  have htl : tk g < x.y.tasks.length := by have := hx.stopLe; unfold tk; omega
  have hfit := hx.inv.2.2.2.2.2.2.2.1 (tk g) htl (blkOf x.y (tk g) j) (by
      have hmem : blkOf x.y (tk g) j ∈ grpOf x.y (tk g) := by rw [blkOf_eq hj]; exact List.getElem_mem hj
      have e : grpOf x.y (tk g) = x.y.groups.getD x.y.tasks[tk g].1 [] := by rw [← task_eq htl]; rfl
      rw [e] at hmem
      exact hmem)
    (z0Of x.y (tk g) ci) (by
      rw [List.mem_range']
      refine ⟨ci, ?_, ?_⟩
      · have := hci; rwa [nchOf, task_eq htl] at this
      · rw [z0Of, task_eq htl])
  rw [← task_eq htl] at hfit
  unfold cPos posB LeavesJob.levelLen
  exact div_add_div_le _ _ _ _ (by rw [lenOf]; omega)

/-- The block's side's level `l` buffer: not wrapping, 8-aligned. -/
theorem Ok.base_fit (hx : Ok x) {l s : Nat} (hl : l < 3) (hs : s < 3) :
    NoWrap (x.y.bases l s) (24 * x.y.levelLen l s) ∧ (x.y.bases l s).toNat % 8 = 0 :=
  ⟨(hx.inv.2.2.2.2.2.2.2.2.2 l hl s hs).2.1, (hx.inv.2.2.2.2.2.2.2.2.2 l hl s hs).2.2.1⟩

omit [Host] in
theorem cN_eq {y : LeavesJob} {t l : Nat} : cN y t l = 24 * (lenOf y t / 4 ^ l) := rfl

/-- **Copy `l`'s destination**: 8-aligned, not wrapping, its bytes output bytes. -/
theorem Ok.dstOut (hx : Ok x) {g : Nat → BitVec 64} {ci j : Nat} (hC : BlockCtx x g ci j)
    (hs : (blkOf x.y (tk g) j).side < 3) {l : Nat} (hl : l < 3) :
    (cDst x.y (tk g) ci j l).toNat % 8 = 0 ∧ NoWrap (cDst x.y (tk g) ci j l) (cN x.y (tk g) l) ∧
      ∀ i < cN x.y (tk g) l, x.y.Out (cDst x.y (tk g) ci j l + BitVec.ofNat 64 i) := by
  have hfit := hx.copyFit hC (l := l)
  obtain ⟨hnw, h8⟩ := hx.base_fit hl hs
  unfold NoWrap at hnw
  have hcN := cN_eq (y := x.y) (t := tk g) (l := l)
  have e : (cDst x.y (tk g) ci j l).toNat =
      ((x.y.bases l (blkOf x.y (tk g) j).side).toNat + 24 * cPos x.y (tk g) ci j l) % 2 ^ 64 := by
    rw [cDst, off, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨by omega, by unfold NoWrap; omega, fun i hi ↦ ⟨l, hl, _, hs, ?_⟩⟩
  rw [inRange_iff (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Host] in
/-- A stage's `cN` bytes: in the frame from `192`. -/
theorem cSo_fit (l : Nat) {y : LeavesJob} {t : Nat} : 192 ≤ cSo l ∧ cSo l + cN y t l ≤ fsz := by
  have h := lenOf_le y t
  have hf : fsz = 64752 := rfl
  have e : lenOf y t / 4 ^ l ≤ 2048 / 4 ^ l := Nat.div_le_div_right h
  rcases l with _ | _ | l
  · simp only [cSo, cN, pow_zero, Nat.div_one] at e ⊢; omega
  · have e1 : 2048 / 4 ^ (0 + 1) = 512 := rfl
    simp only [cSo, cN] at e ⊢; omega
  · have e2 : 2048 / 4 ^ (l + 1 + 1) ≤ 128 := by
      rw [show 4 ^ (l + 1 + 1) = 4 ^ l * 16 by ring, ← Nat.div_div_eq_div_mul]
      exact (Nat.div_le_div_right (Nat.div_le_self 2048 _)).trans (by decide)
    simp only [cSo, cN] at e ⊢; omega

/-- **The destination is apart from the frame**: from the stage and from the return slot. -/
theorem Ok.dstApart (hx : Ok x) {g : Nat → BitVec 64} {ci j : Nat} (hC : BlockCtx x g ci j)
    (hs : (blkOf x.y (tk g) j).side < 3) {l : Nat} (hl : l < 3) {c n : Nat}
    (hcn : c + n ≤ cN x.y (tk g) l) (hc8 : c % 8 = 0) :
    Apart (cDst x.y (tk g) ci j l + BitVec.ofNat 64 c) n (off x.fb (cSo l) + BitVec.ofNat 64 c) n ∧
      Apart (cDst x.y (tk g) ci j l + BitVec.ofNat 64 c) n x.fb 8 := by
  obtain ⟨h8, hnw, hout⟩ := hx.dstOut hC hs hl
  unfold NoWrap at hnw
  obtain ⟨h192, hso⟩ := cSo_fit l (y := x.y) (t := tk g)
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  have hf : fsz = 64752 := rfl
  have hcN := cN_eq (y := x.y) (t := tk g) (l := l)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- no byte: both starts 8-aligned
    have hr : x.rsp0.toNat % 16 = 8 := hx.align
    have := hx.fb_toNat
    have := hx.big
    have := hx.rsp_toNat
    refine ⟨by unfold Apart; omega, ?_⟩
    unfold Apart
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hDc : (cDst x.y (tk g) ci j l + BitVec.ofNat 64 c).toNat = (cDst x.y (tk g) ci j l).toNat + c :=
    toNat_add_ofNat_of (by omega)
  have hS : (off x.fb (cSo l) + BitVec.ofNat 64 c).toNat = x.fb.toNat + cSo l + c := by
    rw [toNat_add_ofNat_of (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
  have hne : ∀ i < n, ∀ p, scratchRet x.m0 x.S p → cDst x.y (tk g) ci j l + BitVec.ofNat 64 c + BitVec.ofNat 64 i ≠ p :=
    fun i hi p hp he ↦ hx.apart p hp (.inr (by rw [← he, ProverAsm.Witness.X64.Tramp.add_ofNat_add]; exact hout _ (by omega)))
  refine ⟨apart_same (by unfold NoWrap; omega) (by unfold NoWrap; omega) fun i hi j' hj' he ↦
      hne i hi _ ?_ he, ?_⟩
  · rw [show off x.fb (cSo l) + BitVec.ofNat 64 c + BitVec.ofNat 64 j' = x.fb + BitVec.ofNat 64 (cSo l + c + j') by
      rw [off, ProverAsm.Witness.X64.Tramp.add_ofNat_add, ProverAsm.Witness.X64.Tramp.add_ofNat_add, Nat.add_assoc]]
    exact (hx.frameByte (by omega)).2
  · exact ProverAsm.Runtime.LibcWitness.apart_of_disjoint (by unfold NoWrap; omega)
      (by unfold NoWrap; omega) (by decide) fun i hi j' hj' he ↦
        hne i (by rw [Nat.max_eq_left hn] at hi; exact hi) _ (hx.frameByte (by omega)).2 he

/-- A part's other writes are on the claim's stack. -/
theorem Ok.copyW_ret (hx : Ok x) {p : BitVec 64} (h : CopyW x p) : scratchRet x.m0 x.S p := by
  have hf : fsz = 64752 := rfl
  rcases h with h | h
  · have hfb := hx.frameNoWrap
    unfold NoWrap at hfb
    rw [inRange_iff (by omega)] at h
    exact hx.frameRet h.1 (by omega)
  · exact hx.lowRet h

/-- A stage's byte is no other write of a part. -/
theorem Ok.stage_copyW (hx : Ok x) {o i : Nat} (ho : 192 ≤ o) (h : o + i < fsz + 8) :
    ¬ CopyW x (off x.fb o + BitVec.ofNat 64 i) := by
  have hf : fsz = 64752 := rfl
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  have e : (off x.fb o + BitVec.ofNat 64 i).toNat = x.fb.toNat + o + i := by
    rw [toNat_add_ofNat_of (by rw [toNat_off (by omega)]; omega), toNat_off (by omega)]
  rintro (h' | h')
  · exact hx.notLow ho h h'
  · have := hx.fb_toNat; have := hx.lo_toNat; have := hx.big; have := hx.rsp_toNat
    have e2 : (x.fb - x.lo).toNat = x.fb.toNat - x.lo.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    rw [e2, inRange_iff (by omega), e] at h'
    omega

/-- **`n` more bytes of copy `l`**: the `n` bytes from `c` of the destination the stage's, memory
written only there and in `CopyW`. -/
theorem Ok.pcbStep (hx : Ok x) {l c n ci j : Nat} {g : Nat → BitVec 64} {d d' : MachineData}
    (h : PCb x l c ci j g d) (hl : l < 3)
    (hcp : Copied d.dmem d'.dmem (cDst x.y (tk g) ci j l + BitVec.ofNat 64 c) (off x.fb (cSo l) + BitVec.ofNat 64 c) n)
    (hso : SameOutside d.dmem d'.dmem
      (fun p ↦ InRange (cDst x.y (tk g) ci j l + BitVec.ofNat 64 c) n p ∨ CopyW x p))
    (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df) (hcn : c + n ≤ cN x.y (tk g) l) :
    PCb x l (c + n) ci j g d' := by
  obtain ⟨hC, hrt, hdf0, hlc, h1, h4, h16, hpg, hs⟩ := h
  obtain ⟨h8, hnw, hout⟩ := hx.dstOut hC hs hl
  have hcN := cN_eq (y := x.y) (t := tk g) (l := l)
  obtain ⟨h192, hso'⟩ := cSo_fit l (y := x.y) (t := tk g)
  have hfb := hx.frameNoWrap
  unfold NoWrap at hfb
  have hf : fsz = 64752 := rfl
  -- a byte of the destination's part is an output byte
  have hdo : ∀ p, InRange (cDst x.y (tk g) ci j l + BitVec.ofNat 64 c) n p → x.y.Out p := fun p hp ↦ by
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hp
    rw [ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    exact hout _ (by omega)
  have hWo : ∀ p, CopyW x p → ¬ x.y.Out p := fun p hp ho ↦ hx.apart p (hx.copyW_ret hp) (.inr ho)
  -- a stage's byte is written by no part
  have hstage : ∀ o m, 192 ≤ o → o + m ≤ fsz + 8 → ∀ i < m,
      ¬ (InRange (cDst x.y (tk g) ci j l + BitVec.ofNat 64 c) n (off x.fb o + BitVec.ofNat 64 i) ∨
        CopyW x (off x.fb o + BitVec.ofNat 64 i)) := fun o m ho hm i hi hw ↦ by
    have hb : off x.fb o + BitVec.ofNat 64 i = x.fb + BitVec.ofNat 64 (o + i) := by rw [off, ProverAsm.Witness.X64.Tramp.add_ofNat_add]
    rcases hw with hw | hw
    · exact hx.apart _ (by rw [hb]; exact (hx.frameByte (by omega)).2) (.inr (hdo _ hw))
    · exact hx.stage_copyW ho (by omega) hw
  unfold NoWrap at hnw
  refine ⟨hC, ?_, hdf.trans hdf0, ?_, ?_, ?_, ?_, hpg, hs⟩
  · refine ProverAsm.Witness.X64.Tramp.RtNowH.frame hrt hk hso fun p hp ↦ ?_
    rcases hp with hp | hp
    · have ho := hdo p hp
      have hr := hx.offRt p (.inl (.inr ho))
      exact ⟨hr.1, hx.outMapped ho, hr⟩
    · exact hx.stackOff (hx.copyW_ret hp)
  · refine LvCopy.step hlc hcp hso hWo (fun i hi hw ↦ hx.stage_copyW h192 (by omega) hw) hcn
      (by unfold NoWrap; omega) (hx.framePart (o := cSo l) (n := cN x.y (tk g) l) hso').1 ?_
      fun i hi ↦ hout i hi
    have := (hx.dstApart hC hs hl (c := 0) (n := cN x.y (tk g) l) (by omega) rfl).1
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at this
  · exact SlotsAt.keep h1 hk hso fun i hi ↦ hstage 15552 _ (by decide)
      (by rw [size_lvsB]; have := lenOf_le x.y (tk g); omega) i hi
  · exact SlotsAt.keep h4 hk hso fun i hi ↦ hstage 3264 _ (by decide)
      (by rw [size_f4B]; have := lenOf_le x.y (tk g); omega) i hi
  · exact SlotsAt.keep h16 hk hso fun i hi ↦ hstage 192 _ (by decide)
      (by rw [size_f16B]; have := lenOf_le x.y (tk g); omega) i hi

end

end

end ProverX64V3Clmul.Pool.Leaves

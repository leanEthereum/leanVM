module

public import X86.Pilot.ConcatTurn

/-!
# `concat`: the length update, the return

From the length update after slice `j` (`AtT`): back to the copy loop's head at `j + 1`, or after the last slice
`out = Vec { cap: size, ptr, len: size }` and the return with `Post` (`tTurn`).
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat_3cd5b863 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ConcatWalks X86.Cfg

@[expose] public section

theorem add16 (a : BitVec 64) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 16) (a + BitVec.ofNat 64 (16 * j)) = a + BitVec.ofNat 64 (16 * (j + 1)) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

theorem add16_toNat (a : BitVec 64) (j : Nat) :
    (a + BitVec.ofNat 64 (16 * (j + 1))).toNat = (a.toNat + 16 * (j + 1)) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

section
variable [AllocModel] [XHostV]

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- **The length update**: the next slice, or the return. -/
theorem tTurn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : BitVec 64} {j : Nat}
    {st : MachineState} (hT : AtT k m b j st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ AtL k m b (j + 1) st') st := by
  obtain ⟨hR, hW, hsp, hWn, ha, htot⟩ := hpre.nums
  have hj := hT.jl
  have hk := hT.cf.kept
  have hs := hpre.stk
  have hRm : Mapped st.data.dmem (R 96 m) 104 := hs.frame.1.of_kept hk
  have hRn := hs.frame.2
  have hOm : Mapped st.data.dmem (outOf m) 24 := hpre.oMap.of_kept hk
  have o0 := hpre.oNw
  have oW := hpre.oW
  unfold Apart at oW
  unfold NoWrap at hRn o0
  let E := Env.ofMachine st.data [(R 96 m, 104), (outOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm0 : Match E (init [104, 24] [(.rsp, .ptr 0 8)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hT.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SJ st.data := by
    show Match E ((init [104, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 40 8) 1 0) st.data
    refine Match.withAlias hm0 ?_
    show E.load 0 40 8 = E.base 1 + BitVec.ofInt 64 0
    rw [load_eq (r := 0) rfl hRm (by decide), hT.w40]
    exact (ptr0 (env := E) (r := 1) rfl).symm
  have hsum : BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .rbp) =
      BitVec.ofNat 64 (pre m.dmem (srcOf m) (j + 1)) := by
    rw [hT.r13, hT.rbp]
    simp only [BinOp.apply, low_W64, ext_W64, pre, lenAt]
    exact add_lenWord _ _
  have hA1 : (srcOf m).toNat + 16 * (j + 1) ≤ 2 ^ 64 := by omega
  have hpm := pre_mono m.dmem (srcOf m) (show j + 1 ≤ nOf m by omega)
  have hX : ∀ i < size, ¬(InRange (R 96 m) 96 (base + BitVec.ofNat 64 i) ∨
      InRange (outOf m) 24 (base + BitVec.ofNat 64 i)) := fun i hi h => h.elim
    (fun h => not_inRange_of_apart (hs.frameG.symm.mono (Nat.le_refl _) (by omega)) base_nw
      (hs.frame.2.mono (by omega)) hi h)
    (fun h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h)
  have hbk : ∀ i < 16 * pre m.dmem (srcOf m) (j + 1), ¬(InRange (R 96 m) 96 (b + BitVec.ofNat 64 i) ∨
      InRange (outOf m) 24 (b + BitVec.ofNat 64 i)) := fun i hi h => h.elim
    (blk_apart hT.blk (hs.frame.1.mono (by omega)) (hs.frame.2.mono (by omega)) i (by unfold T; omega))
    (blk_apart hT.blk hpre.oMap hpre.oNw i (by unfold T; omega))
  ok_split wT_ok with sp pops w0 w8 w16 ww rg k1 bp1 sp1 r151 ww1 rg1
  refine walk_then hp wT hwf (by walk_ret) hT.pc hm ⟨?_, ?_, trivial⟩
  · intro st1 ⟨hm1, hc, hpc⟩
    dsimp only at hm1 hc hpc
    simp only [Stop.Ok] at hpc
    have hjn : j + 1 = nOf m := by
      have c : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r15))
          (st.data.regs.get64 .r14) = true := hc.1
      rw [hT.r15, hT.r14, add16, eqN, add16_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at c
      simp only [decide_eq_true_eq] at c
      omega
    have hf : SameOutside st.data.dmem st1.data.dmem (fun q => InRange (R 96 m) 96 q ∨ InRange (outOf m) 24 q) :=
      (hm1.sameOutside_within hwf ww).mono fun q ⟨pr, hpr, b', sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        rcases hpr with rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inl ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
          dsimp only at h1 h2
          exact .inr ((inRange_iff (by omega)).mpr ⟨by omega, by omega⟩)
    have hk1 := hm1.kept hwf
    have hO : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wT.S0.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [rg]; rfl) rfl ho
    have hb8 : blk m st1.data = b := by
      unfold blk
      rw [hO 8 (by decide), w8]
      show E.load 0 24 8 = b
      rw [load_eq (r := 0) rfl hRm (by decide), hT.w24]
    refine .done _ (.inl ⟨exit_ret (r := 0) rfl hRm (o := 96) (by decide) (hT.cf.word_at (by simp [ws])) hpc,
      exit_rsp hm1 rfl sp (k := 104) (by rw [← r_add 96 m, BitVec.add_assoc, ← BitVec.ofNat_add]), ?_⟩)
    unfold Post
    rw [hb8]
    refine ⟨?_, ?_, hT.blk.keep hf hX hk1, ?_, (hT.fr.trans hf).mono fun q hq => ?_,
      exit_saved hm1 rfl hRm pops (fun p hp => ?_) (fun q hq hn => ?_), hk.trans hk1, hm1.df.trans hT.cf.df⟩
    · have h := hO 0 (by decide)
      rw [BitVec.add_zero] at h
      rw [h, w0]
      show E.load 0 16 8 = _
      rw [load_eq (r := 0) rfl hRm (by decide), hT.w16]
    · rw [hO 16 (by decide), w16]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .rbp) = _
      rw [hsum, hjn]
      rfl
    · have e : T m = pre m.dmem (srcOf m) (j + 1) := by rw [hjn]; rfl
      rw [e, ← hjn]
      exact (hf.bytesOf hbk).trans hT.cp
    · rcases hq with h | h | h
      · exact .inr h
      · exact .inr (.inr (.inr (.inl (hs.inW h))))
      · exact .inl h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hT.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hT.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hT.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hT.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hT.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hT.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hn
  · intro st1 ⟨hm1, hc, hpc⟩
    dsimp only at hm1 hc hpc
    simp only [Stop.Ok] at hpc
    have hj1 : j + 1 < nOf m := by
      have c : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r15))
          (st.data.regs.get64 .r14) = false := hc.1
      rw [hT.r15, hT.r14, add16, eqN, add16_toNat, BitVec.toNat_add, BitVec.toNat_ofNat] at c
      simp only [decide_eq_false_iff_not] at c
      omega
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (R 96 m) 96) := frame96 hpre hm1 hwf ww1 rfl (by decide)
    have f32 := hm1.sameOutside_range hwf ww1 (r := 0) (lo := 32) (hi := 40) rfl (hs.frame.2.mono (by omega))
      (by decide)
    have hRw : ∀ o, o + 8 ≤ 32 →
        word st1.data.dmem (R 96 m + BitVec.ofNat 64 o) = word st.data.dmem (R 96 m + BitVec.ofNat 64 o) :=
      fun o ho => f32.word fun i hi hx => by revert hx; range_omega
    have hk1 := hm1.kept hwf
    refine .done _ (.inr ⟨hpc, hj1, by reg_auto [], (reg_all hm1 k1 (q := .rax) (by simp)).trans hT.rax,
      (reg_of hm1 bp1).trans hsum, (reg_all hm1 k1 (q := .r12) (by simp)).trans hT.r12,
      (reg_all hm1 k1 (q := .r14) (by simp)).trans hT.r14, ?_, (hRw 16 (by decide)).trans hT.w16,
      (hRw 24 (by decide)).trans hT.w24, ?_, CallFrame.walk1 hT.cf hm1 hwf ww1 (r := 0) rfl rfl rfl,
      hT.blk.keep hf (fun i hi h => hX i hi (.inl h)) hk1, (hf.bytesOf fun i hi h => hbk i hi (.inl h)).trans hT.cp,
      (hT.fr.trans hf).mono fun q hq => hq.elim id fun h => .inr (.inr (.inl (hs.inW h)))⟩)
    · rw [reg_of hm1 r151]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r15) = _
      rw [hT.r15, add16]
    · rw [f32.word fun i hi hx => by revert hx; range_omega]
      exact hT.w40

end

end

end X86.Pilot.Concat

module

public import X86.Pilot.RV2Entry2
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: back from `derive_config`

`entryB`: `derive_config`'s error returned (RAX its error word), or the configuration copied into the frame and the
levels' head entered at level 0 (`Hd`); an empty zip refuted by the level count.
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

theorem entryB {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hD : D13 k m st) : Eventually stepX (fun st' => Ret m st' ∨ (OkCfg m ∧ ∃ c, Hd k m c 0 st')) st := by
  have hwf := E1_wf hpre hD.ko 0
  have hm : Match (E1 m st.data 0) S13 st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hD.rbx.trans (eval_ptr rfl 64).symm, hD.rsp.trans (eval_ptr rfl 8).symm,
      trivial⟩ trivial trivial trivial
  have el : ∀ {o : Nat}, o + 8 ≤ 280 → (Sym.load 0 o 8).eval (E1 m st.data 0) =
      X86.word st.data.dmem (B m + BitVec.ofNat 64 o) := fun ho => E1_load hpre hD.ko _ ho
  have hret := RV2Walks.r13
  simp only [Bool.and_eq_true, beq_iff_eq] at hret
  obtain ⟨hret, hax⟩ := hret
  have hws0 : WordsAt st.data.dmem (B m) (ws0 m) := WordsAt.sub hD.words fun p hp => List.mem_cons_of_mem _ hp
  -- the slot's first word: all ones exactly at an error
  have hcap : ∀ (hs : Shp m) (hq : qlOf m = LOf m),
      X86.word st.data.dmem (B m + BitVec.ofNat 64 64) ≠ BitVec.allOnes 64 := fun hs hq h => by
    have hb := ((hD.ok hs hq).2.2.2.2.bL.nw)
    unfold NoWrap cfgOf at hb
    simp only at hb
    rw [h] at hb
    simp at hb
  ok_split w13_ok with k0 ax0 bx0 dx0 bp0 sp0 q12 q13 q14 q15 mem0 rg0 k1 ax1 bx1 cx1 dx1 bp1 sp1 n48 n176 n168 n160
    n208 n200 n192 n184 n216 ww1 rg1 k2 ax2 bx2 cx2 dx2 bp2 sp2 z13 p136 p144 p152 p56 p24 p16 p40 p48 p176 p168 p160
    p208 p200 p192 p184 p216 ww2 rg2
  refine walk_then hp w13 hwf (by walk_ret) hD.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- the error returned
    have hc : CmpOp.apply .eq .W64 ((Sym.load 0 64 8).eval (E1 m st.data 0))
        (BitVec.ofNat 64 18446744073709551615) = true := hc1.1
    rw [el (by decide)] at hc
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at hc
    have herr : ∃ e, runOf m = .error e ∧ X86.word st.data.dmem (B m + BitVec.ofNat 64 72) = e := by
      by_cases hs : Shp m
      · by_cases hq : qlOf m = LOf m
        · exact absurd hc (hcap hs hq)
        · exact ⟨17, run17 hs hq, (hD.e17 hs hq).2⟩
      · exact ⟨16, run16 hs, (hD.e16 hs).2⟩
    obtain ⟨e, hrun, he⟩ := herr
    refine .done _ (.inl (exitRet hpre hws0 hD.df hD.fr hD.ko hD.lv hm1 hret hpc1 ?_ fun x hx => by
      rw [hrun] at hx; cases hx))
    rw [hrun, show reg st1.data .rax = _ from reg_of hm1 hax, el (by decide), he]
    rfl
  · -- an empty zip, refuted
    exfalso
    have hc2 : CmpOp.apply .eq .W64 ((Sym.load 0 64 8).eval (E1 m st.data 0))
        (BitVec.ofNat 64 18446744073709551615) = false := hc1.2.1
    rw [el (by decide)] at hc2
    have hok' : Shp m ∧ qlOf m = LOf m := by
      by_cases hs : Shp m
      · by_cases hq : qlOf m = LOf m
        · exact ⟨hs, hq⟩
        · rw [(hD.e17 hs hq).1] at hc2; exact absurd hc2 (by decide)
      · rw [(hD.e16 hs).1] at hc2; exact absurd hc2 (by decide)
    obtain ⟨h80, h104, -, -, -⟩ := hD.ok hok'.1 hok'.2
    have hc : CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        ((Sym.ite (.cmp .ult .W64 (.load 0 104 8) (.load 0 80 8)) (.load 0 104 8) (.load 0 80 8)).eval (E1 m st.data 0))
        ((Sym.ite (.cmp .ult .W64 (.load 0 104 8) (.load 0 80 8)) (.load 0 104 8) (.load 0 80 8)).eval
          (E1 m st.data 0))) (BitVec.ofNat 64 0) = true := hc1.1
    have hmin : (Sym.ite (.cmp .ult .W64 (.load 0 104 8) (.load 0 80 8)) (.load 0 104 8) (.load 0 80 8)).eval
        (E1 m st.data 0) = BitVec.ofNat 64 (LOf m) := by
      show (if CmpOp.apply .ult .W64 ((Sym.load 0 104 8).eval (E1 m st.data 0))
        ((Sym.load 0 80 8).eval (E1 m st.data 0)) = true then (Sym.load 0 104 8).eval (E1 m st.data 0)
        else (Sym.load 0 80 8).eval (E1 m st.data 0)) = _
      rw [el (by decide), el (by decide), h80, h104]
      split <;> rfl
    have hL := LOf_le hok'.1
    rw [hmin, andZ, eqN, lt64 (n := LOf m) (by omega), lt64 (n := 0) (by decide)] at hc
    simp only [decide_eq_true_eq] at hc
    unfold LOf at hc
    omega
  · -- the levels' head
    have hc2 : CmpOp.apply .eq .W64 ((Sym.load 0 64 8).eval (E1 m st.data 0))
        (BitVec.ofNat 64 18446744073709551615) = false := hc1.2.1
    rw [el (by decide)] at hc2
    have hok' : Shp m ∧ qlOf m = LOf m := by
      by_cases hs : Shp m
      · by_cases hq : qlOf m = LOf m
        · exact ⟨hs, hq⟩
        · rw [(hD.e17 hs hq).1] at hc2; exact absurd hc2 (by decide)
      · rw [(hD.e16 hs).1] at hc2; exact absurd hc2 (by decide)
    obtain ⟨hs, hq⟩ := hok'
    obtain ⟨h80, h104, h112, h120, hcf⟩ := hD.ok hs hq
    have hL := LOf_le hs
    have hL1 : 1 ≤ LOf m := Nat.succ_pos _
    have hmin : (Sym.ite (.cmp .ult .W64 (.load 0 104 8) (.load 0 80 8)) (.load 0 104 8) (.load 0 80 8)).eval
        (E1 m st.data 0) = BitVec.ofNat 64 (LOf m) := by
      show (if CmpOp.apply .ult .W64 ((Sym.load 0 104 8).eval (E1 m st.data 0))
        ((Sym.load 0 80 8).eval (E1 m st.data 0)) = true then (Sym.load 0 104 8).eval (E1 m st.data 0)
        else (Sym.load 0 80 8).eval (E1 m st.data 0)) = _
      rw [el (by decide), el (by decide), h80, h104]
      split <;> rfl
    have hf := walk_frame hpre hD.ko hm1 ww2 (by decide)
    have hk := hm1.kept hwf
    have hK := w_keepH hpre hf fun _ h => B_in hpre h
    have ww : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 280 → (loadSym w13.S2.mem 0 o 8).eval (E1 m st.data 0) = v →
        X86.word st1.data.dmem (B m + BitVec.ofNat 64 o) = v := fun ho h => (wword hpre hD.ko hm1 rg2 ho).trans h
    have hwC : WordsAt st1.data.dmem (B m) (wsC m (cfgOf m st.data.dmem)) := by
      intro p hp
      simp only [wsC, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ww (o := 16) (by decide) (by rw [p16, el (by decide)]; exact h112)
      · exact ww (o := 24) (by decide) (by rw [p24, el (by decide)]; exact h120)
      · refine ww (o := 40) (by decide) ?_
        rw [p40]
        show BinOp.apply .sub .W64 ((Sym.load 0 104 8).eval _) (BitVec.ofNat 64 1) = _
        rw [el (by decide), h104, subN hL1]
      · exact ww (o := 48) (by decide) (by rw [p48, el (by decide)]; exact h104)
      · exact ww (o := 136) (by decide) (by rw [p136, el (by decide)]; rfl)
      · exact ww (o := 144) (by decide) (by rw [p144]; exact hmin)
      · exact ww (o := 152) (by decide) (by rw [p152, el (by decide)]; rfl)
      · exact ww (o := 160) (by decide) (by rw [p160, el (by decide)]; exact word_ofNat_toNat _)
      · exact ww (o := 168) (by decide) (by rw [p168, el (by decide)]; rfl)
      · exact ww (o := 176) (by decide) (by rw [p176, el (by decide)]; exact h80)
      · exact ww (o := 184) (by decide) (by rw [p184, el (by decide)]; exact word_ofNat_toNat _)
      · exact ww (o := 192) (by decide) (by rw [p192, el (by decide)]; rfl)
      · exact ww (o := 200) (by decide) (by rw [p200, el (by decide)]; exact h104)
      · exact ww (o := 208) (by decide) (by rw [p208, el (by decide)]; exact h112)
      · exact ww (o := 216) (by decide) (by rw [p216, el (by decide)]; exact h120)
    have hw0 : WordsAt st1.data.dmem (B m) ((8, reg m .rsi) :: ws0 m) :=
      WordsAt.walk1 hD.words hm1 hwf ww2 (r := 0) (sz := 280) rfl (by simp [wordsAvoid, ws0]) (by decide)
    have hcs : ∀ q ∈ [Reg64.rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 k2 hq
    refine .done _ (.inr ⟨⟨hs, hq⟩, cfgOf m st.data.dmem, Nat.succ_pos _, x0 m, hpc1,
      ⟨(hcs .r14 (by simp)).trans hD.r14, (reg_of hm1 sp2).trans (eval_ptr rfl 8),
      WordsAt.append (WordsAt.sub hw0 fun p hp => List.mem_cons_of_mem _ hp) hwC,
      hm1.df.trans hD.df, (hD.fr.trans hf).mono fun q h => h.elim id fun h => .inr (.inr (.inl (B_in hpre h))),
      hD.ko.trans hk, fun q hq => (hK.2 q).trans (hD.lv q hq), hcf.keep hK hk⟩, runOk hs hq,
      ⟨by rw [show reg st1.data .rcx = _ from reg_of hm1 cx2, el (by decide)]; rfl,
        by rw [show reg st1.data .rbp = _ from reg_of hm1 bp2, el (by decide)]; rfl, reg_of hm1 z13, ?_⟩,
      hD.mem.frame hpre hf hk, by rw [gnd_frame hpre hf]; exact hD.gnd⟩)
    intro p hp
    simp only [lvW, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact hw0 (8, _) List.mem_cons_self
    · exact ww (o := 56) (by decide) (by rw [p56]; rfl)

end

end X86.Pilot.RV2

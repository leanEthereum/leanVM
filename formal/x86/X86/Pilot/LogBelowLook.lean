module

public import X86.Pilot.LogBelowStart

/-!
# `GPow::log_below`: the lookup's outcome

`look`: from `At15`, `w15`: a hit returns (`At77`, `k < bound` as the tag); a miss saves `bound` and `x` in the frame
and enters the resolve loop (`At30`, turn 0).
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248
  X86.Pilot.LogBelowWalks

@[expose] public section

/-- `TEST $1, %al` then `JE` on a tag 0 or 1. -/
theorem tag_eq (c : Bool) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (if c = true then 1 else 0) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      !c := by
  cases c <;> decide

/-- `SETA` into a cleared EBP, over values. -/
theorem gt_val (B K : BitVec 64) :
    BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if (!CmpOp.apply .ult .W64 B K && !CmpOp.apply .eq .W64 B K) = true
      then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = if K.toNat < B.toNat then 1 else 0 := by
  simp only [CmpOp.apply, low_W64, BitVec.ult]
  by_cases h : K.toNat < B.toNat
  · have h1 : decide (B.toNat < K.toNat) = false := by simp only [decide_eq_false_iff_not]; omega
    have h2 : (B == K) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => by rw [e] at h; omega
    simp only [h1, h2, h, Bool.not_false, Bool.and_self, ↓reduceIte]
    rfl
  · simp only [h, ↓reduceIte]
    rcases Nat.lt_or_ge B.toNat K.toNat with h' | h'
    · have h1 : decide (B.toNat < K.toNat) = true := by simp only [decide_eq_true_eq]; omega
      simp only [h1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rfl
    · have h2 : (B == K) = true := by
        simp only [beq_iff_eq]
        exact BitVec.eq_of_toNat_eq (by omega)
      simp only [h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- `SETA` into a cleared EBP. -/
theorem gt_eval [Labels] (E : Env) (k : Sym) :
    (gtS k).eval E = if (k.eval E).toNat < ((Sym.reg .rbx).eval E).toNat then 1 else 0 :=
  gt_val _ _

/-- A register a state keeps. -/
theorem keeps_mem {S : SState} {qs : List Reg64} {q : Reg64} (h : LogBelowWalks.keeps S qs = true) (hq : q ∈ qs) :
    S.reg q = some (.reg q) :=
  beq_iff_eq.mp (List.all_eq_true.mp h q hq)

theorem trunc_lt {v : BitVec 64} (h : v.toNat < 2 ^ 32) : UnOp.apply .trunc .W32 v = v := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

section
variable [AllocModel] [XHostV]

/-- A word of the `GPow` at `o` kept by a change inside the window. -/
theorem selfWord {m : MachineData} (hpre : Pre m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (WL m) (stack + 424))) {o : Nat} (ho : o + 8 ≤ 96) :
    word d (selfOf m + BitVec.ofNat 64 o) = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
  hf.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact not_inRange_of_apart (hpre.sW.mono (Nat.le_refl _) (by omega)) hpre.sNw (hpre.wNw.mono (by omega))
      (by omega)

/-- **The lookup's outcome**: from `At15`, the exit on a hit, else the resolve loop's head at turn 0. -/
theorem look {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hA : At15 k m st) : Eventually (stepX) (fun st' => At77 k m st' ∨ At30 k m 0 (xL m) st') st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hk0 := hA.cf.kept
  obtain ⟨fM, fN⟩ := hpre.frame hk0
  have fN' := fN
  unfold NoWrap at fN'
  have sM : Mapped st.data.dmem (selfOf m) 96 := hpre.sMap.of_kept hk0
  have sN := hpre.sNw
  have sW := hpre.sW
  unfold NoWrap at sN
  unfold Apart at sW
  let E := Env.ofMachine st.data [(FL m, 120), (selfOf m, 96)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hr14 : st.data.regs.get64 .r14 = selfOf m := hA.r14
  have hm : Match E S15 st.data := by match_auto using [S15] [hA.rsp, hr14]
  have hrax : st.data.regs.get64 .rax = if (getS (siOf m) (xL m)).isSome then 1 else 0 := hA.rax
  have htag : ∀ b, (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)).eval E = b →
      b = !(getS (siOf m) (xL m)).isSome := fun b h => by
    subst h
    show CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = _
    rw [hrax]
    exact tag_eq _
  ok_split w15_ok with a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b1 b2 b3 b4 b5 b6
  walk_leaves hp w15 hwf hA.pc hm []
  · -- a miss
    have hmiss : getS (siOf m) (xL m) = none := by
      have h := htag _ hc.1
      cases e : getS (siOf m) (xL m) with
      | none => rfl
      | some v => rw [e] at h; cases h
    have hk1 := hm'.kept hwf
    have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (FL m + BitVec.ofNat 64 8) 16) :=
      hm'.sameOutside_range hwf a9 (r := 0) (lo := 8) (hi := 24) rfl (fN.mono (by decide)) (by decide)
    have wn : NoWrap (WL m) (stack + 424) := hpre.wNw.mono (by omega)
    have hfW : SameOutside m.dmem st'.data.dmem (InRange (WL m) (stack + 424)) := (hA.fr.trans hf1).mono
      fun q hq => by
        rcases hq with hq | hq
        · exact hq
        · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
          rw [inRange_iff wn]
          omega
    have hcf1 : CallFrame m (FL m) (wsL m) st'.data := by cf_walk hA.cf hm' hwf a9
    have hw8 : word st'.data.dmem (FL m + BitVec.ofNat 64 8) = bndL m := by
      rw [hm'.word hwf (r := 0) (sz := 120) (by rw [a10]; rfl) rfl (by decide), a7]
      exact hA.rbx
    have hw16 : word st'.data.dmem (FL m + BitVec.ofNat 64 16) = xL m := by
      rw [hm'.word hwf (r := 0) (sz := 120) (by rw [a10]; rfl) rfl (by decide), a8]
      exact hA.r12
    have hcf : CallFrame m (FL m) (wsB m) st'.data := by
      refine ⟨fun p hp => ?_, hcf1.df, hcf1.kept⟩
      rcases List.mem_append.mp hp with hp | hp
      · exact hcf1.words p hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact hw8
        · exact hw16
    have hl64 : E.load 1 64 8 = word m.dmem (selfOf m + BitVec.ofNat 64 64) := by
      rw [load_eq (r := 1) rfl sM (by decide)]
      exact selfWord hpre hA.fr (by decide)
    have hl72 : E.load 1 72 8 = word m.dmem (selfOf m + BitVec.ofNat 64 72) := by
      rw [load_eq (r := 1) rfl sM (by decide)]
      exact selfWord hpre hA.fr (by decide)
    refine .done _ (.inr ⟨hpc', by rauto [], ?_, ?_, ?_, ?_, ?_, ?_, by decide, rfl, hmiss, hcf, hfW⟩)
    · rw [show reg st'.data .rbx = _ from reg_of hm' a1]
      rfl
    · rw [show reg st'.data .rbp = _ from reg_of hm' a2]
      show E.load 1 72 8 = _
      rw [hl72]
      unfold mN
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · rw [show reg st'.data .r12 = _ from hm'.regs .r12 _ (keeps_mem a6 (by simp))]
      exact hA.r12
    · rw [show reg st'.data .r13 = _ from reg_of hm' a3]
      show E.load 1 64 8 = _
      rw [hl64]
      unfold mP
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    · rw [show reg st'.data .r14 = _ from hm'.regs .r14 _ (keeps_mem a6 (by simp))]
      exact hA.r14
    · rw [show reg st'.data .r15 = _ from reg_of hm' a4]
      rfl
  · -- a hit
    have hs : (getS (siOf m) (xL m)).isSome = true := by
      have h := htag _ hc.1
      cases e : (getS (siOf m) (xL m)).isSome with
      | true => rfl
      | false => rw [e] at h; cases h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨hdx, hv32⟩ := hA.rdx v hv
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf b5
    have hk1 : Kept m.dmem st'.data.dmem := by rw [hd]; exact hk0
    have hfr : SameOutside m.dmem st'.data.dmem (InRange (WL m) (stack + 424)) := by rw [hd]; exact hA.fr
    have hn : notedM m = none := by simp only [notedM, hv]
    have hres : resM m = if v.toNat < (bndL m).toNat then some v.toNat else none := by simp only [resM, hv]
    have htr : UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx) = v := by
      rw [show st.data.regs.get64 .rdx = v from hdx]
      exact trunc_lt hv32
    refine .done _ (.inl ⟨hpc', by rauto [], ?_, fun K hK => ?_, by rw [hd]; exact hA.cf.words,
      by rw [hm'.df]; exact hA.cf.df, by rw [hd]; exact fM, MemPost.ofMid hpre (Mid.frame hpre hfr hk1) hn⟩)
    · rw [show reg st'.data .rbp = _ from reg_of hm' b1, gt_eval]
      show (if (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx)).toNat < (st.data.regs.get64 .rbx).toNat then
        (1 : BitVec 64) else 0) = _
      rw [htr, show st.data.regs.get64 .rbx = bndL m from hA.rbx, hres]
      by_cases h : v.toNat < (bndL m).toNat
      · simp only [h, ↓reduceIte, Option.isSome_some]
      · simp only [h, ↓reduceIte, Option.isSome_none, Bool.false_eq_true]
    · rw [show reg st'.data .r15 = _ from reg_of hm' b2]
      show UnOp.apply .trunc .W32 (UnOp.apply .trunc .W32 (st.data.regs.get64 .rdx)) = _
      rw [htr, trunc_lt hv32]
      rw [hres] at hK
      by_cases h : v.toNat < (bndL m).toNat
      · simp only [h, ↓reduceIte, Option.some.injEq] at hK
        rw [← hK, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · simp only [h, ↓reduceIte, reduceCtorEq] at hK

end

end

end X86.Pilot.LogBelow

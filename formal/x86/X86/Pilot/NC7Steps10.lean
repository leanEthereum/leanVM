module

public import X86.Pilot.NC7Steps9

/-!
# `New_call_7`: the committed inputs' row turn

137 (`K137`): instance `512 g + 64 w + i` past `count` stores a zero row; else its word `l n + 512 g + 64 w + i`
(below the words' length, else the trap) through 142; then the next turn or 145 (`K145`).
-/

namespace X86.Pilot.NC7Steps10

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps9 X86.Pilot.NC7Facts1

@[expose] public section

variable [Host] [AllocModel]

omit [Host] [AllocModel] in
/-- A committed instance past `count` is zero. -/
theorem inp_zero {m : MachineData} (hc : inW m 0 ≠ 0) {i l : Nat} (hi : ¬i < (inW m 3).toNat) : inpOf m i l = 0 := by
  unfold inpOf committed
  simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, hi]

/-- A committed instance below `count`: its word, as the entry had it. -/
theorem inp_com {m : MachineData} (hpre : Pre m) (hc : inW m 0 ≠ 0) {g : Nat} (hg : g ≤ eOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (XT m g)) {i l : Nat} (hi : i < (inW m 3).toNat)
    (hix : l * (inW m 2).toNat + i < (inW m 1).toNat) :
    word d (inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + i))) = inpOf m i l := by
  have hdp : dataP m = inW m 0 := by
    unfold dataP
    split
    · rfl
    · next h => exact absurd hc h
  have hdn : dataN m = 8 * (inW m 1).toNat := by
    unfold dataN
    split
    · rfl
    · next h => exact absurd hc h
  have hX := notXT hpre (hpre.xMap) hpre.xNw hpre.fX hpre.oX hpre.rX hg
  rw [hdp, hdn] at hX
  unfold inpOf committed
  simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte, hi]
  refine hf.word fun j hj h => hX (8 * (l * (inW m 2).toNat + i) + j) (by omega) ?_
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add] at h

omit [Host] [AllocModel] in
theorem rdx_t [Labels] {E : Env} {i : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rdx)) (.lit 512)).eval E = true)
    (hr : E.regs .rdx = BitVec.ofNat 64 (8 * i)) (hi : i < 64) : i + 1 = 64 := by
  have h1 := congrArg BitVec.toNat (NC7Conds.eq_t h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

omit [Host] [AllocModel] in
theorem rdx_f [Labels] {E : Env} {i : Nat}
    (h : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.reg .rdx)) (.lit 512)).eval E = false)
    (hr : E.regs .rdx = BitVec.ofNat 64 (8 * i)) (hi : i < 64) : i + 1 < 64 := by
  have h1 := NC7Conds.toNat_ne (NC7Conds.eq_f h)
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, hr, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  omega

/-- **A committed row turn** (137): the row stored, to the next turn or to 145. -/
theorem k137 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w i : Nat} (st : MachineState) (hK : K137 k m g sP uP l w i st) :
    Eventually (step1 Host.exe) (fun st' => K137 k m g sP uP l w (i + 1) st' ∨ K145 k m g sP uP l w st') st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  have hi := hK.i64
  have hl := hK.l25
  have hw := hK.w8
  have hgi := hK.tf.hi
  have hbig := hP.big
  have hcnt := hP.cnt hK.com
  have hln : l * (inW m 2).toNat + (inW m 2).toNat ≤ 25 * (inW m 2).toNat := by
    have h := Nat.mul_le_mul_right (inW m 2).toNat hl
    rwa [Nat.succ_mul] at h
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have ht : (G m + BitVec.ofNat 64 (184 + 8 * i)).toNat = (G m).toNat + (184 + 8 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have hmR : Mapped st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) 8 := hmG.shift (by omega)
  let E := Env.ofMachine st.data [(G m + BitVec.ofNat 64 (184 + 8 * i), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SK st.data := by match_auto using [SK, rowS] [hK.tf.rsp, hK.rdx]
  walk_leaves hp yK86 hwf hK.pc hm [] as st1 hm1 hc1 hpc1
  rotate_left 2
  -- the trap: the word's index is below the words' length
  · exfalso
    have h1 := NC7Conds.nult_t hc1.1
    have h2 := NC7Conds.nult_f hc1.2.1
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h1 h2
    rw [show st.data.regs.get64 .rcx = _ from hK.rcx, show st.data.regs.get64 .rdi = _ from hK.rdi,
      BitVec.toNat_ofNat] at h1
    rw [show st.data.regs.get64 .rax = _ from hK.rax, show st.data.regs.get64 .r12 = _ from hK.kl.r12,
      BitVec.toNat_ofNat] at h2
    omega
  -- leaf 3: below `count`, the word through 142
  · ok_split yK86_1 with k1 k2 k3 mm rg
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hlt := NC7Conds.nult_f hc1.1
    have hlt2 := NC7Conds.nult_f hc1.2.1
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at hlt hlt2
    rw [show st.data.regs.get64 .rcx = _ from hK.rcx, show st.data.regs.get64 .rdi = _ from hK.rdi,
      BitVec.toNat_ofNat] at hlt
    rw [show st.data.regs.get64 .rax = _ from hK.rax, show st.data.regs.get64 .r12 = _ from hK.kl.r12,
      BitVec.toNat_ofNat] at hlt2
    have hix : l * (inW m 2).toNat + 512 * g + 64 * w + i < (inW m 1).toNat := by
      rwa [Nat.mod_eq_of_lt (by omega)] at hlt
    have hic : 512 * g + 64 * w + i < (inW m 3).toNat := by
      rwa [Nat.mod_eq_of_lt (by omega)] at hlt2
    clear hlt hlt2
    have e : ∀ q, st1.data.regs.get64 q = st.data.regs.get64 q := by
      intro q
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done) |
        (refine reg_all hm1 k3 ?_; simp; done)
    have r1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (e .rsp).trans hK.tf.rsp
    have rdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * i) := (e .rdx).trans hK.rdx
    have r15_1 : st1.data.regs.get64 .r15 =
        inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w)) := (e .r15).trans hK.r15
    have hdp : dataP m = inW m 0 := by
      unfold dataP
      split
      · rfl
      · next h => exact absurd hK.com h
    have hdn : dataN m = 8 * (inW m 1).toNat := by
      unfold dataN
      split
      · rfl
      · next h => exact absurd hK.com h
    have hxm := hP.xMap
    have hxn := hP.xNw
    have hfx := apartG hP hP.fX hP.xNw (by rw [hdn]; omega)
    rw [hdp, hdn] at hxm hxn hfx
    unfold NoWrap at hxn
    unfold Apart at hfx
    have ht2 : (inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w + i))).toNat =
        (inW m 0).toNat + 8 * (l * (inW m 2).toNat + 512 * g + 64 * w + i) := toNat_add_ofNat _ _ (by omega)
    have hmD : Mapped st1.data.dmem (inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w + i)))
        8 := hd1 ▸ (hxm.shift (by omega)).of_kept hcf.kept
    have hmR1 : Mapped st1.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) 8 := hd1 ▸ hmR
    let E2 := Env.ofMachine st1.data [(G m + BitVec.ofNat 64 (184 + 8 * i), 8),
      (inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g + 64 * w + i)), 8)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_auto
    have hm2 : Match E2 SK2 st1.data := by match_auto using [SK2, rowS] [r1, rdx1, r15_1]
    walk_leaves hp yK42 hwf2 hpc1 hm2 [] as st2 hm2' hc2 hpc2
    all_goals
      ok_split yK42_0 with ax cx dx si k1' k2' w0 ww rg2
      have hf2 : SameOutside st.data.dmem st2.data.dmem (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8) := by
        have h := hm2'.sameOutside_range hwf2 ww (r := 0) (sz := 8) (lo := 0) (hi := 8) rfl
          (by unfold NoWrap; omega) (by decide)
        rw [BitVec.add_zero, Nat.sub_zero] at h
        rw [← hd1]
        exact h
      have hk2 : Kept st.data.dmem st2.data.dmem := by
        rw [← hd1]
        exact hm2'.kept hwf2
      have hw2 := hm2'.word hwf2 (r := 0) (sz := 8) (o := 0) (by rw [rg2]; rfl) rfl (by decide)
      rw [BitVec.add_zero, w0] at hw2
      refine .done _ (turn_next hP hK ?_ (by reg_auto [r1, hK.tf.rsp]) (hm2'.df.trans hm1.df) hf2 hk2 ?_ ?_ ?_ ?_
        ?_)
      · first
        | exact .inl ⟨hpc2, rdx_t hc2.1 rdx1 hi⟩
        | exact .inr ⟨hpc2, rdx_f hc2.1 rdx1 hi⟩
      · rw [hw2]
        simp only [Sym.eval]
        rw [show E2.load 1 0 8 = _ from load_eq (r := 1) rfl hmD (by decide), BitVec.add_zero, hd1,
          show l * (inW m 2).toNat + 512 * g + 64 * w + i = l * (inW m 2).toNat + (512 * g + 64 * w + i) by omega]
        exact inp_com hP hK.com (Nat.le_of_lt hgi) hK.tf.frame hic (by omega)
      · show st2.data.regs.get64 .rax = _
        reg_auto [e]
      · show st2.data.regs.get64 .rcx = _
        reg_auto [e]
      · show st2.data.regs.get64 .rdx = _
        reg_auto [e]
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        show st2.data.regs.get64 q = st.data.regs.get64 q
        rw [← e q]
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (refine reg_all hm2' k1' ?_; simp; done) | (refine reg_all hm2' k2' ?_; simp; done)
  -- leaves 0 and 1: past `count`, a zero row
  all_goals
    ok_split yK86_0 with ax cx dx si k1 k2 w0 ww rg
    have hge : ¬512 * g + 64 * w + i < (inW m 3).toNat := by
      have h2 := NC7Conds.nult_t hc1.2.1
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h2
      rw [show st.data.regs.get64 .rax = _ from hK.rax, show st.data.regs.get64 .r12 = _ from hK.kl.r12,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8) := by
      have h := hm1.sameOutside_range hwf ww (r := 0) (sz := 8) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
      rwa [BitVec.add_zero, Nat.sub_zero] at h
    have hw1 := hm1.word hwf (r := 0) (sz := 8) (o := 0) (by rw [rg]; rfl) rfl (by decide)
    rw [BitVec.add_zero, w0] at hw1
    refine .done _ (turn_next hP hK ?_ (by reg_auto []) hm1.df hf1 (hm1.kept hwf) ?_ ?_ ?_ ?_ ?_)
    · first
      | exact .inl ⟨hpc1, rdx_t hc1.1 hK.rdx hi⟩
      | exact .inr ⟨hpc1, rdx_f hc1.1 hK.rdx hi⟩
    · rw [hw1, inp_zero hK.com hge]
      rfl
    · show st1.data.regs.get64 .rax = _
      reg_auto []
    · show st1.data.regs.get64 .rcx = _
      reg_auto []
    · show st1.data.regs.get64 .rdx = _
      reg_auto []
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done)

end

end X86.Pilot.NC7Steps10

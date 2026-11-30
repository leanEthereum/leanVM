module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps14
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps14`

`r183`, `r190`, `r205` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps14

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps10 X86.Pilot.NC7Facts2
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The rows lane head to its first block** (183 to 190). -/
theorem r183W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l : Nat} (st : MachineState) (hK : R183 k m g sP uP l st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (R190 k m g sP uP l 0) st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hK.tf.rsp]
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB, wsG]))
  ok_split yR10_0 with sp r12 r13 r15 k1 k2 l32 l24 ww rg
  walk_leavesWX hp yR10 hwf
    (allWithin_box yR10 yR10_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hK.pc hm [] as
        st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) (40 - 24)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 24) (hi := 40) rfl (by unfold NoWrap; omega)
      (by decide)
  have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym yR10.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
  have hX : ∀ q, InRange (G m + BitVec.ofNat 64 24) (40 - 24) q → InRange (WB m) (WIN + 41712) q :=
    fun q h => fr_in0 hP h (by decide)
  have hcf1 : CallFrame m (G m) (wsB m g sP uP) st1.data := by cf_walk hcf hm1 hwf ww
  have htf := TF.step hP hK.tf hcf1 (by reg_auto [hK.tf.rsp]) hf1 (fun q h => .inl (hX q h)) (hm1.kept hwf)
    (notIn_fr2 hP (by decide) (by decide) (by decide))
  refine .done _ ⟨hpc1, htf, hK.row, hK.l25, by decide, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    Loaded.keep hP hK.tf.sB hK.st0 hf1 hX⟩
  · rw [hw1 24 (by decide), l24]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.rax
  · rw [hw1 32 (by decide), l32]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.rbx
  · show st1.data.regs.get64 .r14 = _
    reg_auto [hK.r14]
  · show st1.data.regs.get64 .r12 = _
    reg_auto []
  · rw [show 64 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .r13 = _
    reg_auto [l56]
  · rw [show 12800 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .r15 = _
    reg_auto [hK.rdi]
  · rw [show 8 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hK.rbx]
  · show st1.data.regs.get64 .rdi = _
    reg_auto [hK.rdi]

/-- **The rows block head to its first row** (190 to 205). -/
theorem r190W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w : Nat} (st : MachineState) (hK : R190 k m g sP uP l w st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (R205 k m g sP uP l w 0) st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hK.tf.rsp]
  ok_split yR11_0 with ax cx dx sp k1 k2 mm rg
  walk_leavesWX hp yR11 hwf
    (allWithin_box yR11 yR11_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hK.pc hm [] as
        st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
  refine .done _ ⟨hpc1, TF.of_eq hK.tf hd hm1.df (by reg_auto [hK.tf.rsp]), hK.row, hK.l25, hK.w8, by decide,
    ⟨hd ▸ hK.rl.w24, hd ▸ hK.rl.w32, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i' h => absurd h (Nat.not_lt_zero _),
    hd ▸ hK.st0⟩
  · show st1.data.regs.get64 .r14 = _
    reg_auto [hK.rl.r14]
  · show st1.data.regs.get64 .r12 = _
    reg_auto [hK.r12]
  · show st1.data.regs.get64 .r13 = _
    reg_auto [hK.r13]
  · show st1.data.regs.get64 .r15 = _
    reg_auto [hK.r15]
  · show st1.data.regs.get64 .rbx = _
    reg_auto [hK.rbx]
  · show st1.data.regs.get64 .rdi = _
    reg_auto [hK.rdi]
  · rw [show 8 * 0 = 0 from rfl]
    show st1.data.regs.get64 .rdx = _
    reg_auto []
  · rw [Nat.add_zero]
    show st1.data.regs.get64 .rax = _
    reg_auto [hK.r13]
  · rw [Nat.add_zero]
    show st1.data.regs.get64 .rcx = _
    reg_auto [hK.r15]

/-- **A rows turn** (205): the row stored, to the next turn or to 211. -/
theorem r205W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w i : Nat} (st : MachineState) (hK : R205 k m g sP uP l w i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => R205 k m g sP uP l w (i + 1) st' ∨ R211 k m g sP uP
        l w st') st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  have hi := hK.i64
  have hl := hK.l25
  have hw := hK.w8
  have hgi := hK.tf.hi
  have hbig := hP.big
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have ht : (G m + BitVec.ofNat 64 (184 + 8 * i)).toNat = (G m).toNat + (184 + 8 * i) :=
    toNat_add_ofNat _ _ (by omega)
  have hmR : Mapped st.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) 8 := hmG.shift (by omega)
  let E := Env.ofMachine st.data [(G m + BitVec.ofNat 64 (184 + 8 * i), 8)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SK st.data := by match_auto using [SK, rowS] [hK.tf.rsp, hK.rdx]
  walk_leavesWX hp yR12 hwf
    (allWithin_box yR12 yR12_w (r := 0) (lo := 0) (hi := 8) rfl (by decide) (covGo7 hP (o := 184 + 8 * i) (n := 8)
      (by omega_only [hi]))) hK.pc hm [] as st1 hm1 hc1 hpc1
  -- leaf 0: below the rows' count, the word through 196
  · ok_split yR12_0 with k1 k2 k3 mm rg
    have hd1 : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
    have hlt := NC7Conds.ult_t hc1.1
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at hlt
    rw [show st.data.regs.get64 .rax = _ from hK.rax, show st.data.regs.get64 .r14 = _ from hK.rl.r14,
      BitVec.toNat_ofNat] at hlt
    have hic : 512 * g + 64 * w + i < (inW m 2).toNat := by
      rwa [Nat.mod_eq_of_lt (by omega)] at hlt
    clear hlt
    have e : ∀ q, st1.data.regs.get64 q = st.data.regs.get64 q := by
      intro q
      cases q <;> first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done) |
        (refine reg_all hm1 k3 ?_; simp; done)
    have r1 : rspOf st1.data = G m + BitVec.ofNat 64 8 := (e .rsp).trans hK.tf.rsp
    have rdx1 : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (8 * i) := (e .rdx).trans hK.rdx
    have rcx1 : st1.data.regs.get64 .rcx =
        inW m 1 + BitVec.ofNat 64 (200 * (512 * g + 64 * w + i) + 8 * l) := (e .rcx).trans hK.rcx
    have hdp : dataP m = inW m 1 := by
      unfold dataP
      split
      · next h => exact absurd hK.row h
      · rfl
    have hdn : dataN m = 200 * (inW m 2).toNat := by
      unfold dataN
      split
      · next h => exact absurd hK.row h
      · rfl
    have hxm := hP.xMap
    have hxn := hP.xNw
    have hfx := apartG hP hP.fX hP.xNw (by rw [hdn]; omega)
    rw [hdp, hdn] at hxm hxn hfx
    unfold NoWrap at hxn
    unfold Apart at hfx
    have ht2 : (inW m 1 + BitVec.ofNat 64 (8 * (25 * (512 * g + 64 * w + i) + l))).toNat =
        (inW m 1).toNat + 8 * (25 * (512 * g + 64 * w + i) + l) := toNat_add_ofNat _ _ (by omega)
    have hmD : Mapped st1.data.dmem (inW m 1 + BitVec.ofNat 64 (8 * (25 * (512 * g + 64 * w + i) + l))) 8 :=
      hd1 ▸ (hxm.shift (by omega)).of_kept hcf.kept
    have hmR1 : Mapped st1.data.dmem (G m + BitVec.ofNat 64 (184 + 8 * i)) 8 := hd1 ▸ hmR
    let E2 := Env.ofMachine st1.data [(G m + BitVec.ofNat 64 (184 + 8 * i), 8),
      (inW m 1 + BitVec.ofNat 64 (8 * (25 * (512 * g + 64 * w + i) + l)), 8)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_auto
    have hm2 : Match E2 SR2 st1.data := by match_auto using [SR2, rowS] [r1, rdx1, rcx1]
    walk_leavesWX hp yR17 hwf2
      (allWithin_box yR17 yR17_w (r := 0) (lo := 0) (hi := 8) rfl (by decide) (covGo7 hP (o := 184 + 8 * i) (n := 8)
      (by omega_only [hi]))) hpc1 hm2 [] as st2 hm2' hc2 hpc2
    all_goals
      ok_split yR17_0 with ax cx dx si k1' k2' w0 ww rg2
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
      refine .done _ (rturn_next hP hK ?_ (by reg_auto [r1, hK.tf.rsp]) (hm2'.df.trans hm1.df) hf2 hk2 ?_ ?_ ?_
        ?_ ?_)
      · first
        | exact .inl ⟨hpc2, rdx_t hc2.1 rdx1 hi⟩
        | exact .inr ⟨hpc2, rdx_f hc2.1 rdx1 hi⟩
      · rw [hw2]
        simp only [Sym.eval]
        rw [show E2.load 1 0 8 = _ from load_eq (r := 1) rfl hmD (by decide), BitVec.add_zero, hd1]
        exact inp_row hP hK.row (Nat.le_of_lt hgi) hK.tf.frame hic hl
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
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | (refine reg_all hm2' k1' ?_; simp; done) | (refine reg_all hm2' k2' ?_; simp; done)
  -- leaves 1 and 2: past the rows' count, a zero row
  all_goals
    ok_split yR12_1 with ax cx dx si k1 k2 w0 ww rg
    have hge : ¬512 * g + 64 * w + i < (inW m 2).toNat := by
      have h2 := NC7Conds.ult_f hc1.2.1
      simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h2
      rw [show st.data.regs.get64 .rax = _ from hK.rax, show st.data.regs.get64 .r14 = _ from hK.rl.r14,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h2
      omega
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 (184 + 8 * i)) 8) := by
      have h := hm1.sameOutside_range hwf ww (r := 0) (sz := 8) (lo := 0) (hi := 8) rfl (by unfold NoWrap; omega)
        (by decide)
      rwa [BitVec.add_zero, Nat.sub_zero] at h
    have hw1 := hm1.word hwf (r := 0) (sz := 8) (o := 0) (by rw [rg]; rfl) rfl (by decide)
    rw [BitVec.add_zero, w0] at hw1
    refine .done _ (rturn_next hP hK ?_ (by reg_auto []) hm1.df hf1 (hm1.kept hwf) ?_ ?_ ?_ ?_ ?_)
    · first
      | exact .inl ⟨hpc1, rdx_t hc1.1 hK.rdx hi⟩
      | exact .inr ⟨hpc1, rdx_f hc1.1 hK.rdx hi⟩
    · rw [hw1, inp_rzero hK.row hge]
      rfl
    · show st1.data.regs.get64 .rax = _
      reg_auto []
    · show st1.data.regs.get64 .rcx = _
      reg_auto []
    · show st1.data.regs.get64 .rdx = _
      reg_auto []
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | (refine reg_all hm1 k1 ?_; simp; done) | (refine reg_all hm1 k2 ?_; simp; done)

end

end X86.Pilot.NC7Steps14

end

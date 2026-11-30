module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps7
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps7`

`t80`, `t178` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps7

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Inv1
  X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5
  X86.Pilot.NC7Steps6 X86.Pilot.NC7Facts1 X86.Pilot.NC7Facts2
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **80 to the inputs' first lane**: committed (111) or rows (178). -/
theorem t80W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    (st : MachineState) (hA : A80 k m g sP uP st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st => K111 k m g sP uP 0 st ∨ A178 k m g sP uP st) st := by
  have hP := hpre.toPre
  have hcf := hA.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hne : reg st.data .rax ≠ 0 := by rw [hA.rax]; exact hA.uB.ne
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.rsp]
  have l24 : E.load 0 24 8 = inW m 1 := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [ws74]))
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [ws74, wsG]))
  have hr13 : ((Sym.reg .r13).eval E).toNat = (inW m 0).toNat := by
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    rw [show st.data.regs.get64 .r13 = inW m 0 from hA.r13]
  walk_leavesWX hp yA2 hwf
    (allWithin_box yA2 yA2_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hA.pc hm [] as
        st1 hm1 hc1 hpc1
  all_goals try (exfalso
                 have h0 := NC7Conds.zero_t hc1.1
                 simp +zetaDelta only [Sym.eval, Env.ofMachine_regs] at h0
                 exact hne (BitVec.eq_of_toNat_eq (y := 0) h0))
  · ok_split yA2_1 with di sp k1 k2 l168 l72 l40 zs ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) (696 - 40)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 40) (hi := 696) rfl (by unfold NoWrap; omega)
        (by decide)
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yA2.S1.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by cf_walk hcf hm1 hwf ww
    obtain ⟨htf, hst, -⟩ := tf_of hP hA hcf1 (by reg_auto [hA.rsp]) hf1 (hm1.kept hwf)
      (by rw [hw1 40 (by decide), l40]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.rax)
      (by rw [hw1 72 (by decide), l72]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.r15)
      (by rw [hw1 168 (by decide), l168]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.rbx)
    refine .done _ (.inr ⟨hpc1, htf, BitVec.eq_of_toNat_eq ((hr13.symm.trans (NC7Conds.zero_t hc1.1))), ?_, ?_, ?_,
      hst⟩)
    · show st1.data.regs.get64 .rdi = _
      reg_auto [l24]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hA.r14]
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hA.r15]
  · ok_split yA2_2 with ax bx cx di sp r13 k1 k2 l168 l72 l40 zs ww rg
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 40) (696 - 40)) :=
      hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 40) (hi := 696) rfl (by unfold NoWrap; omega)
        (by decide)
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yA2.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf1 : CallFrame m (G m) (ws74 m g) st1.data := by cf_walk hcf hm1 hwf ww
    obtain ⟨htf, hst, h24⟩ := tf_of hP hA hcf1 (by reg_auto [hA.rsp]) hf1 (hm1.kept hwf)
      (by rw [hw1 40 (by decide), l40]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.rax)
      (by rw [hw1 72 (by decide), l72]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.r15)
      (by rw [hw1 168 (by decide), l168]; simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]; exact hA.rbx)
    have hcom : inW m 0 ≠ 0 := fun h => NC7Conds.zero_f hc1.1 (by rw [hr13, h]; rfl)
    refine .done _ (.inl ⟨hpc1, htf, hcom, by decide, h24, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hst⟩)
    · show st1.data.regs.get64 .rcx = _
      reg_auto []
    · show st1.data.regs.get64 .rax = _
      reg_auto [hA.rbx, hA.r13]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [l56]
    · rw [show 4096 * 0 = 0 from rfl, BitVec.add_zero]
      show st1.data.regs.get64 .r13 = _
      reg_auto [hA.r15]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hA.r12]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hA.r14]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [l24]

/-- **178 to the rows' first lane** (183). -/
theorem t178W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    (st : MachineState) (hA : A178 k m g sP uP st) : Eventually (wstepX Alloc.Reg (Wt m)) (R183 k m g sP uP 0) st := by
  have hP := hpre.toPre
  have hcf := hA.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.tf.rsp]
  have l104 : E.load 0 104 8 = BitVec.ofNat 64 (102400 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB, wsG]))
  ok_split yR30_0 with ax bx di sp k1 k2 mm rg
  walk_leavesWX hp yR30 hwf
    (allWithin_box yR30 yR30_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hA.pc hm [] as
        st1 hm1 hc1 hpc1
  refine .done _ ⟨hpc1, TF.of_eq hA.tf (hm1.dmem_eq hwf mm) hm1.df (by reg_auto [hA.tf.rsp]), hA.row, by decide,
    ?_, ?_, ?_, ?_, hm1.dmem_eq hwf mm ▸ hA.st0⟩
  · show st1.data.regs.get64 .rax = _
    reg_auto []
  · rw [show 4096 * 0 = 0 from rfl, BitVec.add_zero]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hA.r15]
  · rw [show 8 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .rdi = _
    reg_auto [l104, hA.rdi]
  · show st1.data.regs.get64 .r14 = _
    reg_auto [hA.r14]

end

end X86.Pilot.NC7Steps7

end

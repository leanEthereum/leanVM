module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps12
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps12`

`k150` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps12

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps11 X86.Pilot.NC7Facts4
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **150 to the next block, lane or the inputs' end**. -/
theorem k150W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w : Nat} (st : MachineState) (hK : K150 k m g sP uP l w st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => K121 k m g sP uP l (w + 1) st' ∨ K111 k m g sP uP (l + 1) st' ∨
      A238 k m g sP uP st') st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  have hl := hK.l25
  have hw := hK.w8
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hsB := hK.tf.sB
  have hsG := s_frame hP hsB
  have hsnw := hsB.nw
  unfold NoWrap at hsnw
  have hc : (sP + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat = sP.toNat + (4096 * l + 8 * w) :=
    toNat_add_ofNat _ _ (by omega)
  have hmC : Mapped st.data.dmem (sP + BitVec.ofNat 64 (4096 * l + 8 * w)) 4040 := hsB.map.shift (by omega)
  let E := Env.ofMachine st.data [(G m, 41720), (sP + BitVec.ofNat 64 (4096 * l + 8 * w), 4040)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SCol .r13) st.data := by match_auto using [SCol] [hK.tf.rsp, hK.r13]
  have l24 : E.load 0 24 8 = inW m 1 := (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w24
  have l32 : E.load 0 32 8 = BitVec.ofNat 64 (w + 1) := (load_eq (r := 0) rfl hmG (by decide)).trans hK.w32
  have l64 : E.load 0 64 8 = BitVec.ofNat 64 (l * (inW m 2).toNat + 512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w64
  have l80 : E.load 0 80 8 = inW m 0 + BitVec.ofNat 64 (8 * (l * (inW m 2).toNat + 512 * g)) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w80
  have l88 : E.load 0 88 8 = BitVec.ofNat 64 (l + 1) := (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w88
  have l96 : E.load 0 96 8 = sP + BitVec.ofNat 64 (4096 * l) := (load_eq (r := 0) rfl hmG (by decide)).trans hK.kl.w96
  walk_leavesWX hp zK92 hwf
    (allWithin_box zK92 zK92_w (r := 1) (lo := 0) (hi := 4040) rfl (by decide) (fun a h1 h2 => covBlk7 (lo := 0)
      (hi := 102400) hsB (Nat.le_refl _) a (by omega_only [h1, hc]) (by omega_only [h2, hc, hl, hw]))) hK.pc hm [] as
          st1 hm1 hc1 hpc1
  · ok_split zK92_0 with ax bx cx di bp sp r9 r13 r15 k1 hcol ww rg
    obtain ⟨htf, hst, hfw⟩ := col_store hP hK hm1 hwf ww rg hcol (by reg_auto [hK.tf.rsp])
    have hne := NC7Conds.neq_t hc1.1
    simp only [Sym.eval] at hne
    rw [l32] at hne
    have hw1 : w + 1 < 8 := by
      have : w + 1 ≠ 8 := fun h => hne (by rw [h])
      omega
    refine .done _ (.inl ⟨hpc1, htf, hK.com, hl, hw1, ⟨(hfw 24 (by decide)).trans hK.kl.w24,
      (hfw 64 (by decide)).trans hK.kl.w64, (hfw 80 (by decide)).trans hK.kl.w80,
      (hfw 88 (by decide)).trans hK.kl.w88, (hfw 96 (by decide)).trans hK.kl.w96, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      hst⟩)
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hK.kl.r12]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hK.kl.r14]
    · show st1.data.regs.get64 .r9 = _
      reg_auto [l32]
    · show st1.data.regs.get64 .rbp = _
      reg_auto [hK.rbp]
    · show st1.data.regs.get64 .rbx = _
      reg_auto [hK.rbx]
    · show st1.data.regs.get64 .r15 = _
      reg_auto [hK.r15]
    · show st1.data.regs.get64 .r13 = _
      reg_auto [hK.r13]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [l24]
  all_goals
    ok_split zK92_1 with ax bx cx di bp sp r9 r13 r15 k1 hcol ww rg
    obtain ⟨htf, hst, hfw⟩ := col_store hP hK hm1 hwf ww rg hcol (by reg_auto [hK.tf.rsp])
    have h8 := NC7Conds.neq_f hc1.2.1
    simp only [Sym.eval] at h8
    rw [l32] at h8
    have hw8 : w + 1 = 8 := ofNat_inj h8 (by omega) (by decide)
    rw [hw8] at hst
    have hst' := Loaded.next hst
  · have hne := NC7Conds.neq_t hc1.1
    simp only [Sym.eval] at hne
    rw [l88] at hne
    have hl1 : l + 1 < 25 := by
      have : l + 1 ≠ 25 := fun h => hne (by rw [h])
      omega
    refine .done _ (.inr (.inl ⟨hpc1, htf, hK.com, hl1, (hfw 24 (by decide)).trans hK.kl.w24, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, hst'⟩))
    · show st1.data.regs.get64 .rcx = _
      reg_auto [l88]
    · rw [show (l + 1) * (inW m 2).toNat = l * (inW m 2).toNat + (inW m 2).toNat from Nat.succ_mul _ _]
      show st1.data.regs.get64 .rax = _
      reg_auto [l80, hK.kl.r14]
    · rw [show (l + 1) * (inW m 2).toNat = l * (inW m 2).toNat + (inW m 2).toNat from Nat.succ_mul _ _]
      show st1.data.regs.get64 .rbx = _
      reg_auto [l64, hK.kl.r14]
    · show st1.data.regs.get64 .r13 = _
      reg_auto [l96]
    · show st1.data.regs.get64 .r12 = _
      reg_auto [hK.kl.r12]
    · show st1.data.regs.get64 .r14 = _
      reg_auto [hK.kl.r14]
    · show st1.data.regs.get64 .rdi = _
      reg_auto [l24]
  · have h25 := NC7Conds.neq_f hc1.1
    simp only [Sym.eval] at h25
    rw [l88] at h25
    have hl1 : l + 1 = 25 := ofNat_inj h25 (by omega) (by decide)
    rw [hl1] at hst'
    exact .done _ (.inr (.inr ⟨hpc1, htf, hst'⟩))

end

end X86.Pilot.NC7Steps12

end

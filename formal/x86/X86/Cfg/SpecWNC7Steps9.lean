module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps9
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps9`

`k111`, `k121` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps9

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4
  X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Facts1
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The committed lane head to its first block** (111 to 121). -/
theorem k111W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l : Nat} (st : MachineState) (hK : K111 k m g sP uP l st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (K121 k m g sP uP l 0) st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hK.tf.rsp]
  have l56 : E.load 0 56 8 = BitVec.ofNat 64 (512 * g) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB, wsG]))
  ok_split yK8_0 with cx bp sp r9 r15 k1 k2 l80 l64 l96 l88 ww rg
  walk_leavesWX hp yK8 hwf
    (allWithin_box yK8 yK8_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hK.pc hm [] as
        st1 hm1 hc1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 64) (104 - 64)) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 41720) (lo := 64) (hi := 104) rfl (by unfold NoWrap; omega)
      (by decide)
  have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
      (loadSym yK8.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
  have hX : ∀ q, InRange (G m + BitVec.ofNat 64 64) (104 - 64) q → InRange (WB m) (WIN + 41712) q :=
    fun q h => fr_in0 hP h (by decide)
  have hcf1 : CallFrame m (G m) (wsB m g sP uP) st1.data := by cf_walk hcf hm1 hwf ww
  have htf := TF.step hP hK.tf hcf1 (by reg_auto [hK.tf.rsp]) hf1 (fun q h => .inl (hX q h)) (hm1.kept hwf)
    (notIn_fr2 hP (by decide) (by decide) (by decide))
  refine .done _ ⟨hpc1, htf, hK.com, hK.l25, by decide, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
    Loaded.keep hP hK.tf.sB hK.st0 hf1 hX⟩
  · rw [fw_keep hP hf1 (by decide) (by decide) (by decide)]
    exact hK.w24
  · rw [hw1 64 (by decide), l64]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.rbx
  · rw [hw1 80 (by decide), l80]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.rax
  · rw [hw1 88 (by decide), l88]
    val_auto [hK.rcx]
  · rw [hw1 96 (by decide), l96]
    simp +zetaDelta only [Sym.eval, Env.ofMachine_regs]
    exact hK.r13
  · show st1.data.regs.get64 .r12 = _
    reg_auto [hK.r12]
  · show st1.data.regs.get64 .r14 = _
    reg_auto [hK.r14]
  · show st1.data.regs.get64 .r9 = _
    reg_auto []
  · rw [show 64 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .rbp = _
    reg_auto [l56]
  · rw [show 64 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .rbx = _
    reg_auto [hK.rbx]
  · rw [show 64 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .r15 = _
    reg_auto [hK.rax]
  · rw [show 8 * 0 = 0 from rfl, Nat.add_zero]
    show st1.data.regs.get64 .r13 = _
    reg_auto [hK.r13]
  · show st1.data.regs.get64 .rdi = _
    reg_auto [hK.rdi]

/-- **The committed block head to its first row** (121 to 137). -/
theorem k121W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w : Nat} (st : MachineState) (hK : K121 k m g sP uP l w st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (K137 k m g sP uP l w 0) st := by
  have hP := hpre.toPre
  have hcf := hK.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hK.tf.rsp]
  ok_split yK85_0 with ax cx dx sp r9 k1 k2 mm rg
  walk_leavesWX hp yK85 hwf
    (allWithin_box yK85 yK85_w (r := 0) (lo := 0) (hi := 41712) rfl (by decide) (covG7 hP)) hK.pc hm [] as
        st1 hm1 hc1 hpc1
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mm
  refine .done _ ⟨hpc1, TF.of_eq hK.tf hd hm1.df (by reg_auto [hK.tf.rsp]), hK.com, hK.l25, hK.w8, by decide,
    ⟨hd ▸ hK.kl.w24, hd ▸ hK.kl.w64, hd ▸ hK.kl.w80, hd ▸ hK.kl.w88, hd ▸ hK.kl.w96, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, fun i' h => absurd h (Nat.not_lt_zero _), hd ▸ hK.st0⟩
  · show st1.data.regs.get64 .r12 = _
    reg_auto [hK.kl.r12]
  · show st1.data.regs.get64 .r14 = _
    reg_auto [hK.kl.r14]
  · show st1.data.regs.get64 .r9 = _
    reg_auto [hK.r9]
  · show st1.data.regs.get64 .rbp = _
    reg_auto [hK.rbp]
  · show st1.data.regs.get64 .rbx = _
    reg_auto [hK.rbx]
  · show st1.data.regs.get64 .r15 = _
    reg_auto [hK.r15]
  · show st1.data.regs.get64 .r13 = _
    reg_auto [hK.r13]
  · show st1.data.regs.get64 .rdi = _
    reg_auto [hK.rdi]
  · rw [show 8 * 0 = 0 from rfl]
    show st1.data.regs.get64 .rdx = _
    reg_auto []
  · rw [Nat.add_zero]
    show st1.data.regs.get64 .rax = _
    reg_auto [hK.rbp]
  · rw [Nat.add_zero]
    show st1.data.regs.get64 .rcx = _
    reg_auto [hK.rbx]

end

end X86.Pilot.NC7Steps9

end

module

public import X86.Pilot.NC7Steps17
public import X86.Pilot.NC7Walks2
public meta import X86.Code.F.New_call_7
public meta import X86.Pilot.NC7Walks
public meta import X86.Pilot.NC7Walks2
public meta import X86.Sym

/-!
# `New_call_7`: the inputs loaded (238) to the output's `calloc` (285)

With `keep` the output's `calloc(2457600, 1)`; else `24 / depth` by `DIV` at 274, then `calloc(102400 (24 / depth),
1)` (`wV`). The other leaves need `depth = 0` or `depth > 24` (`o238`).
-/

namespace X86.Pilot.NC7Steps18

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Walks2
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2
  X86.Pilot.NC7Steps3 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8
  X86.Pilot.NC7Steps16 X86.Pilot.NC7Steps17 X86.Pilot.NC7Facts3

@[expose] public section

theorem lY2 : LO2 = yO.S2 := by rw [LO2, yO]; rfl

theorem dY : divState .W32 .rcx yO.S2 = some SV := by
  rw [← lY2]; exact getD_of_isSome dV_some

theorem sub_val : ∀ d < 25, BitVec.ofNat 64 24 - BitVec.ofNat 64 d = BitVec.ofNat 64 (24 - d) := by
  decide +kernel

theorem len_keep {m : MachineData} (h : keepOf m = true) : lenOf m = 307200 := by
  unfold lenOf outLen
  rw [h]
  rfl

theorem len_nk {m : MachineData} (h : keepOf m = false) : lenOf m = 12800 * (24 / depthOf m) := by
  unfold lenOf outLen
  rw [h]
  rfl

variable [Host] [AllocModel]

/-- The walks' frame writes before the output's `calloc`: below the return address, not `keep`'s byte. -/
theorem lim3 {m : MachineData} (hpre : Pre m) :
    (∀ q, (∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 32, 40), (0, 64, 72)],
      InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) q) → InRange (WB m) (WIN + 41712) q) ∧
    ¬(∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat)), (0, 32, 40), (0, 64, 72)],
      InRange (G m + BitVec.ofNat 64 p.2.1) (p.2.2 - p.2.1) (G m + BitVec.ofNat 64 23)) := by
  refine ⟨fun q ⟨p, hp, h⟩ => ?_, fun ⟨p, hp, h⟩ => ?_⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  · rcases hp with rfl | rfl | rfl
    · exact fr_in0 hpre h (by decide)
    · exact fr_in0 hpre h (by decide)
    · exact fr_in0 hpre h (by decide)
  · rcases hp with rfl | rfl | rfl
    · exact notIn_fr2 hpre (by decide) (by decide) (by decide) h
    · exact notIn_fr2 hpre (by decide) (by decide) (by decide) h
    · exact notIn_fr2 hpre (by decide) (by decide) (by decide) h

/-- **238 to the output's `calloc`**, back at 285. -/
theorem o238 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    (st : MachineState) (hA : A238 k m g sP uP st)
    (hca : Spec (Labels.label "calloc") CallocPre (MallocKit.NonNull CallocPost)) :
    Eventually (step1 Host.exe) (fun st' => ∃ oP, A285 k m g sP uP oP st') st := by
  have hP := hpre.toPre
  have hcf := hA.tf.cf
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  have hd1 := hP.d1
  have hd24 := hP.d24
  obtain ⟨hlX, hl23⟩ := lim3 hP
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) (Host.addrOf (k + 285)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [hA.tf.rsp]
  have l112 : E.load 0 112 8 = BitVec.ofNat 64 (depthOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB]))
  have l72 : E.load 0 72 8 = sP := (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsB]))
  have l23 : E.load 0 23 1 = BitVec.ofNat 64 (keepB m).toNat :=
    (load_eqN (r := 0) rfl hmG (by decide)).trans (wordN1_of hA.tf.keep)
  have hdN : ((Sym.load 0 112 8).eval E).toNat = depthOf m := by
    show (E.load 0 112 8).toNat = _
    rw [l112, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have h24 : ((Sym.lit 24).eval E).toNat = 24 := rfl
  refine walk_then hp yO hwf (by simp only [AllOf, Stop.RetOk, and_true, true_and]; exact ⟨rfl, rfl⟩) hA.pc hm ?_
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp only at hm1 hc1 hpc1
    simp only [Stop.Ok] at hpc1
  all_goals try (exfalso
                 first
                 | (have h0 := NC7Conds.zero_t hc1.1; rw [hdN] at h0; exact Nat.pos_iff_ne_zero.mp hd1 h0)
                 | (have h0 := NC7Conds.and_t hc1.1; rw [hdN, h24] at h0; exact absurd hd24 (Nat.not_le.mpr h0))
                 | (have h0 := NC7Conds.nult_f hc1.1; rw [hdN, h24] at h0; exact absurd hd24 (Nat.not_le.mpr h0)))
  · -- `24 / depth` by `DIV`, then the output's `calloc`.
    have hkf : keepOf m = false := by
      have := keep_c l23 hc1.2.2.2.1
      simpa only [Bool.not_true] using this
    ok_split yO_2 with ax bx cx dx bp sp r12 r15 k1 k2 w64 ww rg
    obtain ⟨d1, pc1⟩ := st1
    subst hpc1
    have hdp : (divD .W32 .rcx :: b52.drop 3).IsInfixAt Host.prog (k + 274) :=
      List.IsInfixAt.trans (List.IsInfixAt.trans
        (show (divD .W32 .rcx :: b52.drop 3).IsInfixAt b52 2 from ⟨[], rfl⟩) b52_in_code (List.cons_ne_nil _ _))
        hp.1 (List.cons_ne_nil _ _)
    have hcx : d1.regs.get64 .rcx = BitVec.ofNat 64 (depthOf m) := (reg_of hm1 cx).trans l112
    refine Eventually.bind (div_ok rfl hdp hwf hm1 dY ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
    · rw [get_low, show d1.regs.get64 .rdx = _ from reg_of hm1 dx]
      rfl
    · rw [get_low, hcx]
      simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
      omega
    walk_leaves hp wV hwf hpc2 hm2 [] as st3 hm3 hc3 hpc3
    ok_split wV_0 with di si sp3 bx3 bp3 r123 r153 k3 ra3 w32 w643 ww3 rg3
    have hd32 : ((Sym.load 0 112 8).eval E).toNat < 2 ^ 32 := by rw [hdN]; omega
    have hseg := seg_val (depthOf m) (by omega) hd1
    have hsE : segS.eval E = BitVec.ofNat 64 24 / BitVec.ofNat 64 (depthOf m) := by
      rw [segS_eval hd32]
      exact congrArg (fun x => BitVec.ofNat 64 24 / x) l112
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st3.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym wV.S0.mem 0 o 8).eval E :=
      fun o ho => hm3.word hwf (r := 0) (sz := 41720) (by rw [rg3]; rfl) rfl ho
    have hcf0 : CallFrame m (G m) (wsB m g sP uP) st3.data := by cf_walk hcf hm3 hwf ww3
    have hcf1 : CallFrame m (G m) (ws285 m g sP uP) st3.data := by
      refine cf285 hcf0 ?_ ?_
      · rw [hw1 32 (by decide), w32, len_nk hkf]
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [hsE]
        exact hseg.1
      · rw [hw1 64 (by decide), w643, hkf]
        simp only [Bool.false_eq_true, ↓reduceIte, Sym.eval, BinOp.apply, low_W64, ext_W64]
        rw [l112]
        exact sub_val _ (by omega)
    have hfX := X86.Match.sameOutside_lim hm3 hwf ww3 (r := 0) (b := G m) (sz := 41720) rfl
      (by unfold NoWrap; omega) (by decide)
    refine aft (env := E) hP hA hcf1 (by reg_auto []) hfX hlX hl23 (hm3.kept hwf) ?_ ?_ ?_ ?_ ?_ hpc3 hca
    · rw [show reg st3.data .rdi = _ from reg_of hm3 di, show reg st3.data .rsi = _ from reg_of hm3 si, len_nk hkf]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [hsE, hseg.2, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have : 24 / depthOf m ≤ 24 := Nat.div_le_self _ _
      omega
    · rw [show reg st3.data .rbx = _ from reg_of hm3 bx3]
      rfl
    · show st3.data.regs.get64 .r12 = _
      reg_auto [l72]
    · rw [show reg st3.data .r15 = _ from reg_of hm3 r153]
      rfl
    · show st3.data.regs.get64 .rbp = _
      reg_auto []
  · -- `keep`: the output's `calloc(2457600, 1)`.
    have hkt : keepOf m = true := by
      have := keep_c l23 hc1.1
      simpa only [Bool.not_false] using this
    ok_split yO_4 with ax bx si di bp sp r12 r15 k1 k2 ra w32 w64 ww rg
    have hw1 : ∀ o, o + 8 ≤ 41720 → word st1.data.dmem (G m + BitVec.ofNat 64 o) =
        (loadSym yO.S4.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 41720) (by rw [rg]; rfl) rfl ho
    have hcf0 : CallFrame m (G m) (wsB m g sP uP) st1.data := by cf_walk hcf hm1 hwf ww
    have hcf1 : CallFrame m (G m) (ws285 m g sP uP) st1.data := by
      refine cf285 hcf0 ?_ ?_
      · rw [hw1 32 (by decide), w32, len_keep hkt]
        rfl
      · rw [hw1 64 (by decide), w64, hkt]
        rfl
    have hfX := X86.Match.sameOutside_lim hm1 hwf ww (r := 0) (b := G m) (sz := 41720) rfl
      (by unfold NoWrap; omega) (by decide)
    refine aft (env := E) hP hA hcf1 (by reg_auto []) hfX hlX hl23 (hm1.kept hwf) ?_ ?_ ?_ ?_ ?_ hpc1 hca
    · rw [show reg st1.data .rdi = _ from reg_of hm1 di, show reg st1.data .rsi = _ from reg_of hm1 si,
        len_keep hkt]
      simp only [Sym.eval, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceMul]
    · rw [show reg st1.data .rbx = _ from reg_of hm1 bx]
      rfl
    · show st1.data.regs.get64 .r12 = _
      reg_auto [l72]
    · rw [show reg st1.data .r15 = _ from reg_of hm1 r15]
      rfl
    · show st1.data.regs.get64 .rbp = _
      reg_auto []

end

end X86.Pilot.NC7Steps18

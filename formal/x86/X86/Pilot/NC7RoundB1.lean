module

public import X86.Pilot.NC7Round9

/-!
# `New_call_7`: the round against `depth` (533 to 306 or the output loop's head)

At 533 (not `keep`) the binary takes `r % depth`, by `divl` (both below `2 ^ 32`; the `divq` path and the
`depth = 0` paths are refuted). A remainder: the latch (`N306`). None: the output loop's head with lane 0 (`U551`).
-/

namespace X86.Pilot.NC7RoundB1

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_7 X86.Pilot.NC7Walks X86.Pilot.NC7Walks2
  X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps17
  X86.Pilot.NC7Steps18 X86.Pilot.NC7Steps19 X86.Pilot.NC7Facts3 X86.Pilot.NC7Round1 X86.Pilot.NC7Round2

@[expose] public section

/-! ## Division facts -/

theorem div_up_dvd {r d : Nat} (hd : 1 ≤ d) (h : r % d = 0) : (r + d - 1) / d = r / d := by
  have h1 := Nat.div_add_mod r d
  have h2 := Nat.mul_comm (r / d) d
  have h3 := Nat.add_mul (r / d) 1 d
  apply Nat.div_eq_of_lt_le <;> omega

theorem div_up_ndvd {r d : Nat} (hd : 1 ≤ d) (h : r % d ≠ 0) : (r + 1 + d - 1) / d = (r + d - 1) / d := by
  have h1 := Nat.div_add_mod r d
  have h2 := Nat.mul_comm (r / d) d
  have h3 := Nat.add_mul (r / d + 1) 1 d
  have h4 := Nat.add_mul (r / d) 1 d
  have h5 := Nat.mod_lt r (show 0 < d by omega)
  have e1 : (r + 1 + d - 1) / d = r / d + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  have e2 : (r + d - 1) / d = r / d + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [e1, e2]

theorem div_up_next {r d : Nat} (hd : 1 ≤ d) (h : r % d = 0) : (r + 1 + d - 1) / d = r / d + 1 := by
  have h1 := Nat.div_add_mod r d
  have h2 := Nat.mul_comm (r / d) d
  have h3 := Nat.add_mul (r / d + 1) 1 d
  have h4 := Nat.add_mul (r / d) 1 d
  apply Nat.div_eq_of_lt_le <;> omega

/-- `(r | d) >> 32` is zero for `r, d ≤ 24`: the `divl` path. -/
theorem shr_or : ∀ a < 25, ∀ b < 25,
    BinOp.apply .shr .W64 (BinOp.apply .or .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) (BitVec.ofNat 64 32) = 0 := by
  decide +kernel

variable [Labels] {E : Env} {x : Sym}

theorem nz_t (h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0))).eval E = true) : (x.eval E).toNat ≠ 0 :=
  NC7Conds.zero_f (by
    change (!(SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E) = true at h
    simpa only [Bool.not_eq_true'] using h)

theorem nz_f (h : (SBool.not (.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0))).eval E = false) : (x.eval E).toNat = 0 :=
  NC7Conds.zero_t (by
    change (!(SBool.cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)).eval E) = false at h
    simpa only [Bool.not_eq_false'] using h)

end

@[expose] public section

variable [XHost] [AllocModel]

/-- **533**: the latch (`depth ∤ r`) or the output loop's head (`depth ∣ r`). -/
theorem m533 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {g : Nat} {sP uP oP : BitVec 64}
    {r : Nat} (st : MachineState) (hM : M533 k m g sP uP oP r st) :
    Eventually stepX (fun st' => N306 k m g sP uP oP r st' ∨ U551 k m g sP uP oP r 0 st') st := by
  have hP := hpre.toPre
  have htf := hM.rf.tf
  have hcf := htf.cf
  have hrl := hM.rl
  have hd1 := hP.d1
  have hd24 := hP.d24
  have hl24 := NC7Steps20.last_le m
  obtain ⟨hmG, hnG⟩ := mapG hP hcf.kept
  unfold NoWrap at hnG
  let E := Env.ofMachine st.data [(G m, 41720)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by match_auto using [SF] [htf.rsp]
  have l112 : E.load 0 112 8 = BitVec.ofNat 64 (depthOf m) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans (hcf.word_at (by simp [wsR, wsB]))
  have hdN : ((Sym.load 0 112 8).eval E).toNat = depthOf m := by
    show (E.load 0 112 8).toNat = _
    rw [l112, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have x10 : E.regs .r10 = BitVec.ofNat 64 r := hM.r10
  have hr10 : (E.regs .r10).toNat = r := by
    rw [x10, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hsh : (Sym.bin .shr .W64 (.bin .or .W64 (.reg .r10) (.load 0 112 8)) (.lit 32)).eval E = 0 := by
    show BinOp.apply .shr .W64 (BinOp.apply .or .W64 (E.regs .r10) (E.load 0 112 8)) (BitVec.ofNat 64 32) = 0
    rw [x10, l112]
    exact shr_or r (by omega) _ (by omega)
  walk_leaves hp wM hwf hM.pc hm [] as st1 hm1 hc1 hpc1
  all_goals first
    | (exfalso; have h0 := NC7Conds.zero_t hc1.2.1; rw [hdN] at h0; omega)
    | (exfalso; have h := NC7Conds.toNat_ne (NC7Conds.eq_f hc1.1); rw [hsh] at h; exact h rfl)
    | skip
  -- `r % depth` by `divl` at 589
  ok_split wM_1 with ax dx cx sp
  rw [lM2] at ax dx cx sp
  obtain ⟨d1, pc1⟩ := st1
  dsimp only at hm1 hpc1
  subst hpc1
  have hdp : (divD .W32 .rcx :: b118.drop 4).IsInfixAt Host.prog (k + 589) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans
      (show (divD .W32 .rcx :: b118.drop 4).IsInfixAt b118 3 from ⟨[], rfl⟩) b118_in_code
        (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  have hcx : d1.regs.get64 .rcx = BitVec.ofNat 64 (depthOf m) := (reg_of hm1 cx).trans l112
  refine Eventually.bind (div_ok rfl hdp hwf hm1 dMl ?_ ?_) fun st2 ⟨hm2, hpc2⟩ => ?_
  · rw [get_low, show d1.regs.get64 .rdx = _ from reg_of hm1 dx]
    rfl
  · rw [get_low, hcx]
    simp only [low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits]
    omega
  have hmod : (modlS.eval E).toNat = r % depthOf m := by
    rw [modlS_eval (by rw [hr10]; omega) (by rw [hdN]; omega)]
    show (E.regs .r10 % E.load 0 112 8).toNat = _
    rw [x10, l112, BitVec.toNat_umod, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show r < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show depthOf m < 2 ^ 64 by omega)]
  walk_leaves hp wMl hwf hpc2 hm2 [] as st3 hm3 hc3 hpc3
  all_goals
    ok_split wMl_0 with dx3 sp3 k3 mm3 rg3
    have hd3 : st3.data.dmem = st.data.dmem := hm3.dmem_eq hwf mm3
    have hsp3 : rspOf st3.data = G m + BitVec.ofNat 64 8 := by reg_auto [htf.rsp]
    have hrf3 : RF m g sP uP oP st3.data := RF.of_eq hM.rf hd3 hm3.df (by rw [hsp3, htf.rsp])
    have hk : ∀ q, q ∈ [Reg64.rbx, .rbp, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] →
        st3.data.regs.get64 q = st.data.regs.get64 q := fun q hq => reg_all hm3 k3 hq
  · -- `depth ∤ r`: the latch
    have hnd : r % depthOf m ≠ 0 := by have := nz_t (x := modlS) hc3.1; rwa [hmod] at this
    have hat : atOf m (r + 1) = atOf m r := by
      simp only [atOf, hM.nk, Bool.false_eq_true, ↓reduceIte]
      rw [div_up_ndvd hd1 hnd]
    refine .done _ (.inl ⟨hpc3, hrf3, hrl, by rw [hd3]; exact hM.w80, by rw [hd3]; exact hM.w96, ?_, ?_,
      by rw [hd3]; exact hM.sat, ?_⟩)
    · rw [hat]
      exact (hk .r14 (by simp)).trans hM.r14
    · exact (hk .rbp (by simp)).trans hM.rbp
    · rw [hd3]
      have h := hM.out
      simp only [wrOf, hM.nk, Bool.false_eq_true, ↓reduceIte]
      rw [hat]
      exact h
  · -- `depth ∣ r`: 548, then the output loop's head
    have hdv : r % depthOf m = 0 := by have := nz_f (x := modlS) hc3.1; rwa [hmod] at this
    have hat : atOf m r = 12800 * (r / depthOf m) := by
      simp only [atOf, hM.nk, Bool.false_eq_true, ↓reduceIte]
      rw [div_up_dvd hd1 hdv]
    obtain ⟨hmG3, -⟩ := mapG hP hrf3.tf.cf.kept
    let E3 := Env.ofMachine st3.data [(G m, 41720)] (fun _ => 0) 0
    have hwf3 : E3.WF := by env_auto
    have hm3' : Match E3 SF st3.data := by match_auto using [SF] [hsp3]
    walk_leaves hp yU0 hwf3 hpc3 hm3' [] as st4 hm4 hc4 hpc4
    ok_split yU0_0 with sp4 r134 ka4 kb4 mm4 rg4
    have hd4 : st4.data.dmem = st3.data.dmem := hm4.dmem_eq hwf3 mm4
    have hsp4 : rspOf st4.data = G m + BitVec.ofNat 64 8 := by reg_auto [hsp3]
    have hk4 : ∀ q, q ∈ [Reg64.r8, .r9, .r10, .r11, .r12, .r14, .r15] →
        st4.data.regs.get64 q = st3.data.regs.get64 q := fun q hq => reg_all hm4 kb4 hq
    refine .done _ (.inr ⟨hpc4, ⟨RF.of_eq hrf3 hd4 hm4.df (by rw [hsp4, hsp3]), hrl, hM.nk, hdv,
      by rw [hd4, hd3]; exact hM.w80, by rw [hd4, hd3]; exact hM.w96, ?_, by rw [hd4, hd3]; exact hM.sat, ?_⟩,
      by decide, ?_, ?_, ?_⟩)
    · show st4.data.regs.get64 .rbp = _
      rw [reg_all hm4 ka4 (by simp)]
      exact (hk .rbp (by simp)).trans hM.rbp
    · rw [hd4, hd3, Nat.mul_zero, Nat.add_zero, ← hat]
      exact hM.out
    · show st4.data.regs.get64 .r13 = _
      rw [reg_of hm4 r134]
      rfl
    · show st4.data.regs.get64 .r12 = _
      rw [hk4 .r12 (by simp), hk .r12 (by simp), Nat.mul_zero]
      exact hM.r12.trans (BitVec.add_zero _).symm
    · show st4.data.regs.get64 .r14 = _
      rw [hk4 .r14 (by simp), hk .r14 (by simp), Nat.mul_zero, Nat.add_zero, ← hat]
      exact hM.r14

end

end X86.Pilot.NC7RoundB1

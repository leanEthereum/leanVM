module

public import X86.Pilot.NewCall0CSteps13
public import X86.Pilot.NewCall0CBdK
import all X86.Pilot.NewCall0CW1572
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the bus's depth (1572 at 5)

`s1572_5`: the last rows term, then the depth `log2_ceil(rows)`: 64 fails the replay (to the heights' free); else
the depth stored at frame 80 and `grind_check(grinding_bits(1 << depth))`, its result the bus's prefix `rp5`.
`s1572`: the loop's iterations.
-/

namespace X86.Pilot.NewCall0CSteps14

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1563 X86.Pilot.NewCall0CW1572 X86.Pilot.NewCall0CW1296 X86.Pilot.NewCall0CModel
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0CSteps12 X86.Pilot.NewCall0CSteps13

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem bsum_ge (P : CP) : 3 ≤ bsum P 6 := by
  have := Nat.one_le_two_pow (n := annLo P.z 0)
  have := Nat.one_le_two_pow (n := Nat.log2 P.bl - 4)
  unfold bsum
  omega

/-- **Iteration 5** of the bus's rows' loop: the depth. -/
theorem s1572_5 {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label X86.Code.F.Grind_check.sym) GrindCheck.PreImg RVGrind.Post2) {m : MachineData}
    (hpre : Pre m) (hc : PC m) {i : Nat} {d0 : DataMem} {st : MachineState} (h0 : M0 m i d0)
    (hX : X1572 k m i d0 5 st) :
    Eventually (stepX) (fun st => X1572 k m i d0 (5 + 1) st ∨ X1615 k m i d0 st ∨ X1612 k m i d0 st) st := by
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rdi, 48), (KeccakF.tbl pbL, 48)] (fun _ => 0)
    (Host.addrOf (k + 1612)).toBitVec
  have hwf : E.WF := env1572 hpre hc hX _
  have hm : Match E S1572_5 st.data := m1572 hpre hX _
  have ha : (acc2S 40).eval E = BitVec.ofNat 64 (bsum (cIn m i) 6) := acc1572 hpre hc h0 hX _
  have hs := hX.hs
  have hb6 := bsum_le hs.lm.2 hs.lb.2 hs.ck (c := 6) (Nat.le_refl 6)
  have hlt : bsum (cIn m i) 6 < 2 ^ 64 := by omega
  have h3 := bsum_ge (cIn m i)
  have hdp : busDepth (szOf m i) = lc (bsum (cIn m i) 6) := by rw [busDepth, busRows_szOf]
  obtain ⟨y, hy, hT⟩ := hX.tm
  ok_split w1572_5_ok with kp0 r150 sp0 r130 r140 mem0 rg0 kp1 di1 sp1 r131 r141 r151 si1 ra1 w801 ww1 rg1
  walk_open hp w1572_5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- depth 64: the heights' free
    have h := hc1.1
    change (SBool.cmp .eq .W64 (.un .lzcnt .W64 (satS (acc2S 40))) (.lit 0)).eval E = true at h
    have hd := lz_true ha hlt h
    have hn : ¬busDepth (szOf m i) < 64 := by rw [hdp, hd]; omega
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    exact .done _ (.inr (.inl (x1615_nr hs hX.cb hpc1 he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      ((reg_of hm1 r130).trans (eval_ptr rfl 1247)) (reg_all hm1 kp0 (q := .rbp) (by simp))
      (reg_all hm1 kp0 (q := .rbx) (by simp)) ((reg_all hm1 kp0 (q := .rdi) (by simp)).trans hX.rdi)
      (chRes_none (hs.rpl_deep hy hn)))))
  · -- depth below 64: `grind_check(grinding_bits(1 << depth))`
    have h := hc1.1
    change (SBool.cmp .eq .W64 (.un .lzcnt .W64 (satS (acc2S 40))) (.lit 0)).eval E = false at h
    have hd := lz_false ha hlt h
    have hD : (lcS (acc2S 40)).eval E = BitVec.ofNat 64 (lc (bsum (cIn m i) 6)) := by
      rw [lcS_eval, ha, ofNat_lt hlt]
    have hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (RVKc.grindingBits (2 ^ busDepth (szOf m i))) :=
      (reg_of hm1 si1).trans (by rw [gbS_eval ha (by omega) hlt hD hd, hdp, gb_pow _ hd])
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hr0 : w1572_5.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have h80 : word st1.data.dmem (R m + BitVec.ofNat 64 80) = BitVec.ofNat 64 (busDepth (szOf m i)) := by
      rw [Sym.Match.word hm1 hwf hr0 rfl (by decide), w801, hD, hdp]
    have hb : RVKc.grindingBits (2 ^ busDepth (szOf m i)) < 256 := by rw [hdp, gb_pow _ hd]; omega
    refine gr_call hgr hpre hc h0 hX.cb hT (lim := [(0, 8, 16), (0, 80, 88)]) (by decide) hf1 (hm1.kept hwf) hm1.df
      ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (eval_ptr rfl 1232)) hsi hb hpc1
      fun st2 hpc2 hB2 hcs hf2 hf12 hk2 hlv2 hok her => .done _ (.inr (.inr ⟨hpc2, hB2,
        (hcs .r13 rfl).trans ((reg_of hm1 r131).trans (eval_ptr rfl 1247)),
        (hcs .r14 rfl).trans ((reg_of hm1 r141).trans (eval_ptr rfl 1232)),
        (hcs .rbp rfl).trans ((reg_all hm1 kp1 (q := .rbp) (by simp)).trans hX.rbp),
        fun y5 hy5 => ?_, fun hn => ?_, ⟨y, hy⟩, by rw [hdp]; exact hd,
        (hcs .r15 rfl).trans ((reg_of hm1 r151).trans ha), ?_, hs.keep8 hpre hX.cb hf2
          (fun q hq => hq.elim (fun h => by have := inLim2 h; omega) (fun h => by unfold SkW at h; omega)) hk2 hlv2
          ((hcs .rbx rfl).trans (reg_all hm1 kp1 (q := .rbx) (by simp)))
          ((hcs .rbp rfl).trans (reg_all hm1 kp1 (q := .rbp) (by simp)))
          ((hcs .r12 rfl).trans (reg_all hm1 kp1 (q := .r12) (by simp)))⟩))
    · rw [rp5, hy, Option.bind_some] at hy5
      exact ⟨(hok y5 hy5).1, (hok y5 hy5).2.1⟩
    · rw [rp5, hy, Option.bind_some] at hn
      exact her hn
    · obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
      rw [← h80]
      exact keepW hf12 (by rw [r_off hpre (by omega)]; omega) fun q hq => by
        unfold SkW at hq
        rw [r_off hpre (by omega)]
        omega

/-- **The bus's rows' loop**. -/
theorem s1572 {k : Nat} (hp : Placed code k)
    (hgr : Spec (Labels.label X86.Code.F.Grind_check.sym) GrindCheck.PreImg RVGrind.Post2) : S1572 k := by
  intro m hpre hc i d0 j st h0 hX
  have hj := hX.c6
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s1572_0 hp hpre hc h0 hX
  · exact s1572_1 hp hpre hc h0 hX
  · exact s1572_2 hp hpre hc h0 hX
  · exact s1572_3 hp hpre hc h0 hX
  · exact s1572_4 hp hpre hc h0 hX
  · exact s1572_5 hp hgr hpre hc h0 hX

end

end X86.Pilot.NewCall0CSteps14

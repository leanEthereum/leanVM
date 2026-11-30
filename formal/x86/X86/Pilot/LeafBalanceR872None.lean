module

public import X86.Pilot.LeafBalanceRoundKit
public import X86.Pilot.LeafBalanceL835

/-!
# `prove_balance`: `SplitEq::new` past the last round (872 to 911)

Past the last round walk `w872` writes `eq = None` (`-1` at 1816), its null reference at 632, the span at 640, `j` at
16 and `chi`'s pointer at 56, and goes to the spare buffers' loop at tree 0 (`noneDone`). `jbe_eval`: the branch.
-/

namespace X86.Pilot.LeafBalanceRound

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Code.F.Leaf_prove_balance
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

/-- `jbe` after `cmp b, a` on two registers holding numbers: `a ≤ b`. -/
theorem jbe_eval [Labels] {E : Env} {a b : Reg64} {x y : Nat} (hx : E.regs a = BitVec.ofNat 64 x)
    (hy : E.regs b = BitVec.ofNat 64 y) (hx' : x < 2 ^ 64) (hy' : y < 2 ^ 64) :
    ((SBool.cmp .ult .W64 (.reg a) (.reg b)).or (SBool.cmp .eq .W64 (.reg a) (.reg b))).eval E = decide (x ≤ y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval, hx, hy]
  by_cases h : x ≤ y
  · simp only [h, decide_true, Bool.or_eq_true, beq_iff_eq]
    rcases Nat.lt_or_eq_of_le h with h | h
    · left; simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy']
      exact decide_eq_true h
    · right; rw [h]
  · simp only [h, decide_false, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨?_, fun he => h ?_⟩
    · simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy']
      exact decide_eq_false (by omega)
    · have := congrArg BitVec.toNat he
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at this
      omega

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- `w872`'s writes past the last round. -/
def limN : List (Nat × Nat × Nat) := [(0, 48, 56), (0, 88, 96), (0, 664, 680), (0, 1848, 1856)]

/-- **Past the last round**: the spare buffers' loop at tree 0, `eq = None`. -/
theorem noneDone (hK : 32 ≤ K) (hpre : Pre C I K m) {al : List V} {be : V} {point : List V}
    {ls : List (List (List V × Ones))} {lam : V} {j : Nat} {r : Option V} {L : LSt} {chi : List V}
    {st st1 : MachineState} (h : CS C I k K m al be point ls lam j r L chi st) (hj : point.length ≤ j)
    (hpc1 : st1.pc = Host.addrOf (k + 911)) (hf1 : SameOutside st.data.dmem st1.data.dmem (FW m limN))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hrsp1 : rspOf st1.data = B m)
    (hrbp1 : reg st1.data .rbp = reg st.data .rbp) (hdf1 : st1.data.df = st.data.df)
    (h13 : reg st1.data .r13 = BitVec.ofNat 64 160) (h12 : reg st1.data .r12 = BitVec.ofNat 64 0)
    (h14 : reg st1.data .r14 = reg st.data .r14) (w16 : word st1.data.dmem (fa m 16) = BitVec.ofNat 64 j)
    (w56 : word st1.data.dmem (fa m 56) = reg st.data .r15) (w632 : word st1.data.dmem (fa m 632) = 0#64)
    (w640 : word st1.data.dmem (fa m 640) = 32#64)
    (w1816 : word st1.data.dmem (fa m 1816) = BitVec.ofNat 64 (2 ^ 64 - 1)) :
    P911 C I k K m al be point ls lam j r L chi 0 st1 := by
  have hbd := h.bd
  have hlim : limOk limN = true := by decide
  have hlR : limR limN = true := by decide
  have hX : ∀ q, FW m limN q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq => fw_stack hpre hK hlim hq
  have hb1 : Body K m st1 := LeafBalanceStepKit.Body.stackOnly hpre hbd hX hf1 hk1 (fw_sv hpre hK hlim)
    (fw_fix hpre hK hlim) hrsp1 (hrbp1.trans hbd.rbp) (hdf1.trans hbd.df)
  have hpsA : ∀ q, PsBytes st.data.dmem (psR m) q → st1.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq => hf1 q fun hx => (hbd.psS q hq).2.1 (hX q hx)
  have hl : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => LeafBalanceStepKit.stack_notBase hpre (hX _ hx) (inRange_add base_nw hi)
  have hh : ∀ q, InRange (at' (psR m) 232) 48 q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hf1 q fun hx => LeafBalanceStepKit.stack_notPs hpre (hX q hx) (StackOpenPs.inR_shift hq (by decide))
  have hown := own_cs h.own
  obtain ⟨hrc, hrcE, hagL⟩ := RC.keep hpre (RC.ofCS h) hb1 hown hf1 (fun q hq => .inl (hX q hq))
    (fun q hq => fw_rc hpre hK hlim hlR hq) (LiveK.of_eq hl) (StackOpenPs.psOf_congr hpsA)
  have kw : ∀ o, o + 8 ≤ 2400 → (∀ i < 8, ¬FW m limN (fa m (o + i))) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o _ hn =>
    hf1.word fun i hi hx => hn i hi (by rw [← fa_add]; exact hx)
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  have nF : ∀ o, (o + 8 ≤ 16 ∨ (24 ≤ o ∧ o + 8 ≤ 56) ∨ (64 ≤ o ∧ o + 8 ≤ 632) ∨ (648 ≤ o ∧ o + 8 ≤ 1816) ∨
      (1824 ≤ o ∧ o + 8 ≤ 2400)) → ∀ i < 8, ¬FW m limN (fa m (o + i)) := fun o ho i hi ⟨w, hw, a1, a2⟩ => by
    rw [fa_toNat hpre (by omega)] at a1 a2
    simp only [limN, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> simp only [] at a1 a2 <;> omega
  have hsp : ∀ t < 3, VecAt st1.data.dmem (fa m (544 + 24 * t)) 16 ∧
      blkR st1.data.dmem (fa m (544 + 24 * t)) 16 = blkR st.data.dmem (fa m (544 + 24 * t)) 16 := fun t ht => by
    have hmem : blkR st.data.dmem (fa m (544 + 24 * t)) 16 ∈ rcBlks st.data.dmem m ++ spBlks st.data.dmem m :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
    have hv := vec16_keep (h.spare t ht) (fun q hq => hf1 q fun hx => by
        obtain ⟨w, hw, a1, a2⟩ := hx
        rw [inF_iff hpre (by omega)] at hq
        simp only [limN, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp only [] at a1 a2 <;> omega)
      (hagL _ hmem).1 (hagL _ hmem).2
    exact ⟨hv.1, hv.2.2.1⟩
  have hspE : spBlks st1.data.dmem m = spBlks st.data.dmem m := by
    unfold spBlks
    exact List.map_congr_left fun t ht => (hsp t (List.mem_range.mp ht)).2
  have hnot : ¬j < point.length := by omega
  have heq : eqOf point j = none := by simp only [eqOf, hnot, ↓reduceIte]
  have hown1 : Own K m st1.data.dmem (rcBlks st.data.dmem m ++ spBlks st.data.dmem m) :=
    Own.keep hown (fun r hr => (hagL r hr).2) (fun r hr => (hagL r hr).1)
      (fun q hq => (ConstraintsProvePs.psBytes_congr hpsA q).mp hq)
      (fun q hq => (LeafBalanceStepKit.psCap_congr hh q).mp hq)
  refine ⟨hpc1, hrc, by decide, h13, h12, h14.trans h.r14, fun p hp => ?_, ?_, fun t ht => ⟨(hsp t ht).1,
    fun h0 => absurd h0 (Nat.not_lt_zero _)⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact w16
    · show word st1.data.dmem (fa m 56) = _
      rw [w56, h.r15]
      unfold ptrAt
      rw [fa_add]
      exact (kw 384 (by decide) (nF 384 (by omega))).symm
    · simp only [eqRef, hnot, ↓reduceIte]
      exact w632
    · exact w640
  · rw [heq]
    exact w1816
  · rw [heq, hrcE, hspE]
    simpa only [eqBlks, List.append_nil] using hown1

end

end

end X86.Pilot.LeafBalanceRound

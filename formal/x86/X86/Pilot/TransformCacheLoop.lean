module

public import X86.Pilot.TransformCacheRec

/-!
# `transform_in_cache`, the turn's end: the bottom half becomes the next turn's block, or the function returns
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache_c61cfb78
open X86.Pilot.NttButterfly (fwdU fwdV)

@[expose] public section

theorem mul2_add1 (x : BitVec 64) : x * 2#64 + 1#64 = x + x + 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

section
variable [XHostV]

/-- The bottom half, the next turn's block. -/
def cNext (m : MachineData) (j : Nat) (x : BitVec 64) (c : Nat → BitVec 64) : Nat → BitVec 64 :=
  fun i => fwdV (c i) (c (i + hJ m j)) (tw m (layOf m + j) x)

/-- The top half done. -/
theorem AtRec.done' {k : Nat} {m : MachineData} {j : Nat} {x : BitVec 64} {c : Nat → BitVec 64}
    {st : MachineState} (hA : AtRec k m j x c st) :
    ∀ i < oJ m j + hJ m j, word st.data.dmem (blkAt m i) = T m i := by
  intro i hi
  rcases Nat.lt_or_ge i (oJ m j) with h | h
  · exact hA.done i h
  · have hc := hA.cur (i - oJ m j) (by omega)
    rw [show oJ m j + (i - oJ m j) = i by omega, show rOf m - j = rOf m - j - 1 + 1 by have := hA.lt; omega,
      tic_top _ _ _ _ _ _ (by show i - oJ m j < hJ m j; omega)] at hc
    rw [hc, show i = oJ m j + (i - oJ m j) by omega, hA.top _ (by omega), show oJ m j + (i - oJ m j) - oJ m j =
      i - oJ m j by omega]
    rfl

/-- The model on the bottom half. -/
theorem AtRec.cur' {k : Nat} {m : MachineData} {j : Nat} {x : BitVec 64} {c : Nat → BitVec 64}
    {st : MachineState} (hA : AtRec k m j x c st) :
    ∀ i < hJ m j, T m (oJ m j + hJ m j + i) =
      tic (tw m) (nnOf m) (rOf m - j - 1) (layOf m + j + 1) (x + x + 1) (cNext m j x c) i := by
  intro i hi
  have hc := hA.cur (hJ m j + i) (by omega)
  rw [show rOf m - j = rOf m - j - 1 + 1 by have := hA.lt; omega] at hc
  rw [Nat.add_assoc, hc]
  exact tic_bot _ _ _ _ _ _ i

theorem loopStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} {x : BitVec 64}
    {c : Nat → BitVec 64} (st : MachineState) (hA : AtRec k m j x c st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ Head k m (j + 1) (x + x + 1#64) (cNext m j x c) st') st := by
  obtain ⟨hkm, hkn⟩ := frame_ok hpre hA.cf.kept
  have ⟨_, hn2, hn3⟩ := turn_nat hpre hA.lt
  have hjr := hA.lt
  have hlen := hpre.lenLt
  let E := Env.ofMachine st.data [(Bm m, 96)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hkm, hkn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SL st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
  ok_split wC_ok with hbx0 hbp0 hsp0 hkp0 hmem0 hr0 hsp1 hpop1 hmem1 hr1
  have hc : ∀ b : Bool, (SBool.cmp .ult .W64 (.reg .r12) (.reg .r13)).eval E = b → (b = true ↔ j + 1 < rOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .r12).eval E = _ from hA.r12, show (Sym.reg .r13).eval E = _ from hA.r13,
      ← hJ_last hpre hjr]
    simp only [decide_eq_true_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by simp only [Width.bits]; omega), Nat.mod_eq_of_lt (by simp only [Width.bits]; omega)]
  have hwBm : ∀ o, o + 8 ≤ 96 → word st.data.dmem (Bm m + BitVec.ofNat 64 o) = E.load 0 o 8 := fun o ho =>
    (load_eq (r := 0) rfl hkm ho).symm
  refine walk_then hp wC hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hcs, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hcs, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- The next turn.
    have hj1 := (hc _ hcs.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem0
    have kp : ∀ q ∈ [Reg64.r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp0 q hq))
    have hnx := turn_next hj1
    have hoN := oJ_next hpre hjr
    refine ⟨hpc', hj1, ?_, ?_, ?_, ?_, ?_, (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 16),
      ⟨fun p hp => by rw [hd]; exact hA.cf.words p hp, hm'.df.trans hA.cf.df, hd ▸ hA.cf.kept⟩,
      fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, hd ▸ hA.frame⟩
    · rw [hm'.regs .rbx _ hbx0]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show E.regs .rbx = _ from hA.rbx, mul2_add1]
    · rw [kp .r13 (by simp), hA.r13, hnx]
    · rw [hm'.regs .rbp _ hbp0, show (Sym.load 0 32 8).eval E = E.load 0 32 8 from rfl, ← hwBm 32 (by omega),
        hA.bot, hoN]
    · rw [kp .r14 (by simp), hA.r14]; rfl
    · rw [kp .r15 (by simp)]; exact hA.r15
    · rw [hd]; exact hA.done' i (by omega)
    · rw [hd, hoN]; exact hA.btm i (by omega)
    · rw [hoN, show rOf m - (j + 1) = rOf m - j - 1 from rfl, show layOf m + (j + 1) = layOf m + j + 1 from rfl]
      exact hA.cur' i (by omega)
  · -- The return.
    have hj1 : ¬ j + 1 < rOf m := fun h => by have := (hc _ hcs.1).mpr h; simp at this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem1
    have hlast : rOf m - j - 1 = 0 := by omega
    refine ⟨exit_ret (r := 0) rfl hkm (o := 88) (by decide) (hA.cf.word_at (by simp [ws])) hpc',
      exit_rsp hm' rfl hsp1 (k := 96) (by rw [← fk m, BitVec.add_assoc]; rfl), fun i hi => ?_, hd ▸ hA.frame,
      exit_saved hm' rfl hkm hpop1 (fun p hp => ?_) (fun q hq hn => ?_), hd ▸ hA.cf.kept, hm'.df.trans hA.cf.df⟩
    · rw [hd]
      rcases Nat.lt_or_ge i (oJ m j + hJ m j) with h | h
      · exact hA.done' i h
      · have := hA.cur' (i - (oJ m j + hJ m j)) (by omega)
        rw [show oJ m j + hJ m j + (i - (oJ m j + hJ m j)) = i by omega, hlast] at this
        rw [this, show i = oJ m j + hJ m j + (i - (oJ m j + hJ m j)) by omega, hA.btm _ (by omega)]
        simp only [tic, cNext, Nat.add_sub_cancel_left]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, hA.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp) hn

end

end

end X86.Pilot.TransformCache

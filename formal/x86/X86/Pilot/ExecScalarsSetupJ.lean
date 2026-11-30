module

public import X86.Pilot.ExecScalarsSetupKit
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: entry `j`'s name against entry `i`'s length (`JOk`)

`wJ` from 31: the lengths differ, then the next `j` (31), the next `i` (22) or the end (50); the lengths equal, the
bytes' loop (37) with the two names' pointers.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **Entry `j`'s name against entry `i`'s length** (`JOk`). -/
theorem jOk {k : Nat} (hp : Placed code k) : JOk k := by
  intro m i j st he hA
  have hP := hA.pro
  have hl := hA.lt
  have hnw := he.wit.nw
  have hn : nStreams m < 2 ^ 64 := BitVec.isLt _
  obtain ⟨eJ, hmJ, hnwJ, hagJ⟩ := entOk he hP (i := j) (by omega)
  obtain ⟨eI, hmI, hnwI, hagI⟩ := entOk he hP hl.2
  have hmI' : Mapped st.data.dmem (entA m i) 16 := hmI.mono (by decide)
  have hnwI' : NoWrap (entA m i) 16 := by unfold NoWrap at hnwI ⊢; omega
  let E := Env.ofMachine st.data [(entA m j, 24), (entA m i, 16)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hmJ, hnwJ⟩, ⟨hmI', hnwI'⟩, trivial⟩ ?_
    refine List.pairwise_pair.mpr ?_
    show Apart (entA m j) 24 (entA m i) 16
    unfold Apart
    omega
  have hrsi : st.data.regs.get64 .rsi = entA m j := hA.rsi
  have hrdx : st.data.regs.get64 .rdx = entA m i := hA.rdx
  have hm : Match E SJ st.data := by
    match_with using [SJ] [] []
  have hL16 : E.load 0 16 8 = word m.dmem (at' (entA m j) 16) := by
    rw [load_eq (r := 0) rfl hmJ (by decide)]
    exact hagJ.atR (o := 16) (by decide)
  have cA := c48 (E := E) (w := wit m) (i := i) (j := j) hrsi hrdx hl.1 (by omega)
  have cL : (SBool.cmp .eq .W64 (.load 0 16 8) (.reg .r13)).eval E = decide (nameL m j = nameL m i) := by
    refine cEq ?_ ?_
    · show (E.load 0 16 8).toNat = _
      rw [hL16]
      rfl
    · show (st.data.regs.get64 .r13).toNat = _
      rw [show st.data.regs.get64 .r13 = _ from hA.r13, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have cR : (SBool.cmp .eq .W64 (.reg .rcx) (.reg .rbx)).eval E = decide (i + 1 = nStreams m) := by
    refine cEq ?_ ?_
    · show (st.data.regs.get64 .rcx).toNat = _
      rw [show st.data.regs.get64 .rcx = _ from hA.rcx, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by show i + 1 < 2 ^ 64; omega)
    · show (st.data.regs.get64 .rbx).toNat = _
      rw [show st.data.regs.get64 .rbx = _ from hP.rbx]
      rfl
  have f0 := wJ_f0
  simp only [Bool.and_eq_true] at f0
  obtain ⟨n0, n1⟩ := f0
  walk_open hp wJ hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- 31: lengths differ, not the last `j`
    have h1 := hc1.1
    have h2 := hc1.2.1
    simp only [evalNot, cA, cL, Bool.not_eq_true', decide_eq_false_iff_not] at h1 h2
    obtain ⟨p, r1, r2, r3, r4, r5⟩ := nxt hP hwf hm1 n0 hA.rcx hA.rax hA.rdx hA.rsi hA.r13
    exact .done _ (.inr (.inl ⟨by omega, hpc1, p, ⟨by omega, hl.2⟩, r1, r2, r3, r4, r5⟩))
  · -- 22: lengths differ, the last `j`, not the last `i`
    have h1 := hc1.1
    have h2 := hc1.2.1
    simp only [evalNot, cA, cR, Bool.not_eq_true', Bool.not_eq_false', decide_eq_false_iff_not,
      decide_eq_true_eq] at h1 h2
    obtain ⟨p, r1, r2, -, -, -⟩ := nxt hP hwf hm1 n1 hA.rcx hA.rax hA.rdx hA.rsi hA.r13
    exact .done _ (.inr (.inr (.inl ⟨h2, by omega, hpc1, p, ⟨by omega, by omega⟩, r1, r2⟩)))
  · -- 50: lengths differ, the last `j` and `i`
    have h1 := hc1.1
    have h2 := hc1.2.1
    simp only [evalNot, cA, cR, Bool.not_eq_false', decide_eq_true_eq] at h1 h2
    obtain ⟨p, -⟩ := nxt hP hwf hm1 n1 hA.rcx hA.rax hA.rdx hA.rsi hA.r13
    exact .done _ (.inr (.inr (.inr ⟨h2, h1, hpc1, p⟩)))
  · -- 37: lengths equal
    have h1 := hc1.1
    simp only [evalNot, cL, Bool.not_eq_false', decide_eq_true_eq] at h1
    have f := wJ_f2
    simp only [Bool.and_eq_true, beq_iff_eq, keepS, List.all_cons, List.all_nil, Bool.and_true] at f
    obtain ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4, g5, g6, g7, g8⟩ := f
    refine .done _ (.inl ⟨h1, hpc1, pro_post hP hwf hm1 g0, hl, (reg_of hm1 g5).trans hA.rcx,
      (reg_of hm1 g4).trans hA.rax, (reg_of hm1 g6).trans hA.rdx, (reg_of hm1 g7).trans hA.rsi,
      (reg_of hm1 g8).trans hA.r13, ?_, ?_, ?_, h1, Nat.zero_le _, fun u hu => absurd hu (Nat.not_lt_zero _)⟩)
    · rw [reg, reg_of hm1 g2]
      show E.load 1 8 8 = _
      rw [load_eq (r := 1) rfl hmI' (by decide)]
      exact hagI.atR (o := 8) (by decide)
    · rw [reg, reg_of hm1 g1]
      show E.load 0 8 8 = _
      rw [load_eq (r := 0) rfl hmJ (by decide)]
      exact hagJ.atR (o := 8) (by decide)
    · rw [reg, reg_of hm1 g3]
      rfl

end

end X86.Pilot.ExecScalarsSetup

module

public import X86.Pilot.ConcatSum

/-!
# `concat`: a turn of the sum loop

From the sum loop's head after `j` slices (`AtS`): the next length added, then the head again, or after the last the
capacity check and the block after the allocation (`AtB`): the dangling pointer for a zero total (`leafZero`), else
`malloc`'s nonnull block (`leafAlloc`). The check's trap is excluded by `Pre.tot`.
-/

namespace X86.Pilot.Concat

open X86.Sym X86.Code.F.Concat_3cd5b863 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ConcatWalks X86.Cfg

@[expose] public section

section
variable [AllocModel]

/-- The precondition's places as numbers. -/
theorem Pre.nums {m : MachineData} (hpre : Pre m) :
    (R 96 m).toNat = (rspOf m).toNat - 96 ∧ (W 96 m).toNat = (rspOf m).toNat - (stack + 96) ∧
      stack + 96 ≤ (rspOf m).toNat ∧ (W 96 m).toNat + (stack + 104) ≤ 2 ^ 64 ∧
      (srcOf m).toNat + 16 * nOf m ≤ 2 ^ 64 ∧ 16 * T m ≤ 9223372036854775800 := by
  have hs := hpre.stk
  obtain ⟨hW, hR⟩ := hs.nat
  have w0 := hs.wNw
  have a0 := hpre.aNw
  unfold NoWrap at w0 a0
  exact ⟨hR, hW, hs.sp, by omega, a0, hpre.tot⟩

theorem T_lt {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j ≤ nOf m) :
    pre m.dmem (srcOf m) j < 2 ^ 60 := by
  have := pre_mono m.dmem (srcOf m) hj
  have := hpre.tot
  unfold T at this
  omega

/-- Slice reference `j`'s place. -/
theorem refAt {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < nOf m) :
    (srcOf m + BitVec.ofNat 64 (16 * j)).toNat = (srcOf m).toNat + 16 * j := by
  have a0 := hpre.aNw
  unfold NoWrap at a0
  exact toNat_add_ofNat _ _ (by omega)

/-- Slice `j`'s length word, kept through a frame on the stack. -/
theorem lenWord_keep {m : MachineData} (hpre : Pre m) {j : Nat} (hj : j < nOf m) {d : DataMem}
    (hf : SameOutside m.dmem d (InRange (R 96 m) 96)) :
    word d (srcOf m + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 8) = lenWord m.dmem (srcOf m) j := by
  obtain ⟨hR, hW, hsp, hWn, ha, -⟩ := hpre.nums
  have aW := hpre.aW
  unfold Apart at aW
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  keep_auto [hf]

variable [XHostV]

/-- The sum loop's environment: the stack, slice reference `j`. -/
abbrev ES (k : Nat) (m : MachineData) (j : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(R 96 m, 104), (srcOf m + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0)
    (Host.addrOf (k + 37)).toBitVec

/-- The sum after slice `j`, in the loop's environment. -/
theorem sum_eval {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hS : AtS k m j st) :
    sumS.eval (ES k m j st.data) = BitVec.ofNat 64 (pre m.dmem (srcOf m) (j + 1)) := by
  have hj := hS.jl
  have hAm : Mapped st.data.dmem (srcOf m + BitVec.ofNat 64 (16 * j)) 16 :=
    (hpre.aMap.shift (by omega)).of_kept hS.cf.kept
  show BinOp.apply .add .W64 ((ES k m j st.data).load 1 8 8) (st.data.regs.get64 .r12) = _
  rw [load_eq (r := 1) rfl hAm (by decide), lenWord_keep hpre hj hS.fr, hS.r12]
  simp only [BinOp.apply, low_W64, ext_W64, pre, lenAt]
  exact add_lenWord _ _

theorem s16_eval {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState} (hS : AtS k m j st) :
    s16.eval (ES k m j st.data) = BitVec.ofNat 64 (16 * pre m.dmem (srcOf m) (j + 1)) := by
  have h := T_lt hpre (j := j + 1) hS.jl
  show BinOp.apply .shl .W64 (sumS.eval (ES k m j st.data)) (BitVec.ofNat 64 4) = _
  rw [sum_eval hpre hS, shl4_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **Back to the head**: one more length summed. -/
theorem leafBack {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st1 : MachineState} (hS : AtS k m j st)
    (hwf : (ES k m j st.data).WF) (hm1 : Match (ES k m j st.data) wS.S0 st1.data)
    (hpc : st1.pc = Host.addrOf (k + 15)) (hj1 : j + 1 < nOf m) : AtS k m (j + 1) st1 := by
  ok_split wS_ok with k0 a0 sp0 r0 ww0 k1 a1 sp1 r1 w1 ww1 rg1 k2 di2 sp2 r2 w2 ww2 rg2
  have hr := hS.rax
  refine ⟨hpc, hj1, by reg_auto [], by reg_auto [hr], (reg_of hm1 r0).trans (sum_eval hpre hS),
    (reg_all hm1 k0 (q := .r14) (by simp)).trans hS.r14, (reg_all hm1 k0 (q := .r15) (by simp)).trans hS.r15,
    (reg_all hm1 k0 (q := .rbx) (by simp)).trans hS.rbx, CallFrame.walk1 hS.cf hm1 hwf ww0 (r := 0) rfl rfl rfl,
    (hS.fr.trans (hm1.sameOutside_within hwf ww0)).mono fun q h => h.elim id fun ⟨_, hp, _⟩ =>
      absurd hp List.not_mem_nil⟩

/-- The frame of a walk writing `[lo, hi)` of the stack region, as part of `[0, 96)`. -/
theorem frame96 {m : MachineData} (hpre : Pre m) {env : Env} {d : MachineData} {S : SState}
    (hm : Match env S d) (hwf : env.WF) {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true)
    (hr : env.regions[0]? = some (R 96 m, 104))
    (hl : lim.all (fun p => p.1 == 0 && decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 96)) = true) :
    SameOutside env.mem0 d.dmem (InRange (R 96 m) 96) := by
  have h := hm.sameOutside_range hwf hw (r := 0) (lo := 0) (hi := 96) hr (hpre.stk.frame.2.mono (by omega)) hl
  simp only [BitVec.add_zero, Nat.sub_zero] at h
  exact h

/-- **A zero total**: the dangling pointer. -/
theorem leafZero {k : Nat} {m : MachineData} (hpre : Pre m) {j : Nat} {st st1 : MachineState} (hS : AtS k m j st)
    (hwf : (ES k m j st.data).WF) (hm1 : Match (ES k m j st.data) wS.S1 st1.data)
    (hpc : st1.pc = Host.addrOf (k + 43)) (hT : T m = 0) : AtB k m (BitVec.ofNat 64 8) st1 := by
  ok_split wS_ok with k0 a0 sp0 r0 ww0 k1 a1 sp1 r1 w1 ww1 rg1 k2 di2 sp2 r2 w2 ww2 rg2
  have hs := hpre.stk
  have hf : SameOutside m.dmem st1.data.dmem (InRange (R 96 m) 96) :=
    (hS.fr.trans (frame96 hpre hm1 hwf ww1 rfl (by decide))).mono fun q h => h.elim id id
  have hRG := hs.frameG
  have hRn := hs.frame.2
  refine ⟨hpc, by reg_auto [], by reg_auto [], by rw [reg_of hm1 r1, hT]; rfl,
    (reg_all hm1 k1 (q := .r14) (by simp)).trans hS.r14, (reg_all hm1 k1 (q := .r15) (by simp)).trans hS.r15, ?_,
    CallFrame.walk1 hS.cf hm1 hwf ww1 (r := 0) rfl rfl rfl, ⟨fun _ => ⟨rfl, ?_⟩, fun h => absurd hT h⟩,
    hf.mono fun q hq => .inr (.inr (.inl (hs.inW hq)))⟩
  · rw [hm1.word hwf (r := 0) (sz := 104) (by rw [rg1]; rfl) rfl (by decide), w1]
    exact hS.rbx
  · intro q
    exact (live_eq hf fun i hi h => not_inRange_of_apart (hRG.symm.mono (Nat.le_refl _) (by omega)) base_nw
      (hRn.mono (by omega)) hi h) q

end

end

end X86.Pilot.Concat

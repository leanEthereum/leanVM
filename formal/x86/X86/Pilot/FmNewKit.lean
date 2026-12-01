module

public import X86.Pilot.FmNewSteps
public import X86.Cfg.Tac

/-!
# `leaf::Formula::new`, the shared lemmas

The places as numbers (`geoN`), the frame (152 bytes from `F`, the stack arguments its last 16) data memory at a point
(`frameN`), bytes the call only reads kept and apart from the frame (`roN_keep`, `roN_apart`), and the return
(`exitN`).
-/

namespace X86.Pilot.FmNew

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Cfg
open X86.Pilot.LeafBalanceModel (Tm Blk Fm)

@[expose] public section

variable [XHostV] [AllocModel] {K : Nat} {b : Blk}

theorem geoN {m : MachineData} (hpre : Pre K b m) :
    (W K m).toNat + (stack + K) = (rspOf m).toNat ∧ (F m).toNat + 128 = (rspOf m).toNat ∧
      (rspOf m).toNat + 24 ≤ 2 ^ 64 ∧ 560 ≤ K ∧ (rspOf m + 8#64).toNat = (rspOf m).toNat + 8 := by
  have h := hpre.stk.sp
  have hk := hpre.kOk
  have hl := hpre.argsLe
  unfold kNeed at hk
  have e : (W K m).toNat = (rspOf m).toNat - (stack + K) := toNat_below h
  refine ⟨by omega, ?_, hl, by omega, toNat_add_ofNat _ _ (by omega)⟩
  unfold F
  rw [toNat_below (by omega)]
  omega

omit [XHostV] [AllocModel] in
theorem f128 (m : MachineData) : F m + BitVec.ofNat 64 128 = rspOf m := below_add _ _

/-- **The frame**, data memory at a point that kept the entry's. -/
theorem frameN {m : MachineData} (hpre : Pre K b m) {d : DataMem} (hk : Kept m.dmem d) : Mapped d (F m) 152 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  have hwN := hpre.stk.wNw
  unfold NoWrap at hwN
  intro i hi
  refine hk _ ?_
  by_cases h : i < 136
  · have e : F m + BitVec.ofNat 64 i = W K m + BitVec.ofNat 64 ((F m).toNat + i - (W K m).toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega
    rw [e]
    exact hpre.stk.wMap _ (by omega)
  · have e : F m + BitVec.ofNat 64 i = rspOf m + 8#64 + BitVec.ofNat 64 (i - 136) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega), g5]
      omega
    rw [e]
    exact (hpre.args _ (by omega)).1

theorem fNw {m : MachineData} (hpre : Pre K b m) : NoWrap (F m) 152 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  unfold NoWrap; omega

/-- **Bytes the call only reads** lie off the frame. -/
theorem roN_frame {m : MachineData} (hpre : Pre K b m) {q : BitVec 64} (h : RoN K m q) : ¬InRange (F m) 136 q := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geoN hpre
  intro hq
  apply h.2.1
  rw [inRange_iff (by omega)] at hq ⊢
  omega

omit [XHostV] in
/-- **Bytes the call only reads** are kept at a point. -/
theorem roN_keep {m : MachineData} {d : DataMem}
    (hf : SameOutside m.dmem d fun q => InRange (W K m) (stack + K) q ∨ InRange base size q ∨ m.dmem.get? q = none)
    {q : BitVec 64} (h : RoN K m q) : d.get? q = m.dmem.get? q :=
  hf q fun h' => by
    rcases h' with h' | h' | h'
    · exact h.2.1 (by unfold InRange at h' ⊢; omega)
    · exact h.2.2.1 h'
    · have := h.1; rw [h'] at this; exact absurd this (by decide)

omit [XHostV] in
theorem roN_word {m : MachineData} {d : DataMem}
    (hf : SameOutside m.dmem d fun q => InRange (W K m) (stack + K) q ∨ InRange base size q ∨ m.dmem.get? q = none)
    {a : BitVec 64} (h : ∀ i < 8, RoN K m (a + BitVec.ofNat 64 i)) : word d a = word m.dmem a :=
  word_congr fun i hi => roN_keep hf (h i hi)

omit [AllocModel] in
/-- The pops and the return through the frame's words. -/
theorem exitN {m : MachineData} {d : MachineData} {R' : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (hw : WordsAt d.dmem (F m) (wsP m)) (hk : Mapped d.dmem (F m) 152) {S : SState}
    {st : MachineState} (hm : Match (Env.ofMachine d ((F m, 152) :: R') vars ret) S st.data)
    (hsp : S.reg .rsp = some (.ptr 0 136)) (hpo : popsOk S 0 pushesN = true)
    (hpc : st.pc = Int64.ofBitVec ((Sym.load 0 128 8).eval (Env.ofMachine d ((F m, 152) :: R') vars ret))) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      ∀ q, calleeSaved q = true → st.data.regs.get64 q = m.regs.get64 q := by
  have wat : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ wsP m → word d.dmem (F m + BitVec.ofNat 64 o) = v :=
    fun hp => hw _ hp
  refine ⟨exit_ret (r := 0) rfl hk (o := 128) (by decide) (wat (by simp [wsP])) hpc,
    exit_rsp hm rfl hsp (k := 136) (by rw [← f128 m, BitVec.add_assoc]; congr 1),
    exit_saved hm rfl hk hpo (fun p hp => ?_) (fun q hq hn => absurd ?_ hn)⟩
  · simp only [pushesN, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, wat (by simp [wsP])⟩
  · have h := calleeSaved_mem hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pushesN]

end

end X86.Pilot.FmNew

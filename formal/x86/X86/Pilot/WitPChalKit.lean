module

public import X86.Pilot.WitPCuts

/-!
# `Witness::prove`'s challenges: the kit

The shape's segment count is one of the eight divisors of 24 (`seg_mem`); the precondition's run excludes the
assertions' panics (`run_ok`: the instance's length is `n_log`, `committed`'s `2^stack_log`); the frame as numbers
(`geo`: the pushes `PB`, the body's RSP `B`, the walks' region 0 `G`, 32 bytes below `B`, the stack).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.WitPModel
  X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt wsAt psOf PSOk)
open X86.Pilot.StackOpenModel (PS Runs Mv)

@[expose] public section

/-! ## The shape -/

/-- A shape's segment count divides 24. -/
theorem seg_mem {s : Shape} (h : s.Ok) : s.segments ∈ [1, 2, 3, 4, 6, 8, 12, 24] := by
  have key : ((List.range 25).all fun d => (List.range 25).all fun x =>
      !(d * x == 24 && decide (0 < d)) || [1, 2, 3, 4, 6, 8, 12, 24].contains x) = true := by decide +kernel
  have hd := h.depth
  have hs := h.seg
  have hx : s.segments ≤ 24 := by
    refine Nat.le_of_not_lt fun h' => ?_
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hd) (Nat.succ_le_of_lt h')
    omega
  have hd' : s.depth ≤ 24 := by
    refine Nat.le_of_not_lt fun h' => ?_
    rcases Nat.eq_zero_or_pos s.segments with h0 | h0
    · rw [h0] at hs; omega
    · have := Nat.mul_le_mul (Nat.succ_le_of_lt h') (Nat.succ_le_of_lt h0)
      omega
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp key _ (List.mem_range.mpr (by omega : s.depth < 25)))
    _ (List.mem_range.mpr (by omega : s.segments < 25))
  simp only [hs, hd, beq_self_eq_true, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    List.contains_iff_mem] at h1
  exact h1

/-! ## The precondition's run -/

theorem instOf_length (m : MachineData) : (instOf m).length = instN m := by
  simp [instOf, esAt]

theorem cmOf_length (m : MachineData) : (cmOf m).length = cmN m := by
  simp [cmOf, wsAt]

section
variable [XHostV] [AllocModel]

/-- **No panic**: the instance's length is `n_log`, `committed`'s `2 ^ stack_log`. -/
theorem run_ok {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) :
    instN m = (shapeOf m).nLog ∧ cmN m = 2 ^ (shapeOf m).stackLog := by
  obtain ⟨o, s', h⟩ := hpre.run
  unfold whole proveM at h
  split at h
  · exact absurd h Prove2Model.panicM_noRun
  · rename_i hc
    rw [← instOf_length, ← cmOf_length]
    exact ⟨Classical.byContradiction fun h1 => hc (.inl h1), Classical.byContradiction fun h2 => hc (.inr h2)⟩

/-! ## The frame -/

/-- The walks' region 0: 32 bytes below the body's RSP. -/
def G (m : MachineData) : BitVec 64 := B m - BitVec.ofNat 64 32

/-- **The frame as numbers.** -/
structure Geo (K : Nat) (m : MachineData) : Prop where
  pb : (PB m).toNat = (rspOf m).toNat - 48
  b : (B m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 87904
  g : (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 87936
  al1 : 32 * (((rspOf m).toNat - 48) / 32) + 8 ≤ (rspOf m).toNat - 48
  al2 : (rspOf m).toNat - 48 ≤ 32 * (((rspOf m).toNat - 48) / 32) + 24
  s1 : (Stack K m).1.toNat = (rspOf m).toNat - (stack + 87976 + K)
  s2 : (Stack K m).2 = stack + 87976 + K + 8
  h0 : stack + 87976 + K ≤ (rspOf m).toNat
  h8 : (rspOf m).toNat + 8 ≤ 2 ^ 64
  ga : (G m).toNat % 32 = 0

theorem geo {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K) : Geo K m := by
  have hs := hpre.stk
  obtain ⟨hW, -⟩ := hs.nat
  have h0 := hs.sp
  have hn := hs.wNw
  have hal := hpre.al
  unfold NoWrap at hn
  unfold FR at hW h0 hn
  have hpb : (PB m).toNat = (rspOf m).toNat - 48 := toNat_below (by omega)
  have ha := X86.and_m32 (PB m)
  rw [hpb] at ha
  have hA1 : 32 * (((rspOf m).toNat - 48) / 32) + 8 ≤ (rspOf m).toNat - 48 := by omega
  have hA2 : (rspOf m).toNat - 48 ≤ 32 * (((rspOf m).toNat - 48) / 32) + 24 := by omega
  have hB : (B m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 87904 := by
    unfold B
    rw [toNat_below (by rw [ha]; omega), ha]
  have hG : (G m).toNat = 32 * (((rspOf m).toNat - 48) / 32) - 87936 := by
    unfold G
    rw [toNat_below (by omega), hB]
    omega
  refine ⟨hpb, hB, hG, hA1, hA2, ?_, ?_, by omega, by omega, by omega⟩
  · show (W (FR + K) m).toNat = _
    unfold FR
    rw [hW]
    omega
  · show stack + FR + K + 8 = _
    unfold FR
    omega

/-- **A part of the stack**: data memory at the entry, not wrapping, apart from the registry. -/
theorem stackPart {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) {b : BitVec 64}
    {n : Nat} (h1 : (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped m.dmem b n ∧ NoWrap b n ∧ Apart b n base size := by
  have hs := hpre.stk
  obtain ⟨hW, -⟩ := hs.nat
  have g := hs.wG
  have w0 := hs.wNw
  have h0 := hs.sp
  unfold NoWrap at w0
  unfold Apart at g
  unfold FR at hW h0 w0 g
  obtain ⟨hm, hn⟩ := part_ok hs.wMap hs.wNw (Kept.refl _) (b := b) (n := n) (by unfold FR; omega)
    (by unfold FR; omega)
  exact ⟨hm, hn, by unfold Apart; omega⟩

/-- A byte of a part of the stack is in `Stack`. -/
theorem stack_in {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {b q : BitVec 64} {n : Nat} (h1 : (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat)
    (h2 : b.toNat + n ≤ (rspOf m).toNat + 8)
    (h : InRange b n q) : InRange (Stack K m).1 (Stack K m).2 q := by
  have gm := geo hpre hK
  obtain ⟨-, hn, -⟩ := stackPart hpre h1 h2
  rw [inRange_iff hn] at h
  rw [inRange_iff (by rw [gm.s1, gm.s2]; have := gm.h0; have := gm.h8; omega), gm.s1, gm.s2]
  omega

/-- **A part of the stack at a cut**: mapped there (the stack outside the prover state's blocks). -/
theorem bd_stk {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) (hK : 32 ≤ K)
    {st : MachineState} (bd : Body K m st) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m).toNat + 8) :
    Mapped st.data.dmem b n ∧ NoWrap b n ∧ Apart b n base size := by
  obtain ⟨hm, hn, ha⟩ := stackPart hpre h1 h2
  exact ⟨fun i hi => bd.cf.kept _ (hpre.stkB _ (stack_in hpre hK h1 h2 (inRange_add hn hi))) (hm i hi), hn, ha⟩

/-- The prover state's 280 bytes at a cut. -/
theorem bd_ps {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} (hpre : Pre C R K m) {st : MachineState}
    (bd : Body K m st) : Mapped st.data.dmem (psP m) 280 :=
  fun i hi => bd.cf.kept _ (hpre.psB _ (inRange_add hpre.psN hi)) (hpre.psM i hi)

omit [XHostV] in
/-- A byte not data memory at a cut was not at the entry or lay in the prover state's blocks. -/
theorem bd_gone {K : Nat} {m : MachineData} {st : MachineState} (bd : Body K m st) {q : BitVec 64}
    (h : st.data.dmem.get? q = none) : m.dmem.get? q = none ∨ PsBlocks m q := by
  by_cases hb : PsBlocks m q
  · exact .inr hb
  · refine .inl ?_
    cases e : m.dmem.get? q with
    | none => rfl
    | some y =>
      have := bd.cf.kept q hb (by rw [e]; rfl)
      rw [h] at this
      exact absurd this (by decide)

omit [XHostV] [AllocModel] in
/-- `CallFrameOut` through a callee or walk whose own frame keeps the words. -/
theorem cfo_then {m0 d d' : MachineData} {B : BitVec 64} {ws : List (Nat × BitVec 64)} {Rf : BitVec 64 → Prop}
    (h : X86.Cfg.CallFrameOut m0 B ws Rf d) (h2 : CallFrame d B ws d') : X86.Cfg.CallFrameOut m0 B ws Rf d' :=
  ⟨h2.words, h2.df.trans h.df, fun q hq hm => h2.kept q (h.kept q hq hm)⟩

omit [XHostV] [AllocModel] in
/-- A `CallFrame` from the current state, from a `CallFrameOut`. -/
theorem cfo_here {m0 d : MachineData} {B : BitVec 64} {ws : List (Nat × BitVec 64)} {Rf : BitVec 64 → Prop}
    (h : X86.Cfg.CallFrameOut m0 B ws Rf d) : CallFrame d B ws d :=
  ⟨h.words, rfl, Kept.refl _⟩

omit [XHostV] [AllocModel] in
/-- The pushes' end is the entry's RSP. -/
theorem pb_add (m : MachineData) : PB m + BitVec.ofNat 64 48 = rspOf m := below_add _ _

omit [XHostV] [AllocModel] in
/-- A frame address from region 0. -/
theorem aG (m : MachineData) (o : Nat) : at' (B m) o = G m + BitVec.ofNat 64 (32 + o) := by
  have e : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  rw [e]
  show G m + BitVec.ofNat 64 32 + BitVec.ofNat 64 o = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

end

end

end X86.Pilot.WitPChal

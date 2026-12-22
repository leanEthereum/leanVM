module

public import ProverAsm.Layout.X64.Frag.Start
public import ProverAsm.Commit.X64.Keep.Call
public import ProverAsm.Commit.X64.Absorb.Bits
public import ProverAsm.Commit.X64.Finish.Kit

/-!
# What the `layout_of` fragment's cut proofs share

The fragment runs from `m0` (`LayoutOfFragPre`) as a function entered with `fsz = 8` (`Frag.Start`).

- `OutL`: its outer memory, what `layout_of` may write besides its result: the runtime's memory at `m0` and the
  stack below RSP, but the cuts' regions (`lfRegions`);
- `lf_off`: the cuts' regions are none of the runtime's, data memory, and above the callees' stack;
- `SlotL`, `InSlotsL`, `slotL_of_inLim`: the frame bytes the fragment writes, the callees' return slot or the
  frame's clobbered slots (`proveLayoutOfLoc.frame`);
- `log2_of_popcnt`: a length whose `popcnt` is `1` is `2^tzcnt`, its `log2` the `tzcnt`.
-/

namespace ProverAsm.Layout.X64.Frag

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout

@[expose] public section

section
variable [Kraken.Labels]

/-- The fragment's outer memory: the runtime's memory at `m0` and the `S` bytes of stack below RSP, but the cuts'
regions. -/
def OutL (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  (σ0.own a ∨ scratch m0 S a) ∧ ¬ InRegions (lfRegions m0) a

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches}
  {m0 : MachineData}

/-- **The cuts' regions at the start** are none of the runtime's, data memory, and above the `S - 8` bytes of
stack below the frame that the fragment's callees use. -/
theorem lf_off (h : LayoutOfFragPre rt S σ0 pool wp cell T sc proveLayoutOfLoc m0) (hS : 8 ≤ S) {p : BitVec 64}
    (hp : InRegions (lfRegions m0) p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
  obtain ⟨-, -, hF, hRt, hrm, hresm, ⟨hreg, -⟩, -⟩ := h
  have hstk := hRt.1
  obtain ⟨r, hr, hin⟩ := hp
  rcases List.mem_cons.mp hr with rfl | hr
  · have hfr : Fragment.InFrag m0 2888 p := hin
    exact ⟨(hF.byte hfr).1, hF.isSome hstk hS hfr, hF.not_below hstk hfr⟩
  -- a region of `layout_of`'s `Regions`: off the stack, none of the runtime's, mapped
  have hr2 : r ∈ proveLayoutOfLoc.reads m0 ++ [(proveLayoutOfLoc.result m0, 16)] := hr
  have hrm' : r ∈ [(proveLayoutOfLoc.layout m0, 208), (proveLayoutOfLoc.rowsArg m0, 48),
      (proveLayoutOfLoc.result m0, 16)] ++ proveLayoutOfLoc.reads m0 ∧ Mapped m0.dmem r.1 r.2 := by
    rcases List.mem_append.mp hr2 with hr2 | hr2
    · exact ⟨List.mem_append_right _ hr2, hrm r hr2⟩
    · obtain rfl := List.mem_singleton.mp hr2
      exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hresm⟩
  obtain ⟨hr', hmp⟩ := hrm'
  obtain ⟨⟨hnw, hap⟩, hno, -⟩ := hreg r hr'
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
  refine ⟨hno i hi, hmp i hi, fun hb => ?_⟩
  have hsub := Fragment.sub_toNat hstk.1
  have hl := (rspOf m0).isLt
  have hS0 := hstk.1
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hb
  have hin' := (inRange_iff hnw).mp hin
  unfold Apart at hap
  rw [hsub] at hap
  omega

/-- The runtime's memory at the start is the fragment's outer memory or not data memory. -/
theorem outL_own (h : LayoutOfFragPre rt S σ0 pool wp cell T sc proveLayoutOfLoc m0) (hS : 8 ≤ S) {p : BitVec 64}
    (hp : σ0.own p) : OutL S σ0 m0 p :=
  ⟨.inl hp, fun hk => (lf_off h hS hk).1 hp⟩

/-- The stack below the frame is the fragment's outer memory. -/
theorem outL_below (h : LayoutOfFragPre rt S σ0 pool wp cell T sc proveLayoutOfLoc m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p) : OutL S σ0 m0 p :=
  ⟨.inr (Nat.lt_of_lt_of_le hp (Nat.sub_le S 8)), fun hk => (lf_off h hS hk).2.2 hp⟩

end

/-- A byte of the stack and the return address is data memory. -/
theorem scratchRet_mapped {m : MachineData} {S : Nat} (hstk : StackOk m S) {p : BitVec 64}
    (h : scratchRet m S p) : (m.dmem.get? p).isSome := by
  have hsub := Fragment.sub_toNat hstk.1
  have := hstk.2.1
  have := hstk.1
  unfold scratchRet at h
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [hsub]; omega) h
  exact hstk.2.2 i hi

/-- **`layout_of`'s GOT slots** at a call into it: from its runtime precondition (the slots hold their functions,
off its stack, none of the runtime's) and its two areas, not wrapping and holding no slot's byte. -/
theorem layoutOfGot_of [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {d : MachineData}
    (hrt : RtPre rt S σ d) (ha : ∀ a ∈ [(reg d .rdi, 208), (reg d .rcx, 48)], NoWrap a.1 a.2 ∧ GotApart a.1 a.2) :
    ProverAsm.Contract.Bus.Callees.LayoutOfGot σ S d := by
  obtain ⟨hstk, -, -, -, ⟨hslots, -, hpw⟩, hoff⟩ := hrt
  have hsub : ProverAsm.Contract.Bus.Callees.layoutOfGot.Sublist runtimeSyms := by decide
  have hsubN := Fragment.sub_toNat hstk.1
  have h1 := hstk.1
  have h2 := hstk.2.1
  refine ⟨⟨fun l hl => ?_, hpw.sublist hsub⟩, fun l hl i hi => (hslots l (hsub.subset hl)).2.2 i hi⟩
  have hl' := hsub.subset hl
  obtain ⟨hw, hnw, -⟩ := hslots l hl'
  have hslot : ∀ p, InRange (gotAddr l) 8 p → ∃ i < 8, p = gotAddr l + BitVec.ofNat 64 i :=
    fun p hp => Fragment.off_of_inRange hnw hp
  refine ⟨ProverAsm.Runtime.bytesAt_of_word hw, hnw, ?_, fun a haa => ?_⟩
  · refine Fragment.apart_of_disjoint (by decide) (by omega) hnw (by unfold NoWrap; rw [hsubN]; omega)
      fun p h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := hslot p h1
    exact hoff l hl' i hi h2
  · obtain ⟨hnwa, hga⟩ := ha a haa
    have hpos : 0 < a.2 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at haa
      rcases haa with rfl | rfl <;> exact Nat.succ_pos _
    refine Fragment.apart_of_disjoint (by decide) hpos hnw hnwa fun p h1 h2 => ?_
    obtain ⟨i, hi, rfl⟩ := hslot p h1
    exact hga l hl' i hi h2

/-! ## The bytes the fragment writes -/

/-- The frame's clobbered slots, `(offset from RSP, bytes)`: `proveLayoutOfLoc`'s `frame`. -/
def slotsL : List (Nat × Nat) := [(0, 144), (152, 40), (200, 2688)]

theorem slotsL_eq (m : MachineData) : proveLayoutOfLoc.frame m = slotsL.map fun s => (frameAt m s.1, s.2) := rfl

/-- Every range of `lim` is region 0's (the frame, `fsz = 8`) and in the callees' return slot or one of
`slotsL`. -/
def InSlotsL (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && (decide (q.2.2 ≤ 8) ||
    slotsL.any fun s => decide (s.1 + 8 ≤ q.2.1) && decide (q.2.2 ≤ s.1 + 8 + s.2))

/-- What the fragment may write of the frame: the callees' return slot and the frame's clobbered slots. -/
def SlotL (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (Fragment.fragBase m0) 8 a ∨ InRegions (proveLayoutOfLoc.frame m0) a

/-- **A byte of ranges `InSlotsL` checks** is one the fragment may write. -/
theorem slotL_of_inLim {m0 : MachineData} (h8 : 8 ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) 2888)
    {env : Env} (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896)) {lim : List (Nat × Nat × Nat)}
    (hl : InSlotsL lim = true) {a : BitVec 64} (h : InLim env lim a) : SlotL m0 a := by
  simp only [InSlotsL, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq'⟩ := hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hfb := Fragment.fragBase_toNat h8
  unfold NoWrap at hnw
  rw [hfb] at h1 h2
  rcases hq' with hlo | ⟨s, hs, hs1, hs2⟩
  · left
    rw [inRange_iff (by rw [hfb]; omega), hfb]
    omega
  · right
    have hall : ∀ s ∈ slotsL, s.1 + s.2 ≤ 2888 := by decide
    have hsl := hall s hs
    have hfa : (frameAt m0 s.1).toNat = (rspOf m0).toNat + s.1 := toNat_add_ofNat _ _ (by omega)
    rw [slotsL_eq]
    refine ⟨(frameAt m0 s.1, s.2), List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    show InRange (frameAt m0 s.1) s.2 a
    rw [inRange_iff (by rw [hfa]; omega), hfa]
    omega

/-- A frame byte the fragment writes is a scratch byte (the return slot, `S ≥ 8`) or a clobbered slot's. -/
theorem slotL_cases {m0 : MachineData} {S : Nat} (hS : 8 ≤ S) (hS0 : S ≤ (rspOf m0).toNat) {a : BitVec 64}
    (h : SlotL m0 a) : scratch m0 S a ∨ InRegions (proveLayoutOfLoc.frame m0) a := by
  refine h.imp (fun h => ?_) id
  have hl := (rspOf m0).isLt
  have hfb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat hS0
  rw [inRange_iff (by rw [hfb]; omega), hfb] at h
  unfold scratch
  rw [inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-! ## Lengths -/

/-- **A length whose `popcnt` is `1`** (`cmpl $1` after `popcntq`): a power of two, its `tzcnt` its `log2`. -/
theorem log2_of_popcnt {x : BitVec 64}
    (h : CmpOp.apply .eq .W32 (UnOp.apply .popcnt .W64 x) (BitVec.ofNat 64 1) = true) :
    x.toNat = 2 ^ x.toNat.log2 ∧ UnOp.apply .ctz .W64 x = BitVec.ofNat 64 x.toNat.log2 := by
  obtain ⟨hp, hk⟩ := ProverAsm.Commit.X64.Absorb.popcnt_one h
  have hl : x.toNat.log2 = (UnOp.apply .ctz .W64 x).toNat := by rw [hp, Nat.log2_two_pow]
  refine ⟨by rw [hl]; exact hp, ?_⟩
  rw [hl, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end ProverAsm.Layout.X64.Frag

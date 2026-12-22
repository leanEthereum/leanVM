module

public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.LibcWitness.Common

/-!
# What `commit_keeping`'s cut proofs carry

The fragment runs from `m0` (`CommitPre`) as a function entered with `fsz = 8` (`Keep.Start`). Its outer memory
(`OutK`) is what code that dispatches may write from `m0` (`DispatchMem`, `CommitPost`'s frame) but the cuts'
regions (`keepRegions`): the runtime's memory, the stack below the frame, the pool's memory and the workers'
scratches. The runtime along the fragment is at some `σ` (`RtK`): its invariant, its live blocks apart and
mapped, its GOT slots, owning only what it owned at `m0` or what was not data memory then, and keeping every
live block of `m0` but the scratches' lines. A block a callee hands out is `FreshK`: live, new, and taken from
the runtime's memory at `m0` or from what was not data memory then.

The contracts' clauses this proof needs and that are not yet in them, each a named hypothesis to be replaced by
the statement once it lands (the approved fixes):

- `FrameGotApart`: the frame is apart from every runtime GOT slot (`FragmentFrame`'s `GotApart`, a-dispost);
- `NewPostK`: `NewPost` with the runtime owning nothing new of the gift (`∀ p, σ'.own p → σ.own p ∨ unmapped`,
  a-merkle-int).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

section
variable [Kraken.Labels]

/-- The fragment's outer memory: what code that dispatches may write from `m0`, but the cuts' regions. -/
def OutK (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  DispatchMem S σ0 pool wp T sc m0 a ∧ ¬ InRegions (keepRegions m0) a

/-- **The runtime along the fragment** at `σ` in `d`: its invariant, its live blocks apart and mapped, its GOT
slots; it owns only what it owned at `m0` or what was not data memory then, and keeps every live block of `m0`
but the `T` workers' scratches' lines. -/
def RtK (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ GotSlots σ d.dmem ∧ (∀ a, σ.own a → σ0.own a ∨ Unm m0 a) ∧
    ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∈ σ.live

/-- **A block handed out along the fragment**: live at `σ`, not at `m0`, mapped and not wrapping in `d`, each
byte the runtime's at `m0` or not data memory then. -/
def FreshK (σ0 σ : RtState) (m0 : MachineData) (b : BitVec 64 × Nat) (d : MachineData) : Prop :=
  b ∈ σ.live ∧ b ∉ σ0.live ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
    ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)

/-- The frame (with the callees' return slot) is apart from every GOT slot of the runtime. -/
def FrameGotApart (m0 : MachineData) : Prop := GotApart (Fragment.fragBase m0) 2896

/-- `NewPost` with the runtime owning, after the call, only what it owned or what was unmapped. -/
def NewPostK (rt : Runtime) (S : Nat) (σ : RtState) (lanes numLeaves rowWords dataWords leafWords : Nat)
    (m m' : MachineData) : Prop :=
  let st := Builder.new numLeaves rowWords dataWords leafWords lanes
  ∃ σ' np up ups, RtPost rt S σ σ' (InRange (reg m .rdi) builderBytes) m m' ∧ KeepsLive σ σ' ∧
    BuilderAt m'.dmem (reg m .rdi) lanes st np up ups none ∧
    (∀ r ∈ (builderRegions (reg m .rdi) np up ups none st).tail, 0 < r.2 → Fresh S σ σ' m m' r.1 r.2) ∧
    ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone

/-! ## The runtime across writes -/

/-- **The runtime along the fragment across memory writes** `W` that miss its memory and its GOT slots. -/
theorem RtK.frame {rt : Runtime} {σ0 σ : RtState} {T : Nat} {sc : Scratches} {m0 d d' : MachineData}
    (h : RtK rt σ0 T sc m0 σ d) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → ¬ σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) :
    RtK rt σ0 T sc m0 σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun p hp => hs p fun hw => (hW p hw).1 hp, LibcWitness.LiveApart.kept h.2.1 hk,
    LibcWitness.GotSlots.frame h.2.2.1 fun l hl i hi => hs _ fun hw => (hW _ hw).2 l hl i hi rfl, h.2.2.2⟩

/-! ## Ranges -/

omit [Kraken.Labels] in
/-- A byte of a range that does not wrap is an offset into it. -/
theorem off_of_inRange {b p : BitVec 64} {n : Nat} (hnw : NoWrap b n) (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i := by
  rw [inRange_iff hnw] at h
  exact addr_of_range h.1 h.2

omit [Kraken.Labels] in
/-- Two ranges that do not wrap and share a byte are not apart. -/
theorem not_apart {b b' a : BitVec 64} {n n' : Nat} (hnw : NoWrap b n) (hnw' : NoWrap b' n')
    (h : InRange b n a) (h' : InRange b' n' a) : ¬ Apart b n b' n' := by
  rw [inRange_iff hnw] at h
  rw [inRange_iff hnw'] at h'
  unfold Apart
  omega

/-! ## The start's regions -/

section
variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData}

/-- **The cuts' regions at the start** (`keepRegions`) are none of the runtime's, data memory, and above the
stack the fragment's callees use (the `S - 8` bytes below the frame). -/
theorem keep_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {p : BitVec 64}
    (hp : InRegions (keepRegions m0) p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
  obtain ⟨-, -, hF, hRt, hPool, -⟩ := h
  have hstk := hRt.1
  have hS0 := hstk.1
  have hsub := Fragment.sub_toNat hS0
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat + (S - 8) ≤ 2 ^ 64 := by
    rw [hsub]; have := (rspOf m0).isLt; omega
  obtain ⟨r, hr, hin⟩ := hp
  simp only [keepRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  -- a GOT slot's byte
  have got : ∀ l ∈ runtimeSyms, InRange (gotAddr l) 8 p →
      ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
    intro l hl hin
    obtain ⟨hw, hnw, hno⟩ := hRt.2.2.2.2.1.1 l hl
    obtain ⟨i, hi, rfl⟩ := off_of_inRange hnw hin
    refine ⟨hno i hi, hw.1 i hi, fun hb => hRt.2.2.2.2.2 l hl i hi ?_⟩
    unfold scratchRet InRange at *
    omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have hfr : Fragment.InFrag m0 2888 p := hin
    exact ⟨(hF.byte hfr).1, hF.isSome hstk hS hfr, hF.not_below hstk hfr⟩
  · obtain ⟨hnw, hap⟩ := hF.2.2.2.2.1
    obtain ⟨i, hi, rfl⟩ := off_of_inRange hnw hin
    refine ⟨(hF.2.2.2.2.2.1 i hi).1, TopologyAt.mapped hPool.1 i hi, fun hb => ?_⟩
    rw [inRange_iff hlo] at hb
    rw [inRange_iff hnw] at hin
    unfold Apart at hap
    rw [hsub] at hb hap
    omega
  · exact got "malloc" (by simp [runtimeSyms]) hin
  · exact got "free" (by simp [runtimeSyms]) hin
  · exact got "memcpy" (by simp [runtimeSyms]) hin

/-- The runtime's memory at the start is the fragment's outer memory. -/
theorem outK_own (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {p : BitVec 64}
    (hp : σ0.own p) : OutK S σ0 pool wp T sc m0 p :=
  ⟨.inr (.inl hp), fun hk => (keep_off h hS hk).1 hp⟩

/-- The stack below the frame is the fragment's outer memory. -/
theorem outK_below (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {p : BitVec 64} (hp : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p) : OutK S σ0 pool wp T sc m0 p :=
  ⟨.inl (Nat.lt_of_lt_of_le hp (Nat.sub_le S 8)), fun hk => (keep_off h hS hk).2.2 hp⟩

end

/-! ## The bytes the fragment writes -/

/-- The frame's slots and the result's fields, `(offset from RSP, bytes)`: `proveCommitLoc`'s `frame` and
`results`. -/
def slotsW : List (Nat × Nat) :=
  [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8), (240, 40), (296, 8),
    (320, 72), (480, 328), (1264, 40), (1344, 328), (1712, 48), (2688, 32), (2792, 48), (2720, 72), (2880, 8),
    (2840, 40)]

omit [Kraken.Labels] in
theorem slots_eq (m : MachineData) :
    proveCommitLoc.frame m ++ proveCommitLoc.results m = slotsW.map fun s => (frameAt m s.1, s.2) := rfl

/-- Every range of `lim` is region 0's (the frame, `fsz = 8`) and in the callees' return slot or one of
`slotsW`. -/
def InSlots (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && (decide (q.2.2 ≤ 8) ||
    slotsW.any fun s => decide (s.1 + 8 ≤ q.2.1) && decide (q.2.2 ≤ s.1 + 8 + s.2))

/-- What the fragment may write of the frame: the callees' return slot, the frame's slots and the result's
fields. -/
def SlotW (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (Fragment.fragBase m0) 8 a ∨ InRegions (proveCommitLoc.frame m0 ++ proveCommitLoc.results m0) a

omit [Kraken.Labels] in
/-- **A byte of ranges `InSlots` checks** is one the fragment may write. -/
theorem slotW_of_inLim {m0 : MachineData} (h8 : 8 ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) 2888)
    {env : Env} (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896)) {lim : List (Nat × Nat × Nat)}
    (hl : InSlots lim = true) {a : BitVec 64} (h : InLim env lim a) : SlotW m0 a := by
  simp only [InSlots, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq,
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
    have hall : ∀ s ∈ slotsW, s.1 + s.2 ≤ 2888 := by decide
    have hsl := hall s hs
    have hfa : (frameAt m0 s.1).toNat = (rspOf m0).toNat + s.1 := toNat_add_ofNat _ _ (by omega)
    rw [slots_eq]
    refine ⟨(frameAt m0 s.1, s.2), List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    show InRange (frameAt m0 s.1) s.2 a
    rw [inRange_iff (by rw [hfa]; omega), hfa]
    omega

/-- **The fragment writes none of its arguments' read-only bytes**: the message, the tables and the round
constants hold no byte it may write of the frame. -/
theorem slotW_not {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {msg : List K} {m0 : MachineData} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {r : BitVec 64 × Nat}
    (hr : r = (proveCommitLoc.msg m0, 8 * msg.length) ∨
      r ∈ ProverAsm.Statement.tableRegions commitTables ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)])
    {a : BitVec 64} (ha : InRange r.1 r.2 a) : ¬ SlotW m0 a := by
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, hpw⟩, -, -, hapF, -⟩ := h
  have hrs : r ∈ (proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0 ++
      ProverAsm.Statement.tableRegions commitTables ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] := by
    rcases hr with rfl | hr
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
      rcases List.mem_append.mp hr with h | h
      · exact .inl (List.mem_append_right _ h)
      · exact .inr h
  have hoff := (hreg r hrs).1
  rintro (hb | hin)
  · -- the callees' return slot is on the stack
    have hstk := hRt.1
    have hsub := Fragment.sub_toNat hstk.1
    have hfb := Fragment.fragBase_toNat hF.1
    have hl := (rspOf m0).isLt
    rw [inRange_iff (by rw [hfb]; omega), hfb] at hb
    rw [inRange_iff hoff.1] at ha
    have hap := hoff.2
    unfold Apart at hap
    rw [hsub] at hap
    omega
  obtain ⟨q, hq, hqa⟩ := hin
  rw [List.mem_append] at hq
  rcases hq with hq | hq
  · exact hapF a ⟨q, hq, hqa⟩ ⟨r, hrs, ha⟩
  · -- a result's field, apart from `r`
    have hq' : q ∈ (proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0 ++
        ProverAsm.Statement.tableRegions commitTables ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hq))
    refine not_apart hoff.1 (hreg q hq').1.1 ha hqa ?_
    have hp2 := List.pairwise_cons.mp hpw
    rcases hr with rfl | hr
    · exact hp2.1 q (List.mem_append_left _ (List.mem_append_left _ hq))
    · have hp3 := List.pairwise_append.mp hp2.2
      have hp4 := List.pairwise_append.mp hp3.1
      rcases List.mem_append.mp hr with hr | hr
      · exact (hp4.2.2 q hq r hr).symm
      · exact (hp3.2.2 q (List.mem_append_left _ hq) r hr).symm

end

end

end ProverAsm.Commit.X64.Keep

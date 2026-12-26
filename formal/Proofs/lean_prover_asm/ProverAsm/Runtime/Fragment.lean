module

public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.RtKeep
public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# A fragment's frame: the enclosing function's frame above RSP

A fragment (`FragmentOrStop`: `commit_keeping`, `ood_sample`, the layout's fragments) runs inside the
function it is inlined into, from a state `m` whose frame (`FragmentFrame`) is the `size` bytes from RSP.
Its cut proofs treat it as a function entered from `m` with `fsz = 8`: region 0 is the frame with the
callees' return slot below it, the `size + 8` bytes from `fragBase m`, RSP − 8 (`InFrag`). Unlike a
function's own frame, which is stack below the entry's RSP, most of these bytes are above RSP, so the
stack lemmas do not cover them; `FragmentFrame` does.

- `FragmentFrame.mapped`, `.isSome`, `.byte`: the frame's bytes are data memory, none of the runtime's,
  the pool's or the workers' scratches.
- `off_of_inRange`, `not_apart`, `apart_of_disjoint`: ranges that do not wrap, by their bytes.
- `FragmentFrame.not_out`: no frame byte is the fragment's outer memory, the runtime's memory, the stack
  below the frame, or a set `X` apart from the frame (as `X`, the blocks the fragment hands back).
- `FragmentFrame.not_own`: the runtime owns no frame byte later, owning only what it owned, what was
  unmapped and `X`.
- `FragmentFrame.call_apart`: a callee entered at `fragBase m` with `Sr + 8 ≤ S` bytes of stack writes
  no frame byte through the runtime, its stack or a gift in `X`; `callee_scratch` puts its stack below
  the frame.
- `callee_scratchRet`, `callee_rtPre`: a callee entered at the frame's base with `Sr + 8 ≤ S` bytes runs on the
  start's stack, and its `RtPre` follows from the start's; `callee_rtPre_rt`, in a function that states what it keeps
  with `rtRel`.
- `inFrag_of_inLim`: a byte of ranges of the frame region is a frame byte.
- `dirty_inFrag`: a cut whose region 0 is the frame and whose dirty ranges lie in it (`DirtyFrag`) dirties
  only frame bytes.
-/

namespace ProverAsm.Runtime.Fragment

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- The base of a fragment's frame region at `m`: the callees' return slot, 8 bytes below RSP. -/
abbrev fragBase (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 8

/-- `a` is a byte of the fragment's frame of `size` bytes from RSP at `m`, or of the return slot below it. -/
def InFrag (m : MachineData) (size : Nat) (a : BitVec 64) : Prop := InRange (fragBase m) (size + 8) a

theorem sub_toNat {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) : (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have hn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := x.isLt; omega)
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn]; exact h), hn]

theorem fragBase_toNat {m : MachineData} (h8 : 8 ≤ (rspOf m).toNat) :
    (fragBase m).toNat = (rspOf m).toNat - 8 :=
  sub_toNat h8

/-- Byte `j ≥ 8` of the frame region is byte `j - 8` above RSP. -/
theorem fragBase_add (m : MachineData) {j : Nat} (hj : 8 ≤ j) :
    fragBase m + BitVec.ofNat 64 j = rspOf m + BitVec.ofNat 64 (j - 8) := by
  show rspOf m - BitVec.ofNat 64 8 + _ = _
  rw [show j = j - 8 + 8 by omega, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 (j - 8)),
    ← BitVec.add_assoc, BitVec.sub_add_cancel, show j - 8 + 8 - 8 = j - 8 by omega]
/-! ## Ranges -/

/-- A byte of a range that does not wrap is an offset into it. -/
theorem off_of_inRange {b p : BitVec 64} {n : Nat} (hnw : NoWrap b n) (h : InRange b n p) :
    ∃ i < n, p = b + BitVec.ofNat 64 i := by
  rw [inRange_iff hnw] at h
  exact addr_of_range h.1 h.2

/-- Two ranges that do not wrap and share a byte are not apart. -/
theorem not_apart {b b' a : BitVec 64} {n n' : Nat} (hnw : NoWrap b n) (hnw' : NoWrap b' n')
    (h : InRange b n a) (h' : InRange b' n' a) : ¬ Apart b n b' n' := by
  rw [inRange_iff hnw] at h
  rw [inRange_iff hnw'] at h'
  unfold Apart
  omega

/-- Two nonempty ranges that do not wrap and share no byte are apart. -/
theorem apart_of_disjoint {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (hnw : NoWrap a n)
    (hnw' : NoWrap b k) (h : ∀ p, InRange a n p → ¬ InRange b k p) : Apart a n b k :=
  Classical.byContradiction fun hap => by
    obtain ⟨p, h1, h2⟩ := common_of_not_apart hn hk hap
    exact h p ((inRange_iff hnw).mpr h1) ((inRange_iff hnw').mpr h2)

/-- A byte of a region off the stack is not on the stack or the return address. -/
theorem not_scratchRet_of_offStack {m : MachineData} {S : Nat} {a q : BitVec 64} {n : Nat} (hst : StackOk m S)
    (ho : OffStack m S a n) (hq : InRange a n q) : ¬ scratchRet m S q := fun hs ↦ by
  have hnw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [sub_toNat hst.1]
    have := hst.1
    have := hst.2.1
    omega
  exact not_apart ho.1 hnw hq hs ho.2

section
variable [Kraken.Labels] {σ : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {Sf size : Nat}
  {rs ix : List (BitVec 64 × Nat)} {m : MachineData}

theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.noWrap
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) : NoWrap (fragBase m) (size + 8) := by
  have h8 := h.1
  have hnw : (rspOf m).toNat + size ≤ 2 ^ 64 := h.2.1
  unfold NoWrap
  rw [fragBase_toNat h8]
  omega

/-- The frame with the return slot holds no byte of the runtime's GOT slots. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.gotApart
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) : GotApart (fragBase m) (size + 8) :=
  h.2.2.2.2.2.1

omit [Kraken.Labels] in
/-- **Regions off the stack hold no byte of it** (`OffStack`, stated by byte), with the stack in place. -/
theorem not_scratchRet_of_offStacks {m : MachineData} {S : Nat} {rs : List (BitVec 64 × Nat)} (hst : StackOk m S)
    (h : ∀ r ∈ rs, OffStack m S r.1 r.2) : ∀ p, InRegions rs p → ¬ scratchRet m S p :=
  fun _ ⟨r, hr, hin⟩ ↦ not_scratchRet_of_offStack hst (h r hr) hin

/-- The callees' stack below the frame and the return address are in no worker's scratch. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.stackScratch
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {p : BitVec 64}
    (hp : scratchRet m Sf p) : ¬ InRegions (sc.regions T) p :=
  h.2.2.2.2.2.2.1 p hp

/-- The frame with the return slot is off every live heap block. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.stackOffLive
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) : StackOffLive σ (fragBase m) (size + 8) :=
  h.2.2.2.2.2.2.2

/-- The pool's memory and a dispatch's statics are apart from the frame, the regions `rs`, the stack, the
runtime's memory and its GOT slots. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.sharedApart
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) :
    SharedApart σ Sf pool wp T cell sc ((fragBase m, size + 8) :: rs) m ix :=
  h.2.2.2.2.1

/-- **A byte a dispatch reads** (`DispatchReads`) is off the stack and the return address, none of the runtime's,
none of a GOT slot's, in no worker's scratch, and apart from the frame and the regions `rs`. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.reads
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {q : BitVec 64} (hq : DispatchReads pool wp T cell m.dmem q) :
    ¬ scratchRet m Sf q ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (sc.regions T ++ (fragBase m, size + 8) :: rs) q :=
  h.sharedApart.2.2.2.1 q (.inl hq)

/-- A frame byte by its address: from 8 below RSP to `size` above it. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.inFrag_iff
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {a : BitVec 64} :
    InFrag m size a ↔ (rspOf m).toNat - 8 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + size := by
  unfold InFrag
  rw [inRange_iff h.noWrap, fragBase_toNat h.1]
  have := h.1
  omega

/-- A frame byte is byte `i < size + 8` from the frame's base. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.inFrag_off
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {a : BitVec 64}
    (ha : InFrag m size a) : ∃ i < size + 8, a = off (fragBase m) i := by
  have hnw := h.noWrap
  unfold NoWrap at hnw
  rw [h.inFrag_iff, ← fragBase_toNat h.1] at ha
  exact addr_of_range ha.1 (by have := h.1; rw [fragBase_toNat h.1] at ha ⊢; omega)

/-- **The frame's bytes are none of the runtime's or the workers' scratches.** -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.byte
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {a : BitVec 64}
    (ha : InFrag m size a) :
    ¬ σ.own a ∧ ¬ InRegions (sc.regions T) a := by
  obtain ⟨i, hi, rfl⟩ := h.inFrag_off ha
  exact h.2.2.2.1 i hi

/-- **The frame's bytes are data memory**, the return slot's from the stack. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.mapped
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {S : Nat} (hstk : StackOk m S)
    (hS : 8 ≤ S) : Mapped m.dmem (fragBase m) (size + 8) := fun j hj => by
  have h8 := h.1
  by_cases hj8 : j < 8
  · have hs := hstk.2.2 (S - 8 + j) (by omega)
    have he : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 + j) = fragBase m + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      have hS0 := hstk.1
      have hl := (rspOf m).isLt
      rw [toNat_add_ofNat _ _ (by rw [sub_toNat hS0]; omega), sub_toNat hS0,
        toNat_add_ofNat _ _ (by rw [fragBase_toNat h8]; omega), fragBase_toNat h8]
      omega
    rwa [he] at hs
  · have hm := h.2.2.1 (j - 8) (by omega)
    rwa [← fragBase_add m (by omega)] at hm

theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.isSome
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {S : Nat} (hstk : StackOk m S)
    (hS : 8 ≤ S) {a : BitVec 64} (ha : InFrag m size a) : (m.dmem.get? a).isSome := by
  obtain ⟨i, hi, rfl⟩ := h.inFrag_off ha
  exact h.mapped hstk hS i hi

/-- No frame byte is on the stack below the frame: below 8 bytes under RSP. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.not_below
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {S : Nat} (hstk : StackOk m S)
    {a : BitVec 64} (ha : InFrag m size a) : ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S - 8) a := by
  have hS0 := hstk.1
  have hsub := sub_toNat hS0
  rw [h.inFrag_iff] at ha
  rw [inRange_iff (by rw [hsub]; have := (rspOf m).isLt; omega), hsub]
  omega

/-- **No frame byte is outer memory**: the runtime's memory at `m`, the stack below the frame, or a set
`X` apart from the frame (`Finish.OutF σ S 8 m X`, unfolded). -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.not_out
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {S : Nat} (hstk : StackOk m S)
    {X : BitVec 64 → Prop} (hX : ∀ a, X a → ¬ InFrag m size a) {a : BitVec 64} (ha : InFrag m size a) :
    ¬ (σ.own a ∨ InRange (rspOf m - BitVec.ofNat 64 S) (S - 8) a ∨ X a) := by
  rintro (ho | hb | hx)
  · exact (h.byte ha).1 ho
  · exact h.not_below hstk ha hb
  · exact hX a hx ha

/-- **The runtime owns no frame byte** at a later state `σ'` that owns only what `σ` owned, what was not data
memory at `m`, and `X` (apart from the frame). -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.not_own
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {S : Nat} (hstk : StackOk m S)
    (hS : 8 ≤ S) {X : BitVec 64 → Prop} (hX : ∀ a, X a → ¬ InFrag m size a) {σ' : RtState}
    (hown : ∀ a, σ'.own a → σ.own a ∨ Unm m a ∨ X a) {a : BitVec 64} (ha : InFrag m size a) : ¬ σ'.own a :=
  fun ho => by
    rcases hown a ho with h1 | h1 | h1
    · exact (h.byte ha).1 h1
    · have := h.isSome hstk hS ha
      unfold Unm at h1
      rw [Option.isNone_iff_eq_none.mp h1] at this
      cases this
    · exact hX a h1 ha

omit [Kraken.Labels] in
/-- **A callee's stack** entered at the frame's base with `Sr + 8 ≤ S` bytes is the stack below the frame,
and below the frame's bytes. -/
theorem callee_scratch {S Sr : Nat} (hstk : StackOk m S) (hSr : Sr + 8 ≤ S) {d : MachineData}
    (hd : rspOf d = fragBase m) {a : BitVec 64} (ha : scratch d Sr a) :
    InRange (rspOf m - BitVec.ofNat 64 S) (S - 8) a ∧ a.toNat < (rspOf m).toNat - 8 := by
  have hS0 := hstk.1
  have hl := (rspOf m).isLt
  have hb := fragBase_toNat (m := m) (by omega)
  have hsub := sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - 8 - Sr := by
    rw [hd, sub_toNat (by rw [hb]; omega), hb]
  unfold scratch at ha
  rw [inRange_iff (by rw [hsub']; omega), hsub'] at ha
  rw [inRange_iff (by rw [hsub]; omega), hsub]
  omega

/-- **A callee's footprint misses the frame**: entered at the frame's base with `Sr + 8 ≤ S` bytes of stack,
at a runtime state `σ'` that owns only what `σ` owned, what was not data memory at `m`, and `X`, with a gift
`G` in `X` (apart from the frame). -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.call_apart
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {S Sr : Nat}
    (hstk : StackOk m S) (hSr : Sr + 8 ≤ S) {X : BitVec 64 → Prop} (hX : ∀ a, X a → ¬ InFrag m size a)
    {σ' : RtState} (hown : ∀ a, σ'.own a → σ.own a ∨ Unm m a ∨ X a) {d : MachineData}
    (hd : rspOf d = fragBase m) {G : BitVec 64 → Prop} (hG : ∀ a, G a → X a) {a : BitVec 64}
    (ha : InFrag m size a) : ¬ (σ'.own a ∨ scratch d Sr a ∨ G a) := by
  rintro (ho | hs | hg)
  · exact h.not_own hstk (by omega) hX hown ha ho
  · have := (callee_scratch hstk hSr hd hs).2
    rw [h.inFrag_iff] at ha
    omega
  · exact hX a (hG a hg) ha

omit [Kraken.Labels] in
/-- **A callee's own stack** (its `Sr` bytes and return address), entered at the frame's base with
`Sr + 8 ≤ S`, is the start's. -/
theorem callee_scratchRet {S Sr : Nat} (hstk : StackOk m S) (hSr : Sr + 8 ≤ S) {d : MachineData}
    (hd : rspOf d = fragBase m) {a : BitVec 64} (ha : scratchRet d Sr a) : scratchRet m S a := by
  have hS0 := hstk.1
  have hl := (rspOf m).isLt
  have hb := fragBase_toNat (m := m) (by omega)
  have hsub := sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - 8 - Sr := by
    rw [hd, sub_toNat (by rw [hb]; omega), hb]
  unfold scratchRet at ha ⊢
  rw [inRange_iff (by rw [hsub']; omega), hsub'] at ha
  rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub]
  omega

/-- **A callee's runtime precondition**, entered at the frame's base with `Sr + 8 ≤ S` bytes of stack, the
start's memory kept but what `σ0` owned, at a runtime state `σ` that owns of the callee's stack only what `σ0` owned at
the start or what was not data memory then. -/
theorem callee_rtPre_on_rt {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} (hrt0 : RtPre rt S σ0 m) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = fragBase m) (hk : KeptRel (rtRel σ0.own) m.dmem d.dmem) (hinv : rt.Inv σ d.dmem)
    (hla : LiveApart σ d.dmem) (hgot : GotSlots σ d.dmem)
    (hown : ∀ a, scratchRet d Sr a → σ.own a → σ0.own a ∨ Unm m a) :
    RtPre rt Sr σ d := by
  have hstk := hrt0.1
  have hS0 := hstk.1
  have hl := (rspOf m).isLt
  have hb := fragBase_toNat (m := m) (by omega)
  have hsub := sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - 8 - Sr := by
    rw [hd, sub_toNat (by rw [hb]; omega), hb]
  -- a byte of the callee's stack is one of the start's, mapped then
  have hmap : ∀ a, scratchRet d Sr a → (m.dmem.get? a).isSome := fun a ha => by
    have hs := callee_scratchRet hstk hSr hd ha
    unfold scratchRet at hs
    rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub] at hs
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m - BitVec.ofNat 64 S) (a := a) (n := S + 8) (by rw [hsub]; omega)
      (by rw [hsub]; omega)
    exact hstk.2.2 i hi
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi => ?_⟩, hinv, hla, fun a ha ho => ?_, hgot,
    fun l hl i hi hs => hrt0.2.2.2.2.2 l hl i hi (callee_scratchRet hstk hSr hd hs)⟩
  · have ha : scratchRet d Sr (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) := by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    exact hk.getRt (hrt0.2.2.2.1 _ (callee_scratchRet hstk hSr hd ha)) (hmap _ ha)
  · rcases hown a ha ho with h | h
    · exact hrt0.2.2.2.1 a (callee_scratchRet hstk hSr hd ha) h
    · have := hmap a ha
      unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this

/-- Old form, for functions that keep all data memory: `callee_rtPre_on_rt`. -/
theorem callee_rtPre_on {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} (hrt0 : RtPre rt S σ0 m) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = fragBase m) (hk : Kept m.dmem d.dmem) (hinv : rt.Inv σ d.dmem)
    (hla : LiveApart σ d.dmem) (hgot : GotSlots σ d.dmem)
    (hown : ∀ a, scratchRet d Sr a → σ.own a → σ0.own a ∨ Unm m a) :
    RtPre rt Sr σ d :=
  callee_rtPre_on_rt hrt0 hSr hd hk.toRel hinv hla hgot hown

/-- **A callee's runtime precondition** at a runtime state `σ` that owns only what `σ0` owned at the start or what
was not data memory then, in a function that has kept all data memory but what `σ0` owned. -/
theorem callee_rtPre_rt {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} (hrt0 : RtPre rt S σ0 m) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = fragBase m) (hk : KeptRel (rtRel σ0.own) m.dmem d.dmem) (hinv : rt.Inv σ d.dmem)
    (hla : LiveApart σ d.dmem) (hgot : GotSlots σ d.dmem) (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m a) :
    RtPre rt Sr σ d :=
  callee_rtPre_on_rt hrt0 hSr hd hk hinv hla hgot fun a _ h => hown a h

/-- **A callee's runtime precondition** at a runtime state `σ` that owns only what `σ0` owned at the start or what
was not data memory then (`callee_rtPre_on`). -/
theorem callee_rtPre {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} (hrt0 : RtPre rt S σ0 m) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = fragBase m) (hk : Kept m.dmem d.dmem) (hinv : rt.Inv σ d.dmem)
    (hla : LiveApart σ d.dmem) (hgot : GotSlots σ d.dmem) (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m a) :
    RtPre rt Sr σ d :=
  callee_rtPre_on hrt0 hSr hd hk hinv hla hgot fun a _ h => hown a h

/-- **A callee's runtime precondition** at a runtime state `σ` that owns of the start's stack only what `σ0` owned
at the start or what was not data memory then (`callee_rtPre_on`: the callee's stack lies in the start's). -/
theorem callee_rtPre_of {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} (hrt0 : RtPre rt S σ0 m) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = fragBase m) (hk : Kept m.dmem d.dmem) (hinv : rt.Inv σ d.dmem)
    (hla : LiveApart σ d.dmem) (hgot : GotSlots σ d.dmem)
    (hown : ∀ a, σ.own a → scratchRet m S a → σ0.own a ∨ Unm m a) :
    RtPre rt Sr σ d :=
  callee_rtPre_on hrt0 hSr hd hk hinv hla hgot fun a hs h => hown a h (callee_scratchRet hrt0.1 hSr hd hs)

omit [Kraken.Labels] in
/-- **Off the start's stack is off a callee's**: a callee entered at the frame's base with `Sr + 8 ≤ S` bytes. -/
theorem _root_.ProverAsm.Statement.Commit.X64.OffStack.callee {S Sr : Nat} (hstk : StackOk m S)
    (hSr : Sr + 8 ≤ S) {d : MachineData} (hd : rspOf d = fragBase m) {a : BitVec 64} {n : Nat}
    (h : OffStack m S a n) : OffStack d Sr a n := by
  have hS0 := hstk.1
  have hl := (rspOf m).isLt
  have hb := fragBase_toNat (m := m) (by omega)
  have hsub := sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - 8 - Sr := by
    rw [hd, sub_toNat (x := fragBase m) (n := Sr) (by rw [hb]; omega), hb]
  refine ⟨h.1, ?_⟩
  have hap := h.2
  unfold Apart at hap ⊢
  rw [hsub] at hap
  rw [hsub']
  omega

/-- **A frame slot is off a callee's stack**: the `n` bytes `o` above RSP, in the frame, for a callee entered at
the frame's base with `Sr + 8 ≤ S` bytes. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.offStack
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {S Sr : Nat} (hstk : StackOk m S) (hSr : Sr + 8 ≤ S)
    {d : MachineData} (hd : rspOf d = fragBase m) {o n : Nat} (hn : 0 < n) (hon : o + n ≤ size) :
    OffStack d Sr (off (rspOf m) o) n := by
  have hS0 := hstk.1
  have hnw : (rspOf m).toNat + size ≤ 2 ^ 64 := h.2.1
  have hb := fragBase_toNat (m := m) (by omega)
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m).toNat - 8 - Sr := by
    rw [hd, sub_toNat (x := fragBase m) (n := Sr) (by rw [hb]; omega), hb]
  have ho : (off (rspOf m) o).toNat = (rspOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; rw [ho]; omega, .inr ?_⟩
  rw [ho, hsub']
  omega

/-- A frame slot's bytes are frame bytes. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.inFrag_slot
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {o n : Nat} (hon : o + n ≤ size) {a : BitVec 64}
    (ha : InRange (off (rspOf m) o) n a) : InFrag m size a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have h8 := h.1
  have hnw : (rspOf m).toNat + size ≤ 2 ^ 64 := h.2.1
  have ho : (off (rspOf m) o).toNat = (rspOf m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rw [inRange_iff (by rw [ho]; omega), ho] at ha
  rw [h.inFrag_iff]
  omega

end

/-! ## The cuts -/

/-- A cut's region 0 is the fragment's frame of `size` bytes with the return slot (ghost 17 its base), and its
dirty ranges lie in it. -/
def DirtyFrag (size : Nat) (c : Cut2) : Bool :=
  c.rs[0]? == some (17, size + 8) && c.dirty.all fun q => q.1 == 0 && decide (q.2.2 ≤ size + 8)

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)}

/-- At a cut of a fragment entered from `m0` (`fsz = 8`), ghost 17 is the frame's base. -/
theorem base17 (hA : At2 k m0 8 Out H c P g st rel) : g 17 = fragBase m0 := by
  show g 17 = rspOf m0 - BitVec.ofNat 64 8
  rw [← hA.fixed.base]
  exact (BitVec.add_sub_cancel _ _).symm

/-- Region 0 of a cut whose region 0 is the frame. -/
theorem region0 (hA : At2 k m0 8 Out H c P g st rel) {size : Nat} (hrs : c.rs[0]? = some (17, size + 8))
    (d : MachineData) : (c.envAt k g d).regions[0]? = some (fragBase m0, size + 8) := by
  show (c.regions g)[0]? = _
  rw [Cut.regions_get, hrs, Option.map_some, base17 hA]

omit [Host] in
/-- **A byte of ranges of the frame region is a frame byte**: ranges `lim` of region 0 (the frame, from
`fragBase m0`), each within its `size + 8` bytes. -/
theorem inFrag_of_inLim {env : Env} {size : Nat} (h0 : env.regions[0]? = some (fragBase m0, size + 8))
    (hnw : NoWrap (fragBase m0) (size + 8)) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ size + 8)) = true) {a : BitVec 64}
    (h : InLim env lim a) : InFrag m0 size a := by
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hl
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨h0', hsz⟩ := hl q hq
  rw [h0', h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  unfold NoWrap at hnw
  unfold InFrag
  rw [inRange_iff hnw]
  omega

/-- **A dirty byte is a frame byte.** -/
theorem dirty_inFrag (hA : At2 k m0 8 Out H c P g st rel) {size : Nat} (hc : DirtyFrag size c = true)
    {a : BitVec 64} (h : InLim (c.envAt k g st.data) c.dirty a) : InFrag m0 size a := by
  simp only [DirtyFrag, Bool.and_eq_true, beq_iff_eq] at hc
  exact inFrag_of_inLim (region0 hA hc.1 st.data) (hA.wf.noWrap 0 _ _ (region0 hA hc.1 st.data)) hc.2 h

end

end

end ProverAsm.Runtime.Fragment

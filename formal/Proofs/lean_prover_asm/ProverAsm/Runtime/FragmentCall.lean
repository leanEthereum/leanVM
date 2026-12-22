module

public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.LibcWitness.Common
public import Elf.X64.Sym.Cfg.Rt

/-!
# A fragment's calls into the runtime

A fragment (`FragmentOrStop`) runs from `m0` as a function entered with `fsz = 8` (`Runtime.Fragment`): region 0
is its frame, the other regions of its cuts lie in a list `R` of the start's ranges. Its calls into the runtime
(`malloc`, `memcpy`, `__tls_get_addr`) share their arguments, stated here over what every fragment's
precondition gives: `FragmentFrame`, `RtPre` and `Regions`.

- `RegionsOff`: the cuts' ranges `R` are none of the runtime's, data memory, and above the stack the callees
  use; `regionsOff_frame`, `regionsOff_regions`, `regionsOff_got`, `regionsOff_sub` give it for the frame, the
  precondition's `Regions` (or a prefix of one) and the runtime's GOT slots, `.append` and `.mono` combine them.
- `OutF`: the fragment's outer memory, what code that dispatches may write from `m0` (`DispatchMem`) but `R`.
- `RtF`: the runtime along the fragment; `rtF_start` at the start, `RtF.walk` across a walk that writes only
  frame bytes, `RtF.post` after a call that gives it nothing.
- `FreshF`, `freshF_of_handed`, `freshF_of_fresh`, `FreshF.post`: a block a callee hands out.
- `poolReads_off`: the bytes the pool reads at the start are off a callee's footprint and the frame's regions.
- `callee_off`, `FreshF.callee_off`, `call_eff`: a call entered at the frame's base with `Sr + 8 ≤ S` bytes of
  stack misses `R` and the blocks handed out along the fragment, and its `RtPost` is a `CallEff` with the outer
  memory `OutF`.
-/

namespace ProverAsm.Runtime.Fragment

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## The cuts' ranges -/

/-- **The cuts' ranges `R` are off the callees' footprint at the start**: none of the runtime's, data memory, and
above the stack the fragment's callees use (the `S - 8` bytes below the frame). -/
def RegionsOff (σ0 : RtState) (S : Nat) (m0 : MachineData) (R : List (BitVec 64 × Nat)) : Prop :=
  ∀ p, InRegions R p →
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p

section
variable {σ0 : RtState} {S : Nat} {m0 : MachineData} {R R' : List (BitVec 64 × Nat)}

theorem RegionsOff.mono (h : RegionsOff σ0 S m0 R) (hs : ∀ p, InRegions R' p → InRegions R p) :
    RegionsOff σ0 S m0 R' := fun p hp => h p (hs p hp)

theorem RegionsOff.append (h : RegionsOff σ0 S m0 R) (h' : RegionsOff σ0 S m0 R') :
    RegionsOff σ0 S m0 (R ++ R') := fun p ⟨r, hr, hin⟩ =>
  (List.mem_append.mp hr).elim (fun hr => h p ⟨r, hr, hin⟩) fun hr => h' p ⟨r, hr, hin⟩

variable [Kraken.Labels]

/-- **The precondition's regions**, mapped at the start. -/
theorem regionsOff_regions (hstk : StackOk m0 S) (hreg : Regions σ0 m0 S R)
    (hmap : ∀ r ∈ R, Mapped m0.dmem r.1 r.2) : RegionsOff σ0 S m0 R := fun p ⟨r, hr, hin⟩ => by
  obtain ⟨⟨hnw, hap⟩, hno, -⟩ := hreg.1 r hr
  obtain ⟨i, hi, rfl⟩ := off_of_inRange hnw hin
  refine ⟨hno i hi, hmap r hr i hi, fun hb => ?_⟩
  have hsub := sub_toNat hstk.1
  have hl := (rspOf m0).isLt
  have hS0 := hstk.1
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hb
  rw [inRange_iff hnw] at hin
  unfold Apart at hap
  rw [hsub] at hap
  omega

/-- **The first `n` bytes of one of the precondition's regions**, mapped at the start. -/
theorem regionsOff_sub (hstk : StackOk m0 S) (hreg : Regions σ0 m0 S R) {r : BitVec 64 × Nat} (hr : r ∈ R)
    {n : Nat} (hn : n ≤ r.2) (hmap : Mapped m0.dmem r.1 n) : RegionsOff σ0 S m0 [(r.1, n)] :=
  fun p ⟨q, hq, hin⟩ => by
  rw [List.mem_singleton] at hq
  subst hq
  obtain ⟨⟨hnw, hap⟩, hno, -⟩ := hreg.1 r hr
  have hnw' : NoWrap r.1 n := by unfold NoWrap at hnw ⊢; omega
  obtain ⟨i, hi, rfl⟩ := off_of_inRange hnw' hin
  refine ⟨hno i (by omega), hmap i hi, fun hb => ?_⟩
  have hsub := sub_toNat hstk.1
  have hl := (rspOf m0).isLt
  have hS0 := hstk.1
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hb
  rw [inRange_iff hnw'] at hin
  unfold Apart at hap
  rw [hsub] at hap
  omega

/-- **The frame with its return slot.** -/
theorem regionsOff_frame {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {Sf size : Nat}
    {rs : List (BitVec 64 × Nat)} (hF : FragmentFrame σ0 pool wp cell T sc Sf size rs m0) (hstk : StackOk m0 S)
    (hS : 8 ≤ S) : RegionsOff σ0 S m0 [(fragBase m0, size + 8)] := fun p ⟨r, hr, hin⟩ => by
  rw [List.mem_singleton] at hr
  subst hr
  exact ⟨(hF.byte hin).1, hF.isSome hstk hS hin, hF.not_below hstk hin⟩

/-- **A runtime GOT slot.** -/
theorem regionsOff_got {rt : Runtime} (hRt : RtPre rt S σ0 m0) {l : Label} (hl : l ∈ runtimeSyms) :
    RegionsOff σ0 S m0 [(gotAddr l, 8)] := fun p ⟨r, hr, hin⟩ => by
  rw [List.mem_singleton] at hr
  subst hr
  obtain ⟨hw, hnw, hno⟩ := hRt.2.2.2.2.1.1 l hl
  obtain ⟨i, hi, rfl⟩ := off_of_inRange hnw hin
  refine ⟨hno i hi, hw.1 i hi, fun hb => hRt.2.2.2.2.2 l hl i hi ?_⟩
  unfold scratchRet InRange at *
  omega

end

/-! ## The runtime along the fragment -/

section
variable [Kraken.Labels]

/-- The fragment's outer memory: what code that dispatches may write from `m0`, but the cuts' ranges `R`. -/
def OutF (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (R : List (BitVec 64 × Nat)) (a : BitVec 64) : Prop :=
  DispatchMem S σ0 pool wp T sc m0 a ∧ ¬ InRegions R a

/-- **The runtime along the fragment** at `σ` in `d`: its invariant, its live blocks apart and mapped, its GOT
slots; it owns only what it owned at `m0` or what was not data memory then, and keeps every live block of `m0`
but the `T` workers' scratches' lines. -/
def RtF (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (σ : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ GotSlots σ d.dmem ∧ (∀ a, σ.own a → σ0.own a ∨ Unm m0 a) ∧
    ∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∈ σ.live

/-- **A block handed out along the fragment**: live at `σ`, not at `m0`, mapped and not wrapping in `d`, each
byte the runtime's at `m0` or not data memory then. -/
def FreshF (σ0 σ : RtState) (m0 : MachineData) (b : BitVec 64 × Nat) (d : MachineData) : Prop :=
  b ∈ σ.live ∧ b ∉ σ0.live ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
    ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)

/-- **The runtime along the fragment at its start.** -/
theorem rtF_start {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData}
    (hRt : RtPre rt S σ0 m0) : RtF rt σ0 T sc m0 σ0 m0 :=
  ⟨hRt.2.1, hRt.2.2.1, hRt.2.2.2.2.1, fun _ h => .inl h, fun _ hb _ => hb⟩

/-- **The runtime along the fragment across memory writes** `W` that miss its memory and its GOT slots. -/
theorem RtF.frame {rt : Runtime} {σ0 σ : RtState} {T : Nat} {sc : Scratches} {m0 d d' : MachineData}
    (h : RtF rt σ0 T sc m0 σ d) (hk : Kept d.dmem d'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W)
    (hW : ∀ a, W a → ¬ σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i) :
    RtF rt σ0 T sc m0 σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun p hp => hs p fun hw => (hW p hw).1 hp, LibcWitness.LiveApart.kept h.2.1 hk,
    LibcWitness.GotSlots.frame h.2.2.1 fun l hl i hi => hs _ fun hw => (hW _ hw).2 l hl i hi rfl, h.2.2.2⟩

omit [Kraken.Labels] in
/-- A byte not data memory after kept memory was not data memory before. -/
theorem unm_of_kept {m0 : MachineData} {d : DataMem} (hk : Kept m0.dmem d) {a : BitVec 64}
    (h : (d.get? a).isNone) : Unm m0 a := by
  unfold Unm
  cases h0 : m0.dmem.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **The runtime after a call** that gives it nothing (`NoGift`), from the runtime along the fragment: its
`RtPost` with memory kept since the start. -/
theorem RtF.post {rt : Runtime} {σ0 σ σ' : RtState} {T : Nat} {sc : Scratches} {m0 d1 d2 : MachineData}
    {Sr : Nat} {G : BitVec 64 → Prop} (h : RtF rt σ0 T sc m0 σ d1) (hk : Kept m0.dmem d1.dmem)
    (hpost : RtPost rt Sr σ σ' G d1 d2) (hng : NoGift σ σ' d1) (hkl : KeepsLive σ σ') :
    RtF rt σ0 T sc m0 σ' d2 :=
  ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha => (hng a ha).elim (h.2.2.2.1 a)
    fun hn => .inr (unm_of_kept hk hn), fun b hb hn => hkl b (h.2.2.2.2 b hb hn)⟩

omit [Kraken.Labels] in
/-- **A block a call handed out is one along the fragment**: handed out (`Handed`, no gift) by a call from a
runtime state that owns only what the start's owned or what was not data memory then, live after it, the
start's live blocks apart from its memory and mapped. -/
theorem freshF_of_handed {σ0 σ σ' : RtState} {m0 d1 d2 : MachineData} {Sr : Nat} {b : BitVec 64 × Nat}
    (hla0 : LiveApart σ0 m0.dmem) (hk : Kept m0.dmem d1.dmem) (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a)
    (hH : Handed Sr σ σ' (fun _ => False) d1 d2 b.1 b.2) (hin : b ∈ σ'.live) (hn : 0 < b.2) :
    FreshF σ0 σ' m0 b d2 := by
  have hby : ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) := fun i hi => by
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hσ _ h
    · exact .inr (unm_of_kept hk h)
    · exact h.elim
  refine ⟨hin, fun h0 => ?_, hH.1, hH.2.1, hby⟩
  rcases hby 0 hn with h | h
  · exact hla0.1 b h0 0 hn h
  · have := (hla0.2.2 b h0).1 0 hn
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

omit [Kraken.Labels] in
/-- **A block a call handed out (`Fresh`) is one along the fragment.** -/
theorem freshF_of_fresh {σ0 σ σ' : RtState} {m0 d1 d2 : MachineData} {Sr : Nat} {b : BitVec 64 × Nat}
    (hla0 : LiveApart σ0 m0.dmem) (hk : Kept m0.dmem d1.dmem) (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a)
    (hf : Fresh Sr σ σ' d1 d2 b.1 b.2) (hn : 0 < b.2) : FreshF σ0 σ' m0 b d2 :=
  freshF_of_handed hla0 hk hσ hf.1 hf.2.1 hn

omit [Kraken.Labels] in
/-- A block handed out along the fragment stays one at a later runtime state that keeps it live, its live blocks
mapped. -/
theorem FreshF.post {σ0 σ σ' : RtState} {m0 d d' : MachineData} {b : BitVec 64 × Nat} (h : FreshF σ0 σ m0 b d)
    (hla : LiveApart σ' d'.dmem) (hkl : KeepsLive σ σ') : FreshF σ0 σ' m0 b d' :=
  ⟨hkl _ h.1, h.2.1, (hla.2.2 _ (hkl _ h.1)).1, h.2.2.2⟩

/-- `GotApart` of a range holds of its sub-ranges. -/
theorem GotApart.sub {a b : BitVec 64} {n k : Nat} (h : GotApart a n) (hs : ∀ x, InRange b k x → InRange a n x) :
    GotApart b k := fun l hl i hi hr => h l hl i hi (hs _ hr)

section
variable {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {m0 : MachineData}
  {R : List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
/-- **The cuts' ranges are off a callee's footprint**: none of the runtime's at a state `σ` that owns only what
the start's owned or what was not data memory then, nor a callee's stack (entered at the frame's base with
`Sr + 8 ≤ S`). -/
theorem callee_off (hoff : RegionsOff σ0 S m0 R) (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S) {σ : RtState}
    (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {d : MachineData} (hd : rspOf d = fragBase m0) {p : BitVec 64}
    (hp : InRegions R p) : ¬ σ.own p ∧ ¬ scratch d Sr p := by
  obtain ⟨hno, hsome, hbel⟩ := hoff p hp
  refine ⟨fun ho => ?_, fun hs => hbel (callee_scratch hstk hSr hd hs).1⟩
  rcases hσ p ho with h' | h'
  · exact hno h'
  · unfold Unm at h'
    rw [Option.isNone_iff_eq_none.mp h'] at hsome
    cases hsome

omit [Kraken.Labels] in
/-- The runtime's memory at the start is the fragment's outer memory. -/
theorem outF_own (hoff : RegionsOff σ0 S m0 R) {p : BitVec 64} (hp : σ0.own p) :
    OutF S σ0 pool wp T sc m0 R p :=
  ⟨.inr (.inl hp), fun hk => (hoff p hk).1 hp⟩

omit [Kraken.Labels] in
/-- The stack below the frame is the fragment's outer memory. -/
theorem outF_below (hoff : RegionsOff σ0 S m0 R) {p : BitVec 64}
    (hp : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p) : OutF S σ0 pool wp T sc m0 R p :=
  ⟨.inl (Nat.lt_of_lt_of_le hp (Nat.sub_le S 8)), fun hk => (hoff p hk).2.2 hp⟩

/-- **The bytes the pool reads at the start (`PoolReads`) are off a callee's footprint**: none of the runtime's,
of the start's stack and return address, or of the regions `rs` the frame names (`FragmentFrame`); from
`SharedApart`, `PanicFree` (its regions holding `rs`), `RodataSafe` (holding `GLOBAL_PANIC_COUNT`), the
scratches (`PoolReady`, `FragmentFrame`) and `ScratchPre`. -/
theorem poolReads_off {cell : BitVec 64} {rs rs' ro : List (BitVec 64 × Nat)} {size : Nat}
    (hF : FragmentFrame σ0 pool wp cell T sc S size rs m0) (hstk : StackOk m0 S)
    (hready : PoolReady σ0 T pool wp cell sc m0.dmem) (hpf : PanicFree S rs' m0)
    (hrs : ∀ p, InRegions rs p → InRegions rs' p) (hro : ProverAsm.Statement.RodataSafe σ0 pool wp T m0.dmem ro)
    (hpc : (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8) ∈ ro) (hsp : ScratchPre T sc rs)
    {q : BitVec 64} (hq : PoolReads pool wp T cell sc.tbs sc.off m0.dmem q) :
    ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ InRegions rs q := by
  have shared : DispatchShared pool wp T cell m0.dmem q →
      ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ InRegions rs q := fun hs => by
    obtain ⟨hsr, ho, -, hin⟩ := hF.2.2.2.2.2.1.2 q hs
    exact ⟨ho, hsr, fun ⟨r, hr, h⟩ => hin ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), h⟩⟩
  rcases hq with h | h | h | h | h | ⟨i, hi, h⟩
  · exact shared (.inl h)
  · exact shared (.inr (.inl (by unfold InRange at h ⊢; unfold topoBytes at h; omega)))
  · exact shared (.inr (.inr (.inl (by unfold InRange at h ⊢; omega))))
  · exact shared (.inr (.inr (.inr h)))
  · change InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q at h
    obtain ⟨⟨hnw, hap⟩, hra⟩ := hpf
    obtain ⟨j, hj, rfl⟩ := off_of_inRange hnw h
    refine ⟨(hro _ hpc j hj).1, fun hs => ?_, fun hr => hra _ ⟨_, List.mem_singleton_self _, h⟩ (hrs _ hr)⟩
    have hsub := sub_toNat hstk.1
    exact not_apart hnw (by unfold NoWrap; rw [hsub]; have := hstk.1; have := hstk.2.1; omega) h hs hap
  · have hsc : InRegions (sc.regions T) q :=
      ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
    exact ⟨(hready.2.2.2 i hi).2.2.2 q h, fun hs => hF.stackScratch hs hsc, hsp q hsc⟩

/-- **A block handed out along the fragment is off a callee's footprint**: live at `σ` (whose live blocks are
apart from its memory), and not the callee's stack, which was data memory and none of the runtime's at the
start (entered at the frame's base with `Sr + 8 ≤ S`). -/
theorem FreshF.callee_off {rt : Runtime} {σ : RtState} {b : BitVec 64 × Nat} {d d1 : MachineData}
    (h : FreshF σ0 σ m0 b d) (hla : LiveApart σ d1.dmem) (hRt : RtPre rt S σ0 m0) (hSr : Sr + 8 ≤ S)
    (hd : rspOf d1 = fragBase m0) {i : Nat} (hi : i < b.2) :
    ¬ σ.own (b.1 + BitVec.ofNat 64 i) ∧ ¬ scratch d1 Sr (b.1 + BitVec.ofNat 64 i) := by
  refine ⟨hla.1 b h.1 i hi, fun hs => ?_⟩
  have hb := (callee_scratch hRt.1 hSr hd hs).1
  have hS0 := hRt.1.1
  have hsub := sub_toNat hS0
  have hl := (rspOf m0).isLt
  have hr : scratchRet m0 S (b.1 + BitVec.ofNat 64 i) := by
    unfold scratchRet
    rw [inRange_iff (by rw [hsub]; have := hRt.1.2.1; omega), hsub]
    rw [inRange_iff (by rw [hsub]; omega), hsub] at hb
    omega
  rcases h.2.2.2.2 i hi with ho | hu
  · exact hRt.2.2.2.1 _ hr ho
  · unfold scratchRet at hr
    have hm : Mapped m0.dmem (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := hRt.1.2.2
    obtain ⟨j, hj, he⟩ := off_of_inRange (by unfold NoWrap; rw [hsub]; have := hRt.1.2.1; omega) hr
    have := hm j hj
    rw [← he] at this
    unfold Unm at hu
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this

end

end

/-! ## Walks and calls -/

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {m0 : MachineData} {R : List (BitVec 64 × Nat)} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- **A walk that writes only frame bytes keeps the runtime along the fragment.** -/
theorem RtF.walk {cell : BitVec 64} {Sf size : Nat} {rs : List (BitVec 64 × Nat)}
    (hF : FragmentFrame σ0 pool wp cell T sc Sf size rs m0) (hstk : StackOk m0 S) (hS : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hrs : A.rs[0]? = some (17, size + 8)) {σ : RtState}
    (hrt : RtF rt σ0 T sc m0 σ st.data) (hm : Match (A.envAt k g st.data) S' st1.data)
    {lim : List (Nat × Nat × Nat)} (hlim : lim.all (fun q => q.1 == 0 && decide (q.2.2 ≤ size + 8)) = true)
    (hw : writesWithin S' lim = true) : RtF rt σ0 T sc m0 σ st1.data := by
  refine hrt.frame (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) fun a ha => ?_
  have hf := inFrag_of_inLim (region0 hA hrs st.data) hF.noWrap hlim ha
  exact ⟨hF.not_own hstk hS (X := fun _ => False) (fun _ h => h.elim)
      (fun a h => (hrt.2.2.2.1 a h).elim .inl fun u => .inr (.inl u)) hf,
    fun l hl i hi he => hF.gotApart l hl i hi (he ▸ hf)⟩

/-- **A call into the runtime from the fragment** entered at the frame's base with `Sr + 8 ≤ S` bytes, the
runtime at `σ` owning only what the start's owned or what was not data memory then, the cut's regions none of
its memory nor the callee's stack (`callee_off` for regions in `R`, `FreshF.callee_off` for blocks handed out
along the fragment), its gift `G` in the callee's ranges `clim`: its `RtPost` is a `CallEff` with the
fragment's outer memory. -/
theorem call_eff (hoff : RegionsOff σ0 S m0 R) (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S)
    (hA : At2 k m0 8 (OutF S σ0 pool wp T sc m0 R) H A P g st)
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = fragBase m0)
    {σ σ' : RtState} (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a)
    (hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ scratch st1.data Sr (b + BitVec.ofNat 64 i))
    {G : BitVec 64 → Prop} {clim : List (Nat × Nat × Nat)} (hG : ∀ a, G a → InLim (A.envAt k g st.data) clim a)
    {d2 : MachineData} (hpost : RtPost rt Sr σ σ' G st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutF S σ0 pool wp T sc m0 R) m0 B g' p clim
      (fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) st1.data d2 :=
  CallEff.of_rtpost_in hpost (hA.kept.trans (hm.kept_ro hA.wf))
    (fun a ha => (hσ a ha).imp_left (outF_own hoff))
    (fun _ ha => .inl (outF_below hoff (callee_scratch hstk hSr hrsp ha).1)) hG
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    fun r b n hr i hi hh => hh.elim (hap r b n hr i hi).1 (hap r b n hr i hi).2

end

end

end ProverAsm.Runtime.Fragment

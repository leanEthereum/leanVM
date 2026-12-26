module

public import ProverAsm.Runtime.Hole
public import ProverAsm.Commit.X64.Keep.Start
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Commit.X64.RegionsRo
public import Elf.X64.Sym.Cfg.RtKeep
import Elf.X64.Sym.Cfg.RtPost

/-!
# What `commit_keeping`'s cut proofs carry

The fragment runs from `m0` (`CommitPre`) as a function entered with `fsz = 8` (`Keep.Start`). Its outer memory
(`OutK`) is what code that dispatches may write from `m0` (`DispatchMem`, `CommitPost`'s frame) but the cuts'
regions (`keepRegions`): the runtime's memory, the stack below the frame, the pool's memory and the workers'
scratches. The runtime along the fragment is at some `σ` (`RtK`): its invariant, its live blocks apart and
mapped, its GOT slots, owning only what it owned at `m0` or what was not data memory then, and keeping every
live block of `m0` but the scratches' lines. A block a callee hands out is `FreshK`: live, new, and taken from
the runtime's memory at `m0` or from what was not data memory then.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

/-! ## The bytes that the pool's code uses -/

section
variable [Kraken.Labels] {σ : RtState} {pool wp cell : BitVec 64} {T : Nat} {sc : Scratches} {Sf size : Nat}
  {rs ix : List (BitVec 64 × Nat)} {m : MachineData}

/-- What the pool's threads may write at any time is of their memory. -/
theorem lateMem_worker {tbs : Nat → BitVec 64} {d : DataMem} {q : BitVec 64} (hT : 2 ≤ T) (hq : LateMem σ T tbs q) :
    WorkerMem σ wp T tbs d q :=
  hq.elim (fun hs ↦ .inr ⟨hT, hs⟩) fun ⟨i, _, hi, hin⟩ ↦ .inl ⟨i, hi, .inr hin⟩

/-- A worker's record is of what the pool's threads may write at any time. -/
theorem lateMem_record {tbs : Nat → BitVec 64} {q : BitVec 64}
    (h : ∃ i, 0 < i ∧ i < T ∧ InRange (σ.thr i) threadBytes q) : 2 ≤ T ∧ LateMem σ T tbs q :=
  let ⟨i, h0, hi, hin⟩ := h
  ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl hin⟩)⟩

/-- **A byte that the pool's code uses**, a dispatch's (`DispatchReads`) or its threads' (`WorkerMem`), is off the
stack, none of the runtime's, no GOT slot's, in no scratch, and apart from the frame and the regions. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.used
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) :
    ¬ scratchRet m Sf q ∧ ¬ σ.own q ∧ GotApart q 1 ∧
      ¬ InRegions (sc.regions T ++ (Fragment.fragBase m, size + 8) :: rs) q :=
  h.sharedApart.2.2.2.1 q hq

/-- **A byte that a dispatch or the pool's threads may write**: as `used`. -/
theorem _root_.ProverAsm.Statement.Commit.X64.FragmentFrame.written
    (h : FragmentFrame σ pool wp cell T sc Sf size rs m ix) {q : BitVec 64}
    (hq : PoolMem pool wp T m.dmem q ∨ 2 ≤ T ∧ LateMem σ T sc.tbs q) :
    ¬ scratchRet m Sf q ∧ ¬ σ.own q ∧ GotApart q 1 ∧
      ¬ InRegions (sc.regions T ++ (Fragment.fragBase m, size + 8) :: rs) q :=
  h.used (hq.imp .inl fun ⟨hT, hl⟩ ↦ lateMem_worker hT hl)

end

section
variable [Kraken.Labels]

/-- The message's lane blocks at the start `m0`: its words over `2^(log_n - 6)`. -/
def nLanesOf (m0 : MachineData) : Nat := proveCommitLoc.msgLen m0 / 2 ^ (proveCommitLoc.logN m0 - 6)

/-- The codeword's log at the start, `log_n - 6 + log_inv_rate`. -/
def codeLogOf (m0 : MachineData) : Nat := proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0

/-- The builder `new` returns: `2^N` leaves, rows of `rowWordsOf n_lanes` words, `n_lanes` data words, 64 leaf
words. -/
def builder0 (lanes : Nat) (m0 : MachineData) : Builder :=
  Builder.new (2 ^ codeLogOf m0) (rowWordsOf (nLanesOf m0)) (nLanesOf m0) 64 lanes

/-- The fragment's outer memory: what code that dispatches may write from `m0`, but the cuts' regions. -/
def OutK (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (a : BitVec 64) : Prop :=
  DispatchMem S σ0 pool wp T sc m0 a ∧ ¬ InRegions (keepRegions m0) a

/-- **The runtime along the fragment** at `σ` in `d`, before its first dispatch: its invariant, its live blocks
apart and mapped, its GOT slots; it owns only what it owned at `m0` or what was not data memory then, and keeps
every live block of `m0` but the `T` workers' scratches' lines; the pool ready for a dispatch with the scratches
`sc` (`PoolReady`), its memory no more than at `m0`; each block live at `σ` but not at `m0` taken from the
runtime's memory at `m0` or from what was not data memory then; the hole left alone since `m0` (`HoleKept`); and the
threads those of `m0`. -/
def RtK (rt : Runtime) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData)
    (σ : RtState) (d : MachineData) : Prop :=
  rt.Inv σ d.dmem ∧ LiveApart σ d.dmem ∧ GotSlots σ d.dmem ∧ (∀ a, σ.own a → σ0.own a ∨ Unm m0 a) ∧
    (∀ b ∈ σ0.live, b ∉ sc.blocks T → b ∈ σ.live) ∧ PoolReady σ T pool wp cell sc d.dmem ∧
    (∀ q, PoolMem pool wp T d.dmem q → PoolMem pool wp T m0.dmem q) ∧
    (∀ b ∈ σ.live, b ∉ σ0.live → ∀ p, InRange b.1 b.2 p → σ0.own p ∨ Unm m0 p) ∧ HoleKept m0 d ∧
    SameThreads σ0 σ

/-- **A block handed out along the fragment**: live at `σ`, not at `m0`, mapped and not wrapping in `d`, each
byte the runtime's at `m0` or not data memory then. -/
def FreshK (σ0 σ : RtState) (m0 : MachineData) (b : BitVec 64 × Nat) (d : MachineData) : Prop :=
  b ∈ σ.live ∧ b ∉ σ0.live ∧ Mapped d.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧
    ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i)

/-! ## The runtime across writes -/

/-- The pool's memory after a change of memory that keeps the workers' array, which the pool ready for a
dispatch maps, is what it was. -/
theorem poolMem_back {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {σ : RtState} {d d' : DataMem}
    (h : PoolReady σ T pool wp cell sc d) {W : BitVec 64 → Prop} (hs : SameOutside d d' W)
    (hP : ∀ a, W a → (d.get? a).isSome → ¬ PoolReads pool wp T cell sc.tbs sc.off d a) {q : BitVec 64}
    (hq : PoolMem pool wp T d' q) : PoolMem pool wp T d q :=
  (ProverX64V3Clmul.Runtime.poolMem_congr_of (fun hT x hx => hs x fun hw => by
    have hm := (h.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.1 _ hx
    rw [eq_add_off] at hm
    exact hP x hw hm (.inl (.inl ⟨hT, .inr (.inl hx)⟩))) q).mp hq

/-- **The runtime along the fragment across memory writes** `W` that miss its memory, its GOT slots and the
mapped bytes the pool ready for a dispatch reads (`PoolReads`). -/
theorem RtK.frame {rt : Runtime} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {m0 d d' : MachineData} (h : RtK rt σ0 T pool wp cell sc m0 σ d) (hk : Kept d.dmem d'.dmem)
    {W : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem W)
    (hh : HoleKept d d')
    (hW : ∀ a, W a → ¬ σ.own a ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, a ≠ gotAddr l + BitVec.ofNat 64 i)
    (hP : ∀ a, W a → (d.dmem.get? a).isSome → ¬ PoolReads pool wp T cell sc.tbs sc.off d.dmem a) :
    RtK rt σ0 T pool wp cell sc m0 σ d' :=
  ⟨rt.inv_frame σ _ _ h.1 fun p hp => hs p fun hw => (hW p hw).1 hp, LibcWitness.LiveApart.kept h.2.1 hk,
    LibcWitness.GotSlots.frame h.2.2.1 fun l hl i hi => hs _ fun hw => (hW _ hw).2 l hl i hi rfl, h.2.2.2.1,
    h.2.2.2.2.1, PoolReady.of_agree h.2.2.2.2.2.1 ⟨rfl, rfl⟩ (LibcWitness.LiveApart.kept h.2.1 hk)
      (fun q _ hm => hk q hm) (fun q hq hm => hs q fun hw => hP q hw hm hq)
      (fun _ hb => hb) (fun _ hb => hb) fun _ ho => .inl ho,
    fun q hq => h.2.2.2.2.2.2.1 q (poolMem_back h.2.2.2.2.2.1 hs hP hq), h.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.1.trans hh, h.2.2.2.2.2.2.2.2.2⟩

/-- The last argument of the fragment's cuts from its first dispatch on: its calls may unmap only what the runtime could
change at the start. -/
abbrev relK (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) : Option (BitVec 64 → Prop) :=
  rtRel (RtMem σ0 T sc.lines m0.dmem)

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

omit [Kraken.Labels] in
/-- A byte not data memory before the first dispatch was the runtime's at the start or not data memory then. -/
theorem own_or_unm {σ0 : RtState} {m0 : MachineData} {d : DataMem} (hk : KeptOff σ0.own m0.dmem d) {a : BitVec 64}
    (h : (d.get? a).isNone) : σ0.own a ∨ Unm m0 a :=
  ProverX64V3Clmul.Runtime.isNone_of_keptOff hk h

omit [Kraken.Labels] in
/-- A byte not data memory along the fragment is one that the runtime could change at the start. -/
theorem rtMem_of_none {σ0 : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {d : DataMem}
    (hk : KeptOff (RtMem σ0 T lines m0.dmem) m0.dmem d) {a : BitVec 64} (h : (d.get? a).isNone) :
    RtMem σ0 T lines m0.dmem a :=
  (ProverX64V3Clmul.Runtime.isNone_of_keptOff hk h).elim id fun h => .inr (.inl h)

/-- **The runtime after a call** that gives it nothing (`NoGift`), from the runtime along the fragment: its
`RtPost` with memory kept since the start, its writes off the mapped bytes the pool reads, and each block it
makes live taken from the runtime's memory or from what was not data memory at the call. -/
theorem RtK.post {rt : Runtime} {σ0 σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {m0 d1 d2 : MachineData} {Sr : Nat} {G : BitVec 64 → Prop} (h : RtK rt σ0 T pool wp cell sc m0 σ d1)
    (hk : KeptOff σ0.own m0.dmem d1.dmem) (hpost : RtPost rt Sr σ σ' G d1 d2) (hng : NoGift σ σ' d1)
    (hkl : KeepsLive σ σ') (hh : HoleKept d1 d2)
    (hP : ∀ a, (σ.own a ∨ scratch d1 Sr a ∨ G a ∨ (d1.dmem.get? a).isNone) → (d1.dmem.get? a).isSome →
      ¬ PoolReads pool wp T cell sc.tbs sc.off d1.dmem a)
    (hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d1.dmem.get? p).isNone) :
    RtK rt σ0 T pool wp cell sc m0 σ' d2 := by
  have hs := hpost.2.2.2.1
  refine ⟨hpost.2.1, hpost.2.2.1, hpost.got, fun a ha => (hng a ha).elim (h.2.2.2.1 a)
    fun hn => own_or_unm hk hn, fun b hb hn => hkl b (h.2.2.2.2.1 b hb hn),
    PoolReady.of_agree_lines h.2.2.2.2.2.1 hpost.threads hpost.2.2.1
      (fun i hi q hq => let hw := (h.2.2.2.2.2.1.1.2.2.2.1 i hi).2.2.2.2.2.1 q hq
        hpost.keepOff q hw.2.1 hw.1)
      (fun q hq hm => hs q fun hw => hP q hw hm hq) (fun _ _ _ hb => hkl _ hb) (fun b hb _ => hkl b hb)
      (fun q _ ho => hng q ho) fun b hb => (Classical.em (b ∈ σ.live)).imp_right fun hn i hi q hq hin => ?_,
    fun q hq => h.2.2.2.2.2.2.1 q (poolMem_back h.2.2.2.2.2.1 hs hP hq), fun b hb hb0 p hp => ?_,
    h.2.2.2.2.2.2.2.2.1.trans hh, hpost.threads.1.trans h.2.2.2.2.2.2.2.2.2.1,
    hpost.threads.2.trans h.2.2.2.2.2.2.2.2.2.2⟩
  · obtain ⟨hm, ho⟩ := PoolReady.tlsByte h.2.2.2.2.2.1 hi hq
    rcases hnew b hb hn q hin with ho' | hu
    · exact ho ho'
    · rw [Option.isNone_iff_eq_none.mp hu] at hm; cases hm
  by_cases hbs : b ∈ σ.live
  · exact h.2.2.2.2.2.2.2.1 b hbs hb0 p hp
  · rcases hnew b hb hbs p hp with ho | hn
    · exact h.2.2.2.1 p ho
    · exact own_or_unm hk hn

omit [Kraken.Labels] in
/-- The blocks a call made live, each `Fresh`, came from the runtime's memory or from what was not data
memory at the call. -/
theorem new_of_fresh {σ σ' : RtState} {Sr : Nat} {d1 d2 : MachineData}
    (h : ∀ b ∈ σ'.live, b ∉ σ.live → Fresh Sr σ σ' d1 d2 b.1 b.2) :
    ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → σ.own p ∨ (d1.dmem.get? p).isNone := by
  intro b hb hn p hp
  have hH := (h b hb hn).1
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hH.2.1 hp
  rcases (hH.2.2 i hi).1 with ho | hu | hf
  · exact .inl ho
  · exact .inr hu
  · exact hf.elim

omit [Kraken.Labels] in
/-- **A block a call handed out is one along the fragment**: `Fresh` from a runtime state that owns only what
the start's owned or what was not data memory then, the start's live blocks apart from its memory and mapped. -/
theorem freshK_of_fresh {σ0 σ σ' : RtState} {m0 d1 d2 : MachineData} {Sr : Nat} {b : BitVec 64 × Nat}
    (hla0 : LiveApart σ0 m0.dmem) (hk : KeptOff σ0.own m0.dmem d1.dmem) (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a)
    (hf : Fresh Sr σ σ' d1 d2 b.1 b.2) (hn : 0 < b.2) : FreshK σ0 σ' m0 b d2 := by
  obtain ⟨hH, hin, -⟩ := hf
  have hby : ∀ i < b.2, σ0.own (b.1 + BitVec.ofNat 64 i) ∨ Unm m0 (b.1 + BitVec.ofNat 64 i) := fun i hi => by
    rcases (hH.2.2 i hi).1 with h | h | h
    · exact hσ _ h
    · exact own_or_unm hk h
    · exact h.elim
  refine ⟨hin, fun h0 => ?_, hH.1, hH.2.1, hby⟩
  rcases hby 0 hn with h | h
  · exact hla0.1 b h0 0 hn h
  · have := (hla0.2.2 b h0).1 0 hn
    unfold Unm at h
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- `GotApart` of a range holds of its sub-ranges. -/
theorem GotApart.sub {a b : BitVec 64} {n k : Nat} (h : GotApart a n) (hs : ∀ x, InRange b k x → InRange a n x) :
    GotApart b k := fun l hl i hi hr => h l hl i hi (hs _ hr)

/-! ## The start's regions -/

section
variable {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData}

/-- **A GOT slot's byte** of one of the runtime's functions is none of the runtime's at the start, data memory,
and off the stack the fragment's callees use. -/
theorem got_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {l} (hl : l ∈ runtimeSyms)
    {p : BitVec 64} (hin : InRange (gotAddr l) 8 p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
  have hRt := h.2.2.2.1
  obtain ⟨hw, hnw, hno⟩ := hRt.2.2.2.2.1.1 l hl
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnw hin
  refine ⟨hno i hi, hw.1 i hi, fun hb => hRt.2.2.2.2.2 l hl i hi ?_⟩
  unfold scratchRet InRange at *
  omega

/-- **The cuts' regions at the start** (`keepRegions`) are none of the runtime's, data memory, and above the
stack the fragment's callees use (the `S - 8` bytes below the frame). -/
theorem keep_off (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {p : BitVec 64}
    (hp : InRegions (keepRegions m0) p) :
    ¬ σ0.own p ∧ (m0.dmem.get? p).isSome ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) p := by
  obtain ⟨-, -, hF, hRt, hPool, -⟩ := id h
  have hstk := hRt.1
  have hS0 := hstk.1
  have hsub := Fragment.sub_toNat hS0
  have hlo : (rspOf m0 - BitVec.ofNat 64 S).toNat + (S - 8) ≤ 2 ^ 64 := by
    rw [hsub]; have := (rspOf m0).isLt; omega
  obtain ⟨r, hr, hin⟩ := hp
  simp only [keepRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have hfr : Fragment.InFrag m0 2888 p := hin
    exact ⟨(hF.byte hfr).1, hF.isSome hstk hS hfr, hF.not_below hstk hfr⟩
  · -- `TOPOLOGY`'s bytes are read by a dispatch, which `SharedApart` puts off the stack and the runtime
    have hin' : InRange (addrOf topologyLabel) 20 p := hin
    have hsh := hF.sharedApart.2.2.2.1 p (.inl (.inr (.inl hin')))
    refine ⟨hsh.2.1, ?_, fun hb => hsh.1 (by unfold scratchRet InRange at *; omega)⟩
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hF.sharedApart.2.1 hin'
    exact TopologyAt.mapped hPool.1.1 i hi
  · exact got_off (l := "malloc") h (by simp [runtimeSyms]) hin
  · exact got_off (l := "free") h (by simp [runtimeSyms]) hin
  · exact got_off (l := "memcpy") h (by simp [runtimeSyms]) hin

/-- A byte of the fragment's frame is data memory at the start. -/
theorem inFrag_isSome (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {a : BitVec 64} (ha : Fragment.InFrag m0 2888 a) : (m0.dmem.get? a).isSome := by
  obtain ⟨i, hi, rfl⟩ := h.2.2.1.inFrag_off ha
  exact h.2.2.1.mapped h.2.2.2.1.1 hS i hi

/-- A frame byte is none that the runtime could change at the start. -/
theorem frame_not_rtMem (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {a : BitVec 64}
    (ha : Fragment.InFrag m0 2888 a) : ¬ RtMem σ0 T sc.lines m0.dmem a := by
  rintro (ho | hu | ⟨i, hi, hl⟩)
  · exact (h.2.2.1.byte ha).1 ho
  · have := inFrag_isSome h hS ha
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact (h.2.2.1.byte ha).2 ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩

/-- A frame slot is data memory along the fragment. -/
theorem frame_mapped (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {d : DataMem}
    (hk : KeptOff (RtMem σ0 T sc.lines m0.dmem) m0.dmem d) {o n : Nat} (hon : o + n ≤ 2888) :
    Mapped d (frameAt m0 o) n := fun _ hi =>
  have hf := h.2.2.1.inFrag_slot hon (ProverAsm.Runtime.inRange_add hi)
  hk _ (frame_not_rtMem h hS hf) (inFrag_isSome h hS hf)

/-- **The runtime along the fragment at its start.** -/
theorem rtK_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) :
    RtK rt σ0 T pool wp cell sc m0 σ0 m0 :=
  ⟨h.2.2.2.1.2.1, h.2.2.2.1.2.2.1, h.2.2.2.1.2.2.2.2.1, fun _ h => .inl h, fun _ hb _ => hb, h.2.2.2.2.1,
    fun _ hq => hq, fun _ hb hn => absurd hb hn, HoleKept.refl m0, rfl, rfl⟩

/-- **The cuts' regions are off a callee's footprint**: none of the runtime's at a state `σ` that owns only what
the start's owned or what was not data memory then, nor a callee's stack (entered at the frame's base with
`Sr + 8 ≤ S`). -/
theorem keep_callee (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {d : MachineData}
    (hd : rspOf d = Fragment.fragBase m0) {p : BitVec 64} (hp : InRegions (keepRegions m0) p) :
    ¬ σ.own p ∧ ¬ scratch d Sr p := by
  obtain ⟨hno, hsome, hbel⟩ := keep_off h (by omega) hp
  refine ⟨fun ho => ?_, fun hs => hbel (Fragment.callee_scratch h.2.2.2.1.1 hSr hd hs).1⟩
  rcases hσ p ho with h' | h'
  · exact hno h'
  · unfold Unm at h'
    rw [Option.isNone_iff_eq_none.mp h'] at hsome
    cases hsome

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

/-- The read-only data `CommitPre` names: the tables, the vtables and the round constants. -/
abbrev roK : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions commitTables ++
    ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
    [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)]

/-- `roK` is part of `CommitPre`'s regions. -/
theorem roK_rs {m0 : MachineData} {msg : List K} {r : BitVec 64 × Nat} (hr : r ∈ roK) :
    r ∈ (proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0 ++
      ProverAsm.Statement.tableRegions commitTables ++
      ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] := by
  simp only [roK, List.mem_append] at hr ⊢
  tauto

/-- `roK` is part of `CommitPre`'s read-only data (`RodataSafe`). -/
theorem roK_ro {r : BitVec 64 × Nat} (hr : r ∈ roK) :
    r ∈ ProverAsm.Statement.tableRegions commitTables ++
      ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8),
        (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] := by
  simp only [roK, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
  tauto

omit [Kraken.Labels] in
/-- In a pairwise list `(a :: res) ++ tb ++ vt ++ rc`, a member of `res` and one of `tb ++ vt ++ rc` are related. -/
theorem pairwise_res {α : Type} {R : α → α → Prop} {a : α} {res tb vt rc : List α}
    (h : (a :: res ++ tb ++ vt ++ rc).Pairwise R) {q r : α} (hq : q ∈ res) (hr : r ∈ tb ++ vt ++ rc) : R q r := by
  obtain ⟨hX, -, hXr⟩ := List.pairwise_append.mp h
  obtain ⟨hY, -, hYv⟩ := List.pairwise_append.mp hX
  obtain ⟨-, -, hZt⟩ := List.pairwise_append.mp hY
  have hqZ : q ∈ a :: res := List.mem_cons_of_mem _ hq
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · exact hZt q hqZ r hr
    · exact hYv q (List.mem_append_left _ hqZ) r hr
  · exact hXr q (List.mem_append_left _ (List.mem_append_left _ hqZ)) r hr

/-- **The fragment writes none of its arguments' read-only bytes**: the message, the tables, the vtables and the
round constants hold no byte it may write of the frame. -/
theorem slotW_not {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {msg : List K} {m0 : MachineData} (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hS : 8 ≤ S) {r : BitVec 64 × Nat}
    (hr : r = (proveCommitLoc.msg m0, 8 * msg.length) ∨ r ∈ roK)
    {a : BitVec 64} (ha : InRange r.1 r.2 a) : ¬ SlotW m0 a := by
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, hpw⟩, -, -, hapF, -⟩ := h
  have hrs : r ∈ (proveCommitLoc.msg m0, 8 * msg.length) :: proveCommitLoc.results m0 ++
      ProverAsm.Statement.tableRegions commitTables ++
      ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
      [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] := by
    rcases hr with rfl | hr
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
    · exact roK_rs hr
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
        ProverAsm.Statement.tableRegions commitTables ++
        ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (commitVtables ++ transformVtables)) ++
        [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ hq)))
    refine Fragment.not_apart hoff.1 (hreg q hq').1.1 ha hqa ?_
    rcases hr with rfl | hr
    · have hp2 := List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_append.mp
        (List.pairwise_append.mp hpw).1).1).1
      exact hp2.1 q hq
    · exact (pairwise_res hpw hq hr).symm

/-! ## The bytes the pool reads -/

omit [Kraken.Labels] in
theorem inRange_mono {a q : BitVec 64} {n n' : Nat} (h : InRange a n q) (hn : n ≤ n') : InRange a n' q := by
  unfold InRange at *
  omega

omit [Kraken.Labels] in
/-- A byte of a mapped range is data memory. -/
theorem mapped_at {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  have := hm _ h
  rwa [eq_add_off] at this

/-- **The bytes the pool ready for a dispatch reads are data memory.** -/
theorem poolReads_mapped {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {σ : RtState} {d : DataMem}
    (h : PoolReady σ T pool wp cell sc d) {q : BitVec 64} (hq : PoolReads pool wp T cell sc.tbs sc.off d q) :
    (d.get? q).isSome :=
  PoolReady.reads_mapped h hq

/-- **A byte that the pool's code uses at the start is data memory**: a dispatch's or its threads'. -/
theorem used_mapped {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) : (m0.dmem.get? q).isSome := by
  have hR := h.2.2.2.2.1
  have hS := h.2.2.1.sharedApart.2.2.2.2.2
  have hst : 2 ≤ T → StartMem σ0 T sc.tbs q → (m0.dmem.get? q).isSome := fun hT hs ↦ (hS hT).1 q (.inl hs)
  rcases hq with hq | ⟨i, hi, ⟨hT, h0, hw, hin⟩ | hin⟩ | ⟨hT, hs⟩
  · exact poolReads_mapped hR (.inl hq)
  · have hl := ((hR.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 hw
    rw [hl] at hin
    exact hst hT (.inl ⟨i, h0, hi, .inl hin⟩)
  · exact (PoolReady.tlsByte hR hi (.inr (.inl hin))).1
  · exact hst hT hs

/-- **What a dispatch or the pool's threads may write after the dispatches since the start, they may at the start**: the
pool's memory gains only the records of workers that started, and the threads are the same. -/
theorem pool_start {rt : Runtime} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {lines : Nat → BitVec 64 × Nat} {m0 d : MachineData} (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d)
    {q : BitVec 64} (hq : PoolMem pool wp T d.dmem q ∨ 2 ≤ T ∧ LateMem σ T sc.tbs q) :
    PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q :=
  hq.elim (fun hp ↦ (hrt.2.2.2.1 q hp).imp_right lateMem_record) fun ⟨hT, hl⟩ ↦
    .inr ⟨hT, lateMem_threads hrt.2.2.2.2.2.2.2 hl⟩

/-- A byte of a frame slot the fragment writes is a frame byte. -/
theorem slotW_frag {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {a : BitVec 64} (ha : SlotW m0 a) :
    Fragment.InFrag m0 2888 a := by
  rcases ha with ha | ⟨r, hr, ha⟩
  · exact inRange_mono ha (by decide)
  · rw [slots_eq] at hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hall : ∀ s ∈ slotsW, s.1 + s.2 ≤ 2888 := by decide
    exact h.2.2.1.inFrag_slot (hall s hs) ha

/-- **What the fragment and its callees write is none of the bytes the pool reads** (`PoolReads`, at a state
`d` whose pool memory is the start's or a started worker's record, with the scratches' cells `sc`'s): a byte the
runtime owned at the start or that was unmapped then, the callees' stack below the frame, or a frame slot the fragment
writes. -/
theorem not_poolReads_of {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {d : DataMem}
    (hpm : ∀ q, PoolMem pool wp T d q → PoolMem pool wp T m0.dmem q ∨ ∃ i, 0 < i ∧ i < T ∧ InRange (σ0.thr i)
      threadBytes q)
    {lines : Nat → BitVec 64 × Nat}
    {a : BitVec 64}
    (ha : (σ0.own a ∨ Unm m0 a) ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) a ∨ SlotW m0 a) :
    ¬ PoolReads pool wp T cell { sc with lines := lines }.tbs { sc with lines := lines }.off d a := by
  intro hq
  have hfr : SlotW m0 a → Fragment.InFrag m0 2888 a := slotW_frag h
  have hused := used_mapped (q := a) h
  obtain ⟨-, -, hF, hRt, hPR, -⟩ := h
  have hstk : StackOk m0 S := hRt.1
  have hq0 : (DispatchReads pool wp T cell m0.dmem a ∨ WorkerMem σ0 wp T sc.tbs m0.dmem a) ∨
      ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes a := by
    rcases hq with (h1 | h1) | h1
    · exact .inl ((hpm a h1).imp .inl fun hr => let ⟨hT, hl⟩ := lateMem_record hr; lateMem_worker hT hl)
    · exact .inl (.inl (.inr h1))
    · exact .inr h1
  -- the callees' stack below the frame and the frame's return slot are the start's call stack
  have hsub := Fragment.sub_toNat hstk.1
  have hS0 := hstk.1
  have hl := (rspOf m0).isLt
  have h8 : 8 ≤ (rspOf m0).toNat := hF.1
  have stk : InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) a ∨ InRange (Fragment.fragBase m0) 8 a →
      scratchRet m0 S a := fun hs => by
    have h2 := hstk.2.1
    unfold scratchRet
    rw [inRange_iff (by rw [hsub]; omega), hsub]
    rcases hs with hs | hs
    · rw [inRange_iff (by rw [hsub]; omega), hsub] at hs
      omega
    · rw [inRange_iff (by rw [Fragment.fragBase_toNat h8]; omega), Fragment.fragBase_toNat h8] at hs
      omega
  have hcell : ∀ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes a → InRegions (sc.regions T) a :=
    fun i hi hc => ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩
  rcases ha with ho | hs | hw
  · rcases ho with ho | hu
    · rcases hq0 with hc | ⟨i, hi, hc⟩
      · exact (hF.used hc).2.1 ho
      · exact ((hPR.1.2.2.2.1 i hi).2.2.2.1 a hc).1 ho
    · have := hq0.elim hused fun hc => poolReads_mapped hPR (.inr hc)
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  · have hr := stk (.inl hs)
    rcases hq0 with hc | ⟨i, hi, hc⟩
    · exact (hF.used hc).1 hr
    · exact hF.stackScratch hr (hcell i hi hc)
  · have hf := hfr hw
    rcases hq0 with hc | ⟨i, hi, hc⟩
    · exact (hF.used hc).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hf⟩
    · exact (hF.byte hf).2 (hcell i hi hc)

/-- **What the fragment and its callees write is none of the bytes the pool reads**, at a state `d` with the
runtime along the fragment (`not_poolReads_of`). -/
theorem not_poolReads {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {msg : List K} {m0 : MachineData}
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σ : RtState}
    {d : MachineData} (hrt : RtK rt σ0 T pool wp cell sc m0 σ d) {a : BitVec 64}
    (ha : σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) a ∨ SlotW m0 a) :
    ¬ PoolReads pool wp T cell sc.tbs sc.off d.dmem a :=
  not_poolReads_of (lines := sc.lines) h hS (fun q hq => .inl (hrt.2.2.2.2.2.2.1 q hq)) (ha.imp_left (hrt.2.2.2.1 a))

end

end

end ProverAsm.Commit.X64.Keep

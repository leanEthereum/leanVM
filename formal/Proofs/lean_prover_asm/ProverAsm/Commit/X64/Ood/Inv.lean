module

public import ProverAsm.Commit.X64.Ood.Start
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Runtime.FragmentCall
public import ProverAsm.Commit.X64.RegionsRo
import Mathlib.Tactic.Tauto

/-!
# What `ood_sample`'s cut proofs carry

The fragment runs from `m0` (`OodPre`) as a function entered with `fsz = 8` (`Ood.Start`); its cuts' one region up
to the append is the frame (`oodRegions`). Its outer memory (`OutO`) is what `OodPost` lets it write outside the
frame: what code that dispatches may write from `m0` (`DispatchMem`), and the proof's old block `(buf, cap0)`, which
`do_reserve_and_handle` may move and free; never the frame. The runtime along the fragment is `Fragment.RtF`, a
block handed out `Fragment.FreshF` (`Runtime.FragmentCall`).

- `regionsOff_start`: the frame is off the callees' footprint at the start (`Fragment.RegionsOff`);
- `outO_not`: the outer memory holds no byte of the cuts' region;
- `CallEff.outO`: a call into the runtime from the fragment, its gift in the callee's ranges, is a `CallEff` with
  the outer memory `OutO` (`Fragment.call_effOf_rt`, whose outer memory `OutF` is in `OutO`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

section
variable [Kraken.Labels]

/-- **The fragment's outer memory**: what code that dispatches may write from `m0`, or the proof's old block, but
the frame. -/
def OutO (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (buf : BitVec 64) (cap0 : Nat)
    (m0 : MachineData) (a : BitVec 64) : Prop :=
  (DispatchMem S σ0 pool wp T sc m0 a ∨ InRange buf cap0 a) ∧ ¬ InRegions (oodRegions m0) a

theorem outO_of_outF {S : Nat} {σ0 : RtState} {pool wp : BitVec 64} {T : Nat} {sc : Scratches} {buf : BitVec 64}
    {cap0 : Nat} {m0 : MachineData} {a : BitVec 64} (h : Fragment.OutF S σ0 pool wp T sc m0 (oodRegions m0) a) :
    OutO S σ0 pool wp T sc buf cap0 m0 a :=
  ⟨.inl h.1, h.2⟩

omit [Kraken.Labels] in
/-- **The outer memory of a call effect grows**: a `CallEff` with an outer memory `Out` is one with any larger. -/
theorem _root_.NativeRustcX64.Sym.Cfg.CallEff.out_mono {E : Env} {Out Out' : BitVec 64 → Prop}
    {m0 : MachineData} {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} {clim : List (Nat × Nat × Nat)}
    {Rc : BitVec 64 → Prop} {d1 d2 : MachineData} {rel : Option (BitVec 64 → Prop)}
    (h : CallEff E Out m0 B g' p clim Rc d1 d2 rel) (hO : ∀ a, Out a → Out' a) :
    CallEff E Out' m0 B g' p clim Rc d1 d2 rel :=
  ⟨h.frame, fun a ha => (h.rc a ha).imp_left (hO a), h.apart, h.kept, h.saved⟩

variable {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {sponge : Sponge} {proof : List UInt8} {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

/-- **The frame is off the callees' footprint at the start.** -/
theorem regionsOff_start (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS : 8 ≤ S) : Fragment.RegionsOff σ0 S m0 (oodRegions m0) :=
  Fragment.regionsOff_frame h.2.2.1 h.2.2.2.1.1 hS

/-- The outer memory holds no byte of the frame. -/
theorem outO_not {a : BitVec 64} (h : OutO S σ0 pool wp T sc buf cap0 m0 a) : ¬ InRegions (oodRegions m0) a := h.2

/-! ## The arguments' regions and the frame's slots -/

/-- The round constants' region. -/
abbrev rcR : BitVec 64 × Nat := (ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)

/-- The vtables' regions. -/
abbrev vtR : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.vtableRegions (ProverAsm.Statement.dispatchVtables (mleEvalVtables ++ fillEqVtables))

/-- `OodPre`'s regions: the arguments (`OodLoc.regions`), the tables, the vtables, the round constants, `IN_TASK`'s
byte at `it`, the `tls_index` at `tls`. -/
abbrev argRegions (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) : List (BitVec 64 × Nat) :=
  proveOodLoc.regions m0 buf cap0 n ++ ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] ++ [(it, 1)] ++
    ProverAsm.Statement.tlsIndexRegions [tls, addrOf workerIdTlsIndexLabel]

/-- `OodPre`'s regions but the `ProverState`: the proof's block, the stack, the claim, the tables, the vtables, the
round constants, `IN_TASK`'s byte, the `tls_index`. -/
abbrev restRegions (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) :
    List (BitVec 64 × Nat) :=
  [(buf, cap0), (proveOodLoc.stack m0, 8 * n), (proveOodLoc.claim m0, stackClaimBytes)] ++
    ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] ++ [(it, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tls, addrOf workerIdTlsIndexLabel]

theorem argRegions_eq (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) :
    argRegions m0 buf cap0 n it tls = (proveOodLoc.ps m0, 288) :: restRegions m0 buf cap0 n it tls := rfl

/-- The round constants are a region of the arguments. -/
theorem rcR_mem (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) :
    rcR ∈ argRegions m0 buf cap0 n it tls :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))

/-- `OodPre`'s writable regions, `RegionsRo`'s first list: the arguments and `IN_TASK`'s byte at `it`. -/
abbrev argW (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it : BitVec 64) : List (BitVec 64 × Nat) :=
  proveOodLoc.regions m0 buf cap0 n ++ [(it, 1)]

/-- `OodPre`'s read-only regions, `RegionsRo`'s second list: the tables, the vtables, the round constants, the
`tls_index`es. Two of them may share bytes. -/
abbrev argRo (tls : BitVec 64) : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] ++
    ProverAsm.Statement.tlsIndexRegions [tls, addrOf workerIdTlsIndexLabel]

section
variable {α : Type} {x : α} {A B C D E F : List α}

omit [Kraken.Labels] in
/-- The writable parts `A`, `E` first, then the read-only ones. -/
theorem mem_rwRo (h : x ∈ A ++ B ++ C ++ D ++ E ++ F) : x ∈ (A ++ E) ++ (B ++ C ++ D ++ F) := by
  simp only [List.mem_append] at h ⊢
  tauto

omit [Kraken.Labels] in
/-- The read-only parts are some of all the parts. -/
theorem mem_of_ro (h : x ∈ B ++ C ++ D ++ F) : x ∈ A ++ B ++ C ++ D ++ E ++ F := by
  simp only [List.mem_append] at h ⊢
  tauto

omit [Kraken.Labels] in
/-- One more read-only part. -/
theorem mem_ro_mid (h : x ∈ B ++ C ++ F) : x ∈ B ++ C ++ D ++ F := by
  simp only [List.mem_append] at h ⊢
  tauto

end

/-- A region of `OodPre`'s is a writable one or a read-only one. -/
theorem arg_mem {m0 : MachineData} {buf : BitVec 64} {cap0 n : Nat} {it tls : BitVec 64} {r : BitVec 64 × Nat}
    (hr : r ∈ argRegions m0 buf cap0 n it tls) : r ∈ argW m0 buf cap0 n it ++ argRo tls :=
  mem_rwRo hr

/-- **`OodPre`'s regions**: the writable ones (`argW`) and the read-only ones (`argRo`). -/
theorem ood_ro (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) :
    RegionsRo σ0 m0 S (argW m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel))
      (argRo (addrOf inTaskTlsIndexLabel)) :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- **A region of `OodPre`'s** is off the stack, none of the runtime's, apart from the GOT slots. -/
theorem ood_regs (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) :
    ∀ r ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel),
      OffStack m0 S r.1 r.2 ∧ (∀ i < r.2, ¬ σ0.own (off r.1 i)) ∧ GotApart r.1 r.2 :=
  fun _ hr ↦ (ood_ro h).entry (arg_mem hr)

/-- **The `ProverState` is apart from each other region of `OodPre`'s**: a writable one (`RegionsRo`'s pairwise
part, the `ProverState` first) or a read-only one (its cross part). -/
theorem ps_apart (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {r : BitVec 64 × Nat}
    (hr : r ∈ restRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) :
    Apart (proveOodLoc.ps m0) 288 r.1 r.2 := by
  have hR := ood_ro h
  have hps : (proveOodLoc.ps m0, 288) ∈ argW m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    List.mem_append_left _ List.mem_cons_self
  have hw := (List.pairwise_cons.mp hR.pw).1
  exact (List.mem_append.mp (mem_rwRo hr)).elim (hw r) fun hr ↦ hR.cross' (r := (proveOodLoc.ps m0, 288)) hps hr

/-- **A region of the arguments holds no byte of the callees' return slot**: it is off the stack. -/
theorem retSlot_not (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {r : BitVec 64 × Nat} (hr : r ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) {a : BitVec 64}
    (ha : InRange r.1 r.2 a) : ¬ InRange (Fragment.fragBase m0) 8 a := fun hb => by
  have hoff := (ood_regs h r hr).1
  have hstk := h.2.2.2.1.1
  have hsub := Fragment.sub_toNat hstk.1
  have hfb := Fragment.fragBase_toNat h.2.2.1.1
  have hl := (rspOf m0).isLt
  have hS := hstk.1
  have h8 := h.2.2.1.1
  rw [inRange_iff (by rw [hfb]; omega), hfb] at hb
  rw [inRange_iff hoff.1] at ha
  have hap := hoff.2
  unfold Apart at hap
  rw [hsub] at hap
  omega

/-- The frame's slots the fragment writes, `(offset from RSP, bytes)`: `proveOodLoc`'s `frame`, the
`ProverState` and the claim. -/
def slotsO : List (Nat × Nat) :=
  [(320, 24), (480, 40), (1344, 24), (2192, 168), (2416, 16), (960, 288), (2360, 56)]

omit [Kraken.Labels] in
theorem slots_eq (m : MachineData) : proveOodLoc.frame m ++
    [(proveOodLoc.ps m, 288), (proveOodLoc.claim m, stackClaimBytes)] = slotsO.map fun s => (frameAt m s.1, s.2) :=
  rfl

/-- Every byte of `lim`'s ranges is region 0's (the frame, `fsz = 8`) and in the callees' return slot or one of
`slotsO`. -/
def InSlots (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && (List.range' q.2.1 (q.2.2 - q.2.1)).all fun j =>
    decide (j < 8) || slotsO.any fun s => decide (s.1 + 8 ≤ j) && decide (j < s.1 + 8 + s.2)

/-- What the fragment may write of the frame: the callees' return slot and `slotsO`. -/
def SlotW (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (Fragment.fragBase m0) 8 a ∨ InRegions (slotsO.map fun s => (frameAt m0 s.1, s.2)) a

omit [Kraken.Labels] in
/-- **A byte of ranges `InSlots` checks** is one the fragment may write. -/
theorem slotW_of_inLim (h8 : 8 ≤ (rspOf m0).toNat) (hnw : NoWrap (rspOf m0) 2888) {env : Env}
    (h0 : env.regions[0]? = some (Fragment.fragBase m0, 2896)) {lim : List (Nat × Nat × Nat)}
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
  rcases hq' (a.toNat - ((rspOf m0).toNat - 8)) (List.mem_range'_1.mpr (by omega)) with hlo | ⟨s, hs, hs1, hs2⟩
  · left
    rw [inRange_iff (by rw [hfb]; omega), hfb]
    omega
  · right
    have hall : ∀ s ∈ slotsO, s.1 + s.2 ≤ 2888 := by decide
    have hsl := hall s hs
    have hfa : (frameAt m0 s.1).toNat = (rspOf m0).toNat + s.1 := toNat_add_ofNat _ _ (by omega)
    refine ⟨(frameAt m0 s.1, s.2), List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    show InRange (frameAt m0 s.1) s.2 a
    rw [inRange_iff (by rw [hfa]; omega), hfa]
    omega

/-- No read-only region of `OodPre` has the frame's size, so the frame is none of them. -/
theorem argRo_size {tls : BitVec 64} {r : BitVec 64 × Nat} (hr : r ∈ argRo tls) : r.2 ≠ 2896 := by
  have ht : ∀ t ∈ oodTables, t.2.length ≠ 2896 := by decide +kernel
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨t, h, rfl⟩ := List.mem_map.mp hr
        exact ht t h
      · obtain ⟨v, h, rfl⟩ := List.mem_map.mp hr
        obtain ⟨_, -, rfl⟩ := List.mem_map.mp h
        exact show vtableCall + 8 ≠ 2896 by decide
    · obtain rfl := List.mem_singleton.mp hr
      exact show ProverAsm.Statement.TranscriptTier.rcSize ≠ 2896 by decide
  · unfold ProverAsm.Statement.tlsIndexRegions at hr
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hr
    exact show (16 : Nat) ≠ 2896 by decide

/-! ## The memory of the pool and of its threads

`DispatchMem` lets the pool's threads write the pool's memory and, with two threads or more, their own (`LateMem`), at any
time. Both are among the bytes that `SharedApart` keeps off the stack, the runtime's memory and the regions. -/

/-- The pool's memory and what its threads may write are bytes of which `SharedApart` speaks. -/
theorem shared_of_pool {σ : RtState} {d : DataMem} {q : BitVec 64}
    (h : PoolMem pool wp T d q ∨ 2 ≤ T ∧ LateMem σ T sc.tbs q) :
    DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q :=
  h.elim (fun h => .inl (.inl h)) fun ⟨hT, h⟩ =>
    .inr (h.elim (fun h => .inr ⟨hT, h⟩) fun ⟨i, _, hi, h⟩ => .inl ⟨i, hi, .inr h⟩)

/-- **After code that dispatches** the pool's memory and what its threads may write are the start's: a worker that started
since then has the record that the start names. -/
theorem pool_back {σ : RtState} {fr : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hD : DispatchRt rt σ0 σ pool wp cell T sc fr lines m0 d) {q : BitVec 64}
    (h : PoolMem pool wp T d.dmem q ∨ 2 ≤ T ∧ LateMem σ T sc.tbs q) :
    PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q :=
  h.elim (fun h => (hD.2.2.2.1 q h).imp_right fun ⟨i, h0, hi, h⟩ => ⟨by omega, .inl (.inl ⟨i, h0, hi, .inl h⟩)⟩)
    fun ⟨hT, h⟩ => .inr ⟨hT, lateMem_threads hD.2.2.2.2.2.2.2 h⟩

/-- What the pool reads after code that dispatches: what it read at the start, or a new worker's record. -/
theorem poolReads_back {σ : RtState} {fr : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hD : DispatchRt rt σ0 σ pool wp cell T sc fr lines m0 d) {q : BitVec 64}
    (h : PoolReads pool wp T cell sc.tbs sc.off d.dmem q) :
    PoolReads pool wp T cell sc.tbs sc.off m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q := by
  rcases h with (h | h) | h
  · exact (pool_back hD (.inl h)).imp_left fun h => .inl (.inl h)
  · exact .inl (.inl (.inr h))
  · exact .inl (.inr h)

/-- The bytes of `SharedApart` after code that dispatches are the start's. -/
theorem shared_back {σ : RtState} {fr : List (BitVec 64 × Nat)} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hD : DispatchRt rt σ0 σ pool wp cell T sc fr lines m0 d) {q : BitVec 64}
    (h : DispatchReads pool wp T cell d.dmem q ∨ WorkerMem σ wp T sc.tbs d.dmem q) :
    DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q := by
  have hs : SameThreads σ0 σ := hD.2.2.2.2.2.2.2
  rcases h with (h | h) | ⟨i, hi, ⟨hT, h0, ho, h⟩ | h⟩ | ⟨hT, h⟩
  · exact shared_of_pool (pool_back hD (.inl h))
  · exact .inl (.inr h)
  · -- a started worker's thread block is its record
    have he := ((hD.2.2.1.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 ho
    rw [he, hs.2] at h
    exact .inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl h⟩⟩)
  · exact .inr (.inl ⟨i, hi, .inr h⟩)
  · refine .inr (.inr ⟨hT, ?_⟩)
    unfold StartMem at h ⊢
    rwa [hs.2] at h

/-- **The bytes of `SharedApart` are data memory at the start.** -/
theorem shared_mapped (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) {q : BitVec 64}
    (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) : (m0.dmem.get? q).isSome := by
  have hready := h.2.2.2.2.1
  have hst := h.2.2.1.sharedApart.2.2.2.2.2
  rcases hq with hq | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · exact PoolReady.reads_mapped hready (.inl hq)
  · rw [((hready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2 ho] at hq
    exact (hst hT).1 q (.inl (.inl ⟨i, h0, hi, .inl hq⟩))
  · exact (PoolReady.tlsByte hready hi (.inr (.inl hq))).1
  · exact (hst hT).1 q (.inl hq)

/-- **The pool's memory and what its threads may write** is data memory at the start, off the stack and the return address,
none of the runtime's and of its GOT slots, in no worker's scratch, and apart from the frame and `OodPre`'s regions. -/
theorem pool_facts (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) {q : BitVec 64}
    (hq : PoolMem pool wp T m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) :
    (m0.dmem.get? q).isSome ∧ ¬ scratchRet m0 S q ∧ ¬ σ0.own q ∧ GotApart q 1 ∧
      ¬ InRegions (sc.regions T ++ (Fragment.fragBase m0, 2896) ::
        (argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++
          proveOodLoc.frame m0)) q :=
  ⟨shared_mapped h (shared_of_pool hq), h.2.2.1.sharedApart.2.2.2.1 q (shared_of_pool hq)⟩

/-- What the pool reads at the start and what its threads may write is off a callee's footprint (`Fragment.poolReads_off`). -/
theorem reads_late_off (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) {q : BitVec 64}
    (hq : PoolReads pool wp T cell sc.tbs sc.off m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) :
    ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ InRegions
      (argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++
        proveOodLoc.frame m0) q := by
  rcases hq with hq | hq
  · obtain ⟨-, -, hF, -, hready, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp, -⟩ := id h
    exact Fragment.poolReads_off hF hready hsp hq
  · obtain ⟨-, h1, h2, -, h3⟩ := pool_facts h (.inr hq)
    exact ⟨h2, h1, fun ⟨r, hr, hin⟩ => h3 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr), hin⟩⟩

/-! ## The runtime's memory along the fragment -/

/-- **What the runtime may own along the fragment**, as a runtime state: the start's memory and the `T` workers'
scratches' lines, which a dispatch may hand it (`DispatchRt`); the start's live blocks. -/
def rtL (σ0 : RtState) (T : Nat) (sc : Scratches) : RtState :=
  { σ0 with own := fun a => σ0.own a ∨ InRegions (sc.blocks T) a }

/-- **What the fragment may unmap before the proof's growth**, as its cuts state it: what the runtime may own along it. -/
abbrev rl0 (σ0 : RtState) (T : Nat) (sc : Scratches) : Option (BitVec 64 → Prop) := rtRel (rtL σ0 T sc).own

/-- **What it may unmap from the growth on**: that and the proof's old block, which `realloc` may give back. -/
abbrev rl1 (σ0 : RtState) (T : Nat) (sc : Scratches) (buf : BitVec 64) (cap0 : Nat) : Option (BitVec 64 → Prop) :=
  rtRel fun a => (rtL σ0 T sc).own a ∨ InRange buf cap0 a

omit [Kraken.Labels] in
/-- A byte of a scratch's line is one of the scratches' regions. -/
theorem blocks_regions {T : Nat} {sc : Scratches} {a : BitVec 64} (h : InRegions (sc.blocks T) a) :
    InRegions (sc.regions T) a := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hin⟩

omit [Kraken.Labels] in
/-- A byte of a scratch's line is memory the runtime may change (`RtMem`). -/
theorem rtMem_of_blocks {σ : RtState} {T : Nat} {sc : Scratches} {d : DataMem} {a : BitVec 64}
    (h : InRegions (sc.blocks T) a) : RtMem σ T sc.lines d a := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact .inr (.inr ⟨i, List.mem_range.mp hi, hin⟩)

omit [Kraken.Labels] in
/-- What the runtime may own along the fragment is memory that it may change (`RtMem`). -/
theorem rtMem_of_rtL {σ : RtState} {T : Nat} {sc : Scratches} {d : DataMem} {a : BitVec 64} (h : (rtL σ T sc).own a) :
    RtMem σ T sc.lines d a :=
  h.elim .inl rtMem_of_blocks

omit [Kraken.Labels] in
/-- A byte of a scratch's line is one code that dispatches may write (`ScratchFree`). -/
theorem scratchFree_of_blocks {σ : RtState} {T : Nat} {sc : Scratches} {d : DataMem} {a : BitVec 64}
    (h : InRegions (sc.blocks T) a) : ScratchFree σ T sc.tbs sc.off sc.lines d a := by
  obtain ⟨r, hr, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact .inl ⟨i, List.mem_range.mp hi, .inr hin⟩

/-- **What the runtime may own along the fragment is outer memory**, but the frame. -/
theorem outO_of_rtL {a : BitVec 64} (h : (rtL σ0 T sc).own a) (hn : ¬ InRegions (oodRegions m0) a) :
    OutO S σ0 pool wp T sc buf cap0 m0 a :=
  ⟨.inl (h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inr (scratchFree_of_blocks h))))), hn⟩

/-- **The outer memory along the fragment** (`Fragment.OutF` at `rtL`) is the fragment's. -/
theorem outO_of_outFL {a : BitVec 64} (h : Fragment.OutF S (rtL σ0 T sc) pool wp T sc m0 (oodRegions m0) a) :
    OutO S σ0 pool wp T sc buf cap0 m0 a := by
  obtain ⟨hd, hn⟩ := h
  refine ⟨.inl ?_, hn⟩
  rcases hd with h | h | h | h | h | h | h
  · exact .inl h
  · exact h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inr (scratchFree_of_blocks h))))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inr (.inr (scratchFree_of_blocks h))))
  · exact .inr (.inr (.inl h))

/-- **What the pool reads at the start and what its threads may write is none of the runtime's along the fragment.** -/
theorem reads_not_rtL (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) {q : BitVec 64}
    (hq : PoolReads pool wp T cell sc.tbs sc.off m0.dmem q ∨ 2 ≤ T ∧ LateMem σ0 T sc.tbs q) : ¬ (rtL σ0 T sc).own q := by
  rintro (ho | hl)
  · exact (reads_late_off h hq).1 ho
  have hsh : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q → ¬ InRegions (sc.regions T) q :=
    fun hq' ⟨r, hr, hin⟩ => (h.2.2.1.sharedApart.2.2.2.1 q hq').2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩
  rcases hq with (hq | ⟨i, hi, hc⟩) | hq
  · exact hsh (.inl hq) (blocks_regions hl)
  · obtain ⟨r, hr, hin⟩ := hl
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hr
    have htls := h.2.2.2.2.1.1.2.2.2.1
    by_cases hij : i = j
    · subst hij
      exact ((htls i hi).2.2.2.1 q hc).2 hin
    · exact (htls i hi).2.2.1 j (List.mem_range.mp hj) hij q (.inl hc) (.inr hin)
  · exact hsh (shared_of_pool (.inr hq)) (blocks_regions hl)

/-- **The frame is off the callees' footprint along the fragment**: none of what the runtime may own along it. -/
theorem regionsOffL (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS : 8 ≤ S) : Fragment.RegionsOff (rtL σ0 T sc) S m0 (oodRegions m0) := fun p hp => by
  obtain ⟨hno, hs, hb⟩ := regionsOff_start h hS p hp
  refine ⟨fun ho => ho.elim hno fun hl => ?_, hs, hb⟩
  obtain ⟨r, hr, hin⟩ := hp
  rw [oodRegions, List.mem_singleton] at hr
  subst hr
  exact (h.2.2.1.byte hin).2 (blocks_regions hl)

/-- **A callee's runtime precondition along the fragment**, entered at the frame's base with `Sr + 8 ≤ S` bytes of
stack, the start's memory kept, at a runtime state `σ` that owns only what it may along the fragment (`rtL`). -/
theorem callee_rtPreL (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) {σ : RtState} {d : MachineData} (hd : rspOf d = Fragment.fragBase m0)
    (hk : KeptRel (rl0 σ0 T sc) m0.dmem d.dmem) (hrt : Fragment.RtF rt (rtL σ0 T sc) T sc m0 σ d) : RtPre rt Sr σ d := by
  have hRt := h.2.2.2.1
  have hF := h.2.2.1
  have hstk := hRt.1
  have hS0 := hstk.1
  have hl := (rspOf m0).isLt
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub := Fragment.sub_toNat hS0
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  have hmap : ∀ a, scratchRet d Sr a → (m0.dmem.get? a).isSome := fun a ha => by
    have hs := Fragment.callee_scratchRet hstk hSr hd ha
    unfold scratchRet at hs
    rw [inRange_iff (by rw [hsub]; have := hstk.2.1; omega), hsub] at hs
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 S) (a := a) (n := S + 8)
      (by rw [hsub]; omega) (by rw [hsub]; omega)
    exact hstk.2.2 i hi
  refine ⟨⟨by rw [hd, hb]; omega, by rw [hd, hb]; omega, fun i hi => ?_⟩, hrt.1, hrt.2.1, fun a ha ho => ?_,
    hrt.2.2.1, fun l hl i hi hs => hRt.2.2.2.2.2 l hl i hi (Fragment.callee_scratchRet hstk hSr hd hs)⟩
  · have ha : scratchRet d Sr (rspOf d - BitVec.ofNat 64 Sr + BitVec.ofNat 64 i) := by
      unfold scratchRet InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      exact hi
    have hs := Fragment.callee_scratchRet hstk hSr hd ha
    exact hk.getRt (fun h' => h'.elim (hRt.2.2.2.1 _ hs) fun h1 => hF.stackScratch hs (blocks_regions h1)) (hmap _ ha)
  · have hs := Fragment.callee_scratchRet hstk hSr hd ha
    rcases hrt.2.2.2.1 a ho with (h1 | h1) | h1
    · exact hRt.2.2.2.1 a hs h1
    · exact hF.stackScratch hs (blocks_regions h1)
    · have := hmap a ha
      unfold Unm at h1
      rw [Option.isNone_iff_eq_none.mp h1] at this
      cases this

/-- The runtime along the fragment from the start's: what it owns is what it may own along it. -/
theorem _root_.ProverAsm.Runtime.Fragment.RtF.toL {σ : RtState} {d : MachineData}
    (hrt : Fragment.RtF rt σ0 T sc m0 σ d) : Fragment.RtF rt (rtL σ0 T sc) T sc m0 σ d :=
  ⟨hrt.1, hrt.2.1, hrt.2.2.1, fun a ha => (hrt.2.2.2.1 a ha).imp_left Or.inl, hrt.2.2.2.2⟩

end

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp : BitVec 64}
  {sc : Scratches} {buf : BitVec 64} {cap0 : Nat} {m0 : MachineData}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}

/-- A cut of the fragment that may unmap `R`, as one that may unmap more. -/
theorem cut_relax {m : MachineData} {fsz : Nat} {Out R R' : BitVec 64 → Prop}
    (hA : At2 k m fsz Out H A P g st (rtRel R)) (h : ∀ a, R a → R' a) : At2 k m fsz Out H A P g st (rtRel R') :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept.mono_rt h, hA.frame, hA.outer, hA.born, hA.p⟩

/-- **A call into the runtime from the fragment** entered at the frame's base with `Sr + 8 ≤ S` bytes, the runtime
at `σ` owning only what the start's owned or what was not data memory then, the cut's regions in the frame, its gift
`G` in the callee's ranges `clim`: its `RtPost` is a `CallEff` with the outer memory `OutO`. -/
theorem CallEff.outO (hoff : Fragment.RegionsOff σ0 S m0 (oodRegions m0))
    (hoffL : Fragment.RegionsOff (rtL σ0 T sc) S m0 (oodRegions m0)) (hstk : StackOk m0 S) (hSr : Sr + 8 ≤ S)
    (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) H A P g st (rl0 σ0 T sc))
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
      InRegions (oodRegions m0) (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S' st1.data) (hrsp : rspOf st1.data = Fragment.fragBase m0)
    {σ σ' : RtState} (hσ : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a) {G : BitVec 64 → Prop}
    {clim : List (Nat × Nat × Nat)} (hG : ∀ a, G a → InLim (A.envAt k g st.data) clim a) {d2 : MachineData}
    (hpost : RtPost rt Sr σ σ' G st1.data d2) {B : Cut2} {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutO S σ0 pool wp T sc buf cap0 m0) m0 B g' p clim
      (fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone) st1.data d2 (rl0 σ0 T sc) :=
  CallEff.of_rt_in hpost (hA.kept.trans (hm.kept_ro hA.wf)) (fun a ha => (hσ a ha).imp_left .inl)
    (fun a ha => .inl (outO_of_outFL (Fragment.outF_own hoffL ha)))
    (fun a ha => .inl (outO_of_outF (Fragment.outF_below hoff (Fragment.callee_scratch hstk hSr hrsp ha).1))) hG
    (fun r b n hr i hi => hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
    fun r b n hr i hi => by
      have hk := Fragment.callee_off hoff hstk hSr hσ hrsp (hreg r b n hr i hi)
      exact fun hh => hh.elim hk.1 hk.2

end

end

end ProverAsm.Commit.X64.Ood

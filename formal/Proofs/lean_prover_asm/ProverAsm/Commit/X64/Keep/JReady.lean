module

public import ProverAsm.Commit.X64.Keep.JStep
public import ProverAsm.Commit.X64.Keep.Layout
public import ProverAsm.Commit.X64.Keep.SegStart
public import ProverAsm.Contract.Commit.MerkleComposes

/-!
# `commit_keeping`'s windows: the Merkle sink's clauses at `transform`'s call

`sinkReady`: `J` (`JInst` with the Merkle model `merkleModelX`) at `transform`'s call gives the sink's clauses
(`SinkReady`) for the Merkle sink's job with `MerklePre`, the job's bytes `merkleJ` (the builder's header, in its
frame slot `1344(%rsp)`, and its own memory, in its regions: the units' slices, the nodes' buffer, the nodes and
counters), and the heap `merkleHeap`, the flags' block once allocated. The memory the runtime could hand out is
of the flags' bytes `keepArena`: no byte of a block the windows hold live off the scratches' lines
(`live_not_rtMem`).

The job's bytes are of two kinds, and each kind misses what the clauses keep them from:

- a frame byte (`slot_byte`) is protected (`Prot`): not on the callee's stack, which is below the frame; none of
  the runtime's, of its GOT slots or of a scratch; apart from the other frame slots and the start's regions
  (`RegionsApart`), not in a block handed out along the fragment (the window's buffer, the table's), and not a
  byte a dispatch reads (`FragmentFrame`'s `SharedApart`);
- a byte of the builder's blocks (`blk_byte`) is of a live block made of what the runtime could change at the
  start (`BlocksOk`): so it is no protected byte (the callee's stack, the frame, the start's regions, a byte a
  dispatch reads), no scratch cell, off the scratches' lines and apart from the window's buffer and the table's.

A byte a dispatch shares (`DispatchShared` and `GLOBAL_PANIC_COUNT`) is one it reads (`shared_reads`), at the start
too: the pool's memory only shrinks along the fragment (`DispatchRt`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters

@[expose] public section

theorem eq_of_inRange_one {a q : BitVec 64} (h : InRange a 1 q) : q = a := by
  simp only [InRange] at h
  bv_omega

/-- The regions of `transform`'s arguments at the window over `buf` of `n` bytes, the table's buffers at `ev`,
`tb`: `callRegions` without the stack argument's word and what the inlined dispatches read. -/
abbrev argRegions [Kraken.Labels] (m0 : MachineData) (msg : List K) (buf : BitVec 64) (n : Nat) (ev tb : BitVec 64) :
    List (BitVec 64 × Nat) :=
  [(frameAt m0 480, 48), (frameAt m0 320, windowBytes), (buf, n), (frameAt m0 240, 32),
    (proveCommitLoc.msg m0, 8 * msg.length)] ++ nttRegions (frameAt m0 1712) ev tb (codeLogOf m0) ++
    ProverAsm.Statement.tableRegions transformTables

/-- `transform`'s regions at `commit_keeping`'s call (`TransformPre`'s) are `argRegions`. -/
theorem argRegions_eq [Kraken.Labels] (m0 : MachineData) (msg : List K) (b w : Nat) (buf ev tb : BitVec 64) :
    (keepArgs m0 msg b w buf).regions (frameAt m0 480) (frameAt m0 1712) ev tb ++
      ProverAsm.Statement.tableRegions transformTables = argRegions m0 msg buf (8 * winWords m0 b) ev tb :=
  List.append_assoc _ _ _

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-! ## The bytes a dispatch reads -/

/-- **What a dispatch shares is what it reads**, at the start: the panic count and the statics by their
addresses, the pool's memory because it only shrinks along the fragment. -/
theorem shared_reads {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) {q : BitVec 64}
    (h : InRange ProverAsm.Statement.TranscriptTier.panicCountAddr 8 q ∨ DispatchShared pool wp T cell d.dmem q) :
    DispatchReads pool wp T cell m0.dmem q := by
  rcases h with h | h | h | h | h
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inl (hrt.2.2.2.1 q h)
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))

/-- What the runtime could change at the start is no byte a dispatch reads. -/
theorem rtMem_not_reads (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hm : RtMem σ0 T sc.lines m0.dmem q) (hq : DispatchReads pool wp T cell m0.dmem q) : False := by
  have hR := h.2.2.1.reads hq
  exact rtMem_not_prot hm ⟨hR.2.1, poolReads_mapped h.2.2.2.2.1 (.inl hq),
    fun ⟨r', hr', hin⟩ ↦ hR.2.2.2 ⟨r', List.mem_append_left _ hr', hin⟩⟩

/-- A frame byte is no byte a dispatch reads. -/
theorem frame_not_reads (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {q : BitVec 64}
    (hp : Fragment.InFrag m0 2888 q) (hq : DispatchReads pool wp T cell m0.dmem q) : False :=
  (h.2.2.1.reads hq).2.2.2 ⟨_, List.mem_append_right _ List.mem_cons_self, hp⟩

/-! ## The job's bytes -/

/-- A byte off the runtime's memory, its GOT slots and the scratches is off the runtime (`OffRt`). -/
theorem offRt_of {σ : RtState} {lines : Nat → BitVec 64 × Nat} {q : BitVec 64} (ho : ¬ σ.own q)
    (hg : GotApart q 1) (hs : ¬ InRegions ({ sc with lines := lines }.regions T) q) :
    OffRt σ T sc.tbs sc.off lines q :=
  ⟨ho, hg, fun i hi hin ↦ hs (hin.elim
    (fun hc ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩)
    fun hl ↦ ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩)⟩

/-- A frame slot from offset `o'` is above a callee's stack, entered at the frame's base. -/
theorem frameSlot_not_scratchRet (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hSr : Sr + 8 ≤ S) {d : MachineData} (hd : rspOf d = Fragment.fragBase m0) {o' n' : Nat} (hn' : 0 < n')
    (hon : o' + n' ≤ 2888) {q : BitVec 64} (hq : InRange (frameAt m0 o') n' q) : ¬ scratchRet d Sr q := fun hs ↦ by
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hS0 := hstk.1
  have hl := (rspOf m0).isLt
  have hnw : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.2.2.1.2.1
  have hb := Fragment.fragBase_toNat (m := m0) (by omega)
  have hsub' : (rspOf d - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - 8 - Sr := by
    rw [hd, Fragment.sub_toNat (by rw [hb]; omega), hb]
  have e : (frameAt m0 o').toNat = (rspOf m0).toNat + o' := toNat_add_ofNat _ _ (by omega)
  unfold scratchRet at hs
  rw [inRange_iff (by rw [hsub']; omega), hsub'] at hs
  rw [inRange_iff (by rw [e]; omega), e] at hq
  omega

/-- **A byte of a frame slot** `(o', n')` apart from the slots of `transform`'s arguments (`480`, `320`, `240`,
`1712`), at `transform`'s call: not on the callee's stack, off the runtime, in none of the call's regions and the
scratches, and no byte a dispatch reads. -/
theorem frameSlot_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {buf ev tb : BitVec 64} {n : Nat} (hfb : FreshK σ0 σ m0 (buf, n) d)
    (hft : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d) {o' n' : Nat}
    (hm : (o', n') ∈ [(0, 8), (80, 8), (96, 8), (104, 8), (112, 8), (120, 8), (144, 8), (160, 8), (192, 8),
      (240, 40), (296, 8), (320, 72), (480, 328), (1264, 40), (1344, 328), (1712, 48)]) (hn' : 0 < n')
    (hon : o' + n' ≤ 2888) (h480 : o' + n' ≤ 480 ∨ 528 ≤ o') (h320 : o' + n' ≤ 320 ∨ 320 + windowBytes ≤ o')
    (h240 : o' + n' ≤ 240 ∨ 272 ≤ o') (h1712 : o' + n' ≤ 1712 ∨ 1712 + nttBytes ≤ o') {q : BitVec 64}
    (hq : InRange (frameAt m0 o') n' q) :
    ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
      ¬ InRegions (argRegions m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) q ∧
      ¬ DispatchReads pool wp T cell m0.dmem q := by
  have hF := h.2.2.1
  have hS : 8 ≤ S := by omega
  have hfr : Fragment.InFrag m0 2888 q := hF.inFrag_slot hon hq
  have hP := prot_frame h hS hfr
  have hslot : ∀ {o k : Nat}, 0 < k → o + k ≤ o' ∨ o' + n' ≤ o → o + k ≤ 2888 →
      ¬ InRange (frameAt m0 o) k q := fun hk hap hok hin ↦
    not_both_of_apart (apart_slots h hk hn' hok hon hap) (noWrap_slot h hk hok) (noWrap_slot h hn' hon) hin hq
  have hrs : ∀ r ∈ rsK sc m0 msg, ¬ InRange r.1 r.2 q := fun r hr hin ↦ by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hap, -⟩ := id h
    exact hap q (slot_loc h (o' := o') (n' := n') hm le_rfl le_rfl hon hn' hq) ⟨r, hr, hin⟩
  refine ⟨frameSlot_not_scratchRet h hSr hd hn' hon hq,
    offRt_of (hP.not_own hrt) (GotApart.sub hF.gotApart fun x hx ↦ by rw [eq_of_inRange_one hx]; exact hfr)
      (hP.not_scratch hrt), ?_, frame_not_reads h hfr⟩
  rintro ⟨r, hr, hin⟩
  rcases List.mem_append.mp hr with hr | hr
  · simp only [argRegions, nttRegions, List.cons_append, List.nil_append, List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr
    · exact hslot (o := 480) (k := 48) (by decide) (h480.elim .inr fun h ↦ .inl (by omega)) (by decide) hin
    · exact hslot (o := 320) (k := windowBytes) (by decide) (h320.elim .inr fun h ↦ .inl h) (by decide) hin
    · exact hP.not_fresh hfb hin
    · exact hslot (o := 240) (k := 32) (by decide) (h240.elim .inr fun h ↦ .inl (by omega)) (by decide) hin
    · exact hrs _ ((start_sub m0 msg).subset List.mem_cons_self) hin
    · exact hslot (o := 1712) (k := nttBytes) (by decide) (h1712.elim .inr fun h ↦ .inl h) (by decide) hin
    · exact hP.not_fresh (hft _ List.mem_cons_self (pos_of_inRange hin)) hin
    · exact hP.not_fresh (hft _ (List.mem_cons_of_mem _ List.mem_cons_self) (pos_of_inRange hin)) hin
    · exact hrs _ ((start_sub m0 msg).subset (List.mem_cons_of_mem _ hr)) hin
  · exact hP.not_scratch hrt ⟨r, hr, hin⟩

/-- **A byte of the read-only data `CommitPre` names** (`roK`) at `transform`'s call: not on the callee's stack,
off the runtime, no byte a dispatch reads, none of the result's slot `480(%rsp)`, the window's buffer, the source's
slot `240(%rsp)` or the dispatcher's `IN_TASK` byte, and data memory. -/
theorem ro_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hk0 : Kept m0.dmem d.dmem)
    (hd : rspOf d = Fragment.fragBase m0) {buf : BitVec 64} {n : Nat} (hfb : FreshK σ0 σ m0 (buf, n) d)
    {r : BitVec 64 × Nat} (hr : r ∈ roK) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧ ¬ DispatchReads pool wp T cell m0.dmem q ∧
      ¬ InRange (frameAt m0 480) 48 q ∧ ¬ InRange buf n q ∧ ¬ InRange (frameAt m0 240) 32 q ∧
      ¬ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q ∧ (d.dmem.get? q).isSome := by
  have hF := h.2.2.1
  have hstk : StackOk m0 S := h.2.2.2.1.1
  have hr0 : r ∈ rsK0 m0 msg := roK_rs hr
  have hrs : r ∈ rsK sc m0 msg := rsK0_mem hr0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hreg, hpw⟩, -, -, hap, -, -, hro, -, -⟩ := id h
  have hP : Prot σ0 T sc m0 q := prot_rs h hrs (hro r (roK_ro hr)).1 hq
  have hsnw : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    have e := Fragment.sub_toNat hstk.1
    have h1 := hstk.1
    have h2 := hstk.2.1
    unfold NoWrap; rw [e]; omega
  have hiT : (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1) ∈ rsK sc m0 msg := inK_mem (by simp [inK])
  have hapT : Apart r.1 r.2 (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 :=
    (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2 r hr0 _ List.mem_cons_self
  refine ⟨fun hs ↦ not_both_of_apart (hreg r hrs).1.2 (hreg r hrs).1.1 hsnw hq
      (Fragment.callee_scratchRet hstk hSr hd hs),
    offRt_of (hP.not_own hrt) (GotApart.sub (show GotApart r.1 r.2 from (hreg r hrs).2.2)
      fun x hx ↦ by rw [eq_of_inRange_one hx]; exact hq) (hP.not_scratch hrt),
    fun hdr ↦ (hF.reads hdr).2.2.2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ hrs)), hq⟩,
    fun hin ↦ hap q (slot_loc h (o' := 480) (n' := 328) (by decide) le_rfl (by decide) (by decide) (by decide) hin)
      ⟨r, hrs, hq⟩,
    fun hin ↦ hP.not_fresh hfb hin,
    fun hin ↦ hap q (slot_loc h (o' := 240) (n' := 40) (by decide) le_rfl (by decide) (by decide) (by decide) hin)
      ⟨r, hrs, hq⟩,
    fun hin ↦ not_both_of_apart hapT (hreg r hrs).1.1 (hreg _ hiT).1.1 hq hin, hk0 q hP.2.1⟩

/-- **A byte of the builder's slot** at `transform`'s call (`frameSlot_byte`). -/
theorem slot_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    {buf ev tb : BitVec 64} {n : Nat} (hfb : FreshK σ0 σ m0 (buf, n) d)
    (hft : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d) {q : BitVec 64}
    (hq : InRange (frameAt m0 1344) 328 q) :
    ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
      ¬ InRegions (argRegions m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) q ∧
      ¬ DispatchReads pool wp T cell m0.dmem q :=
  frameSlot_byte h hSr hrt hd hfb hft (by decide) (by decide) (by decide) (.inr (by decide)) (.inr (by decide))
    (.inr (by decide)) (.inl (by decide)) hq

/-- **A byte of one of the builder's blocks** at `transform`'s call, the block live, made of what the runtime could
change at the start, off the scratches' lines and apart from the window's buffer and the table's: not on the
callee's stack, off the runtime, in none of the call's regions and the scratches, and no byte a dispatch reads. -/
theorem blk_byte (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S)
    {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : MachineData}
    (hrt : DispatchRt rt σ0 σ pool wp cell T sc [] lines m0 d) (hd : rspOf d = Fragment.fragBase m0)
    (hla : LiveApart σ d.dmem) {buf ev tb : BitVec 64} {n : Nat}
    (hnwo : ∀ o ∈ otherBlocks m0 (buf, n) ev tb, 0 < o.2 → NoWrap o.1 o.2)
    {r : BitVec 64 × Nat} (hrl : r ∈ σ.live) (hrm : ∀ a, InRange r.1 r.2 a → RtMem σ0 T sc.lines m0.dmem a)
    (hoff : OffLines T lines r) (hap : ∀ o ∈ otherBlocks m0 (buf, n) ev tb, 0 < o.2 → Apart r.1 r.2 o.1 o.2)
    {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
      ¬ InRegions (argRegions m0 msg buf n ev tb ++ { sc with lines := lines }.regions T) q ∧
      ¬ DispatchReads pool wp T cell m0.dmem q := by
  have hF := h.2.2.1
  have hS : 8 ≤ S := by omega
  have hm := hrm q hq
  have hslot : ∀ {o k : Nat}, o + k ≤ 2888 → ¬ InRange (frameAt m0 o) k q := fun hok hin ↦
    rtMem_not_prot hm (prot_frame h hS (hF.inFrag_slot hok hin))
  have hos : ∀ o ∈ otherBlocks m0 (buf, n) ev tb, ¬ InRange o.1 o.2 q := fun o ho hin ↦
    not_both_of_apart (hap o ho (pos_of_inRange hin)) (hla.2.2 r hrl).2.1 (hnwo o ho (pos_of_inRange hin)) hq hin
  have hsc : ¬ InRegions ({ sc with lines := lines }.regions T) q := fun ⟨r', hr', hin⟩ ↦ by
    obtain ⟨i, hi, hr'⟩ := List.mem_flatMap.mp hr'
    rcases List.mem_cons.mp hr' with rfl | hr'
    · exact cell_not_rtMem h (List.mem_range.mp hi) hin hm
    · rw [List.mem_singleton.mp hr'] at hin
      exact hoff i (List.mem_range.mp hi) q hin hq
  refine ⟨fun hs ↦ ?_, offRt_of (live_not_own hla hrl hq)
      (GotApart.sub (hrt.1.2.2.2.1 r hrl) fun x hx ↦ by rw [eq_of_inRange_one hx]; exact hq) hsc, ?_,
    rtMem_not_reads h hm⟩
  · obtain ⟨h1, h2⟩ := callee_old h hSr hd hs
    exact rtMem_not_prot hm ⟨h1, h2, hF.stackScratch (Fragment.callee_scratchRet h.2.2.2.1.1 hSr hd hs)⟩
  rintro ⟨r', hr', hin⟩
  rcases List.mem_append.mp hr' with hr' | hr'
  · simp only [argRegions, nttRegions, List.cons_append, List.nil_append, List.mem_cons] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hr'
    · exact hslot (o := 480) (k := 48) (by decide) hin
    · exact hslot (o := 320) (k := windowBytes) (by decide) hin
    · exact hos _ List.mem_cons_self hin
    · exact hslot (o := 240) (k := 32) (by decide) hin
    · exact rtMem_not_prot hm ((regP_msg h hSr hrt hd).2.2 q hin).1
    · exact hslot (o := 1712) (k := nttBytes) (by decide) hin
    · exact hos _ (List.mem_cons_of_mem _ List.mem_cons_self) hin
    · exact hos _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hin
    · exact rtMem_not_prot hm ((regP_table h hSr hrt hd hr').2.2 q hin).1
  · exact hsc ⟨r', hr', hin⟩

omit [Kraken.Labels] in
/-- A byte of a block live at `σ` and off the scratches' lines is none the runtime could change there. -/
theorem live_not_rtMem {σ : RtState} {lines : Nat → BitVec 64 × Nat} {d : DataMem} (hla : LiveApart σ d)
    {r : BitVec 64 × Nat} (hr : r ∈ σ.live) (hoff : OffLines T lines r) {q : BitVec 64} (hq : InRange r.1 r.2 q)
    (hm : RtMem σ T lines d q) : False := by
  rcases hm with ho | hu | ⟨i, hi, hl⟩
  · exact live_not_own hla hr hq ho
  · have := live_mapped hla hr hq
    rw [Option.isNone_iff_eq_none.mp hu] at this
    cases this
  · exact hoff i hi q hl hq

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-! ## The sink's clauses -/

/-- **The Merkle sink's code realizes its claims' steps on the window `w` of `2^pin.b`** (`SinkStepsRealized`, in the
laid out program, with `Ss` bytes of stack, synchronizing through the aligned words `L` and `O`), for the job `j`,
its bytes `Jb` and heap `H`, the claims' steps those of the model's machine (`cstep`, the flags at `fa`) from task
`2^(h - b - pin.b) · (w - 1)`. Decision 10's obligation: the sink's `SinkCodeSteps`, assembled by `AbsorbSegs`. -/
def WinRealized (rt : Runtime) (Ss T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K) (cx : Ctx)
    (pin : JPins) (j : SinkJob) (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (uptr : Nat → BitVec 64)
    (N cut : Nat) (Arena : BitVec 64 → Prop) (fa : BitVec 64) (w : Nat) : Prop :=
  ∃ (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)), (∀ d, AlignedWords (L d)) ∧
    AlignedWords O ∧
    SinkStepsRealized Host.exe rt Ss (keepSink m0) j Jb H T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      L O (Ctx.mStepsL (MerkleInst.cstep cx (frameAt m0 1344) pin.np uptr N cut Arena (fun _ ↦ fa))
        (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1))) MerkleInst.l0
      (j.Ready (keepArgs m0 msg pin.b w pin.buf).firstRow (keepArgs m0 msg pin.b w pin.buf).windowRows cx.sh.b
        (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane))
      (MerkleSame (frameAt m0 1344) Arena (keepFree T sc))

/-- **`J` at `transform`'s call gives the Merkle sink's clauses** (`SinkReady`), for the Merkle sink's job at the
builder's slot `1344(%rsp)` with `MerklePre` (windows of `2^(h - b - pin.b)` tasks, the blocks' rows `blk`, as
`transform` hands them, `hblk`), its nodes at `pin.np` and counters at `uptr` laid out apart (`Layout`), the
scratch cells the dispatch's (`keepFree`), the model's flags placed at `fa` inside `Arena`, which is of the memory
the runtime could change at the start (`hA`), holds the flags' bytes `keepArena` (`hAk`) and is off the window's
buffer (`hAw`), rows of `8 · rwOf m0` bytes (`hrb`), and the sink's code realizing the claims' steps on each window
(`hSR`); the job's bytes `merkleJ` (the builder's own memory and the header words the claims write), its heap
`merkleHeap`; `J`'s model part `merkleModelX`. -/
theorem sinkReady (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hSr : Sr + 8 ≤ S) {Ss : Nat}
    {cx : Ctx} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher} {Arena : BitVec 64 → Prop}
    {lanes : Nat} {pin : JPins} {X : Nat → Builder → (Nat → Bool) → Prop} {blk : Nat → List K}
    (hL : MerkleInst.Layout (frameAt m0 1344) pin.np uptr N cut Arena (keepFree T sc))
    {fa : BitVec 64} (hfa : NoWrap fa cx.G0 ∧ ∀ i < cx.G0, Arena (fa + BitVec.ofNat 64 i))
    (hA : ∀ q, Arena q → RtMem σ0 T sc.lines m0.dmem q) (hAk : ∀ q, keepArena σ0 T sc lanes m0 pin q → Arena q)
    (hAw : ∀ q, Arena q → ¬ InRange pin.buf (8 * winWords m0 pin.b) q)
    (hb0 : (builder0 lanes m0).numLeaves = N ∧ (builder0 lanes m0).cut = cut) (hrb : lh.rowBytes = 8 * rwOf m0)
    (hh : codeLogOf m0 = cx.sh.h) (hN : N = 2 ^ cx.sh.h) (h1 : 1 ≤ cx.sh.h) (hrw : 0 < rwOf m0)
    (hk : ∀ b w buf, (keepArgs m0 msg b w buf).blockLog T = cx.sh.b) (hbb : cx.sh.b + pin.b ≤ cx.sh.h)
    (hpb : pin.b ≤ 1) (hups : pin.ups.length = Nat.log2 N + 1)
    (huptr : ∀ j (hj : j < pin.ups.length), uptr j = pin.ups[j])
    (hblk : ∀ f, blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b
      (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0))) f = blk f)
    (hSR : ∀ w, 0 < w → w ≤ 2 ^ pin.b → WinRealized rt Ss T sc m0 msg cx pin
      (merkleJob (frameAt m0 1344) pin.np pin.up uptr N cut lh (keepTabs m0) Arena (keepFree T sc)
        (merkleEff cx (frameAt m0 1344) pin.np uptr N cut Arena fa)
        (MerklePre cx (frameAt m0 1344) pin.np uptr N cut Arena (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b))
          blk))
      (merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut (keepTabs m0)) (merkleHeap (frameAt m0 1344)) uptr N cut Arena fa w) :
    SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg
      (merkleJob (frameAt m0 1344) pin.np pin.up uptr N cut lh (keepTabs m0) Arena (keepFree T sc)
        (merkleEff cx (frameAt m0 1344) pin.np uptr N cut Arena fa)
        (MerklePre cx (frameAt m0 1344) pin.np uptr N cut Arena (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b))
          blk))
      (merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut (keepTabs m0)) (merkleHeap (frameAt m0 1344))
      (JInst σ0 T sc lanes m0 (merkleModelX cx (frameAt m0 1344) pin.np pin.up uptr N cut lh [] Arena (keepFree T sc)
        (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (2 ^ pin.b) X) pin) := by
  intro b w buf ev tb σ lines d hb1 hw0 hwb hrsp hrdi hro henv hrt hfb hlb hft hJ
  obtain ⟨hos, hnwo, ⟨hla, hk0, hown, hlines⟩, st, fp, done, -, -, hO, ⟨x, hR, hI, rfl, rfl, hq, hst, -⟩, -⟩ := hJ
  -- the pins: the window's buffer and the by-halves flag
  have hos' : (buf, 8 * winWords m0 b) :: tableBlocks m0 ev tb =
      (pin.buf, 8 * winWords m0 pin.b) :: tableBlocks m0 pin.ev pin.tb := hos
  obtain ⟨rfl, hww⟩ := Prod.mk.inj (List.cons.inj hos').1
  obtain rfl : b = pin.b := winWords_inj hb1 hpb (hh ▸ h1) hrw (Nat.eq_of_mul_eq_mul_left (by decide) hww)
  have htb : tableBlocks m0 ev tb = tableBlocks m0 pin.ev pin.tb := (List.cons.inj hos').2
  have hft1 : ∀ r ∈ tableBlocks m0 ev tb, 0 < r.2 → FreshK σ0 σ m0 r d := fun r hr hn ↦ (hft r hr hn).1
  refine ⟨?_, fun q hq ha ↦ hAw q ha hq⟩
  -- a byte of one of the builder's regions
  have hreg : ∀ r ∈ commonRegions pin.np pin.up pin.ups x.1, ∀ q, InRange r.1 r.2 q →
      ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (argRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q ∧
        ¬ DispatchReads pool wp T cell m0.dmem q := fun r hr q hrq ↦ by
    obtain ⟨hrl, -, hrm, hoff, hap⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr)
      (pos_of_inRange hrq)
    exact blk_byte h hSr hrt hrsp hla hnwo hrl hrm hoff hap hrq
  -- the job's bytes but the tables'
  have hJb0 : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut [] q →
      ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (argRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q ∧
        ¬ DispatchReads pool wp T cell m0.dmem q := by
    rintro q (ho | hw)
    · rcases merkleOwn_common hI ⟨cx.sh.h, hN⟩ hR.1.numLeaves_eq hR.1.cut_eq hups huptr ho with hs | ⟨r, hr, hrq⟩
      · exact slot_byte h hSr hrt hrsp hfb hft1 hs
      · exact hreg r hr q hrq
    · exact slot_byte h hSr hrt hrsp hfb hft1 (hdrW_slot hw)
  -- a job's byte is of the builder's slot, of one of its regions or of a table
  have hcase0 : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut [] q →
      InRange (frameAt m0 1344) 328 q ∨ ∃ r ∈ commonRegions pin.np pin.up pin.ups x.1, InRange r.1 r.2 q := by
    rintro q (ho | hw)
    · exact merkleOwn_common hI ⟨cx.sh.h, hN⟩ hR.1.numLeaves_eq hR.1.cut_eq hups huptr ho
    · exact .inl (hdrW_slot hw)
  have hcase : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut (keepTabs m0) q →
      merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut [] q ∨
        ∃ t ∈ keepTabs m0, InRange t.1 t.2.length q := by
    rintro q ((h1 | h1 | h1 | h1 | ⟨t, ht, h1⟩) | hw)
    · exact .inl (.inl (.inl h1))
    · exact .inl (.inl (.inr (.inl h1)))
    · exact .inl (.inl (.inr (.inr (.inl h1))))
    · exact .inl (.inl (.inr (.inr (.inr (.inl h1)))))
    · exact .inr ⟨t, ht, h1⟩
    · exact .inl (.inr hw)
  -- a table's byte
  have hTb : ∀ t ∈ keepTabs m0, ∀ q, InRange t.1 t.2.length q →
      ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧ ¬ DispatchReads pool wp T cell m0.dmem q ∧
        ¬ InRange (frameAt m0 480) 48 q ∧ ¬ InRange pin.buf (8 * winWords m0 pin.b) q ∧
        ¬ InRange (frameAt m0 240) 32 q ∧ ¬ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q ∧
        (d.dmem.get? q).isSome := fun t ht q hq ↦ by
    rcases List.mem_append.mp ht with ht | ht
    · exact ro_byte h hSr hrt hk0 hrsp hfb (absorbTabs_roK m0.dmem (List.mem_map_of_mem ht)) hq
    · rw [List.mem_singleton.mp ht, envTab_length] at hq
      obtain ⟨h1, h2, h3, h4⟩ := frameSlot_byte (msg := msg) h hSr hrt hrsp hfb hft1 (o' := 296) (n' := 8)
        (by decide) (by decide) (by decide) (.inl (by decide)) (.inl (by decide)) (.inr (by decide))
        (.inl (by decide)) hq
      exact ⟨h1, h2, h4, fun hin ↦ h3 ⟨_, List.mem_append_left _ List.mem_cons_self, hin⟩,
        fun hin ↦ h3 ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
          hin⟩,
        fun hin ↦ h3 ⟨_, List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), hin⟩,
        slot_not_inTask h (o := 296) (n := 8) (by decide) (by decide) (by decide) hq,
        hk0 q (prot_frame h (by omega) (h.2.2.1.inFrag_slot (by decide) hq)).2.1⟩
  have hJb : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut (keepTabs m0) q →
      ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧ ¬ DispatchReads pool wp T cell m0.dmem q :=
    fun q hj ↦ (hcase q hj).elim (fun hj ↦ ⟨(hJb0 q hj).1, (hJb0 q hj).2.1, (hJb0 q hj).2.2.2⟩)
      fun ⟨t, ht, hq⟩ ↦ ⟨(hTb t ht q hq).1, (hTb t ht q hq).2.1, (hTb t ht q hq).2.2.1⟩
  have hrO : ∀ r ∈ commonRegions pin.np pin.up pin.ups x.1, ∀ q, InRange r.1 r.2 q →
      r ∈ σ.live ∧ RtMem σ0 T sc.lines m0.dmem q := fun r hr q hrq ↦ by
    obtain ⟨hrl, -, hrm, -, -⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr)
      (pos_of_inRange hrq)
    exact ⟨hrl, hrm q hrq⟩
  -- the job's bytes are mapped, and none is the dispatcher's `IN_TASK`
  have hJmap0 : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut [] q → (d.dmem.get? q).isSome :=
    fun q hj ↦ (hcase0 q hj).elim
      (fun hs ↦ hk0 q (prot_frame h (by omega) (h.2.2.1.inFrag_slot (by decide) hs)).2.1)
      fun ⟨r, hr, hrq⟩ ↦ live_mapped hla (hrO r hr q hrq).1 hrq
  have hJmap : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut (keepTabs m0) q →
      (d.dmem.get? q).isSome :=
    fun q hj ↦ (hcase q hj).elim (hJmap0 q) fun ⟨t, ht, hq⟩ ↦ (hTb t ht q hq).2.2.2.2.2.2.2
  have hJi0 : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut [] q →
      ¬ InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 q := fun q hj hi ↦ (hcase0 q hj).elim
    (fun hs ↦ slot_not_inTask h (o := 1344) (n := 328) (by decide) (by decide) (by decide) hs hi)
    fun ⟨r, hr, hrq⟩ ↦ rtMem_not_prot (hrO r hr q hrq).2 (prot_inTask h hi)
  -- none of the job's bytes is one `transform` writes
  have hTW : ∀ q, merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut (keepTabs m0) q →
      ¬ InRegions (transformWrites d (keepArgs m0 msg pin.b w pin.buf) { sc with lines := lines }) q := by
    rintro q hj ⟨r, hr, hin⟩
    simp only [transformWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hcase q hj with hj | ⟨t, ht, hq⟩
    · rcases hr with rfl | rfl | rfl | rfl
      · rw [hrdi] at hin
        exact (hJb0 q hj).2.2.1 ⟨_, List.mem_append_left _ List.mem_cons_self, hin⟩
      · exact (hJb0 q hj).2.2.1 ⟨(pin.buf, 8 * winWords m0 pin.b),
          List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hin⟩
      · exact (hJb0 q hj).2.2.1 ⟨(frameAt m0 240, 32), List.mem_append_left _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), hin⟩
      · exact hJi0 q hj hin
    · obtain ⟨-, -, -, h480, hbuf, h240, hiT, -⟩ := hTb t ht q hq
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hrdi] at hin; exact h480 hin
      · exact hbuf hin
      · exact h240 hin
      · exact hiT hin
  have hJm0 : ∀ q, MerkleInst.HdrW (frameAt m0 1344) q ∨ InBuilder pin.np uptr N cut q →
      merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut [] q :=
    fun q hq ↦ hq.elim Or.inr merkleJ_builder
  have hJm : ∀ q, MerkleInst.HdrW (frameAt m0 1344) q ∨ InBuilder pin.np uptr N cut q →
      merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut (keepTabs m0) q :=
    fun q hq ↦ hq.elim Or.inr merkleJ_builder
  -- a builder's byte is made of what the runtime could change at the start
  have hBm : ∀ q, InBuilder pin.np uptr N cut q → RtMem σ0 T sc.lines m0.dmem q := fun q hb ↦ by
    obtain ⟨r, hr, hrq⟩ := inBuilder_common hI ⟨cx.sh.h, hN⟩ hR.1.numLeaves_eq hR.1.cut_eq hups huptr hb
    exact (hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr) (pos_of_inRange hrq)).2.2.1 q hrq
  -- the window's tasks: `W` of them from task `W · (w - 1)`, blocks of `B` rows
  obtain ⟨B0x, Cx, Bx, φx, hrunx⟩ := hR.2.2.2.2.2
  have hcb : cut ≤ cx.sh.b := by
    have := hR.1.cut_eq; have := hrunx.inv.cut; have := cx.sh.c_le_b; omega
  have hlv : mbLeaves (frameAt m0 1344) d.dmem = 2 ^ cx.sh.h := (inv_leaves hI).trans hN
  have hc0 : 0 < 2 ^ cx.sh.b := Nat.two_pow_pos _
  have htw0 : 0 < 2 ^ (cx.sh.h - cx.sh.b - pin.b) := Nat.two_pow_pos _
  have hwr : (keepArgs m0 msg pin.b w pin.buf).windowRows = 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    show 2 ^ (codeLogOf m0 - pin.b) = _
    rw [hh, ← Nat.pow_add]; congr 1; omega
  have hG : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ pin.b = cx.G0 := by
    show _ = 2 ^ (cx.sh.h - cx.sh.b)
    rw [← Nat.pow_add]; congr 1; omega
  have hwG : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * w ≤ cx.G0 := hG ▸ Nat.mul_le_mul_left _ hwb
  rw [Nat.sub_sub_self hwb] at hst
  have hww1 : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + 2 ^ (cx.sh.h - cx.sh.b - pin.b) =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * w := by
    rw [← Nat.mul_succ]; congr 1; omega
  have hfirst : (keepArgs m0 msg pin.b w pin.buf).firstRow =
      2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) * 2 ^ cx.sh.b := by
    show (keepArgs m0 msg pin.b w pin.buf).windowRows * (w - 1) = _
    rw [hwr, Nat.mul_right_comm]
  have hwt : (keepArgs m0 msg pin.b w pin.buf).windowRows / 2 ^ cx.sh.b = 2 ^ (cx.sh.h - cx.sh.b - pin.b) := by
    rw [hwr, Nat.mul_div_cancel _ hc0]
  -- a row of the window: its task is at its first step
  have hat : ∀ f, f < (keepArgs m0 msg pin.b w pin.buf).firstRow + (keepArgs m0 msg pin.b w pin.buf).windowRows →
      f / 2 ^ cx.sh.b < cx.G0 ∧ MerkleInst.AtStart (x.2 (f / 2 ^ cx.sh.b)) := fun f hf ↦ by
    rw [hfirst, hwr, ← Nat.add_mul, hww1] at hf
    have := (Nat.div_lt_iff_lt_mul hc0).mpr hf
    exact ⟨by omega, (hst _ (by omega)).mpr this⟩
  -- a byte of the flags' block, once allocated
  have hHb : ∀ b' ∈ merkleHeap (frameAt m0 1344) d.dmem, b' ∈ σ.live ∧ ∀ q, InRange b'.1 b'.2 q →
      ¬ scratchRet d Sr q ∧ OffRt σ T sc.tbs sc.off lines q ∧
        ¬ InRegions (argRegions m0 msg pin.buf (8 * winWords m0 pin.b) ev tb ++
          { sc with lines := lines }.regions T) q ∧
        ¬ DispatchReads pool wp T cell m0.dmem q := fun b' hb' ↦ by
    unfold merkleHeap at hb'
    split at hb'
    · rename_i ho
      rw [List.mem_singleton.mp hb']
      have ho' : OnceDone (frameAt m0 1344) d.dmem := ho
      have hlen : flagsLen (frameAt m0 1344) d.dmem = cx.G0 :=
        (MerkleInst.len_word hL.hdr hR ((MerkleInst.onceDone_iff hL.hdr hR).mp ho')).2
      have hfo : flagsOf (frameAt m0 1344) d.dmem =
          some (flagsPtr (frameAt m0 1344) d.dmem, flagsLen (frameAt m0 1344) d.dmem) := by
        unfold flagsOf; exact ite_eq_left ho'
      have hmem : (flagsPtr (frameAt m0 1344) d.dmem, flagsLen (frameAt m0 1344) d.dmem) ∈
          (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) d.dmem) x.1).tail := by
        rw [regions_tail, hfo]; exact List.mem_append_right _ (List.mem_singleton_self _)
      obtain ⟨hrl, -, hrm, hoff, hap⟩ :=
        hO.2 _ hmem (by show 0 < flagsLen _ _; rw [hlen]; exact Nat.two_pow_pos _)
      exact ⟨hrl, fun q hq ↦ blk_byte (msg := msg) h hSr hrt hrsp hla hnwo hrl hrm hoff hap hq⟩
    · exact absurd hb' List.not_mem_nil
  -- the invariant with the tables
  have htail : (merkleRegions (frameAt m0 1344) pin.np pin.up uptr N cut []).tail =
      commonRegions pin.np pin.up pin.ups x.1 := by
    have e := builderRegions_eq (p := frameAt m0 1344) (np := pin.np) (up := pin.up) (fp := none)
      hR.1.numLeaves_eq hR.1.cut_eq hups huptr
    simp only [Option.toList_none, List.append_nil] at e
    rw [← e, regions_tail, Option.toList_none, List.append_nil]
  have hIt : MerkleInv (frameAt m0 1344) pin.np pin.up uptr N cut lh (keepTabs m0) Arena (keepFree T sc) d.dmem :=
    merkleInv_keep h (by omega) hI hk0 hro henv (fun q hp ha ↦ hp.not_rtMem (hA q ha))
      (fun r hr ↦ by
        rw [htail] at hr
        exact common_pos (K := cx.sh.h) (hR.1.numLeaves_eq.trans hN) (by rw [hR.1.cut_eq]; omega)
          (by rw [hups, hN, Nat.log2_two_pow]) r hr)
      fun r hr q hq hp ↦ by
        rw [htail] at hr
        exact rtMem_not_prot (hrO r hr q hq).2 hp
  simp only [SinkClauses, hk pin.b w pin.buf]
  refine ⟨⟨hIt, fun f _ f2 hd ↦ ((merkleDone_iff_at hL hR hlv f).mp hd).2 (hat f f2).2, fun i hi ↦ ?_⟩,
    fun q hs hj ↦ (hJb q hj).1 hs, fun q hq hj ↦ hTW q hj hq, fun i hi ↦ ?_,
    fun q hq hj ↦ (hJb q hj).2.2 (shared_reads hrt hq), ?_, merkleHeap_reads fun _ h ↦ Or.inr h,
    ⟨fun b' hb' ↦ ⟨(hHb b' hb').1, fun q hq ↦ ((hHb b' hb').2 q hq).2.1⟩,
      fun b' hb' q hq ↦ ((hHb b' hb').2 q hq).1⟩, merkleHeap_ignores fun q hq ↦ hTW q (Or.inr hq), hJmap,
    fun i hi b' hb' hin ↦ ?_,
    fun b' hb' q hq hpm ↦ ((hHb b' hb').2 q hq).2.2.2 (.inl (hrt.2.2.2.1 q hpm)), fun q hm ↦ ?_⟩
  · -- each block's `Pre`
    rw [hwt] at hi
    refine ⟨hblk _, d.dmem, x, hR, ?_, fun t _ ↦ hq t⟩
    rw [row_div hfirst i]
    exact (hst _ (by omega)).mpr (by omega)
  · -- each block fits
    rw [hwt] at hi
    show MerkleFits _ _ _ _ _
    refine ⟨?_, ?_, ?_, fun ho ↦ ?_, fun _ ↦ by rw [inv_cut hI]; exact hcb⟩
    · show 8 * (2 ^ cx.sh.b * rwOf m0) = _
      rw [inv_rows hI, hrb, Nat.mul_left_comm]
    · rw [hfirst]; exact Nat.dvd_add (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
    · have hle : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + i + 1 ≤ cx.G0 := by omega
      have e : 2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) * 2 ^ cx.sh.b + i * 2 ^ cx.sh.b + 2 ^ cx.sh.b =
          (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1) + i + 1) * 2 ^ cx.sh.b := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      rw [hlv, hfirst, e, ← G0_mul cx]
      exact Nat.mul_le_mul_right _ hle
    · have hlen : flagsLen (frameAt m0 1344) d.dmem = cx.G0 :=
        (MerkleInst.len_word hL.hdr hR ((MerkleInst.onceDone_iff hL.hdr hR).mp ho)).2
      rw [hlen, hlv, ← G0_mul cx, Nat.mul_div_cancel _ hc0]
  · -- the calls are admissible
    have hcell : ∀ i < 8, ¬ MerkleInst.Hdr (frameAt m0 1344) (cell + BitVec.ofNat 64 i) ∧
        ¬ InBuilder pin.np uptr N cut (cell + BitVec.ofNat 64 i) ∧ ¬ Arena (cell + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hc : DispatchReads pool wp T cell m0.dmem (cell + BitVec.ofNat 64 i) :=
        .inr (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))
      exact ⟨fun ⟨o, ho, e⟩ ↦ frame_not_reads h (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide)
        (by rw [e]; exact ProverAsm.Runtime.inRange_add ho)) hc, fun hb ↦ (hJb0 _ (merkleJ_builder hb)).2.2.2 hc,
        fun ha ↦ rtMem_not_reads h (hA _ ha) hc⟩
    have hadm := merkle_sinkAdmissible (units := pin.up) (lh := lh) (tabs := keepTabs m0) (blk := blk)
      (blkR := blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b
        (keepArgs m0 msg pin.b w pin.buf).lane)
      σ T { sc with lines := lines } cell (keepArgs m0 msg pin.b w pin.buf) cx.sh.b
      (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (merkleJ (frameAt m0 1344) pin.np pin.up uptr N cut (keepTabs m0)) (merkleHeap (frameAt m0 1344))
      ((keepArgs m0 msg pin.b w pin.buf).regions (frameAt m0 480) (frameAt m0 1712) ev tb ++
        ProverAsm.Statement.tableRegions transformTables ++ { sc with lines := lines }.regions T) hL
      (fun q hb hf ↦ by obtain ⟨j, hj, hc⟩ := hf; exact cell_not_rtMem h hj hc (hBm q hb))
      (fun q ha hf ↦ by obtain ⟨j, hj, hc⟩ := hf; exact cell_not_rtMem h hj hc (hA q ha)) hfa hN rfl hfirst hwt
      htw0 (Nat.dvd_mul_right _ _) (fun q hq ↦ ⟨hJm q hq, by rw [argRegions_eq]; exact (hJb0 q (hJm0 q hq)).2.2.1⟩)
      (fun q hq ↦ (hJb q hq).2.1)
      (fun e q hB _ ↦ ⟨_, mem_merkleHeap hB.1, hB.2⟩) hcell Host.exe rt Ss
    obtain ⟨L, O, hLa, hOa, hreal⟩ := hSR w hw0 hwb
    rw [hwt]
    exact hadm L O hLa hOa hreal
  · -- the window's words are off the flags' block
    exact ((hHb b' hb').2 _ hin).2.2.1 ⟨(pin.buf, 8 * winWords m0 pin.b),
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      ProverAsm.Commit.X64.inRange_add _ hi⟩
  · -- what the runtime could hand out is of the flags' bytes `keepArena`
    refine hAk q ⟨rtMem_back hk0 hown hlines hm, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · have hr' : r ∈ commonRegions pin.np pin.up pin.ups (builder0 lanes m0) ++ [] := hr
        rw [List.append_nil,
          commonRegions_congr (hb0.1.trans hR.1.numLeaves_eq.symm) (hb0.2.trans hR.1.cut_eq.symm)] at hr'
        obtain ⟨hrl, -, -, hoff, -⟩ := hO.2 r (by rw [regions_tail]; exact List.mem_append_left _ hr')
          (pos_of_inRange hin)
        exact live_not_rtMem hla hrl hoff hin hm
      · obtain ⟨hf, hoff⟩ := hft r (htb ▸ hr) (pos_of_inRange hin)
        exact live_not_rtMem hla hf.1 hoff hin hm
    · rw [List.mem_singleton.mp hr] at hin
      exact live_not_rtMem hla hfb.1 hlb hin hm

#guard_axioms sinkReady

end

end

end ProverAsm.Commit.X64.Keep

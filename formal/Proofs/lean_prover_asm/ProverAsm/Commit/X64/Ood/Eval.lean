module

public import ProverAsm.Commit.X64.Ood.Point
public import ProverAsm.Commit.X64.Ood.Grow
public import ProverAsm.Contract.Commit.MleEvalPar
public meta import ProverAsm.Commit.X64.Ood.Walks

/-!
# `ood_sample`'s call of `mle_eval_par` (`cS` to `cM`)

From `sample_vec`'s return the walk `wS` writes the callees' return slot and the words at `480` and `512`, and calls
`mle_eval_par(1344(%rsp), stack, len, point, log_n)`. Its precondition holds there (`mle_pre`): the bytes the
fragment has not written since the start hold their start values (`same_cut`, `same_leaf`: the stack, the tables,
the vtables, the `tls_index`, `IN_TASK`, `WORKER_ID`), the point's `Vec` is its bytes (`vecEAt_bytes`), and the
regions the call takes are apart: the result's slot is the frame's, the point's block was the runtime's or unmapped
at the start, the others are `OodPre`'s (`KR`). It returns at `cM` with `PM` (`cS_step`).
-/

namespace ProverAsm.Commit.X64.Ood

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

public section

/-- The `n` challenges `sampledN` draws are `n`. -/
theorem sampledN_length : ∀ (sp : Sponge) (n : Nat), (sampledN sp n).1.length = n
  | _, 0 => rfl
  | sp, n + 1 => by simp only [sampledN, List.length_cons, sampledN_length]

/-- The bytes of `F64` words, eight each. -/
theorem ks_length (xs : List K) : (xs.flatMap K.toBytes).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
    omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {sponge : Sponge} {proof : List UInt8}
  {buf : BitVec 64} {cap0 : Nat} {stack : List K} {m0 : MachineData}

omit [Kraken.Labels] in
/-- A byte of a worker's scratch is one of the scratches' regions. -/
theorem inScratch_regions {i : Nat} (hi : i < T) {q : BitVec 64}
    (h : InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q) : InRegions (sc.regions T) q := by
  rcases h with h | h
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩

/-- `OodPre`'s regions but the `ProverState`, the proof's block and the claim: the tables, the vtables, the round
constants, `IN_TASK`'s byte at `it`, the `tls_index` at `tls`. -/
abbrev restT (it tls : BitVec 64) : List (BitVec 64 × Nat) :=
  ProverAsm.Statement.tableRegions oodTables ++ vtR ++ [rcR] ++ [(it, 1)] ++ ProverAsm.Statement.tlsIndexRegions [tls, addrOf workerIdTlsIndexLabel]

/-- **The regions the fragment keeps**: the stack and `restT`. -/
abbrev KR (m0 : MachineData) (n : Nat) (it tls : BitVec 64) : List (BitVec 64 × Nat) :=
  (proveOodLoc.stack m0, 8 * n) :: restT it tls

omit [Kraken.Labels] in
theorem argW_eq (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it : BitVec 64) :
    argW m0 buf cap0 n it = [(proveOodLoc.ps m0, 288), (buf, cap0), (proveOodLoc.stack m0, 8 * n),
      (proveOodLoc.claim m0, stackClaimBytes), (it, 1)] := rfl

theorem arg_eq (m0 : MachineData) (buf : BitVec 64) (cap0 n : Nat) (it tls : BitVec 64) :
    argRegions m0 buf cap0 n it tls = (proveOodLoc.ps m0, 288) :: (buf, cap0) :: (proveOodLoc.stack m0, 8 * n) ::
      (proveOodLoc.claim m0, stackClaimBytes) :: restT it tls := by
  simp only [argRegions, restT, OodLoc.regions, List.cons_append, List.nil_append]

theorem kr_arg {r : BitVec 64 × Nat} (hr : r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) :
    r ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := by
  rw [arg_eq]
  rcases List.mem_cons.mp hr with rfl | hr
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))

/-- `restT`'s regions are `KR`'s. -/
theorem restT_kr {r : BitVec 64 × Nat} {it tls : BitVec 64} (hr : r ∈ restT it tls) :
    r ∈ KR m0 stack.length it tls :=
  List.mem_cons_of_mem _ hr

/-- **The regions the fragment keeps are apart** from the `ProverState`, the proof's block and the claim. -/
theorem kr_apart (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {r : BitVec 64 × Nat} (hr : r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) :
    Apart (proveOodLoc.ps m0) 288 r.1 r.2 ∧ Apart buf cap0 r.1 r.2 ∧
      Apart (proveOodLoc.claim m0) stackClaimBytes r.1 r.2 := by
  -- the `ProverState`, the proof's block, the stack, the claim and `IN_TASK`'s byte are writable (`argW`, in its
  -- order); a read-only region is apart from each of them (`RegionsRo.cross'`)
  have hR := ood_ro h
  have hpw := hR.pw
  rw [argW_eq] at hpw
  obtain ⟨h1, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨h2, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨h3, hpw⟩ := List.pairwise_cons.mp hpw
  obtain ⟨h4, -⟩ := List.pairwise_cons.mp hpw
  have hW : ∀ x ∈ [(proveOodLoc.ps m0, 288), (buf, cap0), (proveOodLoc.claim m0, stackClaimBytes)],
      x ∈ argW m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) :=
    fun x hx ↦ by
      rw [argW_eq]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rcases List.mem_cons.mp hr with he | hr
  · -- the stack
    have h3' : Apart (proveOodLoc.stack m0) (8 * stack.length) (proveOodLoc.claim m0) stackClaimBytes :=
      h3 (proveOodLoc.claim m0, stackClaimBytes) List.mem_cons_self
    rw [he]
    refine ⟨h1 _ (List.mem_cons_of_mem _ List.mem_cons_self), h2 _ List.mem_cons_self, ?_⟩
    unfold Apart at h3' ⊢
    dsimp only
    omega
  have hr' : r ∈ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ∨ r ∈ argRo (addrOf inTaskTlsIndexLabel) :=
    List.mem_append.mp (mem_rwRo (A := []) hr)
  rcases hr' with hr | hr
  · exact ⟨h1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))),
      h2 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)), h4 r hr⟩
  · exact ⟨hR.cross' (r := (proveOodLoc.ps m0, 288)) (hW _ List.mem_cons_self) hr,
      hR.cross' (r := (buf, cap0)) (hW _ (List.mem_cons_of_mem _ List.mem_cons_self)) hr,
      hR.cross' (r := (proveOodLoc.claim m0, stackClaimBytes))
        (hW _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) hr⟩

/-- **A byte of `OodPre`'s regions, data memory at the start, is none code that dispatches may write.** -/
theorem notDM_arg (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {q : BitVec 64} (hq : InRegions (argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) q)
    (hm : (m0.dmem.get? q).isSome) : ¬ DispatchMem S σ0 pool wp T sc m0 q := by
  have hreg := ood_regs h
  obtain ⟨-, -, -, hRt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsp,
    -⟩ := id h
  obtain ⟨r, hr, hin⟩ := hq
  have hoff := (hreg r hr).1
  have hown : ¬ σ0.own q := fun ho => by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hoff.1 hin
    exact (hreg r hr).2.1 i hi ho
  have hstk := hRt.1
  have hsub := Fragment.sub_toNat hstk.1
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap; rw [hsub]; have := hstk.1; have := hstk.2.1; omega
  have hrs : InRegions (argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ++ proveOodLoc.frame m0) q :=
    ⟨r, List.mem_append_left _ hr, hin⟩
  have hnone : ¬ (m0.dmem.get? q).isNone := fun hn => by
    rw [Option.isNone_iff_eq_none.mp hn] at hm
    cases hm
  rintro (hs | ho | hn | hp | ⟨i, hi, hsc⟩ | ho | hn)
  · exact Fragment.not_apart hoff.1 hnwS hin (ProverAsm.Transcript.X64Tier.InRange.mono hs (Nat.le_add_right _ _))
      hoff.2
  · exact hown ho
  · exact hnone hn
  · exact (reads_late_off h (hp.imp_left fun hp => .inl (.inl hp))).2.2 hrs
  · exact hsp q (inScratch_regions hi hsc) hrs
  · exact hown ho
  · exact hnone hn

/-- **A byte of the regions the fragment keeps** is none code that dispatches may write, of the frame's slots it
writes (`SlotW`), or of the proof's block. -/
theorem kr_off (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {q : BitVec 64} (hq : InRegions (KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) q)
    (hm : (m0.dmem.get? q).isSome) :
    ¬ DispatchMem S σ0 pool wp T sc m0 q ∧ ¬ SlotW m0 q ∧ ¬ InRange buf cap0 q := by
  have hreg := ood_regs h
  obtain ⟨-, -, hF, hRt, -, -, -, -, -, -, -, -, -, -, -, -, hlive0, -, -, -, -, -, -, -, -, -, -, hapF,
    -⟩ := id h
  obtain ⟨r, hr, hin⟩ := hq
  have hrA := kr_arg (buf := buf) (cap0 := cap0) hr
  have hnwr := (hreg r hrA).1.1
  obtain ⟨hps, hbuf, hcl⟩ := kr_apart h hr
  have hnwB : NoWrap buf cap0 := (hRt.2.2.1.2.2 _ hlive0).2.1
  have hpsA : (proveOodLoc.ps m0, 288) ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := by
    rw [arg_eq]; exact List.mem_cons_self
  have hclA : (proveOodLoc.claim m0, stackClaimBytes) ∈
      argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := by
    rw [arg_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  refine ⟨notDM_arg h ⟨r, hrA, hin⟩ hm, fun hs => ?_, fun hb => Fragment.not_apart hnwB hnwr hb hin hbuf⟩
  rcases hs with hs | hs
  · exact retSlot_not h hS8 hrA hin hs
  · rw [← slots_eq] at hs
    obtain ⟨r', hr', hin'⟩ := hs
    rcases List.mem_append.mp hr' with hr' | hr'
    · exact hapF q ⟨r', hr', hin'⟩ ⟨r, hrA, hin⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with rfl | rfl
      · exact Fragment.not_apart (hreg _ hpsA).1.1 hnwr hin' hin hps
      · exact Fragment.not_apart (hreg _ hclA).1.1 hnwr hin' hin hcl

/-- **A byte a dispatch reads at the start, not the pool's memory** (`WORKER_ID`, the statics) is data memory, none
code that dispatches may write, of the frame or of the proof's block. -/
theorem reads_off (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {q : BitVec 64} (hq : DispatchReads pool wp T cell m0.dmem q) (hnp : ¬ PoolMem pool wp T m0.dmem q) :
    (m0.dmem.get? q).isSome ∧ ¬ DispatchMem S σ0 pool wp T sc m0 q ∧ ¬ SlotW m0 q ∧ ¬ InRange buf cap0 q := by
  obtain ⟨-, -, hF, hRt, hready, -⟩ := id h
  obtain ⟨hsr, ho, -, hin⟩ := hF.sharedApart.2.2.2.1 q (.inl hq)
  have hm := PoolReady.reads_mapped hready (PoolReads.of_dispatchReads hq)
  have hfr : ¬ InRange (Fragment.fragBase m0) 2896 q := fun h' =>
    hin ⟨_, List.mem_append_right _ List.mem_cons_self, h'⟩
  have hbA : (buf, cap0) ∈ argRegions m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := by
    rw [arg_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
  have hnone : ¬ (m0.dmem.get? q).isNone := fun hn => by
    rw [Option.isNone_iff_eq_none.mp hn] at hm
    cases hm
  have hslots : ∀ s ∈ slotsO, s.1 + s.2 ≤ 2888 := by decide
  refine ⟨hm, ?_, fun hs => hfr ?_, fun hb => hin ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
    (List.mem_append_left _ hbA)), hb⟩⟩
  · rintro (hs | ho' | hn | hp | ⟨i, hi, hsc⟩ | ho' | hn)
    · exact hsr (ProverAsm.Transcript.X64Tier.InRange.mono hs (Nat.le_add_right _ _))
    · exact ho ho'
    · exact hnone hn
    · -- what the pool's threads may write is off what a dispatch reads (`LateOff`)
      refine hp.elim hnp fun ⟨hT, hl⟩ => ?_
      obtain ⟨-, -, hst, hgp⟩ := hready.2.2.1 hT q hl
      rcases hq with hq | hq | hq | hq | hq
      · exact hnp hq
      · exact hst (.inl hq)
      · exact hst (.inr (.inl hq))
      · exact hst (.inr (.inr hq))
      · exact hgp hq
    · obtain ⟨r, hr, h'⟩ := inScratch_regions hi hsc
      exact hin ⟨r, List.mem_append_left _ hr, h'⟩
    · exact ho ho'
    · exact hnone hn
  · rcases hs with hs | ⟨r, hr, hin'⟩
    · exact ProverAsm.Transcript.X64Tier.InRange.mono hs (by decide)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact hF.inFrag_slot (o := s.1) (n := s.2) (hslots s hs) hin'

omit [Kraken.Labels] in
/-- **A block of the runtime's or unmapped memory at the start** is apart from data memory the runtime did not
own then. -/
theorem apart_heap {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (hnwa : NoWrap a n) (hnwb : NoWrap b k)
    (ha : ∀ i < n, σ0.own (a + BitVec.ofNat 64 i) ∨ Unm m0 (a + BitVec.ofNat 64 i))
    (hb : ∀ q, InRange b k q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q) : Apart a n b k :=
  Fragment.apart_of_disjoint hn hk hnwa hnwb fun p h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hnwa h1
    obtain ⟨hm, ho⟩ := hb _ h2
    rcases ha i hi with h | h
    · exact ho h
    · unfold Unm at h
      rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm

/-- The regions the fragment keeps have a byte. -/
theorem kr_pos (hpos : 1 ≤ stack.length) {r : BitVec 64 × Nat} (hr : r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) :
    0 < r.2 := by
  have ht : ∀ t ∈ oodTables, 0 < t.2.length := by decide
  rcases List.mem_cons.mp hr with rfl | hr
  · show 0 < 8 * stack.length; omega
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · obtain ⟨t, htm, rfl⟩ := List.mem_map.mp hr
          exact ht t htm
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
          obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv
          show 0 < vtableCall + 8
          omega
      · rw [List.mem_singleton.mp hr]
        exact (by decide : 0 < ProverAsm.Statement.TranscriptTier.rcSize)
    · rw [List.mem_singleton.mp hr]; exact Nat.one_pos
  · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hr
    exact Nat.succ_pos 15

/-- **`OodPre`'s read-only data** none of the runtime's or the pool's: the tables, the vtables, the counter, the
round constants and the `tls_index`es (`OodPre`'s `RodataSafe`s and `InlineDispatchPre`'s). -/
theorem ood_rodata (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) :
    ProverAsm.Statement.RodataSafe σ0 pool wp T m0.dmem (ProverAsm.Statement.tableRegions oodTables ++
      vtR ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), rcR] ++
      ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, ⟨hvt, -⟩, hroW,
    -⟩ := id h
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact hro r (List.mem_append_left _ hr)
      · exact hvt r (List.mem_append_left _ hr)
    · exact hro r (List.mem_append_right _ hr)
  · simp only [ProverAsm.Statement.tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with rfl | rfl
    · exact hvt _ (List.mem_append_right _ List.mem_cons_self)
    · exact hroW _ List.mem_cons_self

/-- **The bytes of the regions the fragment keeps** are data memory at the start and none of the runtime's. -/
theorem kr_mo (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    {q : BitVec 64} (hq : InRegions (KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q := by
  have hreg := ood_regs h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hks, -, -, -, -, -, -, -, -, -, -, -,
    -, ⟨-, -, -, -, hit⟩, -⟩ := id h
  have hro := ood_rodata h
  obtain ⟨r, hr, hin⟩ := hq
  have hrA := kr_arg (buf := buf) (cap0 := cap0) hr
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hreg r hrA).1.1 hin
  refine ⟨?_, (hreg r hrA).2.1 i hi⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · have := ProverAsm.Transcript.X64Tier.BytesAt.mapped hks.2
    rw [ks_length] at this
    exact this i hi
  · rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · exact (hro r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))).1 i hi
          · exact (hro r (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))).1 i hi
        · rw [List.mem_singleton.mp hr] at hi ⊢
          exact (hro _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_cons_of_mem _ List.mem_cons_self)))).1 i hi
      · rw [List.mem_singleton.mp hr] at hi ⊢
        exact hit.1 i hi
    · exact (hro r (List.mem_append_right _ hr)).1 i hi


/-- **A byte the fragment has not written**: data memory at the start, none code that dispatches may write, of the
frame's slots the fragment writes (`SlotW`) or of the proof's block, holds its start value at a cut whose writes lie
in `SlotW`. -/
theorem same_cut [Host] {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {rs ix : List (BitVec 64 × Nat)} (hF : FragmentFrame σ0 pool wp cell T sc S 2888 rs m0 ix)
    {rel : Option (BitVec 64 → Prop)} (hA : At2 k m0 8 (OutO S σ0 pool wp T sc buf cap0 m0) (fun _ _ => False) c P g st rel)
    (hrs : c.rs[0]? = some (17, 2896)) (hd : InSlots c.dirty = true) {q : BitVec 64}
    (hm : (m0.dmem.get? q).isSome) (hdm : ¬ DispatchMem S σ0 pool wp T sc m0 q) (hsl : ¬ SlotW m0 q)
    (hb : ¬ InRange buf cap0 q) : st.data.dmem.get? q = m0.dmem.get? q :=
  hA.frame q fun hw => by
    rcases hw with hw | hw | hw | hw
    · exact hsl (slotW_of_inLim hF.1 hF.2.1 (Fragment.region0 hA (size := 2888) hrs st.data) hd hw)
    · exact hw
    · exact hw.1.elim hdm hb
    · unfold Unm at hw
      rw [Option.isNone_iff_eq_none.mp hw] at hm
      cases hm

/-- **A byte of a worker's scratch** is data memory at the start and none of the runtime's then. -/
theorem scratch_mo (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) :
    ∀ q, InRegions (sc.regions T) q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q := by
  have hready := h.2.2.2.2.1
  have hRt := h.2.2.2.1
  rintro q ⟨r, hr, hin⟩
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  rw [List.mem_range] at hi
  have hts := hready.1.2.2.2.1 i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hm := hts.1.2.2.2.2.2.2.2.2.1 _ hin
    rw [eq_add_off] at hm
    exact ⟨hm, (hts.2.2.2.1 q hin).1⟩
  · have hpos : 0 < (sc.lines i).2 := by
      have : 0 < (lineBlock (sc.lines i)).2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hin
      simp only [lineBlock] at this
      exact Nat.pos_of_mul_pos_left this
    have hl := hts.2.1 hpos
    have hm := (hRt.2.2.1.2.2 _ hl).1 _ hin
    have ho := hRt.2.2.1.1 _ hl _ hin
    rw [eq_add_off] at hm ho
    exact ⟨hm, ho⟩

/-- **A read-only word of the threads' code**, a byte `q` of it: data memory at the start, none that code that dispatches may
write, of the frame's slots or of a worker's scratch. -/
theorem threadRo_off (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0) (hT : 2 ≤ T)
    {q : BitVec 64} (hq : ThreadRo q) :
    (m0.dmem.get? q).isSome ∧ ¬ DispatchMem S σ0 pool wp T sc m0 q ∧ ¬ SlotW m0 q := by
  have hF := h.2.2.1
  have hready := h.2.2.2.2.1
  have hsh := hF.sharedApart
  have hm : (m0.dmem.get? q).isSome := (hsh.2.2.2.2.2 hT).1 q (.inr hq)
  obtain ⟨hsr, ho, hsc, hfr⟩ : ¬ scratchRet m0 S q ∧ ¬ σ0.own q ∧ ¬ InRegions (sc.regions T) q ∧
      ¬ InRange (Fragment.fragBase m0) 2896 q := by
    obtain ⟨h1, h2, -, h3, h4⟩ := hsh.2.2.2.2.1 hT q hq
    exact ⟨h1, h2, h3, fun h' => argRo_size (h4 _ List.mem_cons_self h') rfl⟩
  have hnone : ¬ (m0.dmem.get? q).isNone := not_none_of_some hm
  have hslots : ∀ s ∈ slotsO, s.1 + s.2 ≤ 2888 := by decide
  refine ⟨hm, ?_, fun hs => hfr ?_⟩
  · rintro (hs | ho' | hn | hp | ⟨i, hi, h'⟩ | ho' | hn)
    · exact hsr (ProverAsm.Transcript.X64Tier.InRange.mono hs (Nat.le_add_right _ _))
    · exact ho ho'
    · exact hnone hn
    · obtain ⟨h1, h2⟩ := (hready.2.2.2 hT).2.2 q hq
      exact hp.elim h1 fun hl => h2 hl.2
    · exact hsc (inScratch_regions hi h')
    · exact ho ho'
    · exact hnone hn
  · rcases hs with hs | ⟨r, hr, hin'⟩
    · exact ProverAsm.Transcript.X64Tier.InRange.mono hs (by decide)
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact hF.inFrag_slot (o := s.1) (n := s.2) (hslots s hs) hin'

/-- **`mle_eval_par`'s precondition at its call** `d1`, entered at the frame's base with `Sr + 8 ≤ S` bytes of stack:
the result at `1344(%rsp)` (RDI), the stack (RSI, RDX), the point's bytes in the block at `zp` (RCX, R8); the runtime
at `σ` along the fragment, as after code that dispatches from the start, the point's block live; memory kept, and
the bytes the fragment has not written as at the start. -/
theorem mle_pre (h : OodPre rt S σ0 T pool wp cell sc proveOodLoc sponge proof buf cap0 stack m0)
    (hS8 : 8 ≤ S) {Sr : Nat} (hSr : Sr + 8 ≤ S) {z : List E} (hz1 : 1 ≤ z.length) (hz63 : z.length ≤ 63)
    {σ : RtState} {zcap zp : Nat} {d1 : MachineData} (hrsp : rspOf d1 = Fragment.fragBase m0) (hdf : d1.df = false)
    (hrdi : reg d1 .rdi = frameAt m0 1344) (hrsi : reg d1 .rsi = proveOodLoc.stack m0)
    (hrdx : (reg d1 .rdx).toNat = stack.length) (hrcx : reg d1 .rcx = BitVec.ofNat 64 zp)
    (hr8 : (reg d1 .r8).toNat = z.length) (hk : KeptRel (rl0 σ0 T sc) m0.dmem d1.dmem)
    (hsame : ∀ q, (m0.dmem.get? q).isSome → ¬ DispatchMem S σ0 pool wp T sc m0 q → ¬ SlotW m0 q →
      d1.dmem.get? q = m0.dmem.get? q)
    (hrt : Fragment.RtF rt σ0 T sc m0 σ d1) (hD : DispatchRt rt σ0 σ pool wp cell T sc [] sc.lines m0 d1)
    (hzL : (BitVec.ofNat 64 zp, 24 * zcap) ∈ σ.live)
    (hzb : ∀ i < 24 * zcap, σ0.own (BitVec.ofNat 64 zp + BitVec.ofNat 64 i) ∨
      Unm m0 (BitVec.ofNat 64 zp + BitVec.ofNat 64 i))
    (hzlen : z.length ≤ zcap) (hbytes : BytesAt d1.dmem (BitVec.ofNat 64 zp) (z.flatMap E.toBytes)) :
    MleEvalParPre rt Sr σ T pool wp cell sc stack z d1 := by
  have hreg := ood_regs h
  have hR := ood_ro h
  obtain ⟨-, h16, hF, hRt, hready, -, htab, hvt, -, -, -, -, -, -, -, -, -, -, hks, -, hpos, -, -, -, -, -,
    -, hapF, hsp, hpf, -, ⟨-, -, htls, htls8, hit⟩, -, htlsW⟩ := id h
  have hro := ood_rodata h
  have hstk : StackOk m0 S := hRt.1
  have hnwZ : NoWrap (BitVec.ofNat 64 zp) (24 * zcap) := (hrt.2.1.2.2 _ hzL).2.1
  have hnwC : NoWrap (BitVec.ofNat 64 zp) (24 * z.length) := by unfold NoWrap at hnwZ ⊢; omega
  have hzbC : ∀ i < 24 * z.length, σ0.own (BitVec.ofNat 64 zp + BitVec.ofNat 64 i) ∨
      Unm m0 (BitVec.ofNat 64 zp + BitVec.ofNat 64 i) := fun i hi => hzb i (by omega)
  have hC0 : 0 < 24 * z.length := by omega
  -- the bytes of the regions: the frame's, the kept ones', the scratches', the stack's
  have hnotOwn : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ σ.own q := fun q hm ho ho' =>
    (hrt.2.2.2.1 q ho').elim ho fun hu => by
      unfold Unm at hu
      rw [Option.isNone_iff_eq_none.mp hu] at hm
      cases hm
  have hheap : ∀ q, InRange (BitVec.ofNat 64 zp) (24 * z.length) q → (m0.dmem.get? q).isSome → ¬ σ0.own q →
      False := fun q hq hm ho => by
    obtain ⟨j, hj, rfl⟩ := Fragment.off_of_inRange hnwC hq
    rcases hzbC j hj with h' | h'
    · exact ho h'
    · unfold Unm at h'
      rw [Option.isNone_iff_eq_none.mp h'] at hm
      cases hm
  have hA1 : ∀ q, InRange (frameAt m0 1344) 24 q → Fragment.InFrag m0 2888 q := fun q hq =>
    hF.inFrag_slot (o := 1344) (n := 24) (by decide) hq
  have hmoF : ∀ q, InRange (frameAt m0 1344) 24 q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q := fun q hq =>
    ⟨hF.isSome hstk hS8 (hA1 q hq), (hF.byte (hA1 q hq)).1⟩
  have hAF : (frameAt m0 1344, 24) ∈ proveOodLoc.frame m0 := by simp [proveOodLoc]
  have hmoSc := scratch_mo h
  have hmr : mleRegions d1 stack.length z.length = [(frameAt m0 1344, 24), (proveOodLoc.stack m0, 8 * stack.length),
      (BitVec.ofNat 64 zp, 24 * z.length)] := by
    simp only [mleRegions, hrdi, hrsi, hrcx]
  -- every region the call takes: the result's slot, the point's bytes, or one the fragment keeps
  have hcls : ∀ r ∈ ([(frameAt m0 1344, 24), (proveOodLoc.stack m0, 8 * stack.length),
      (BitVec.ofNat 64 zp, 24 * z.length)] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) ++
      (ProverAsm.Statement.tableRegions oodTables ++ vtR ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]),
      r = (frameAt m0 1344, 24) ∨ r = (BitVec.ofNat 64 zp, 24 * z.length) ∨
        r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := by
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inr List.mem_cons_self)
        · exact .inr (.inl rfl)
      · exact .inr (.inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hr))))
    · exact .inr (.inr (List.mem_cons_of_mem _ (mem_of_ro (A := []) (mem_ro_mid (D := [rcR]) hr))))
  -- the bytes the fragment keeps hold their start values
  have hkeepKR : ∀ r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), ∀ i < r.2,
      d1.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi => by
    have hq : InRegions (KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) (r.1 + BitVec.ofNat 64 i) :=
      ⟨r, hr, ProverAsm.Transcript.X64Tier.inRange_add _ hi⟩
    have hm := (kr_mo h hq).1
    obtain ⟨h1, h2, -⟩ := kr_off h hS8 hq hm
    exact hsame _ hm h1 h2
  have hso : SameOutside m0.dmem d1.dmem (fun q => d1.dmem.get? q ≠ m0.dmem.get? q) := fun p hp => not_not.mp hp
  have hkm : ∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ InRegions (sc.regions T) q → (d1.dmem.get? q).isSome :=
    fun q hm ho hs => hk.getRt (fun h' => h'.elim ho fun hb => hs (blocks_regions hb)) hm
  have hstkD := (callee_rtPreL h hSr hrsp hk hrt.toL).1
  have hnwS : NoWrap (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8) := by
    unfold NoWrap
    have := hstkD.1
    have := hstkD.2.1
    rw [Fragment.sub_toNat hstkD.1]
    omega
  have hmoS : ∀ q, InRange (rspOf d1 - BitVec.ofNat 64 Sr) (Sr + 8) q → (m0.dmem.get? q).isSome ∧ ¬ σ0.own q :=
    fun q hq => by
      have hs := Fragment.callee_scratchRet hstk hSr hrsp hq
      refine ⟨?_, hRt.2.2.2.1 q hs⟩
      have hm := hstk.2.2 _ hs
      rwa [eq_add_off] at hm
  have hkrA := fun {r} (hr : r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) => kr_arg (buf := buf) (cap0 := cap0) hr
  -- the vtables, the tables
  have hvtK : ∀ v ∈ mleEvalVtables ++ fillEqVtables, (addrOf v.1, vtableCall + 8) ∈
      KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := fun v hv =>
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨(v.1, vtableCall + 8),
        List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩)))))
  -- the classes of the regions' bytes and their apartness
  have hoffA := hF.offStack hstk hSr hrsp (o := 1344) (n := 24) (by decide) (by decide)
  have hnwK : ∀ r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), NoWrap r.1 r.2 := fun r hr =>
    (hreg r (hkrA hr)).1.1
  have hAK : ∀ r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel), Apart (frameAt m0 1344) 24 r.1 r.2 :=
    fun r hr => Fragment.apart_of_disjoint (by decide) (kr_pos hpos hr) hoffA.1 (hnwK r hr)
      fun p h1 h2 => hapF p ⟨_, hAF, h1⟩ ⟨r, hkrA hr, h2⟩
  have hZA : Apart (BitVec.ofNat 64 zp) (24 * z.length) (frameAt m0 1344) 24 :=
    apart_heap hC0 (by decide) hnwC hoffA.1 hzbC hmoF
  have hZK : ∀ r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel),
      Apart (BitVec.ofNat 64 zp) (24 * z.length) r.1 r.2 := fun r hr =>
    apart_heap hC0 (kr_pos hpos hr) hnwC (hnwK r hr) hzbC fun q hq => kr_mo h ⟨r, hr, hq⟩
  have hclsq : ∀ q, InRegions (([(frameAt m0 1344, 24), (proveOodLoc.stack m0, 8 * stack.length),
      (BitVec.ofNat 64 zp, 24 * z.length)] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) ++
      (ProverAsm.Statement.tableRegions oodTables ++ vtR ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel])) q →
      InRange (frameAt m0 1344) 24 q ∨ InRange (BitVec.ofNat 64 zp) (24 * z.length) q ∨
        InRegions (KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel)) q := by
    rintro q ⟨r, hr, hin⟩
    rcases hcls r hr with rfl | rfl | hrK
    · exact .inl hin
    · exact .inr (.inl hin)
    · exact .inr (.inr ⟨r, hrK, hin⟩)
  -- the writable regions the fragment keeps, the stack and `IN_TASK`'s byte: a sublist of `OodPre`'s writable
  -- regions (`argW`), pairwise apart
  have hKlW : List.Sublist [(proveOodLoc.stack m0, 8 * stack.length), (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]
      (argW m0 buf cap0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel)) := by
    rw [argW_eq]
    exact .cons _ (.cons _ (.cons_cons _ (.cons _ (.refl _))))
  have hKlK : ∀ r ∈ [(proveOodLoc.stack m0, 8 * stack.length), (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)],
      r ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) := fun r hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hr))
  -- the read-only regions the call takes are the fragment's: kept, and `OodPre`'s
  have hTK : ∀ t ∈ ProverAsm.Statement.tableRegions oodTables ++ vtR ++
      ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel],
      t ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) ∧
        t ∈ argRo (addrOf inTaskTlsIndexLabel) := fun _ ht =>
    ⟨List.mem_cons_of_mem _ (mem_of_ro (A := []) (mem_ro_mid (D := [rcR]) ht)), mem_ro_mid (D := [rcR]) ht⟩
  refine ⟨hdf, ?_, callee_rtPreL h hSr hrsp hk hrt.toL, hD.2.2.1, ?_, hrdx,
    by rw [hrcx]; exact hbytes, hr8, hz63, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun p hp hs => hF.stackScratch (Fragment.callee_scratchRet hstk hSr hrsp hs) hp, fun i hi => ?tls, ?_, ?_,
    fun i hi => ?tlsW, htlsW.2.1, ?_⟩
  case tls =>
    rw [hkeepKR (addrOf inTaskTlsIndexLabel, 16) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨addrOf inTaskTlsIndexLabel, List.mem_cons_self, rfl⟩))) i hi]
    exact htls i hi
  case tlsW =>
    rw [hkeepKR (addrOf workerIdTlsIndexLabel, 16) (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨addrOf workerIdTlsIndexLabel, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))) i hi]
    exact htlsW.1 i hi
  · show (rspOf d1).toNat % 16 = 8
    rw [hrsp, Fragment.fragBase_toNat hF.1]
    have := hF.1
    omega
  · -- the stack
    rw [hrsi]
    refine ⟨hks.1, ProverAsm.Transcript.X64Tier.BytesAt.keep hks.2 hso fun i hi => not_not.mpr ?_⟩
    rw [ks_length] at hi
    exact hkeepKR _ List.mem_cons_self i hi
  · -- the result's slot
    rw [hrdi]
    intro i hi
    have hfr := hA1 _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
    exact hkm _ (hF.isSome hstk hS8 hfr) (hF.byte hfr).1 (hF.byte hfr).2
  · -- the tables
    intro t ht
    obtain ⟨⟨hb, hal⟩, hmap, hnw, hap⟩ := htab t ht
    have hrK : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ KR m0 stack.length (sc.tbs 0 + addrOf inTaskDtpoffLabel) (addrOf inTaskTlsIndexLabel) :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))))
    refine ⟨⟨fun i hi => ?_, hal⟩, fun i hi => by rw [hkeepKR _ hrK i hi]; exact hmap i hi, hnw,
      (OffStack.callee hstk hSr hrsp (show OffStack m0 S _ _ from ⟨hnw, hap⟩)).2⟩
    rw [hkeepKR _ hrK i hi]
    exact hb i hi
  · -- the vtables' `call` slots
    intro v hv
    obtain ⟨hw, hnw⟩ := hvt v hv
    refine ⟨ProverAsm.Transcript.X64Tier.WordAt.keep hw hso fun i hi => not_not.mpr ?_, hnw⟩
    rw [addr_add]
    exact hkeepKR _ (hvtK v hv) _ (show vtableCall + i < vtableCall + 8 by omega)
  · -- the read-only data
    intro r hr
    have hr0 : r ∈ ProverAsm.Statement.tableRegions oodTables ++ vtR ++
        [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), rcR] ++
        ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] := by
      rcases List.mem_append.mp hr with hr | hr
      · rcases List.mem_append.mp hr with hr | hr
        · exact List.mem_append_left _ (List.mem_append_left _ hr)
        · exact List.mem_append_right _ hr
      · rw [List.mem_singleton.mp hr]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hm0, hown⟩ := hro r hr0
    refine ⟨fun i hi => ?_, fun i hi => ⟨hnotOwn _ (hm0 i hi) (hown i hi).1,
      fun hp => (pool_back hD (.inl hp)).elim (hown i hi).2 fun hl => ?_⟩⟩
    · -- it is still data memory: kept, or `GLOBAL_PANIC_COUNT`'s, none of the runtime's
      rcases List.mem_append.mp hr with hr | hr
      · rw [hkeepKR r (hTK r hr).1 i hi]
        exact hm0 i hi
      · obtain rfl := List.mem_singleton.mp hr
        obtain ⟨-, ho, -, hin⟩ := hF.sharedApart.2.2.2.1 _
          (.inl (.inr (.inr (.inr (.inr (ProverAsm.Transcript.X64Tier.inRange_add _ hi))))))
        exact hkm _ (hm0 i hi) ho fun ⟨r, hr, h⟩ => hin ⟨r, List.mem_append_left _ hr, h⟩
    -- a new worker's record is off the regions and off `GLOBAL_PANIC_COUNT`
    rcases List.mem_append.mp hr with hr | hr
    · exact (reads_late_off h (.inr hl)).2.2 ⟨r, List.mem_append_left _ (hkrA (hTK r hr).1),
        ProverAsm.Transcript.X64Tier.inRange_add _ hi⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact (hready.2.2.1 hl.1 _ hl.2).2.2.2 (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
  · -- the regions: the writable ones (the result's slot, the stack, the point, `IN_TASK`'s byte) and the read-only
    -- ones (the tables, the vtables, the `tls_index`es), which may share bytes (`RegionsRo`)
    rw [hmr]
    -- a region the call takes: off the call's stack, none of the runtime's, apart from its GOT slots
    have hent : ∀ r ∈ ([(frameAt m0 1344, 24), (proveOodLoc.stack m0, 8 * stack.length),
        (BitVec.ofNat 64 zp, 24 * z.length)] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) ++
        (ProverAsm.Statement.tableRegions oodTables ++ vtR ++
          ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel]),
        OffStack d1 Sr r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2 := by
      intro r hr
      rcases hcls r hr with rfl | rfl | hrK
      · refine ⟨hF.offStack hstk hSr hrsp (o := 1344) (n := 24) (by decide) (by decide), fun i hi => ?_,
          Fragment.GotApart.sub hF.gotApart hA1⟩
        obtain ⟨hm, ho⟩ := hmoF _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
        exact hnotOwn _ hm ho
      · refine ⟨⟨hnwC, apart_heap hC0 (by omega) hnwC hnwS hzbC hmoS⟩, fun i hi => hrt.2.1.1 _ hzL i (by omega),
          fun l hl i hi hin => ?_⟩
        obtain ⟨hw, -, hno⟩ := hRt.2.2.2.2.1.1 l hl
        exact hheap _ hin (hw.1 i hi) (hno i hi)
      · obtain ⟨hos, hno, hgot⟩ := hreg r (hkrA hrK)
        refine ⟨hos.callee hstk hSr hrsp, fun i hi => ?_, hgot⟩
        obtain ⟨hm, ho⟩ := kr_mo h ⟨r, hrK, ProverAsm.Transcript.X64Tier.inRange_add _ hi⟩
        exact hnotOwn _ hm ho
    -- the writable regions pairwise apart: the result's slot and the point apart from the others (`hAK`, `hZK`,
    -- `hZA`), the rest from `OodPre`'s writable regions (`hKlW`)
    have hP : List.Pairwise (fun r r' : BitVec 64 × Nat => Apart r.1 r.2 r'.1 r'.2)
        ((frameAt m0 1344, 24) :: (BitVec.ofNat 64 zp, 24 * z.length) ::
          [(proveOodLoc.stack m0, 8 * stack.length), (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]) := by
      refine List.pairwise_cons.mpr ⟨fun r hr => ?_, List.pairwise_cons.mpr ⟨fun r hr => hZK r (hKlK r hr),
        hR.pw.sublist hKlW⟩⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ProverAsm.Commit.X64.Apart.symm hZA
      · exact hAK r (hKlK r hr)
    refine ⟨⟨fun r hr => hent r (List.mem_append_left _ hr), hP.perm (.cons _ (.swap _ _ _))
      fun h => ProverAsm.Commit.X64.Apart.symm h⟩,
      fun t ht => hent t (List.mem_append_right _ ht), fun t ht r hr => ?_⟩
    -- a read-only region apart from each writable one: the result's slot and the point (`hAK`, `hZK`), the others
    -- (`OodPre`'s `RegionsRo`, `hR.cross`)
    obtain ⟨htK, htR⟩ := hTK t ht
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ProverAsm.Commit.X64.Apart.symm (hAK t htK)
    · exact hR.cross (r := (proveOodLoc.stack m0, 8 * stack.length)) htR (hKlW.subset List.mem_cons_self)
    · exact ProverAsm.Commit.X64.Apart.symm (hZK t htK)
    · exact hR.cross (r := (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)) htR
        (hKlW.subset (List.mem_cons_of_mem _ List.mem_cons_self))
  · -- the scratches
    rw [hmr]
    intro q hsc hL
    rcases hclsq q hL with hA | hZ | ⟨r, hr, hin⟩
    · exact (hF.byte (hA1 q hA)).2 hsc
    · exact hheap q hZ (hmoSc q hsc).1 (hmoSc q hsc).2
    · exact hsp q hsc ⟨r, List.mem_append_left _ (hkrA hr), hin⟩
  · -- the counter
    rw [hmr]
    refine ⟨hpf.1.callee hstk hSr hrsp, fun q hp hin => ?_⟩
    obtain ⟨r, hr, hin⟩ := hin
    rcases List.mem_append.mp hr with hr | hr
    · rcases hclsq q ⟨r, hr, hin⟩ with hA | hZ | ⟨r', hr', hin'⟩
      · exact hpf.2 q hp ⟨_, List.mem_append_left _ (List.mem_append_right _ hAF), hA⟩
      · obtain ⟨p, hpm, hpi⟩ := hp
        rw [List.mem_singleton] at hpm
        subst hpm
        obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hpf.1.1 hpi
        have hr0 : (ProverAsm.Statement.TranscriptTier.panicCountAddr, 8) ∈ ProverAsm.Statement.tableRegions oodTables ++
            vtR ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8), rcR] ++
            ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] :=
          List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
        exact hheap _ hZ ((hro _ hr0).1 i hi) ((hro _ hr0).2 i hi).1
      · exact hpf.2 q hp ⟨r', List.mem_append_left _ (List.mem_append_left _ (hkrA hr')), hin'⟩
    · exact hpf.2 q hp ⟨r, List.mem_append_right _ hr, hin⟩
  · -- what a dispatch reads
    rw [hmr]
    have hsh := hF.sharedApart
    refine ⟨fun q hp hs => ?_, hsh.2.1, hsh.2.2.1, fun q hq => ?_, fun hT q hq => ?_, ?_⟩
    · refine (pool_back hD (.inl hp)).elim (fun hp => hsh.1 q hp hs) fun ⟨hT, hl⟩ => ?_
      obtain ⟨-, -, hst, hgp⟩ := hready.2.2.1 hT q hl
      rcases hs with hs | hs | hs | hs
      · exact hst (.inl hs)
      · exact hst (.inr (.inl hs))
      · exact hst (.inr (.inr hs))
      · exact hgp hs
    · have hq0 := shared_back hD hq
      obtain ⟨hsr, ho, hgot, hin⟩ := hsh.2.2.2.1 q hq0
      refine ⟨fun hs => hsr (Fragment.callee_scratchRet hstk hSr hrsp hs), shared_not_own h hrt.toL hq0, hgot,
        fun hL => ?_⟩
      obtain ⟨r, hr, hin'⟩ := hL
      rcases List.mem_append.mp hr with hr | hr
      · exact hin ⟨r, List.mem_append_left _ hr, hin'⟩
      · rcases hclsq q ⟨r, hr, hin'⟩ with hA | hZ | ⟨r', hr', hin''⟩
        · exact hin ⟨_, List.mem_append_right _ List.mem_cons_self, hA1 q hA⟩
        · exact hheap q hZ (shared_mapped h hq0) ho
        · exact hin ⟨r', List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ (hkrA hr'))), hin''⟩
    · -- what only the threads' code reads: a region holds a byte of it only where `OodPre` lists it as read-only
      obtain ⟨hsr, ho, hgot, hsc, hrg⟩ := hsh.2.2.2.2.1 hT q hq
      have hmq : (m0.dmem.get? q).isSome := (hsh.2.2.2.2.2 hT).1 q (.inr hq)
      -- a writable region that the fragment keeps is none of `OodPre`'s read-only ones
      have hself : ∀ t ∈ [(proveOodLoc.stack m0, 8 * stack.length), (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)],
          ¬ InRange t.1 t.2 q := fun t ht hin =>
        have hrd := hrg t (List.mem_cons_of_mem _ (List.mem_append_left _ (hkrA (hKlK t ht)))) hin
        Fragment.not_apart (hnwK t (hKlK t ht)) (hnwK t (hKlK t ht)) hin hin (hR.cross hrd (hKlW.subset ht))
      refine ⟨fun hs => hsr (Fragment.callee_scratchRet hstk hSr hrsp hs), hnotOwn q hmq ho, hgot, hsc,
        fun r hr hin => ?_⟩
      rcases List.mem_append.mp hr with hr | hr
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact (argRo_size (hrg _ List.mem_cons_self (hA1 q hin)) rfl).elim
        · exact (hself _ List.mem_cons_self hin).elim
        · exact (hheap q hin hmq ho).elim
        · exact (hself _ (List.mem_cons_of_mem _ List.mem_cons_self) hin).elim
      · exact hr
    · -- the threads stay ready to start: nothing wrote the words that a start reads
      have hsr : StartReady σ0 T sc.tbs d1.dmem := hsh.2.2.2.2.2.of_agree (fun hT q hq hm => by
          obtain ⟨-, ho, -, hin⟩ := hsh.2.2.2.1 q (.inr (.inr ⟨hT, hq⟩))
          exact hkm q hm ho fun ⟨r, hr, h⟩ => hin ⟨r, List.mem_append_left _ hr, h⟩) fun hT q hq => by
        obtain ⟨h1, h2, h3⟩ := threadRo_off h hT hq
        exact hsame q h1 h2 h3
      unfold StartReady StartApart StartMem at hsr ⊢
      rwa [hD.2.2.2.2.2.2.2.2]
  · -- the `tls_index`'s offset word
    refine ProverAsm.Transcript.X64Tier.WordAt.keep htls8 hso fun i hi => not_not.mpr ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact hkeepKR _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨addrOf inTaskTlsIndexLabel, List.mem_cons_self, rfl⟩))) (8 + i) (show 8 + i < 16 by omega)
  · -- `IN_TASK`
    exact ProverAsm.Transcript.X64Tier.WordAt.keep hit hso fun i hi => not_not.mpr (hkeepKR _
      (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))) i hi)
  · -- `WORKER_ID`'s `tls_index`'s offset word
    refine ProverAsm.Transcript.X64Tier.WordAt.keep htlsW.2.2 hso fun i hi => not_not.mpr ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact hkeepKR _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨addrOf workerIdTlsIndexLabel, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))) (8 + i)
      (show 8 + i < 16 by omega)

end

end

end ProverAsm.Commit.X64.Ood

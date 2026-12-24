module

public import ProverAsm.Layout.TableFill.JobInv

/-!
# `Table::fill`: the job's bytes at the dispatch's calls

Between the head and `drain`'s or the trampoline's entry the publication writes only `IN_TASK`, the kit's frame, the
pool's memory and the callees' stack (`PubKeep`); between the fill's entry and the head the fill wrote only its stack
and `filled`, and the runtime its memory (`HeadMem`). `ro_facts`: what the claims read besides the environment (the
context, the read-only data, `TABLES` and its buffers) is none of those, so `ro_keep`: at the call it is the entry's.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Contract.Layout ProverX64V3Clmul.DispKit
open ProverAsm.Commit.X64 (InRange.exists inRange_add not_inRange_of_apart')
open ProverAsm.Model.Witness.Tables (TableKind runRows)

@[expose] public section

section
variable [Kraken.Labels] {c : Call} (he : Entry c)
include he

omit [Kraken.Labels] he in
/-- A byte apart from the scratches' regions is in no worker's scratch. -/
theorem not_inScratch {p : BitVec 64} (h : ¬ InRegions (c.sc.regions c.T) p) :
    ∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (c.sc.lines i) p := by
  rintro i hi (h' | h')
  · exact h ⟨_, cell_mem hi, h'⟩
  · exact h ⟨_, line_mem hi, h'⟩

/-- **A byte the claims read besides the environment**, or a buffer of `TABLES`: off the call's stack, none of the
bytes the fill writes, none of the runtime's, data memory, none of the pool's memory, no GOT slot's, in no scratch. -/
theorem ro_facts {p : BitVec 64}
    (h : c.a.reads p ∨ InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p) :
    ¬ scratchRet c.m0 c.S p ∧ ¬ InRegions c.ws p ∧ ¬ c.σ.own p ∧ (c.m0.dmem.get? p).isSome ∧
      ¬ PoolMem c.pool c.wp c.T c.m0.dmem p ∧ OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines p := by
  rcases h with h | h
  · obtain ⟨h1, h2, h3, h4, h5, h6, -, -⟩ := he.readsOff p h
    exact ⟨h2, h3, h1, he.readsMapped p h, h4, h1, h6, not_inScratch h5⟩
  have hro : InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p := h
  obtain ⟨hoff, hstk, hws⟩ := rod_off he hro
  have hmp : (c.m0.dmem.get? p).isSome ∧ ¬ PoolMem c.pool c.wp c.T c.m0.dmem p := by
    rcases h with h | h | ⟨b, hb, hin⟩
    · exact ⟨(rod_safe he h).1, (rod_safe he h).2.2⟩
    · obtain ⟨i, hi, rfl⟩ := InRange.exists h
      have hr : (gtA, 56) ∈ roR := List.mem_append_right _ (by simp)
      exact ⟨(he.rodata _ hr).1 i hi, ((he.rodata _ hr).2 i hi).2⟩
    · have hl : b ∈ c.σ.live := gPowBlocks_live he.gTables.2 b hb
      obtain ⟨i, hi, rfl⟩ := InRange.exists hin
      exact ⟨(he.rtPre.2.2.1.2.2 b hl).1 i hi, he.gbPool b hb _ hin⟩
  exact ⟨hstk, hws, hoff.1, hmp.1, hmp.2, hoff⟩

omit he in
/-- A byte apart from the bytes the fill writes is not `IN_TASK`'s. -/
theorem not_it_of_ws {p : BitVec 64} (h : ¬ InRegions c.ws p) : ¬ InRange c.it 1 p :=
  fun h' ↦ h ⟨_, it_ws_mem, h'⟩

omit he in
/-- A byte apart from the bytes the fill writes is not `filled`'s. -/
theorem not_filled_of_ws {p : BitVec 64} (h : ¬ InRegions c.ws p) : ¬ InRange (off c.ctx 96) 8 p :=
  fun h' ↦ h (filled_ws h')

end

section
variable [Kraken.Labels] {O : Offs} {c : Call} (he : Entry c) (hO : FrameNums O c) {K : DispSite}
  (hK : K.fsz = O.fsz + 16) {w0 : Nat} {σc : RtState} {d0 : MachineData} (hd : HeadMem c σc d0.dmem)
include he hO hK hd

omit hO hK in
/-- **The pool's memory at the head is the entry's.** -/
theorem poolMem_head (q : BitVec 64) :
    PoolMem c.pool c.wp c.T d0.dmem q ↔ PoolMem c.pool c.wp c.T c.m0.dmem q :=
  ProverX64V3Clmul.Runtime.poolMem_congr (fun _ hq ↦ keep_dr he hd (.inl (.inr (.inl hq)))) q

/-- **A byte the publication keeps**: off the call's stack, not `IN_TASK`'s and none of the pool's memory. -/
theorem pub_keep {sl : List (Nat × Nat × DVal)} {d : DataMem} (hk : PubKeep K (kctx O c w0) sl d0 d)
    {p : BitVec 64} (hs : ¬ scratchRet c.m0 c.S p) (hit : ¬ InRange c.it 1 p)
    (hpm : ¬ PoolMem c.pool c.wp c.T c.m0.dmem p) : d.get? p = d0.dmem.get? p := by
  have hf : FrameOk K (kctx O c w0) := kframeOk he hO hK w0
  have hstk : ∀ {q}, K.Stk (kctx O c w0) q → scratchRet c.m0 c.S q := (kstk_iff hO hK w0).mp
  refine hk.same p ?_
  rintro (h | h | ⟨-, h⟩ | h)
  · exact hit (h ▸ ProverX64V3Clmul.DispKit.inRange_self _)
  · exact hs (hstk (hf.frame_stk h))
  · exact hpm ((poolMem_head he hd p).mp h)
  · exact hs (hstk (hf.out_stack h).1)

/-- **A byte the publication does not write**: off the call's stack, not `IN_TASK`'s and none of the pool's memory. -/
theorem not_pubSet {p : BitVec 64} (hs : ¬ scratchRet c.m0 c.S p) (hit : ¬ InRange c.it 1 p)
    (hpm : ¬ PoolMem c.pool c.wp c.T c.m0.dmem p) : ¬ PubSet K (kctx O c w0) d0 p := by
  have hf : FrameOk K (kctx O c w0) := kframeOk he hO hK w0
  have hstk : ∀ {q}, K.Stk (kctx O c w0) q → scratchRet c.m0 c.S q := (kstk_iff hO hK w0).mp
  rintro (h | h | ⟨-, h⟩ | h)
  · exact hit (h ▸ ProverX64V3Clmul.DispKit.inRange_self _)
  · exact hs (hstk (hf.frame_stk h))
  · exact hpm ((poolMem_head he hd p).mp h)
  · exact hs (hstk (hf.out_stack h).1)

/-- **What the claims read besides the environment, or a buffer of `TABLES`**: no byte the publication writes. -/
theorem ro_notPub {p : BitVec 64}
    (h : c.a.reads p ∨ InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p) :
    ¬ PubSet K (kctx O c w0) d0 p := by
  obtain ⟨hs, hws, -, -, hpm, -⟩ := ro_facts he h
  exact not_pubSet he hO hK hd hs (not_it_of_ws hws) hpm

omit he hO hK hd in
/-- **The memory the runtime could change at `d`** (kept from the head) holds no byte the publication writes. -/
theorem rtMem_notPub (hI : HeadInv K (kctx O c w0) σc c.sc.lines d0) {d : DataMem} (hk : Kept d0.dmem d)
    {q : BitVec 64} (hq : RtMem σc c.T c.sc.lines d q) : ¬ PubSet K (kctx O c w0) d0 q := by
  have hf := hI.fr
  have hfix : (kctx O c w0).X.Fixed d0.dmem q → False := fun hx ↦ by
    rcases hq with h | h | ⟨i, hi, hl⟩
    · exact (hI.own q (DispPool.shared_of_fixed hx)).1 h
    · exact not_isNone_of_isSome (hk _ (hI.mapped q (DispPool.shared_of_fixed hx))) h
    · exact hI.linesApart i hi q hl hx
  have hst : K.Stk (kctx O c w0) q → False := fun hs ↦ by
    rcases hq with h | h | ⟨i, hi, hl⟩
    · exact hI.stkOwn q hs h
    · exact not_isNone_of_isSome (hk _ (hI.stkMapped q hs)) h
    · exact hI.stackX q hs (.inl (.inr (.inr ⟨i, hi, hl⟩)))
  rintro (h | h | h | h)
  · exact hfix (.inr (.inl (h ▸ ProverX64V3Clmul.DispKit.inRange_self _)))
  · exact hst (hf.frame_stk h)
  · exact hfix (.inl h)
  · exact hst (hf.out_stack h).1

/-- **What the claims read besides the environment, at the call**: the entry's. -/
theorem ro_keep {sl : List (Nat × Nat × DVal)} {d : DataMem} (hk : PubKeep K (kctx O c w0) sl d0 d) {p : BitVec 64}
    (h : c.a.reads p ∨ InRegions fillRodata p ∨ InRange gtA 56 p ∨ InRegions (gPowBlocks c.m0.dmem) p) :
    d.get? p = c.m0.dmem.get? p := by
  obtain ⟨hs, hws, hown, hm, hpm, -⟩ := ro_facts he h
  rw [pub_keep he hO hK hd hk hs (not_it_of_ws hws) hpm]
  exact hd.2.1 p (fun h ↦ hs (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))) (not_filled_of_ws hws) hown hm

omit hO hK hd in
/-- **A byte of the call's stack**: none of the runtime's, no GOT slot's, in no scratch, data memory. -/
theorem stk_facts {p : BitVec 64} (h : scratchRet c.m0 c.S p) :
    OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines p ∧ (c.m0.dmem.get? p).isSome := by
  refine ⟨⟨he.rtPre.2.2.2.1 p h, fun l hl i hi hq ↦ ?_, not_inScratch fun ⟨r, hr, hin⟩ ↦
    not_inRange_of_apart' (he.scr hr hin).2 (he.scr hr hin).1 (stack_nw he) hin h⟩, ?_⟩
  · obtain ⟨j, hj, he'⟩ := InRange.exists hq
    obtain rfl : j = 0 := by omega
    rw [BitVec.add_zero] at he'
    exact he.rtPre.2.2.2.2.2 l hl i hi (he' ▸ h)
  · obtain ⟨j, hj, rfl⟩ := InRange.exists h
    exact he.rtPre.1.2.2 j hj

omit hO hK hd in
/-- A nonempty window's byte: none of the runtime's, no GOT slot's, in no scratch, data memory, none of the pool's
memory. -/
theorem win_facts {p : BitVec 64} (h : InRegions c.ws p) :
    OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines p ∧ (c.m0.dmem.get? p).isSome ∧
      ¬ PoolMem c.pool c.wp c.T c.m0.dmem p := by
  obtain ⟨r, hr, hin⟩ := h
  refine ⟨⟨(ws_own he ⟨r, hr, hin⟩).1, (ws_own he ⟨r, hr, hin⟩).2, not_inScratch fun hs ↦
    he.scratch p hs ⟨r, List.mem_append_left _ hr, hin⟩⟩, ?_, fun hpm ↦
    (he.shared.2.2.2 p (.inl hpm)).2.2.2 ⟨r, List.mem_append_right _ (List.mem_append_left _
      (List.mem_append_left _ hr)), hin⟩⟩
  obtain ⟨j, hj, rfl⟩ := InRange.exists hin
  exact he.wsMapped r hr j hj

omit he hO hK hd in
/-- `OffRt` at the head's runtime, for a byte data memory at the entry. -/
theorem OffRt.head {p : BitVec 64} (h : OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines p)
    (hm : (c.m0.dmem.get? p).isSome) (hown : ∀ q, σc.own q → c.σ.own q ∨ (c.m0.dmem.get? q).isNone) :
    OffRt σc c.T c.sc.tbs c.sc.off c.sc.lines p :=
  ⟨fun ho ↦ (hown p ho).elim h.1 (not_isNone_of_isSome hm), h.2.1, h.2.2⟩

omit he hO hK hd in
/-- **A byte the publication writes**: none of the head's runtime's, no GOT slot's. -/
theorem pubSet_off (hI : HeadInv K (kctx O c w0) σc c.sc.lines d0) {q : BitVec 64}
    (hq : PubSet K (kctx O c w0) d0 q) : ¬ σc.own q ∧ GotApart q 1 := by
  have hf := hI.fr
  have hst : K.Stk (kctx O c w0) q → ¬ σc.own q ∧ GotApart q 1 := fun h ↦
    ⟨hI.stkOwn q h, fun l hl i hi hin ↦ by
      obtain ⟨j, hj, he⟩ := eq_add_of_inRange hin
      obtain rfl : j = 0 := by omega
      rw [BitVec.add_zero] at he
      exact hI.stkGot l hl i hi (he ▸ h)⟩
  rcases hq with h | h | h | h
  · have hs : (kctx O c w0).X.Shared c.sc.lines d0.dmem q :=
      DispPool.shared_of_fixed (.inr (.inl (h ▸ ProverX64V3Clmul.DispKit.inRange_self _)))
    exact ⟨(hI.own q hs).1, hI.got hs⟩
  · exact hst (hf.frame_stk h)
  · have hs : (kctx O c w0).X.Shared c.sc.lines d0.dmem q := DispPool.shared_of_fixed (.inl h)
    exact ⟨(hI.own q hs).1, hI.got hs⟩
  · exact hst (hf.out_stack h).1

omit [Kraken.Labels] he hO hK hd in
/-- **A callee's stack from region `0`'s `8` ends below the frame's offset `16`.** -/
theorem callee_lt {c' : DispCtx} (hf : FrameOk K c') {m : MachineData} (hr : rspOf m = c'.base + 8#64) {S : Nat}
    (hS : S + 8 ≤ c'.S) {q : BitVec 64} (hq : scratchRet m S q) : q.toNat < c'.base.toNat + 16 := by
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hbase : (c'.base + 8#64).toNat = c'.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have e1 : (c'.base + 8#64 - BitVec.ofNat 64 S).toNat = c'.base.toNat + 8 - S := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold scratchRet at hq
  rw [hr, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hq
  omega

end

/-! ## `TABLES` built -/

section
variable [Kraken.Labels]

/-- `TablesBuilt` reads `TABLES`' 56 bytes. -/
theorem tablesBuilt_iff {d d' : DataMem} (h : ∀ p, InRange gtA 56 p → d'.get? p = d.get? p) :
    TablesBuilt d' ↔ TablesBuilt d := by
  unfold TablesBuilt
  rw [ProverAsm.Runtime.wordOf_congr (d := d') (d' := d) fun i hi ↦ h _ (by
    rw [add_add_ofNat]; exact inRange_add _ (by omega))]

end

end

end ProverAsm.Layout.TableFill

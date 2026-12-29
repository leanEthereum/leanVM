module

public import ProverX64V3Clmul.Pool.FinishCall.CntInline
public import ProverX64V3Clmul.Pool.FinishCall.FirstPass

/-!
# What the count pass of `finish` needs at `L567` besides `FinPre` and `FixPre` (x86-64)

`FinG.CntPre`: INPUT facts about the memory `F.d` at `finish`'s first block, all in one structure. They are not a proved real entry: each field's
docstring says where it is expected from. None of them is about `L608`: `CntPre.at` carries them over the first pass, by what that pass is proved to
leave (`FixOut`, `PassEnd`).

`FinG.CntIn`: the same facts where the count pass starts, with the words of `FinStack` and `FinRows` that its code reads; `CntIn.site` gives what the
walks of its head take (`Cnt.CntSite`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier

namespace FinG

@[expose] public section

variable [Kraken.Labels] (F : FinG)

omit [Kraken.Labels] in
/-- What the count pass writes: each pc's counts, the run's and the segments'. -/
def CntW (q : BitVec 64) : Prop := ∃ j < F.P, slotReg F.tot F.seg F.L j q

/-- **What the count pass needs at `L567`** besides `FinPre` and `FixPre`; `rs` is the address of the run's state, whose counts' `Vec` it reads. INPUT
facts, not a proved real entry; NO THEOREM ON THIS BASE STATES ANY OF THEM, but `seg`, which is no fact about the machine. Where each is expected from:
- `wRs`: the frame's word at `120` is `rs`. No supplier on this base; expected from `run`'s code before `L567`, which stores it;
- `rsTot`, `rsP`, `rsNw`: the run's counts' `Vec` there: `P` counts at `tot`. No supplier on this base; expected from the caller of `run`;
- `rsFirm`: these 16 bytes are data memory that no pass writes (`PassW` has the fixups' counts and the count pass's). No supplier on this base; expected
  from the allocator's separation of blocks;
- `seg`: `F.seg` and `F.A.op` name the same word, the one at `32` of an output, which `FinRows.op` states. Both are free in `FinG`: this field only
  makes the two names agree;
- `apart`, `totNw`, `cntNw`: the counts of all pcs are apart from each other and from `WORKER_ID`, and do not wrap around. No supplier on this base;
  expected from the allocator, for the `Vec` of the run's counts and those of the outputs;
- `cnt`: a count is data memory at `L567` and none of the runtime's, a scratch's, the stack's, `IN_TASK`'s, the pool's or its threads'. The same;
- `cntPool`: with two threads or more, none is a static that a dispatch reads, a `WORKER_ID` or a started worker's record either. The same;
- `vt`, `vtNw`, `vtOff`: the count pass's vtable's `call` slot holds the trampoline, and is off all of these and off what the passes write. No supplier
  on this base; expected from the link. -/
structure CntPre (rs : BitVec 64) : Prop where
  wRs : WordAt F.d (F.R + BitVec.ofNat 64 120) 8 rs.toNat
  rsTot : WordAt F.d (rs + 32#64) 8 F.tot.toNat
  rsP : WordAt F.d (rs + 40#64) 8 F.P
  rsNw : NoWrap (rs + 32#64) 16
  rsFirm : ∀ q, InRange (rs + 32#64) 16 q → F.Still q ∧ ¬ F.PassW q
  seg : ∀ j < F.L, F.seg j = F.A.op j
  apart : CountsApart F.tot F.seg F.L F.P F.cell
  totNw : F.tot.toNat + 4 * F.P < 2 ^ 64
  cntNw : ∀ j < F.P, ∀ q < F.L + 1, (countAddr F.tot F.seg j q).toNat + 4 ≤ 2 ^ 64
  cnt : ∀ q, F.CntW q → F.Still q
  cntPool : 2 ≤ F.T → ∀ q, F.CntW q → ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q
  vt : WordAt F.d (addrOf Cnt.cntVt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! finishCountsTrampoline).toBitVec.toNat
  vtNw : NoWrap (addrOf Cnt.cntVt) (vtableCall + 8)
  vtOff : ∀ q, InRange (addrOf Cnt.cntVt + BitVec.ofNat 64 vtableCall) 8 q → F.Still q ∧ ¬ F.PassW q ∧ ¬ scratchRet F.m0 F.S0 q

/-- **What the count pass's code reads and writes, where the pass starts** (`F.d` is the memory there). Supplier: `CntPre.at`. -/
structure CntIn (rs : BitVec 64) : Prop where
  sa : F.Sa ≤ F.S
  wL : WordAt F.d (F.R + 16#64) 8 F.L
  wBase : WordAt F.d (F.R + 24#64) 8 F.base.toNat
  wEnd : WordAt F.d (F.R + 104#64) 8 (outA F.base F.L).toNat
  wIt : WordAt F.d (F.R + 64#64) 8 F.it.toNat
  wRs : WordAt F.d (F.R + 120#64) 8 rs.toNat
  rsTot : WordAt F.d (rs + 32#64) 8 F.tot.toNat
  rsP : WordAt F.d (rs + 40#64) 8 F.P
  rsNw : NoWrap (rs + 32#64) 16
  rsStill : ∀ q, InRange (rs + 32#64) 16 q → F.Still q
  out : ∀ q, InRange F.base (584 * F.L) q → F.Still q
  outNw : F.base.toNat + 584 * F.L < 2 ^ 64
  segW : ∀ j < F.L, WordAt F.d (outA F.base j + 32#64) 8 (F.seg j).toNat
  apart : CountsApart F.tot F.seg F.L F.P F.cell
  totNw : F.tot.toNat + 4 * F.P < 2 ^ 64
  cntNw : ∀ j < F.P, ∀ q < F.L + 1, (countAddr F.tot F.seg j q).toNat + 4 ≤ 2 ^ 64
  cnt : ∀ q, F.CntW q → F.Still q ∧ ¬ (Statics q ∨ InRange F.cell 8 q) ∧ (2 ≤ F.T → ¬ ThreadRo q)
  cntPool : 2 ≤ F.T → ∀ q, F.CntW q → ¬ PoolBytes F.σ F.T F.p F.wp F.cell F.tbs F.d q
  vt : WordAt F.d (addrOf Cnt.cntVt + BitVec.ofNat 64 vtableCall) 8 (Kraken.label! finishCountsTrampoline).toBitVec.toNat
  vtNw : NoWrap (addrOf Cnt.cntVt) (vtableCall + 8)
  vtOff : ∀ q, InRange (addrOf Cnt.cntVt + BitVec.ofNat 64 vtableCall) 8 q → F.Still q ∧ ¬ F.CntW q ∧ ¬ scratchRet F.m0 F.S0 q

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {rs : BitVec 64} {σ1 : RtState} {l1 : Nat → BitVec 64 × Nat} {m1 : DataMem}

/-- **A `Still` byte that no fixup writes is as at `L567`** after the first pass. -/
theorem FixOut.still (h1 : F.FixOut rt σ1 l1 m1) {q : BitVec 64} (hq : F.Still q) (hw : ¬ F.FixWrites q) : m1.get? q = F.d.get? q :=
  (h1.bytes q (hq.not_fixG id (fun _ ↦ .inl) id)).2 fun k hk hs ↦ hw ⟨k, hk, hs⟩

/-- **A pass's context at `L608`**, after the first pass. -/
theorem FixOut.ctx (h : F.FinPre rt) (h1 : F.FixOut rt σ1 l1 m1) : (F.move σ1 l1 m1).PassCtx rt := by
  refine h.ctx.move h1.reach h1.rt h1.tls fun q hq ↦ ?_
  rcases hq with hq | hq | ⟨hT, hq⟩
  · exact h1.still (h.ctx.stat (.inl hq)) fun hw ↦ (h.stat (.inl hq)).2 (.inl hw)
  · exact h1.still (h.ctx.stat (.inr hq)) fun hw ↦ (h.stat (.inr hq)).2 (.inl hw)
  · exact h1.still (h.ctx.ro hT hq) fun hw ↦ h.pool.roPass hT q hq (.inl hw)

/-- **The count pass's inputs at `L608`**, from `L567`'s and what the first pass leaves. -/
theorem CntPre.at (hc : F.CntPre rs) (h : F.FinPre rt) (h1 : F.FixOut rt σ1 l1 m1)
    (hIt : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) : (F.move σ1 l1 m1).CntIn rs := by
  have hw : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, F.Still (a + BitVec.ofNat 64 i) ∧ ¬ F.PassW (a + BitVec.ofNat 64 i)) → WordAt F.d a n v →
      WordAt m1 a n v := fun hq hw ↦ hw.of_agree fun i hi ↦ h1.still (hq i hi).1 fun h' ↦ (hq i hi).2 (.inl h')
  have mv : ∀ {q}, F.Still q → (F.move σ1 l1 m1).Still q := fun hq ↦ hq.move h1.reach
  have e40 : rs + 32#64 + BitVec.ofNat 64 8 = rs + 40#64 := by rw [BitVec.add_assoc]; rfl
  exact
  { sa := h.stack.sa
    wL := h1.frame.word (o := 16) (by decide) h.stack.wL
    wBase := h1.frame.word (o := 24) (by decide) h.stack.wBase
    wEnd := h1.frame.word (o := 104) (by decide) h.stack.wEnd
    wIt := h1.frame.word (o := 64) (by decide) hIt
    wRs := h1.frame.word (o := 120) (by decide) hc.wRs
    rsTot := hw (fun i hi ↦ hc.rsFirm _ (inRange_add (by decide) (by omega))) hc.rsTot
    rsP := hw (fun i hi ↦ hc.rsFirm _ (by
      rw [← e40, ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact inRange_add (by decide) (by omega))) hc.rsP
    rsNw := hc.rsNw
    rsStill := fun q hq ↦ mv (hc.rsFirm q hq).1
    out := fun q hq ↦ mv (h.out hq).1.toStill
    outNw := h.steps.outNw
    segW := fun j hj ↦ hw (fun i hi ↦ ⟨(h.out (h.out_in hj (show 32 + i < 584 by omega))).1.toStill, (h.out (h.out_in hj (show 32 + i < 584 by omega))).2⟩)
      (by
        show WordAt F.d (outA F.base j + 32#64) 8 (F.seg j).toNat
        rw [hc.seg j hj]
        exact h.rows.op j hj)
    apart := hc.apart
    totNw := hc.totNw
    cntNw := hc.cntNw
    cnt := fun q hq ↦ ⟨mv (hc.cnt q hq), fun hs ↦ (h.stat hs).2 (.inr hq), fun hT hr ↦ h.pool.roPass hT q hr (.inr hq)⟩
    cntPool := fun hT q hq hp ↦ hc.cntPool hT q hq (poolBytes_since (sc := F.sc) hT (h.ctx.ex hT).choose_spec (h1.reach.pool hT).1
      (fun b hb hn _ ↦ h1.reach.keep b hb hn) hp)
    vt := hw (fun i hi ↦ ⟨(hc.vtOff _ (inRange_ofLt hi)).1, (hc.vtOff _ (inRange_ofLt hi)).2.1⟩) hc.vt
    vtNw := hc.vtNw
    vtOff := fun q hq ↦ ⟨mv (hc.vtOff q hq).1, fun hw ↦ (hc.vtOff q hq).2.1 (.inr hw), (hc.vtOff q hq).2.2⟩ }

omit [Kraken.Labels] in
theorem outW_eq (base : BitVec 64) (j : Nat) : Cnt.outW base j = outA base j + 32#64 := by
  rw [Cnt.outW, outA, BitVec.add_assoc, BitVec.ofNat_add]

/-- **What the walks of the count pass take.** -/
theorem CntIn.site (hc : F.CntIn rs) (h : F.PassCtx rt) :
    Cnt.CntSite rt F.S F.Sa F.R F.it F.cell F.base rs F.tot F.seg F.L F.P F.T F.σ F.tbs F.off F.lines F.d := by
  have hF := h.stack.frame
  have far : ∀ q, Cnt.CntFar F.base rs F.tot F.seg F.L F.P q → F.Still q := by
    rintro q (hq | hq | hq)
    · exact hc.out q hq
    · exact hc.rsStill q hq
    · exact (hc.cnt q hq).1
  exact
  { frame := hF
    sa := hc.sa
    lowOk := fun q hq ↦ ⟨(h.stk_off hq).1, (h.stk_off hq).2.1⟩
    got := fun l hl i hi hq ↦ (h.stk_off hq).2.2.1 l hl i hi (BarFix.self _)
    rt := h.rtAt
    topo := h.topo
    topoNw := h.topoNw
    tlt := h.tlt
    itm := fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      rw [BitVec.add_zero]
      exact h.itM
    itNw := by unfold NoWrap; have := F.it.isLt; omega
    itStatics := fun hs ↦ (h.stat (.inl hs)).it (BarFix.self _)
    itOwn := h.itOff.1
    itGot := h.itOff.2.1
    statLow := fun q hq ↦ (h.stat (.inl hq)).stk
    itLow := h.itStk
    wL := hc.wL
    wBase := hc.wBase
    wEnd := hc.wEnd
    wIt := hc.wIt
    wRs := hc.wRs
    rsTot := hc.rsTot
    rsP := hc.rsP
    rsNw := hc.rsNw
    outs := fun i hi ↦ (hc.out _ (inRange_add (by have := hc.outNw; omega) hi)).m
    outNw := Nat.le_of_lt hc.outNw
    o64 := by have := hc.outNw; omega
    segW := fun j hj ↦ by rw [outW_eq]; exact hc.segW j hj
    cnt := hc.apart
    cntM := fun j hj q hq i hi ↦ (hc.cnt _ ⟨j, hj, q, Nat.zero_le _, by omega, hq, inRange_add (n := 4) (by decide) hi⟩).1.m
    cntNw := hc.cntNw
    totNw := hc.totNw
    far := fun q hq ↦ ⟨(far q hq).stk, (far q hq).it⟩
    frameCnt := fun q hq j hj hs ↦ (hc.cnt q ⟨j, hj, hs⟩).1.stk hq
    rtOff := by
      rintro q (hq | hq | hq)
      · exact (h.stk_off hq).2
      · exact (BarFix.one hq) ▸ h.itOff
      · exact (far q hq).off
    statOff := fun q hq ↦ (h.stat (.inl hq)).off }

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall

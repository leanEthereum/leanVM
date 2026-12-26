module

public import ProverX64V3Clmul.Mle.EvalPar.TaskRun

/-!
# `mle_eval_par`'s job from the frame (x86-64)

At the dispatch (`AtGo`) the layout `mleY` meets the job's conditions (`MleOk`) and invariant
(`MleInv`); its bytes (`MleJ`) are the slots, `high`, `low`, the table, the frame's words, the byte
`low_vars`, the row evaluation's constant, `WORKER_ID`'s `tls_index` and the dispatcher's `WORKER_ID`,
none of them the callees' stack, all off the runtime's state (`OffRt`).

`EntJ` is what the job reads of the entry beyond `Ent`: the constant `.LCPI756_0`, the job's vtable,
`WORKER_ID`'s `tls_index` (offset `0`), all areas apart from the result; the dispatcher's
`WORKER_ID` at its block plus `WORKER_ID`'s `@DTPOFF`, off the runtime's state.
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Runtime
open ProverAsm.Runtime hiding Disp
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt Area Born Gf)
open ProverX64V3Clmul.Mle.EqTabSer (toNat_add eq_add_of_inRange)

@[expose] public section

/-- **The dispatch's layout**: the environment at `F + 176`, the slots' view at `F + 120`, the
closures at `F + 192`, the captures at `F + 208`, `high`'s and `low`'s `Vec`s at `F + 96` and
`F + 152`, `low_vars` at `F + 64` (`F = fb m0 + 8`). -/
def mleY [Kraken.Labels] (m0 : MachineData) (pt : List E) (tl : Nat) (p hi sl : BitVec 64) (T : Nat) :
    MleLayout where
  data := fb m0 + BitVec.ofNat 64 184
  s := fb m0 + BitVec.ofNat 64 128
  cl := fb m0 + BitVec.ofNat 64 200
  mc := fb m0 + BitVec.ofNat 64 216
  highV := fb m0 + BitVec.ofNat 64 104
  lowV := fb m0 + BitVec.ofNat 64 160
  lvp := fb m0 + BitVec.ofNat 64 72
  slots := sl
  hp := hi
  wp := p
  tp := reg m0 .rsi
  T := T
  H := hOf pt
  W8 := w8Of pt
  tl := tl
  lv := lvOf pt

/-- **What the job reads of the entry** beyond `Ent`. -/
structure EntJ [Kraken.Labels] (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (m0 : MachineData) : Prop where
  c16 : WordAt m0.dmem (addrOf mleConst) 16 mleConstWord
  cAl : (addrOf mleConst).toNat % 16 = 0
  /-- `.LCPI756_0` is one object with other tables in the linked prover: only `AreaRo`, and no worker's `SCRATCH`
  cell holds a byte of it. -/
  cA : FillTab.AreaRo S σ X lines m0 (addrOf mleConst) 16
  cCell : ∀ j < 16, ∀ i < X.T,
    ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes (addrOf mleConst + BitVec.ofNat 64 j)
  outC : ∀ i < 16, ¬ InRange (reg m0 .rdi) 24 (addrOf mleConst + BitVec.ofNat 64 i)
  /-- The vtable's `call` slot and the `tls_index` may be one object with others too: only `AreaRo`. -/
  vtA : FillTab.AreaRo S σ X lines m0 (addrOf mleEvalVtableLabel + BitVec.ofNat 64 vtableCall) 8
  vt : VtableSlotAt m0.dmem (addrOf mleEvalVtableLabel) vtableCall (Kraken.label! mleTrampoline)
  outVt : ∀ i < 8,
    ¬ InRange (reg m0 .rdi) 24 (addrOf mleEvalVtableLabel + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  wtA : FillTab.AreaRo S σ X lines m0 (addrOf mleTlsIndex) 16
  wtCell : ∀ j < 16, ∀ i < X.T,
    ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes (addrOf mleTlsIndex + BitVec.ofNat 64 j)
  wtOff : WordAt m0.dmem (addrOf mleTlsIndex + 8#64) 8 0
  outWt : ∀ i < 16, ¬ InRange (reg m0 .rdi) 24 (addrOf mleTlsIndex + BitVec.ofNat 64 i)
  cellE : X.tb + addrOf mleWorkerDtpoff = X.cell
  /-- `WORKER_ID`'s word does not wrap around (`PoolReady`). -/
  cellNW : X.cell.toNat + 8 ≤ 2 ^ 64
  cellOff : ∀ j < 8, GotApart (X.cell + BitVec.ofNat 64 j) 1 ∧ ∀ i < X.T,
    ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes (X.cell + BitVec.ofNat 64 j) ∧
    ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 (X.cell + BitVec.ofNat 64 j)

end

public section

variable [Host] {k i : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {m0 : MachineData} {σc : RtState}
  {linesc : Nat → BitVec 64 × Nat} {pt : List E} {table : List K} {p hi sl : BitVec 64}
  {dz : DataMem} {st : MachineState}

/-- The frame's offset `o`, as a number. -/
theorem fb_off (hb0 : Base rt S Sc σ X lines m0) {o : Nat} (ho : o < 312) :
    (fb m0 + BitVec.ofNat 64 o).toNat = (fb m0).toNat + o :=
  toNat_add (by have := hb0.fb_noWrap; unfold NoWrap at this; omega)

/-- The layout's words, at their frame offsets. -/
theorem mleY_words (m0 : MachineData) (pt : List E) (tl : Nat) (p hi sl : BitVec 64) (T : Nat) :
    (mleY m0 pt tl p hi sl T).words =
      [(fb m0 + BitVec.ofNat 64 184, (fb m0 + BitVec.ofNat 64 128).toNat),
        (fb m0 + BitVec.ofNat 64 192, (fb m0 + BitVec.ofNat 64 200).toNat),
        (fb m0 + BitVec.ofNat 64 128, sl.toNat), (fb m0 + BitVec.ofNat 64 136, 1),
        (fb m0 + BitVec.ofNat 64 144, T),
        (fb m0 + BitVec.ofNat 64 200, (fb m0 + BitVec.ofNat 64 216).toNat),
        (fb m0 + BitVec.ofNat 64 216, (fb m0 + BitVec.ofNat 64 104).toNat),
        (fb m0 + BitVec.ofNat 64 224, (fb m0 + BitVec.ofNat 64 160).toNat),
        (fb m0 + BitVec.ofNat 64 232, (reg m0 .rsi).toNat), (fb m0 + BitVec.ofNat 64 240, tl),
        (fb m0 + BitVec.ofNat 64 248, (fb m0 + BitVec.ofNat 64 72).toNat),
        (fb m0 + BitVec.ofNat 64 112, hi.toNat), (fb m0 + BitVec.ofNat 64 120, hOf pt),
        (fb m0 + BitVec.ofNat 64 168, p.toNat), (fb m0 + BitVec.ofNat 64 176, w8Of pt)] := by
  have e : ∀ o j : Nat, fb m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j = fb m0 + BitVec.ofNat 64 (o + j) :=
    fun o j ↦ FillDbl.addr_ofNat_add _ _ _
  simp only [MleLayout.words, mleY, e]

/-- A word of the layout is in the frame, from its offset `72` to `256`. -/
theorem mleY_word_frame {tl : Nat} {T : Nat} {w : BitVec 64 × Nat}
    (hw : w ∈ (mleY m0 pt tl p hi sl T).words) :
    ∃ o, 72 ≤ o ∧ o + 8 ≤ 256 ∧ w.1 = fb m0 + BitVec.ofNat 64 o := by
  rw [mleY_words] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, by decide, by decide, rfl⟩

/-- Each word of the layout is a word of `goWords`. -/
theorem mleY_word_go {tl : Nat} {w : BitVec 64 × Nat}
    (hw : w ∈ (mleY m0 pt tl p hi sl X.T).words) : w ∈ goWords m0 pt p hi sl X.T tl := by
  rw [mleY_words] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [goWords, tlsWords]

/-- An area's byte is none of the run's `Gf` bytes. -/
theorem Area.not_gf {a : BitVec 64} {n : Nat} (ha : Area S σ X lines m0 a n) {j : Nat} (hj : j < n) :
    ¬ Gf σ X lines m0 (a + BitVec.ofNat 64 j) := fun hg ↦ by
  obtain ⟨h1, h2, h3⟩ := Area.off ha hj
  rcases hg with hl | hb
  · exact h3 (.inl (.inr (.inr hl)))
  · exact hb.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

/-- A read-only area's byte is none of the run's `Gf` bytes. -/
theorem AreaRo.not_gf {a : BitVec 64} {n : Nat} (ha : FillTab.AreaRo S σ X lines m0 a n) {j : Nat} (hj : j < n) :
    ¬ Gf σ X lines m0 (a + BitVec.ofNat 64 j) := fun hg ↦ by
  obtain ⟨h1, h2, h3⟩ := FillTab.AreaRo.off ha hj
  rcases hg with hl | hb
  · exact h3 (.inr (.inr hl))
  · exact hb.elim h2 (KeccakGkr.not_isNone_of_isSome h1)

/-- A block of the run holds none of a read-only area's bytes. -/
theorem Blk.not_areaRo {a b : BitVec 64} {n n' : Nat} (hb : Blk σ X lines m0 σc linesc a n)
    (ha : FillTab.AreaRo S σ X lines m0 b n') {q : BitVec 64} (hq : InRange a n q) (hq' : InRange b n' q) :
    False := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  obtain ⟨j', hj', he⟩ := eq_add_of_inRange hq'
  exact AreaRo.not_gf ha hj' (he ▸ hb.gf j hj)

/-- A block of the run holds none of an area's bytes. -/
theorem Blk.not_area {a b : BitVec 64} {n n' : Nat} (hb : Blk σ X lines m0 σc linesc a n)
    (ha : Area S σ X lines m0 b n') {q : BitVec 64} (hq : InRange a n q) (hq' : InRange b n' q) : False := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  obtain ⟨j', hj', he⟩ := eq_add_of_inRange hq'
  exact Area.not_gf ha hj' (he ▸ hb.gf j hj)

/-- **The layout's conditions.** -/
theorem AtGo.mleOk (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    (he : Ent rt S Sc σ X lines m0 table pt) :
    MleOk (mleY m0 pt table.length p hi sl X.T) := by
  have hla := h.mid.frame.2.2.1
  have hn3 := he.n3
  have hlv3 : 3 ≤ lvOf pt := by unfold lvOf; omega
  refine ⟨(hla.2.2 _ h.slots.live).2.1, fun q hs hr ↦ ?_, ?_, ?_, (hla.2.2 _ h.high.live).2.1,
    (hla.2.2 _ h.low.live).2.1, he.tbA.2.1⟩
  · rcases hr with hr | hr | hr
    · exact h.slHigh q hr hs
    · exact h.slLow q hr hs
    · exact h.slots.not_area he.tbA hs hr
  · show table.length / 2 ^ lvOf pt ≤ 2 ^ (pt.length - lvOf pt)
    refine Nat.div_le_of_le_mul ?_
    rw [← Nat.pow_add, Nat.add_sub_cancel' (lvOf_le pt)]
    exact he.len_le
  · show 2 ^ lvOf pt = 8 * (2 ^ lvOf pt / 8)
    have : 2 ^ lvOf pt = 8 * 2 ^ (lvOf pt - 3) := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mul_div_cancel_left _ (by decide)]

/-- The slots' bytes are none of the frame's. -/
theorem AtGo.slots_not_stack (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    (hb0 : Base rt S Sc σ X lines m0) {q : BitVec 64} (hq : InRange sl (128 * X.T) q) :
    ¬ scratchRet m0 S q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  exact hb0.gf_not_stack (h.slots.gf j hj)

/-- **The job's invariant**, in the run's memory `dz`. -/
theorem AtGo.mleInv (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    (he : Ent rt S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0) (hb0 : Base rt S Sc σ X lines m0) :
    MleInv (mleY m0 pt table.length p hi sl X.T) dz := by
  have hok := h.mleOk he
  have hmid := h.mid
  have hla := hmid.frame.2.2.1
  have hFnw := hb0.fb_noWrap
  unfold NoWrap at hFnw
  have hfr : ∀ o, o < 312 → ¬ InRange sl (128 * X.T) (fb m0 + BitVec.ofNat 64 o) := fun o ho hin ↦
    h.slots_not_stack hb0 hin (hb0.fb_scratch (FillTab.inRange_add_of_lt ho))
  have harea : ∀ {a : BitVec 64} {n : Nat}, FillTab.AreaRo S σ X lines m0 a n → ∀ j < n,
      ¬ InRange sl (128 * X.T) (a + BitVec.ofNat 64 j) := fun ha j hj hin ↦
    h.slots.not_areaRo ha hin (FillTab.inRange_add_of_lt hj)
  have hlv : WordAt dz (fb m0 + BitVec.ofNat 64 72) 8 (lvOf pt) :=
    h.words (fb m0 + BitVec.ofNat 64 72, lvOf pt) (by simp [goWords, tlsWords])
  refine ⟨fun w hw ↦ h.words w (mleY_word_go hw), byte0 hlv (by show lvOf pt < 256; unfold lvOf; omega), hok,
    (hla.2.2 _ h.slots.live).1, (hla.2.2 _ h.high.live).1, (hla.2.2 _ h.low.live).1,
    hmid.area_mapped he.tbA, hmid.areaRo_mapped hj.cA,
    hmid.areaRo_word hj.cA hj.outC hj.c16, hj.cAl, fun w hw ↦ ?_, hfr 72 (by decide),
    harea hj.cA,
    hmid.areaRo_mapped hj.wtA, hj.wtA.2.1, ?_, harea hj.wtA, ?_⟩
  · obtain ⟨o, -, ho, he'⟩ := mleY_word_frame hw
    rw [he']
    refine ⟨by rw [fb_off hb0 (by omega)]; omega, fun j hj' ↦ ?_⟩
    rw [FillDbl.addr_ofNat_add]
    exact hfr _ (by omega)
  · refine hj.wtOff.of_agree fun t ht ↦ ?_
    rw [show addrOf mleTlsIndex + 8#64 = addrOf mleTlsIndex + BitVec.ofNat 64 8 from rfl,
      FillDbl.addr_ofNat_add]
    exact hmid.areaRo_keep hj.wtA hj.outWt _ (by omega)
  · simp only [mleY]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [fb_off hb0 (by omega)]; omega)

/-- **The job's bytes are off the runtime's state**, and so is the callees' stack. -/
theorem AtGo.offRt (h : AtGo i k rt S σ X lines m0 σc linesc pt table.length p hi sl dz st)
    (he : Ent rt S Sc σ X lines m0 table pt) (hj : EntJ S σ X lines m0) (hb0 : Base rt S Sc σ X lines m0)
    {q : BitVec 64} (hq : MleJ (mleY m0 pt table.length p hi sl X.T) X.cell q ∨ scratchRet m0 S q) :
    OffRt σc X.T X.tbs X.off linesc q := by
  have hmid := h.mid
  have hla := hmid.frame.2.2.1
  have hgs := hmid.frame.2.2.2.2.2.1
  have hstack : ∀ q, scratchRet m0 S q → OffRt σc X.T X.tbs X.off linesc q := fun q hq ↦ by
    obtain ⟨-, h2, h3, h4⟩ := hmid.stack hb0 hq
    exact ⟨h2, h4, FillTab.not_inScratch h3⟩
  have hblk : ∀ {a : BitVec 64} {n : Nat}, Blk σ X lines m0 σc linesc a n →
      ∀ q, InRange a n q → OffRt σc X.T X.tbs X.off linesc q := fun hb q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact ⟨hla.1 _ hb.live j hj, FillTab.gotApart_byte (hgs.2.1 _ hb.live) (hla.2.2 _ hb.live).2.1 hj,
      FillTab.not_inScratch (hmid.gf_not_shared hb0 (hb.gf j hj) fun ⟨i', hi', hin⟩ ↦
        hb.offLines i' hi' j hj hin)⟩
  have harea : ∀ {a : BitVec 64} {n : Nat}, Area S σ X lines m0 a n →
      ∀ q, InRange a n q → OffRt σc X.T X.tbs X.off linesc q := fun ha q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    obtain ⟨h1, h2, h3⟩ := Area.off ha hj
    exact ⟨hmid.not_own h1 h2 h3, FillTab.gotApart_byte ha.2.2.2.1 ha.2.1 hj,
      FillTab.not_inScratch (hmid.not_shared h1 h2 h3)⟩
  -- A read-only area off the workers' `SCRATCH` cells.
  have hareaRo : ∀ {a : BitVec 64} {n : Nat}, FillTab.AreaRo S σ X lines m0 a n →
      (∀ j < n, ∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes (a + BitVec.ofNat 64 j)) →
      ∀ q, InRange a n q → OffRt σc X.T X.tbs X.off linesc q := fun ha hc q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    obtain ⟨h1, h2, h3⟩ := FillTab.AreaRo.off ha hj
    exact ⟨hmid.not_ownW h1 h2 h3, FillTab.gotApart_byte ha.2.2.2.1 ha.2.1 hj,
      fun i hi hin ↦ hin.elim (hc j hj i hi) fun hl ↦ hmid.not_W h1 h2 h3 (.inr (.inr ⟨i, hi, hl⟩))⟩
  have hframe : ∀ {o : Nat}, o + 8 ≤ 312 → ∀ q, InRange (fb m0 + BitVec.ofNat 64 o) 8 q →
      scratchRet m0 S q := fun {o} ho q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    rw [FillDbl.addr_ofNat_add]
    exact hb0.fb_scratch (FillTab.inRange_add_of_lt (by omega))
  unfold MleJ at hq
  rcases hq with (hq | hq | ⟨w, hw, hq⟩ | hq | hq | hq | hq) | hq
  · exact hblk h.slots q hq
  · rcases hq with hq | hq | hq
    · exact hblk h.high q hq
    · exact hblk h.low q hq
    · exact harea he.tbA q hq
  · obtain ⟨o, -, ho, he'⟩ := mleY_word_frame hw
    rw [he'] at hq
    exact hstack q (hframe (by omega) q hq)
  · exact hstack q (hframe (o := 72) (by decide) q (by
      unfold InRange at hq ⊢; simp only [mleY] at hq; omega))
  · exact hareaRo hj.cA hj.cCell q hq
  · exact hareaRo hj.wtA hj.wtCell q hq
  · -- The dispatcher's `WORKER_ID`: shared, off the scratches.
    obtain ⟨j, hj', rfl⟩ := eq_add_of_inRange hq
    have hs : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d (X.cell + BitVec.ofNat 64 j) :=
      .inr (.inl (.inr (.inr (Runtime.inRange_add (by decide) hj'))))
    obtain ⟨hgot, hoff⟩ := hj.cellOff j hj'
    refine ⟨(hmid.disp.own _ hs).1, hgot, fun i hi hin ↦ hin.elim (hoff i hi).1 fun hl ↦ ?_⟩
    rcases hmid.newLines i hi _ hl with hl' | hb
    · obtain ⟨i', hi', h'⟩ := hl'
      exact (hoff i' hi').2 h'
    · exact hb.elim (hb0.disp.own _ hs).1 (KeccakGkr.not_isNone_of_isSome (hb0.disp.mapped _ hs))
  · exact hstack q hq

end

end ProverX64V3Clmul.Mle.EvalPar

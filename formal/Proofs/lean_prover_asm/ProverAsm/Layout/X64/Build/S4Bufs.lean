module

public import ProverAsm.Layout.X64.Build.RunD
public import ProverAsm.Layout.X64.Build.S4Fills
public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Layout.X64.Build.S2Post

/-!
# The tables' loop (S4): the buffers across it

`Bufs4`: the model's buffers and windows in memory, as S2's `S2Bufs` states them, along S4 (the blocks handed out
along the fragment, the blocks it may give back `tk`). They stay so across a step that keeps the blocks handed out
and the bytes of each (`Bufs4.keep`), so across S4's walks, which write only the frame and `IN_TASK` (`lim4`):
`fresh_lim4`, `Bufs4.walk`; and across table `t`'s fill, its nonempty windows (`winAddr`) holding their columns,
the other bytes of the blocks handed out kept, from the model's buffers to `fillTable`'s (`Bufs4.fill`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Buf Win Bufs)
open LeanVM.Parameters (K)
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

section
variable [Kraken.Labels]

/-- **S4's buffers** at `σ` in `d`: the model's buffers `b` and windows `wins` at the addresses `ba`, each nonempty
buffer a block handed out along the fragment (`FreshB`, the blocks given back `tk`), each window within its buffer,
the windows' block (ghost 173) and the buffers pairwise apart, the windows (`WinsAt`) and the written slots
(`BufsAt`). -/
def Bufs4 (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (m0 : MachineData) (b : Bufs)
    (wins : Array Win) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  ∃ ba : BufAddrs, (∀ x ∈ ba.blocks b, 0 < x.2 → FreshB σs T sc tk σ m0 x d) ∧
    (∀ c (h : c < wins.size), wins[c].off + wins[c].len ≤ b.len wins[c].buf) ∧
    ((g 173, 16 * nCols) :: ba.blocks b).Pairwise BlockApart ∧ WinsAt d.dmem (g 173) ba wins ∧ BufsAt d.dmem ba b

omit [Kraken.Labels] in
/-- **Table `t`'s fill keeps the buffers' lengths** and the numbers of output and input words. -/
theorem fillTable_sizes (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    (∀ buf, (ProverAsm.Model.Witness.Columns.fillTable wins fill t b).len buf = b.len buf) ∧
      (ProverAsm.Model.Witness.Columns.fillTable wins fill t b).words.size = b.words.size ∧
      (ProverAsm.Model.Witness.Columns.fillTable wins fill t b).inputs.size = b.inputs.size :=
  ProverAsm.Model.Witness.Columns.fold_inv (fun _ a ↦ (∀ buf, a.len buf = b.len buf) ∧
      a.words.size = b.words.size ∧ a.inputs.size = b.inputs.size) _ _ b ⟨fun _ ↦ rfl, rfl, rfl⟩
    fun i _ a ha ↦ by
      have hs : (ProverAsm.Model.Witness.Columns.fillColumn wins fill t i a).words.size = a.words.size ∧
          (ProverAsm.Model.Witness.Columns.fillColumn wins fill t i a).inputs.size = a.inputs.size := by
        unfold ProverAsm.Model.Witness.Columns.fillColumn
        exact (ProverAsm.Model.Witness.Columns.Bufs.Stage.writeRun
          (T := fun _ p ↦ (fill t i).getD (p - (ProverAsm.Model.Witness.Columns.tableWin wins t i).off) 0) a
          fun j _ _ ↦ by simp).sizes
      exact ⟨fun buf ↦ (Bufs.len_writeRun _ _ _ _ buf).trans (ha.1 buf), hs.1.trans ha.2.1, hs.2.trans ha.2.2⟩

omit [Kraken.Labels] in
/-- Table `t`'s fill keeps the buffers' blocks. -/
theorem blocks_fillTable (ba : BufAddrs) (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    ba.blocks (ProverAsm.Model.Witness.Columns.fillTable wins fill t b) = ba.blocks b := by
  obtain ⟨hl, hw, hi⟩ := fillTable_sizes b wins fill t
  have hq : (ProverAsm.Model.Witness.Columns.fillTable wins fill t b).q.size = b.q.size := hl .stack
  have hw' : ∀ w, ((ProverAsm.Model.Witness.Columns.fillTable wins fill t b).words.getD w #[]).size =
      (b.words.getD w #[]).size := fun w ↦ hl (.word w)
  have hi' : ∀ v, ((ProverAsm.Model.Witness.Columns.fillTable wins fill t b).inputs.getD v #[]).size =
      (b.inputs.getD v #[]).size := fun v ↦ hl (.input v)
  simp only [BufAddrs.blocks, hq, hw, hi, hw', hi']

omit [Kraken.Labels] in
/-- The fills of tables `0` to `t - 1` keep the buffers' blocks and lengths. -/
theorem blocks_fillsTo (ba : BufAddrs) (b : Bufs) (wins : Array Win) (fill : Nat → Nat → Array K) (t : Nat) :
    ba.blocks (fillsTo b wins fill t) = ba.blocks b ∧ ∀ buf, (fillsTo b wins fill t).len buf = b.len buf := by
  induction t with
  | zero => simp [fillsTo]
  | succ t ih =>
    rw [fillsTo_succ, blocks_fillTable]
    exact ⟨ih.1, fun buf ↦ ((fillTable_sizes _ wins fill t).1 buf).trans (ih.2 buf)⟩

/-- A buffer's place in `BufAddrs.blocks`: the stack first, then the output words, then the input words. -/
def bufIdx (b : Bufs) : Buf → Nat
  | .stack => 0
  | .word w => 1 + w
  | .input v => 1 + b.words.size + v

omit [Kraken.Labels] in
theorem pos_getD {a : Array (Array (Option K))} {w : Nat} (h : 0 < (a.getD w #[]).size) : w < a.size := by
  by_contra hc
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show a.size ≤ w by omega)] at h
  simp at h

omit [Kraken.Labels] in
/-- **A nonempty buffer's block** is `BufAddrs.blocks`' at its place. -/
theorem blocks_get (ba : BufAddrs) {b : Bufs} {buf : Buf} (hv : 0 < b.len buf) :
    (ba.blocks b)[bufIdx b buf]? = some (ba.at buf, 8 * b.len buf) := by
  cases buf with
  | stack => simp [BufAddrs.blocks, bufIdx, BufAddrs.at, Bufs.len]
  | word w =>
    have hw : w < b.words.size := pos_getD hv
    rw [BufAddrs.blocks, List.getElem?_append_left (by simp [bufIdx]; omega), bufIdx, show 1 + w = w + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range hw]
    rfl
  | input v =>
    have hv' : v < b.inputs.size := pos_getD hv
    rw [BufAddrs.blocks, List.getElem?_append_right (by simp [bufIdx]; omega)]
    simp only [List.length_cons, List.length_map, List.length_range, bufIdx]
    rw [show 1 + b.words.size + v - (b.words.size + 1) = v by omega, List.getElem?_map, List.getElem?_range hv']
    rfl

omit [Kraken.Labels] in
/-- **Two nonempty buffers' blocks** share no byte. -/
theorem bufs_apart {ba : BufAddrs} {b : Bufs} (hpw : (ba.blocks b).Pairwise BlockApart) {buf buf' : Buf}
    (hne : buf ≠ buf') (h1 : 0 < b.len buf) (h2 : 0 < b.len buf') {q : BitVec 64}
    (hq1 : InRange (ba.at buf) (8 * b.len buf) q) (hq2 : InRange (ba.at buf') (8 * b.len buf') q) : False := by
  have e1 := blocks_get ba h1
  have e2 := blocks_get ba h2
  have hij : bufIdx b buf ≠ bufIdx b buf' := by
    intro he
    apply hne
    cases buf <;> cases buf' <;> simp only [bufIdx] at he
    all_goals first
      | rfl
      | (congr 1; omega)
      | (have := pos_getD (a := b.words) h1; omega)
      | (have := pos_getD (a := b.words) h2; omega)
  obtain ⟨hl1, g1⟩ := List.getElem?_eq_some_iff.mp e1
  obtain ⟨hl2, g2⟩ := List.getElem?_eq_some_iff.mp e2
  have hp := List.pairwise_iff_getElem.mp hpw
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · have := hp _ _ hl1 hl2 hlt
    rw [g1, g2] at this
    exact this q hq1 hq2
  · have := hp _ _ hl2 hl1 hlt
    rw [g1, g2] at this
    exact this q hq2 hq1

omit [Kraken.Labels] in
theorem lt_size_of_getElem? {α : Type} {a : Array α} {j : Nat} {v : α} (h : a[j]? = some v) : j < a.size := by
  by_contra hc
  rw [Array.getElem?_eq_none (by omega)] at h
  cases h

omit [Kraken.Labels] in
/-- An output or input word's buffer with a slot is one of `blocks`. -/
theorem lt_size_of_getD {a : Array (Array (Option K))} {w j : Nat} {v : Option K}
    (h : (a.getD w #[])[j]? = some v) : w < a.size ∧ j < (a.getD w #[]).size := by
  refine ⟨?_, lt_size_of_getElem? h⟩
  by_contra hc
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (show a.size ≤ w by omega)] at h
  simp at h

omit [Kraken.Labels] in
/-- The windows stay across a change of memory that keeps their block's bytes. -/
theorem winsAt_agree {d d' : DataMem} {wa : BitVec 64} {ba : BufAddrs} {wins : Array Win} (h : WinsAt d wa ba wins)
    (hag : ∀ j < 16 * nCols, d'.get? (wa + BitVec.ofNat 64 j) = d.get? (wa + BitVec.ofNat 64 j)) :
    WinsAt d' wa ba wins := by
  have win : ∀ o i, o + i < 16 * nCols →
      d'.get? (off wa o + BitVec.ofNat 64 i) = d.get? (off wa o + BitVec.ofNat 64 i) := fun o i ho => by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hag _ ho
  refine ⟨h.1, fun c hc => ?_⟩
  have hc' : c < nCols := h.1 ▸ hc
  exact ⟨usizeAt_agree (h.2 c hc).1 fun i hi => win _ _ (by omega),
    fun hn => usizeAt_agree ((h.2 c hc).2 hn) fun i hi => win _ _ (by omega)⟩

omit [Kraken.Labels] in
/-- A written slot is within its buffer. -/
theorem get_lt {b : Bufs} {buf : Buf} {j : Nat} {v : K} (h : b.get buf j = some v) : j < b.len buf := by
  cases buf <;> exact lt_size_of_getElem? (getD_none_eq.mp h)

/-- Window `i` of table `t`'s address, the word at its slice in the windows at `wa`. -/
def winAddr (d : DataMem) (wa : BitVec 64) (t i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf d (off wa (16 * (globalColumnBases.getD t 0 + i))) 8)

omit [Kraken.Labels] in
/-- A nonempty window of table `t` is one of `wins`. -/
theorem tableWin_get {wins : Array Win} {t i : Nat} (hl : (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0) :
    ∃ hc : globalColumnBases.getD t 0 + i < wins.size,
      ProverAsm.Model.Witness.Columns.tableWin wins t i = wins[globalColumnBases.getD t 0 + i] := by
  have e : ProverAsm.Model.Witness.Columns.tableWin wins t i =
      wins.getD (globalColumnBases.getD t 0 + i) Win.empty := rfl
  by_cases hc : globalColumnBases.getD t 0 + i < wins.size
  · exact ⟨hc, by rw [e, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hc, Option.getD_some]⟩
  · rw [e, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at hl
    exact absurd rfl hl

omit [Kraken.Labels] in
/-- **A nonempty window's address** is its buffer's, `8 off` on. -/
theorem winAddr_eq {d : DataMem} {wa : BitVec 64} {ba : BufAddrs} {wins : Array Win} (hwa : WinsAt d wa ba wins)
    {t i : Nat} (hl : (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0) :
    winAddr d wa t i = ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf +
      BitVec.ofNat 64 (8 * (ProverAsm.Model.Witness.Columns.tableWin wins t i).off) := by
  obtain ⟨hc, he⟩ := tableWin_get hl
  rw [he] at hl ⊢
  rw [winAddr, wordOf_usizeAt ((hwa.2 _ hc).2 hl), BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
/-- **S4's buffers stay** across a step from `σ` in `d` to `σ'` in `d'` that keeps the blocks handed out along the
fragment and each of their bytes. -/
theorem Bufs4.keep {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)} {m0 : MachineData}
    {b : Bufs} {wins : Array Win} {g : Nat → BitVec 64} {σ σ' : RtState} {d d' : MachineData}
    (h : Bufs4 σs T sc tk m0 b wins g σ d) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) d)
    (hfr : ∀ x, FreshB σs T sc tk σ m0 x d → FreshB σs T sc tk σ' m0 x d')
    (hsame : ∀ x, FreshB σs T sc tk σ m0 x d → ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i)) :
    Bufs4 σs T sc tk m0 b wins g σ' d' := by
  obtain ⟨ba, hf, hwl, hpw, ⟨hsz, hwa⟩, hq, hw, hi⟩ := h
  have win : ∀ o i, o + i < 16 * nCols →
      d'.dmem.get? (off (g 173) o + BitVec.ofNat 64 i) = d.dmem.get? (off (g 173) o + BitVec.ofNat 64 i) :=
    fun o i ho => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame _ hW _ ho
  have slot : ∀ (base : BitVec 64) (n : Nat), (base, n) ∈ ba.blocks b → ∀ j (v : K), 8 * j + 8 ≤ n →
      KsAt d.dmem (off base (8 * j)) [v] → KsAt d'.dmem (off base (8 * j)) [v] := fun base n hx j v hj hk =>
    ksAt_agree hk fun i hi => by
      simp only [List.length_singleton] at hi
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame (base, n) (hf _ hx (by omega)) _ (by omega)
  refine ⟨ba, fun x hx hp => hfr x (hf x hx hp), hwl, hpw, ⟨hsz, fun c hc => ?_⟩, fun j v h => ?_,
    fun w j v h => ?_, fun v j u h => ?_⟩
  · have hc' : c < nCols := hsz ▸ hc
    exact ⟨usizeAt_agree (hwa c hc).1 fun i hi => win _ _ (by omega),
      fun hn => usizeAt_agree ((hwa c hc).2 hn) fun i hi => win _ _ (by omega)⟩
  · have hj := lt_size_of_getElem? h
    exact slot _ _ (List.mem_append_left _ List.mem_cons_self) j v (by omega) (hq j v h)
  · obtain ⟨hw', hj⟩ := lt_size_of_getD h
    exact slot _ _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, List.mem_range.mpr hw', rfl⟩)))
      j v (by omega) (hw w j v h)
  · obtain ⟨hv, hj⟩ := lt_size_of_getD h
    exact slot _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩))
      j u (by omega) (hi v j u h)

omit [Kraken.Labels] in
/-- **S4's buffers across table `t`'s fill**, from `σ` in `d` to `σ'` in `d'`: the blocks handed out kept, each
nonempty window of the table holding its column (`fill t i`, at least the window's length) from its address on, and
the other bytes of the blocks handed out kept. -/
theorem Bufs4.fill {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)} {m0 : MachineData}
    {b : Bufs} {wins : Array Win} {fill : Nat → Nat → Array K} {t : Nat} {g : Nat → BitVec 64}
    {σ σ' : RtState} {d d' : MachineData}
    (h : Bufs4 σs T sc tk m0 b wins g σ d) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) d)
    (hfr : ∀ x, FreshB σs T sc tk σ m0 x d → FreshB σs T sc tk σ' m0 x d')
    (hcol : ∀ i < tableWidths.getD t 0, (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0 →
      KsAt d'.dmem (winAddr d.dmem (g 173) t i) (fill t i).toList ∧
        (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≤ (fill t i).size)
    (hsame : ∀ x, FreshB σs T sc tk σ m0 x d → ∀ j < x.2,
      (∀ i < tableWidths.getD t 0, (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0 →
        ¬ InRange (winAddr d.dmem (g 173) t i) (8 * (ProverAsm.Model.Witness.Columns.tableWin wins t i).len)
          (x.1 + BitVec.ofNat 64 j)) →
      d'.dmem.get? (x.1 + BitVec.ofNat 64 j) = d.dmem.get? (x.1 + BitVec.ofNat 64 j)) :
    Bufs4 σs T sc tk m0 (ProverAsm.Model.Witness.Columns.fillTable wins fill t b) wins g σ' d' := by
  obtain ⟨ba, hf, hwl, hpw, hwa, hba⟩ := h
  obtain ⟨hpw0, hpw1⟩ := List.pairwise_cons.mp hpw
  -- a nonempty window's bytes lie in its buffer's block, a nonempty one handed out
  have hin : ∀ i, (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0 → ∀ q,
      InRange (winAddr d.dmem (g 173) t i) (8 * (ProverAsm.Model.Witness.Columns.tableWin wins t i).len) q →
      0 < b.len (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf ∧
      InRange (ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf)
        (8 * b.len (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf) q ∧
      (ProverAsm.Model.Witness.Columns.tableWin wins t i).off ≤ (q - ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf).toNat / 8 ∧
      (q - ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf).toNat / 8 <
        (ProverAsm.Model.Witness.Columns.tableWin wins t i).off + (ProverAsm.Model.Witness.Columns.tableWin wins t i).len := by
    intro i hl q hq
    obtain ⟨hc, he⟩ := tableWin_get hl
    have hle := hwl _ hc
    rw [← he] at hle
    have hpos : 0 < b.len (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf := by omega
    have hfb := hf _ (List.mem_of_getElem? (blocks_get ba hpos)) (by omega)
    have hnw : NoWrap (ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf)
        (8 * b.len (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf) := hfb.1.2.2.2.1
    unfold NoWrap at hnw
    rw [winAddr_eq hwa hl] at hq
    have ha : (ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf +
        BitVec.ofNat 64 (8 * (ProverAsm.Model.Witness.Columns.tableWin wins t i).off)).toNat =
        (ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf).toNat +
          8 * (ProverAsm.Model.Witness.Columns.tableWin wins t i).off :=
      toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [ha]; omega), ha] at hq
    have hq' : InRange (ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf)
        (8 * b.len (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf) q := by
      rw [inRange_iff hnw]
      omega
    refine ⟨hpos, hq', ?_⟩
    have hd : (q - ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf).toNat =
        q.toNat - (ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf).toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
    rw [hd]
    omega
  refine ⟨ba, ?_, fun c hc => ?_, ?_, ?_, ?_⟩
  · rw [blocks_fillTable]
    exact fun x hx hp => hfr x (hf x hx hp)
  · rw [(fillTable_sizes b wins fill t).1]
    exact hwl c hc
  · rw [blocks_fillTable]
    exact hpw
  · refine winsAt_agree hwa fun j hj => hsame _ hW j hj fun i _ hl hq => ?_
    obtain ⟨hpos, hq', -⟩ := hin i hl _ hq
    exact hpw0 _ (List.mem_of_getElem? (blocks_get ba hpos)) _ (inR _ hj) hq'
  · refine bufsAt_fillTable hba (fun i hi jj hjj _ => ?_) fun buf j v hget hnc hk => ?_
    · have hl : (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0 := by omega
      obtain ⟨hks, hsz⟩ := hcol i hi hl
      rw [winAddr_eq hwa hl] at hks
      exact ksAt_window hks hsz hjj
    · have hj := get_lt hget
      have hpos : 0 < b.len buf := by omega
      refine ksAt_agree hk fun u hu => ?_
      simp only [List.length_singleton] at hu
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine hsame _ (hf _ (List.mem_of_getElem? (blocks_get ba hpos)) (by omega)) _ (by omega)
        fun i hi hl hq => ?_
      obtain ⟨hpos', hq', hlo, hhi⟩ := hin i hl _ hq
      by_cases hb : (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf = buf
      · rw [hb] at hlo hhi
        have hfb := hf _ (List.mem_of_getElem? (blocks_get ba hpos)) (by omega)
        have hnw : NoWrap (ba.at buf) (8 * b.len buf) := hfb.1.2.2.2.1
        unfold NoWrap at hnw
        have hd : (ba.at buf + BitVec.ofNat 64 (8 * j + u) - ba.at buf).toNat = 8 * j + u := by
          rw [BitVec.add_comm (ba.at buf), BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [hd] at hlo hhi
        exact hnc i hi ⟨hb.symm, by omega, by omega, hj⟩
      · exact bufs_apart hpw1 hb hpos' hpos hq' (inR _ (by omega))

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte S4's walks may write** (`lim4`: the frame's, `IN_TASK`'s) is in no block handed out along the
fragment. -/
theorem fresh_lim4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {σ : RtState} {x : BitVec 64 × Nat}
    {d : MachineData} (hf : FreshB σs T sc tk σ m0 x d) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) lim4 q) :
    ¬ InRange x.1 x.2 q := by
  intro hx
  have hs := src_fresh hf hx
  have hq' : InLim (A.envAt k g st.data) (dirtyB ++ [(4, 0, 1)]) q := hq
  rcases inLim_append.mp hq' with hq | hq
  · exact (fixed_frag h hS8 (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap
      (by decide) hq)).not_src htk hs
  · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      show (A.regions g)[4]? = _
      rw [Cut.regions_get, hAr, show rs3[4]? = some (56, 1) from rfl, Option.map_some, hg56]
    exact (fixed_it h hS8 (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq)).not_src htk hs

/-- **S4's buffers across a walk of S4** (its writes in `lim4`) that keeps the blocks handed out. -/
theorem Bufs4.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {b : Bufs} {wins : Array Win}
    {g' : Nat → BitVec 64} (h173 : g' 173 = g 173) {σ : RtState} {st1 : MachineState} {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    (hkb : KeepsB σs T sc m0 σ σ st.data st1.data)
    (hB : Bufs4 σs T sc tk m0 b wins g σ st.data) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) st.data) :
    Bufs4 σs T sc tk m0 b wins g' σ st1.data := by
  have hso := hm.sameOutside_within hA.wf hw
  unfold Bufs4
  rw [h173]
  exact hB.keep hW (fun x hx => hkb tk x hx hx.1.1) fun x hx i hi =>
    hso _ fun hq => fresh_lim4 h hS8 hA hAr hg56 htk hx hq (inR _ hi)

end

end

end ProverAsm.Layout.X64.Build

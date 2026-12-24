module

public import ProverAsm.Layout.X64.Build.RunD
public import ProverAsm.Layout.X64.Build.S4Fills
public import ProverAsm.Layout.FillJob.Inv
public import ProverAsm.Layout.X64.Build.S2Post
public import ProverAsm.Model.Witness.Tables.Equiv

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
open ProverAsm.Statement (vtableRegions tlsIndexRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks)
open LeanVM.Parameters (K)
open LeanVM LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

@[expose] public section

/-- **A column `Table::fill` writes** into a window of the height (`TableFillPost`'s `kind.fill (a.ctx kind) a.out`)
is `build`'s column of the table (`tableFill`), on the same arguments at the height `2^{taus[t]}`: `tableFill`'s
windows differ only where the call's are empty or, for `KECCAK`, on its input lanes, which the window `i` is not. -/
theorem fill_tableFill {a : FillArgs} {kind : ProverAsm.Model.Witness.Tables.TableKind} {taus : List Nat} {t i : Nat}
    (hk : ProverAsm.Model.Witness.Tables.tables[t]? = some kind) (hh : a.height = 2 ^ taus.getD t 0)
    (hws : a.windows.length = kind.nCommittedColumns) (hi : i < a.windows.length) (hn : a.windows[i].2 ≠ 0)
    (hkin : kind = .keccak → ¬ (keccakIn ≤ i ∧ i < keccakOut)) :
    (kind.fill (a.ctx kind) a.out).getD i #[] = tableFill a.trace a.mem a.gpow a.prog a.inputs taus t i := by
  have hpos : 0 < a.height := by rw [hh]; exact Nat.two_pow_pos _
  unfold tableFill
  rw [hk]
  simp only
  have hctx : a.ctx kind = ⟨a.trace, fun c ↦ (a.mem.cell c).word, a.gpow, a.prog, a.inputs, 2 ^ taus.getD t 0,
      kind.padding⟩ := by
    rw [← hh]
    rfl
  rw [← hctx]
  have hic : i < kind.nCommittedColumns := hws ▸ hi
  refine ProverAsm.Model.Witness.Tables.fill_getD_congr kind (a.ctx kind) (by simp [FillArgs.out, hws])
    (by simp) (fun c hc => ?_) (fun c hc => ?_) hic ?_ ?_
  · simp only [FillArgs.out, Array.getElem_map, List.getElem_toArray]
    split
    · exact .inl rfl
    · exact .inr (by simp [FillArgs.ctx])
  · simp only [Array.getElem_ofFn]
    split
    · exact .inl rfl
    · exact .inr (by simp [FillArgs.ctx, hh])
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [FillArgs.out]; exact hi)]
    simp only [Option.getD_some, FillArgs.out, Array.getElem_map, List.getElem_toArray, hn, ↓reduceIte,
      Array.isEmpty_replicate]
    exact decide_eq_false (by omega)
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp; exact hic)]
    simp only [Option.getD_some, Array.getElem_ofFn]
    split
    · rename_i hc
      exact absurd ⟨hc.2.1, hc.2.2⟩ (hkin hc.1)
    · simp only [Array.isEmpty_replicate]
      exact decide_eq_false (by have := Nat.two_pow_pos (taus.getD t 0); omega)

/-- **The columns `Table::fill` leaves** (`TableFillPost`'s, in its windows of the height) are `build`'s
(`tableFill`) at the height `2^{taus[t]}`, each at least its window's length. -/
theorem cols_of_post {d : DataMem} {a : FillArgs} {kind : ProverAsm.Model.Witness.Tables.TableKind} {taus : List Nat}
    {t : Nat} (hk : ProverAsm.Model.Witness.Tables.tables[t]? = some kind) (hh : a.height = 2 ^ taus.getD t 0)
    (hws : a.windows.length = kind.nCommittedColumns) (hw0 : ∀ w ∈ a.windows, w.2 = 0 ∨ w.2 = a.height)
    (hkin : ∀ i < a.windows.length, kind = .keccak → keccakIn ≤ i → i < keccakOut → a.windows[i]!.2 = 0)
    (hcols : ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
      KsAt d a.windows[i].1 ((kind.fill (a.ctx kind) a.out).getD i #[]).toList)
    {i : Nat} (hi : i < a.windows.length) (hn : a.windows[i].2 ≠ 0) :
    KsAt d a.windows[i].1 (tableFill a.trace a.mem a.gpow a.prog a.inputs taus t i).toList ∧
      a.windows[i].2 ≤ (tableFill a.trace a.mem a.gpow a.prog a.inputs taus t i).size := by
  have hkin' : kind = .keccak → ¬ (keccakIn ≤ i ∧ i < keccakOut) := fun hkk hc => hn (by
    have := hkin i hi hkk hc.1 hc.2
    rwa [getElem!_pos a.windows i hi] at this)
  have heq := fill_tableFill hk hh hws hi hn hkin'
  have hwh : a.windows[i].2 = a.height := (hw0 _ (List.getElem_mem hi)).resolve_left hn
  refine ⟨heq ▸ hcols i hi hwh, ?_⟩
  rw [← heq, ProverAsm.Model.Witness.Tables.fill_getD_size kind (a.ctx kind) (by simp [FillArgs.out, hws])
    (fun c hc => ?_) (hws ▸ hi) ?_]
  · exact hwh.le
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [FillArgs.out]; exact hi)]
    simp only [Option.getD_some, FillArgs.out, Array.getElem_map, List.getElem_toArray, hn, ↓reduceIte,
      Array.isEmpty_replicate]
    exact decide_eq_false (by have : 0 < a.height := by rw [hh]; exact Nat.two_pow_pos _
                              omega)
  · simp only [FillArgs.out, Array.getElem_map, List.getElem_toArray]
    split
    · exact .inl rfl
    · exact .inr (by simp [FillArgs.ctx])

section
variable [Kraken.Labels]

/-- **`g_powers`' buffer** (ghost 22, its length ghost 26), if nonempty, a block handed out along the fragment
(`FreshB`) and none of `TABLES`' buffers. -/
def GBuf4 (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (m0 : MachineData)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  g 26 = 0 ∨ FreshB σs T sc tk σ m0 (g 22, 8 * (g 26).toNat) d ∧ (g 22, 8 * (g 26).toNat) ∉ gPowBlocks d.dmem

/-- **S4's buffers** at `σ` in `d`: the model's buffers `b` and windows `wins` at the addresses `ba`, each nonempty
buffer a block handed out along the fragment (`FreshB`, the blocks given back `tk`), each window within its buffer,
the output and input words' `Vec` buffers (ghosts 98, 99), the windows' block (ghost 173) and the buffers pairwise
apart (`S2Bufs`'), the windows (`WinsAt`), the written slots (`BufsAt`), and each nonempty buffer none of `TABLES`'
(`gPowBlocks`), which a walk writing the buffers must leave alone; `g_powers`' buffer (`GBuf4`). -/
def Bufs4 (σs : RtState) (T : Nat) (sc : Scratches) (tk : List (BitVec 64 × Nat)) (m0 : MachineData) (ba : BufAddrs)
    (b : Bufs) (wins : Array Win) (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  (∀ x ∈ ba.blocks b, 0 < x.2 → FreshB σs T sc tk σ m0 x d) ∧
    (∀ c (h : c < wins.size), wins[c].off + wins[c].len ≤ b.len wins[c].buf) ∧
    ((g 98, 864) :: (g 99, 648) :: (g 173, 16 * nCols) :: ba.blocks b).Pairwise BlockApart ∧
    WinsAt d.dmem (g 173) ba wins ∧ BufsAt d.dmem ba b ∧ (∀ x ∈ ba.blocks b, 0 < x.2 → x ∉ gPowBlocks d.dmem) ∧
    GBuf4 σs T sc tk m0 g σ d

/-- The model's buffers along S4: their addresses `ba`, the buffers `b` and windows `wins` before the tables' fills,
and the tables' columns `fill`. -/
structure Model4 where
  ba : BufAddrs
  b : Bufs
  wins : Array Win
  fill : Nat → Nat → Array K

/-- **S4's buffers after the fills of tables `0` to `t - 1`** (`fillsTo`), handed out before S4 gave back any
block of the start's. -/
def B4 (σs : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (M : Model4) (t : Nat) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  Bufs4 σs T sc [] m0 M.ba (fillsTo M.b M.wins M.fill t) M.wins g σ d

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

/-- S4's blocks: the windows' (ghost 173) and the nonempty buffers'. -/
def In4 (ba : BufAddrs) (b : Bufs) (g : Nat → BitVec 64) (x : BitVec 64 × Nat) : Prop :=
  x = (g 173, 16 * nCols) ∨ (x ∈ ba.blocks b ∧ 0 < x.2)
/-- **S4's buffers stay** across a step from `σ` in `d` to `σ'` in `d'` that keeps S4's blocks handed out along the
fragment (`In4`) and each of their bytes. -/
theorem Bufs4.keep {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)} {m0 : MachineData}
    {ba : BufAddrs} {b : Bufs} {wins : Array Win} {g : Nat → BitVec 64} {σ σ' : RtState} {d d' : MachineData}
    (h : Bufs4 σs T sc tk m0 ba b wins g σ d) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) d)
    (hfr : ∀ x, In4 ba b g x → FreshB σs T sc tk σ m0 x d → FreshB σs T sc tk σ' m0 x d')
    (hfrG : FreshB σs T sc tk σ m0 (g 22, 8 * (g 26).toNat) d → FreshB σs T sc tk σ' m0 (g 22, 8 * (g 26).toNat) d')
    (hsame : ∀ x, In4 ba b g x → FreshB σs T sc tk σ m0 x d → ∀ i < x.2,
      d'.dmem.get? (x.1 + BitVec.ofNat 64 i) = d.dmem.get? (x.1 + BitVec.ofNat 64 i))
    (hgp : gPowBlocks d'.dmem = gPowBlocks d.dmem) :
    Bufs4 σs T sc tk m0 ba b wins g σ' d' := by
  obtain ⟨hf, hwl, hpw, ⟨hsz, hwa⟩, ⟨hq, hw, hi⟩, hng, hgw⟩ := h
  have win : ∀ o i, o + i < 16 * nCols →
      d'.dmem.get? (off (g 173) o + BitVec.ofNat 64 i) = d.dmem.get? (off (g 173) o + BitVec.ofNat 64 i) :=
    fun o i ho => by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame _ (.inl rfl) hW _ ho
  have slot : ∀ (base : BitVec 64) (n : Nat), (base, n) ∈ ba.blocks b → ∀ j (v : K), 8 * j + 8 ≤ n →
      KsAt d.dmem (off base (8 * j)) [v] → KsAt d'.dmem (off base (8 * j)) [v] := fun base n hx j v hj hk =>
    ksAt_agree hk fun i hi => by
      simp only [List.length_singleton] at hi
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hsame (base, n) (.inr ⟨hx, by omega⟩) (hf _ hx (by omega)) _ (by omega)
  refine ⟨fun x hx hp => hfr x (.inr ⟨hx, hp⟩) (hf x hx hp), hwl, hpw, ⟨hsz, fun c hc => ?_⟩, ⟨fun j v h => ?_,
    fun w j v h => ?_, fun v j u h => ?_⟩, by rw [hgp]; exact hng,
    Or.imp_right (fun hx => ⟨hfrG hx.1, by rw [hgp]; exact hx.2⟩) hgw⟩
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
/-- **A nonempty window's bytes** lie in its buffer's block, a nonempty one handed out, at a slot of the window. -/
theorem Bufs4.win_in {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)} {m0 : MachineData}
    {ba : BufAddrs} {b : Bufs} {wins : Array Win} {t : Nat} {g : Nat → BitVec 64} {σ : RtState} {d : MachineData}
    (h : Bufs4 σs T sc tk m0 ba b wins g σ d) {i : Nat} (hl : (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0)
    {q : BitVec 64} (hq : InRange (winAddr d.dmem (g 173) t i) (8 * (ProverAsm.Model.Witness.Columns.tableWin wins t i).len) q) :
      0 < b.len (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf ∧
      InRange (ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf)
        (8 * b.len (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf) q ∧
      (ProverAsm.Model.Witness.Columns.tableWin wins t i).off ≤ (q - ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf).toNat / 8 ∧
      (q - ba.at (ProverAsm.Model.Witness.Columns.tableWin wins t i).buf).toNat / 8 <
        (ProverAsm.Model.Witness.Columns.tableWin wins t i).off + (ProverAsm.Model.Witness.Columns.tableWin wins t i).len := by
  obtain ⟨hf, hwl, hpw, hwa, hba⟩ := h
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
/-- **S4's buffers across table `t`'s fill**, from `σ` in `d` to `σ'` in `d'`: the blocks handed out kept, each
nonempty window of the table holding its column (`fill t i`, at least the window's length) from its address on, and
the other bytes of the blocks handed out kept. -/
theorem Bufs4.fill {σs : RtState} {T : Nat} {sc : Scratches} {tk : List (BitVec 64 × Nat)} {m0 : MachineData}
    {ba : BufAddrs} {b : Bufs} {wins : Array Win} {fill : Nat → Nat → Array K} {t : Nat} {g : Nat → BitVec 64}
    {σ σ' : RtState} {d d' : MachineData}
    (h : Bufs4 σs T sc tk m0 ba b wins g σ d) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) d)
    (hfr : ∀ x, FreshB σs T sc tk σ m0 x d → FreshB σs T sc tk σ' m0 x d')
    (hcol : ∀ i < tableWidths.getD t 0, (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0 →
      KsAt d'.dmem (winAddr d.dmem (g 173) t i) (fill t i).toList ∧
        (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≤ (fill t i).size)
    (hsame : ∀ x, FreshB σs T sc tk σ m0 x d → ∀ j < x.2,
      (∀ i < tableWidths.getD t 0, (ProverAsm.Model.Witness.Columns.tableWin wins t i).len ≠ 0 →
        ¬ InRange (winAddr d.dmem (g 173) t i) (8 * (ProverAsm.Model.Witness.Columns.tableWin wins t i).len)
          (x.1 + BitVec.ofNat 64 j)) →
      d'.dmem.get? (x.1 + BitVec.ofNat 64 j) = d.dmem.get? (x.1 + BitVec.ofNat 64 j))
    (hgp : ∀ x, FreshB σs T sc tk σ m0 x d → x ∉ gPowBlocks d.dmem → x ∉ gPowBlocks d'.dmem) :
    Bufs4 σs T sc tk m0 ba (ProverAsm.Model.Witness.Columns.fillTable wins fill t b) wins g σ' d' := by
  have hB0 := h
  obtain ⟨hf, hwl, hpw, hwa, hba, hng, hgw⟩ := h
  obtain ⟨hpw0, hpw1⟩ := List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2
  refine ⟨?_, fun c hc => ?_, ?_, ?_, ?_, ?_, Or.imp_right (fun hx => ⟨hfr _ hx.1, hgp _ hx.1 hx.2⟩) hgw⟩
  · rw [blocks_fillTable]
    exact fun x hx hp => hfr x (hf x hx hp)
  · rw [(fillTable_sizes b wins fill t).1]
    exact hwl c hc
  · rw [blocks_fillTable]
    exact hpw
  · refine winsAt_agree hwa fun j hj => hsame _ hW j hj fun i _ hl hq => ?_
    obtain ⟨hpos, hq', -⟩ := hB0.win_in (t := t) hl hq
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
      obtain ⟨hpos', hq', hlo, hhi⟩ := hB0.win_in (t := t) hl hq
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
  · rw [blocks_fillTable]
    exact fun x hx hp => hgp x (hf x hx hp) (hng x hx hp)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}

/-- **A byte S4's walks may write** (`lim4`) is the frame's or `IN_TASK`'s. -/
theorem lim4_byte (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {q : BitVec 64} (hq : InLim (A.envAt k g st.data) lim4 q) :
    Fragment.InFrag m0 2888 q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q := by
  have hq' : InLim (A.envAt k g st.data) (dirtyB ++ [(4, 0, 1)]) q := hq
  rcases inLim_append.mp hq' with hq | hq
  · exact .inl (Fragment.inFrag_of_inLim (Fragment.region0 hA (by rw [hAr]; rfl) _) h.frame.noWrap (by decide) hq)
  · have hb4 : (A.envAt k g st.data).regions[4]? = some (tb + addrOf inTaskDtpoffLabel, 1) := by
      show (A.regions g)[4]? = _
      rw [Cut.regions_get, hAr, show rs3[4]? = some (56, 1) from rfl, Option.map_some, hg56]
    exact .inr (inRange_of_inLim hb4 (hA.wf.noWrap 4 _ _ hb4) (Nat.le_refl _) hq)

/-- **A byte S4's walks may write** (`lim4`: the frame's, `IN_TASK`'s) is in no block handed out along the
fragment. -/
theorem fresh_lim4 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {σ : RtState} {x : BitVec 64 × Nat}
    {d : MachineData} (hf : FreshB σs T sc tk σ m0 x d) {q : BitVec 64} (hq : InLim (A.envAt k g st.data) lim4 q) :
    ¬ InRange x.1 x.2 q := by
  intro hx
  have hs := src_fresh hf hx
  rcases lim4_byte h hA hAr hg56 hq with hq | hq
  · exact (fixed_frag h hS8 hq).not_src htk hs
  · exact (fixed_it h hS8 hq).not_src htk hs

/-- **S4's buffers across a walk of S4** (its writes in `lim4`) that keeps the blocks handed out. -/
theorem Bufs4.walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {ba : BufAddrs} {b : Bufs} {wins : Array Win}
    {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) {σ : RtState} {st1 : MachineState} {S' : SState}
    (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    (hkb : KeepsB σs T sc m0 σ σ st.data st1.data)
    (hB : Bufs4 σs T sc tk m0 ba b wins g σ st.data) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) st.data) :
    Bufs4 σs T sc tk m0 ba b wins g' σ st1.data := by
  have hso := hm.sameOutside_within hA.wf hw
  have hgp := gPow_walk h hS8 htk (σ := σ) hso fun q hq => (lim4_byte h hA hAr hg56 hq).imp_right .inl
  unfold Bufs4 GBuf4
  rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  exact hB.keep hW (fun x _ hx => hkb tk x hx hx.1.1) (fun hx => hkb tk _ hx hx.1.1) (fun x _ hx i hi =>
    hso _ fun hq => fresh_lim4 h hS8 hA hAr hg56 htk hx hq (inR _ hi)) hgp

/-- **S4's buffers with more blocks given back.** -/
theorem Bufs4.mono {tk tk' : List (BitVec 64 × Nat)} (ht : ∀ x ∈ tk, x ∈ tk') {ba : BufAddrs} {b : Bufs}
    {wins : Array Win} {σ : RtState} {d : MachineData} (hB : Bufs4 σs T sc tk m0 ba b wins g σ d) :
    Bufs4 σs T sc tk' m0 ba b wins g σ d :=
  ⟨fun x hx hp => (hB.1 x hx hp).mono ht, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2.1, hB.2.2.2.2.2.1,
    Or.imp_right (fun hx => ⟨hx.1.mono ht, hx.2⟩) hB.2.2.2.2.2.2⟩

/-- **S4's buffers across a call into the runtime** from the frame's base, from `σ` in `d` to `σ'` in `d'`: memory
changed only where the runtime owned it, on the callee's stack, in `G` apart from S4's blocks, or where it was
unmapped; S4's blocks still handed out. -/
theorem Bufs4.callRt (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sc : Nat}
    (hSc : Sc + 8 ≤ S) {tk : List (BitVec 64 × Nat)} (htk : ∀ x ∈ tk, x ∈ a.taken) {ba : BufAddrs} {b : Bufs}
    {wins : Array Win} {σ σ' : RtState} {d d' : MachineData} (hrsp : rspOf d = Fragment.fragBase m0)
    (hB : Bufs4 σs T sc tk m0 ba b wins g σ d) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) d)
    (hla : LiveApart σ d.dmem) {G : BitVec 64 → Prop}
    (hso : SameOutside d.dmem d'.dmem (fun p => σ.own p ∨ scratch d Sc p ∨ G p ∨ (d.dmem.get? p).isNone))
    (hG : ∀ x, In4 ba b g x → ∀ q, G q → ¬ InRange x.1 x.2 q)
    (hfr : ∀ x, In4 ba b g x → FreshB σs T sc tk σ m0 x d → FreshB σs T sc tk σ' m0 x d')
    (hfrG : FreshB σs T sc tk σ m0 (g 22, 8 * (g 26).toNat) d → FreshB σs T sc tk σ' m0 (g 22, 8 * (g 26).toNat) d')
    (hgp : gPowBlocks d'.dmem = gPowBlocks d.dmem) :
    Bufs4 σs T sc tk m0 ba b wins g σ' d' :=
  hB.keep hW hfr hfrG (fun x hx hf i hi => hso _ fun hq => by
    rcases hq with ho | hs | hg | hn
    · exact hla.1 x hf.1.1 i hi ho
    · exact (fresh_off h hS8 htk hf (inR _ hi)).1 (Fragment.callee_scratch h.rtPre.1 hSc hrsp hs).1
    · exact hG x hx _ hg (inR _ hi)
    · have := hf.1.2.2.1 i hi
      rw [Option.isNone_iff_eq_none.mp hn] at this
      cases this) hgp

/-- S4's buffers read only ghosts below `200` (98, 99 and 173). -/
theorem Bufs4.congr {tk : List (BitVec 64 × Nat)} {ba : BufAddrs} {b : Bufs} {wins : Array Win} {σ : RtState}
    {d : MachineData} {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j)
    (hB : Bufs4 σs T sc tk m0 ba b wins g σ d) :
    Bufs4 σs T sc tk m0 ba b wins g' σ d := by
  unfold Bufs4 GBuf4
  rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  exact hB

omit [Host] in
/-- A call of S4 writes within `lim4`. -/
theorem writes_callS4 {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {A B : Cut2} {S' : SState}
    {clim : List (Nat × Nat × Nat)} (h : callS4 res resM A B S' clim = true) : writesWithin S' lim4 = true :=
  writes_of_callOk2 h
/-- S4's block `x` is handed out along the fragment. -/
theorem Bufs4.fresh {tk : List (BitVec 64 × Nat)} {ba : BufAddrs} {b : Bufs} {wins : Array Win} {σ : RtState}
    {d : MachineData} (hB : Bufs4 σs T sc tk m0 ba b wins g σ d) (hW : FreshB σs T sc tk σ m0 (g 173, 16 * nCols) d)
    {x : BitVec 64 × Nat} (hx : In4 ba b g x) : FreshB σs T sc tk σ m0 x d := by
  rcases hx with rfl | ⟨hx, hp⟩
  · exact hW
  · exact hB.1 x hx hp

/-- **S4's buffers across a `free`** of a block `y` live at `σ`, none of S4's blocks, from the frame's base: the
blocks handed out but `y` kept (`KeepsB`). -/
theorem Bufs4.free (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {Sf : Nat}
    (hSf : Sf + 8 ≤ S) {ba : BufAddrs} {b : Bufs} {wins : Array Win} {σ σ' : RtState} {d d' : MachineData}
    (hrsp : rspOf d = Fragment.fragBase m0) (hB : Bufs4 σs T sc [] m0 ba b wins g σ d)
    (hW : FreshB σs T sc [] σ m0 (g 173, 16 * nCols) d) (hla : LiveApart σ d.dmem) {y : BitVec 64 × Nat}
    (hy : y ∈ σ.live) (hne : ∀ x, In4 ba b g x → x ≠ y) (hneG : g 26 ≠ 0 → (g 22, 8 * (g 26).toNat) ≠ y)
    (hpost : RtPost rt Sf σ σ' (InRange y.1 y.2) d d')
    (hlive : σ'.live = σ.live.erase y) (hkb : KeepsB σs T sc m0 σ σ' d d')
    (hgp : gPowBlocks d'.dmem = gPowBlocks d.dmem) :
    Bufs4 σs T sc [] m0 ba b wins g σ' d' :=
  hB.callRt h hS8 hSf (fun _ h => absurd h List.not_mem_nil) hrsp hW hla hpost.2.2.2.1
    (fun x hx q hq hxq => live_apart hla (hB.fresh hW hx).1.1 hy (hne x hx) hxq hq)
    (fun x hx hf => hkb [] x hf (by rw [hlive]; exact (List.mem_erase_of_ne (hne x hx)).mpr hf.1.1))
    (fun hf => hkb [] _ hf (by
      rw [hlive]
      refine (List.mem_erase_of_ne (hneG fun h0 => ?_)).mpr hf.1.1
      have := hf.2.1
      simp [h0] at this)) hgp

/-- **S3's facts with `X` and S4's buffers holding `b`** (`Bufs4` at the model's addresses and windows). -/
def P4B (R : RtState → MachineData → Prop) (X : (Nat → BitVec 64) → RtState → MachineData → Prop) (σs : RtState)
    (T : Nat) (sc : Scratches) (pool wp : BitVec 64) (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4)
    (b : Bufs) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P3X R (fun σ d => X g σ d ∧ Bufs4 σs T sc [] m0 M.ba b M.wins g σ d) σs T sc pool wp k tb
    (tb + addrOf inTaskDtpoffLabel) m0 g d

/-- **S3's facts with `X` and S4's buffers** (`B4`), the model's after the fills of tables `0` to `t - 1`. -/
def P4X (R : RtState → MachineData → Prop) (X : (Nat → BitVec 64) → RtState → MachineData → Prop) (σs : RtState)
    (T : Nat) (sc : Scratches) (pool wp : BitVec 64) (k : Nat) (tb : BitVec 64) (m0 : MachineData) (M : Model4)
    (t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  P4B R X σs T sc pool wp k tb m0 M (fillsTo M.b M.wins M.fill t)

/-- **S3's facts and S4's buffers across a walk of S4** (its writes in `lim4`) to ghosts `g'` that keep those below
`200`, `X` to `X'`. -/
theorem p4_walk (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {tk : List (BitVec 64 × Nat)} {R : RtState → MachineData → Prop}
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 tk R)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {M : Model4} {t : Nat}
    (hA : At2 k m0 8 Out H A (P4X R X σs T sc pool wp k tb m0 M t) g st) (hAr : A.rs = rs3) {S' : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S' st1.data) (hw : writesWithin S' lim4 = true)
    {g' : Nat → BitVec 64} (he : ∀ j < 200, g' j = g j) (hX : ∀ σ, X g σ st.data → X' g' σ st1.data) :
    P4X R X' σs T sc pool wp k tb m0 M t g' st1.data := by
  obtain ⟨hPR, h165⟩ := hA.p
  have h56 : g 56 = tb + addrOf inTaskDtpoffLabel := hPR.1.1.1.2.2.2.1
  refine ⟨PR.step hPR (fun j hj => he j (by omega)) hm.df (hm.kept_ro hA.wf) fun σ hr => ?_,
    (he 165 (by omega)).trans h165⟩
  obtain ⟨hr, hb, hx, hB⟩ := hr
  obtain ⟨hr', hb', hkb, -⟩ := run3_walk h hS8 hRO hA hAr h56 hr hb hm (writesWithin_mono hw lim4_sub3)
  refine ⟨hr', ?_, hX σ hx, Bufs4.walk h hS8 hA hAr h56 (fun _ h => absurd h List.not_mem_nil)
    (fun j hj => he j hj) hm hw hkb hB hb.2.2.1⟩
  unfold Blocks3
  rw [he 98 (by omega), he 99 (by omega), he 173 (by omega)]
  exact hb'


/-- **`TABLES` holds no byte of S1's regions** (`buildRegions`): `BuildPre` puts it apart from the GOT slots, the frame, `buildReads`, `IN_TASK`, the vtables and tables (`RegionsApart`), off the
stack below the frame, and among the regions the fragment writes, so apart from the statics a dispatch reads. -/
theorem tables_s1 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {q : BitVec 64} (hq : InRange (addrOf gPowTablesLabel) 56 q) :
    ¬ InRegions (buildRegions (tb + addrOf inTaskDtpoffLabel) m0) q := by
  have hstk := h.rtPre.1
  have hap : ∀ {r : BitVec 64 × Nat}, r ∈ (rspOf m0, 2888) :: (buildReads proveBuildLoc m0 ++
      [(tb + addrOf inTaskDtpoffLabel, 1)] ++ a.taken ++ traceBlocks m0.dmem (off (proveBuildLoc.exec m0) 56) ++
      (vtableRegions buildVtables ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod)) →
      ¬ InRange r.1 r.2 q := fun hr hin =>
    h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q ⟨_, List.mem_singleton_self _, hq⟩ ⟨_, hr, hin⟩
  have hreg := (h.frame.sharedApart.2.2.2 q).mt
  refine not_s1 (fun hfr => ?_) (fun r hr hin => hap (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hr)))) hin)
    (fun l hl hin => by
      obtain ⟨j, hj, rfl⟩ := inRange_eq hin
      exact h.gotTables l hl j hj hq)
    (fun hs => hreg (fun h' => h'.2.2.2 ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_singleton_self _))), hq⟩)
      (by rcases hs with hs | hs | hs
          · exact .inr (.inl hs)
          · exact .inr (.inr (.inl hs))
          · exact .inr (.inr (.inr (.inr hs)))))
    fun ⟨r, hr, hin⟩ => hap (List.mem_cons_of_mem _ (List.mem_append_right _ (by
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ hr)
      · exact List.mem_append_right _ hr))) hin
  rw [h.frame.inFrag_iff] at hfr
  have hnwS : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
    unfold NoWrap
    rw [Fragment.sub_toNat hstk.1]
    have := hstk.1
    have := hstk.2.1
    omega
  by_cases hlt : q.toNat < (rspOf m0).toNat
  · refine Fragment.not_scratchRet_of_offStack hstk
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hq ?_
    unfold scratchRet
    rw [inRange_iff hnwS, Fragment.sub_toNat hstk.1]
    omega
  · exact hap List.mem_cons_self (by rw [inRange_iff h.frame.2.1]; omega)

/-- **`TABLES` holds no byte of S3's regions** at a cut of them, S2's blocks (`Blocks3`) handed out along the
fragment. -/
theorem tables_rs3 (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hA : At2 k m0 8 Out H A P g st) (hAr : A.rs = rs3)
    (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") (h165 : g 165 = addrOf ".LCPI325_1")
    {σ : RtState} {d : MachineData} (hb3 : Blocks3 σs T sc m0 g σ d) {r : Nat} {b : BitVec 64} {n : Nat}
    (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ InRange (addrOf gPowTablesLabel) 56 (b + BitVec.ofNat 64 i) := by
  intro hq
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  have rod : ∀ {x : BitVec 64 × Nat}, x ∈ buildRod → b = x.1 → n = x.2 → False := by
    rintro x hx rfl rfl
    exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ⟨_, List.mem_singleton_self _, hq⟩
      ⟨x, List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ hx)), inR _ hi⟩
  have fresh : ∀ {y : BitVec 64 × Nat}, FreshB σs T sc [] σ m0 y d → b = y.1 → n = y.2 → False := by
    rintro y hy rfl rfl
    exact (fixed_tables h hq).not_src (fun _ h => absurd h List.not_mem_nil) (src_fresh hy (inR _ hi))
  rcases (show r < 19 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ 25 ≤ r by omega) with
    hr19 | rfl | rfl | rfl | rfl | rfl | rfl | hr25
  · exact tables_s1 h hS8 hq (s1_regionOf hA (rest := [(83, 640), (87, 16), (98, 864), (99, 648), (165, 16),
      (173, 16 * nCols)]) (by rw [hAr]; exact rs3_eq) hAl hg hr19 hrb hi)
  · rw [rs3_19, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    rw [h83] at hq
    obtain ⟨-, -, -, hreg⟩ := h.frame.sharedApart.2.2.2 _ (.inl (.inl (inR _ hi)))
    exact hreg ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_singleton_self _))), hq⟩
  · rw [rs3_20, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    exact rod lcpi0_rod (hrb'.1.symm.trans h87) hrb'.2.symm
  · rw [rs3_21, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    exact fresh hb3.1 hrb'.1.symm hrb'.2.symm
  · rw [rs3_22, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    exact fresh hb3.2.1 hrb'.1.symm hrb'.2.symm
  · rw [rs3_23, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    exact rod lcpi1_rod (hrb'.1.symm.trans h165) hrb'.2.symm
  · rw [rs3_24, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrb'
    exact fresh hb3.2.2.1 hrb'.1.symm hrb'.2.symm
  · rw [List.getElem?_eq_none (by rw [rs3_len]; omega)] at hrb'
    cases hrb'

end

end

end ProverAsm.Layout.X64.Build

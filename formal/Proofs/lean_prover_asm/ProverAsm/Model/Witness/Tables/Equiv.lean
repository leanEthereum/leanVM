module

public import ProverAsm.Model.Witness.Tables.RowEq
public import Spec.Prover.Columns

/-!
# The tables' fill is the specification's columns

`fill_eq`: each table's fill writes into each window its column of `rowsOf`'s rows at the table's
height `2^h`, as `columnAt` reads it (`specColumn`: the rows' cells, zero past them, and past them
`KECCAK`'s output words the padding row's), where the trace's rows of the table record the run's
entries of its opcode in order (`TableRel`), the context agrees with the memory image
(`CtxAgrees`), the padding row is the table's, and the windows are `runs`' (one per column, each
empty or of the height, `KECCAK`'s input lanes empty: `q_keccak` holds them). `fill_getD_congr`: a column with a
window is the same whatever the other windows, and of the height (`fill_getD_size`).
-/

@[expose] public section

namespace ProverAsm.Model.Witness.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction LeanVM.Prover
open LeanVM.Protocol.Verifier

/-! ## The entries of a table have its opcode -/

theorem getD_modify {α : Type} (a : Array α) (k t : Nat) (f : α → α) (d : α) :
    (a.modify k f).getD t d = if k = t ∧ t < a.size then f (a.getD t d) else a.getD t d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hk : k = t
  · subst hk
    by_cases ht : k < a.size
    · simp [ht]
    · simp [ht]
  · simp [hk]

/-- Every entry of table `t` is a step of opcode table `t`. -/
theorem entriesOf_opcode (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (logSize : Nat) (steps : Array Step) (t : Nat) :
    ∀ e ∈ (entriesOf memIdx img logSize steps).tabs.getD t #[],
      opTableIdx e.step.ins.opcode = t := by
  unfold entriesOf
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List Step) (acc : Entries),
      (∀ t, ∀ e ∈ acc.tabs.getD t #[], opTableIdx e.step.ins.opcode = t) →
      ∀ t, ∀ e ∈ (l.foldl (stepEntries memIdx img) acc).tabs.getD t #[],
        opTableIdx e.step.ins.opcode = t from
    h _ _ (fun t e he ↦ by
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at he
      split at he <;> simp at he) t
  intro l
  induction l with
  | nil => exact fun _ h ↦ h
  | cons st rest ih =>
    intro acc hacc
    apply ih
    intro t e he
    obtain ⟨tabs, mem, bc⟩ := acc
    simp only [stepEntries, getD_modify] at he
    split at he
    · rename_i hk
      rcases Array.mem_push.mp he with he | he
      · exact hacc t e he
      · subst he; exact hk.1
    · exact hacc t e he

theorem getD_of_lt {α : Type} {a : Array α} {i : Nat} (h : i < a.size) (d : α) :
    a.getD i d = a[i] := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]

/-! ## The relation of a table's trace rows to its entries -/

/-- The index of a table in `tables()`, its opcode table's (`opTableIdx`). -/
def TableKind.index : TableKind → Nat
  | .arith true => 0
  | .arith false => 1
  | .set => 2
  | .deref => 3
  | .jump => 4
  | .keccak => 5

/-- **The trace's rows of a table record its entries `es`**, in order (`RowRel`, `KeccakRel`);
for `KECCAK`, `q_keccak`'s input lanes of row `x` are the input of its step. -/
def TableRel (ctx : FillCtx) (κ : Nat) (img : MemoryImage κ) : TableKind → Array Entry → Prop
  | .arith isXor, es =>
    let rows := if isXor then ctx.trace.xor else ctx.trace.mul
    rows.size = es.size ∧ ∀ x (h₁ : x < rows.size) (h₂ : x < es.size),
      RowRel ctx κ rows[x].pc rows[x].fp rows[x].bytecodeRead [rows[x].ra, rows[x].rb, rows[x].rc]
        es[x]
  | .set, es =>
    ctx.trace.set.size = es.size ∧ ∀ x (h₁ : x < ctx.trace.set.size) (h₂ : x < es.size),
      RowRel ctx κ ctx.trace.set[x].pc ctx.trace.set[x].fp ctx.trace.set[x].bytecodeRead
        [ctx.trace.set[x].r] es[x]
  | .deref, es =>
    ctx.trace.deref.size = es.size ∧ ∀ x (h₁ : x < ctx.trace.deref.size) (h₂ : x < es.size),
      let r := ctx.trace.deref[x]
      RowRel ctx κ r.pc r.fp r.bytecodeRead [r.r1, r.r2, r.r3] es[x]
  | .jump, es =>
    ctx.trace.jump.size = es.size ∧ ∀ x (h₁ : x < ctx.trace.jump.size) (h₂ : x < es.size),
      let r := ctx.trace.jump[x]
      RowRel ctx κ r.pc r.fp r.bytecodeRead [r.rc, r.rd, r.rf] es[x]
  | .keccak, es =>
    ctx.trace.keccak.size = es.size ∧ ∀ x (h₁ : x < ctx.trace.keccak.size) (h₂ : x < es.size),
      KeccakRel ctx κ img ctx.trace.keccak[x] es[x] ∧
      ∀ l : Fin 25, ctx.keccakInputs.getD (l.val * ctx.height + x) 0 =
        K.ofLane (Keccak.lane (keccakParts (powIndex κ) img es[x].step.fp es[x].step.ins).1 l)

/-- **The specification's column `c` of a table** at the height `2^h` (`columnAt`'s): its rows'
cells, zero past them, but for `KECCAK`'s output words, the padding row's past them. -/
def specColumn (t : TableKind) (R : Array (Array K)) (h c : Nat) : Array K :=
  if t = .keccak ∧ keccakOut ≤ c ∧ c < keccakInw then keccakOutColumn R h c
  else tableColumn R h c

/-! ## Columns -/

theorem cellAt_map (es : Array Entry) (F : Entry → Array K) (x c : Nat) :
    cellAt (es.map F) x c = if hx : x < es.size then (F es[x]).getD c 0 else 0 := by
  unfold cellAt
  split
  · rename_i hx
    simp [Array.getElem?_eq_getElem (by simpa using hx), Array.getD_eq_getD_getElem?]
  · rename_i hx
    rw [Array.getElem?_eq_none (by simpa using Nat.le_of_not_lt hx)]
    rfl

/-- A window of rows whose cells are the entries' rows' and a zero padding cell is the table's
column. -/
theorem target_tableColumn (row : Nat → Array K) (es : Array Entry) (F : Entry → Array K)
    (padRow : Array K) (n h c : Nat) (hn : n = 2 ^ h)
    (hrow : ∀ x (hx : x < es.size), (row x).getD c 0 = (F es[x]).getD c 0)
    (hpad : padRow.getD c 0 = 0) :
    Array.ofFn (n := n) (fun x ↦ target row es.size padRow c x) =
      tableColumn (es.map F) h c := by
  subst hn
  apply Array.ext
  · simp [tableColumn]
  · intro x h₁ h₂
    simp only [tableColumn, Array.getElem_ofFn, cellAt_map, target]
    split
    · rename_i hx; exact hrow x hx
    · exact hpad

/-- `KECCAK`'s output word columns: past the rows, the padding row's word. -/
theorem target_keccakOutColumn (row : Nat → Array K) (es : Array Entry) (F : Entry → Array K)
    (n h c : Nat) (hn : n = 2 ^ h) (hc : keccakOut ≤ c ∧ c < keccakInw)
    (hrow : ∀ x (hx : x < es.size), (row x).getD c 0 = (F es[x]).getD c 0) :
    Array.ofFn (n := n) (fun x ↦ target row es.size TableKind.keccak.padding c x) =
      keccakOutColumn (es.map F) h c := by
  subst hn
  apply Array.ext
  · simp [keccakOutColumn]
  · intro x h₁ h₂
    simp only [keccakOutColumn, Array.getElem_ofFn, cellAt_map, target, Array.size_map]
    split
    · rename_i hx; exact hrow x hx
    · have hN : c < keccakN := by
        unfold keccakN keccakCnt; omega
      have hw : c - keccakOut < (outputWords (keccakF1600 zeroState)).length := by
        rw [show (outputWords (keccakF1600 zeroState)).length = keccakOutputWords by
          simp [outputWords]]
        unfold keccakInw at hc; omega
      simp only [TableKind.padding, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hN,
        dite_true, Option.getD_some, hc, and_self, ite_true, outputWordsK, zeroState,
        List.getD_eq_getElem?_getD, Array.getElem?_map, List.getElem?_toArray]
      cases (outputWords (keccakF1600 (Vector.replicate 25 0)))[c - keccakOut]? <;> rfl

/-- A fill by `runs` whose rows `row` write each window as `spec` does. -/
theorem runs_spec (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N)
    (row : Nat → Array K) (hf : WritesRows row nRows f) (out : Array (Array K))
    (hsize : out.size = N)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height)
    (spec : Nat → Array K)
    (hcol : ∀ c (hc : c < out.size), out[c].isEmpty = false →
      Array.ofFn (n := ctx.height) (fun x ↦ target row nRows ctx.padding c x) = spec c) :
    ctx.runs N nRows f out = out.mapFinIdx fun c w _ ↦ if w.isEmpty then w else spec c := by
  rw [runs_eq ctx N nRows f row hf out hsize hout]
  apply Array.ext
  · simp
  · intro c h₁ h₂
    have hc : c < out.size := by simpa using h₁
    simp only [Array.getElem_mapFinIdx]
    cases he : out[c].isEmpty
    · simp only [Bool.false_eq_true, ite_false]
      exact hcol c hc he
    · rfl

theorem keccakBlock_writesRows (ctx : FillCtx) :
    WritesRows (fun x ↦ keccakRow ctx (ctx.trace.keccak.getD x default) (ctx.keccakInput x)
      (keccakF1600 (ctx.keccakInput x))) ctx.trace.keccak.size (keccakBlock ctx) := by
  intro start len buf h₁ h₂ c hc i hi
  have heq : keccakBlock ctx start len buf = colsBlock (fun x ↦ keccakRow ctx
      (ctx.trace.keccak.getD x default) (ctx.keccakInput x) (keccakF1600 (ctx.keccakInput x)))
      start len buf := by
    unfold keccakBlock colsBlock
    apply List.foldl_ext
    intro buf j hj
    have hj : j < len := List.mem_range.mp hj
    simp [Array.getD_eq_getD_getElem?, hj]
  rw [heq]
  exact colsBlock_writesRows _ _ start len buf h₁ h₂ c hc i hi

/-! ## The fill -/

/-- **Each table's fill is the specification's columns.** Each window of `out` holds its column
of `rowsOf`'s rows of the table at the height `2^h` (`specColumn`), a column without a window
stays empty, where:
* the trace's rows of the table record the run's entries of its opcode (`TableRel`);
* the context agrees with the memory image (`CtxAgrees`) and its padding row is the table's;
* `out` has a window per column, each empty or of the height, `KECCAK`'s input lanes' empty. -/
theorem fill_eq (t : TableKind) (ctx : FillCtx) {κ : Nat} (img : MemoryImage κ) (logSize : Nat)
    (steps : Array Step) (h : Nat) (hc : CtxAgrees ctx img)
    (hrel : TableRel ctx κ img t
      ((entriesOf (powIndex κ) img logSize steps).tabs.getD t.index #[]))
    (hh : ctx.height = 2 ^ h) (hpad : ctx.padding = t.padding) (out : Array (Array K))
    (hsize : out.size = t.nCommittedColumns)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height)
    (hin : t = .keccak → ∀ c (hc : c < out.size), keccakIn ≤ c → c < keccakOut →
      out[c].isEmpty) :
    t.fill ctx out = out.mapFinIdx fun c w _ ↦
      if w.isEmpty then w
      else specColumn t ((rowsOf (powIndex κ) img logSize steps).tabs.getD t.index #[]) h c := by
  have hR : (rowsOf (powIndex κ) img logSize steps).tabs.getD t.index #[] =
      ((entriesOf (powIndex κ) img logSize steps).tabs.getD t.index #[]).map
        (Entry.row (powIndex κ) img) := by
    rw [rowsOf_tabs]
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
    cases (entriesOf (powIndex κ) img logSize steps).tabs[t.index]? <;> simp
  have hop := entriesOf_opcode (powIndex κ) img logSize steps t.index
  rw [hR]
  generalize (entriesOf (powIndex κ) img logSize steps).tabs.getD t.index #[] = es at hrel hop
  have hopx : ∀ x (hx : x < es.size), opTableIdx es[x].step.ins.opcode = t.index :=
    fun x hx ↦ hop _ (Array.getElem_mem hx)
  have hzero : ∀ c, t ≠ .keccak → t.padding.getD c 0 = 0 := by
    intro c hk
    cases t <;> first | exact absurd rfl hk | simp [TableKind.padding,
      Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
  cases t with
  | arith isXor =>
    obtain ⟨hsz, hrows⟩ := hrel
    unfold TableKind.fill
    cases isXor <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hsz hrows ⊢ <;>
    · apply runs_spec ctx 15 _ _ _ (colsBlock_writesRows _ _) out hsize hout
      intro c hcc _
      rw [hsz, specColumn, ite_eq_right (by simp)]
      refine target_tableColumn _ es _ _ _ h c hh (fun x hx ↦ ?_) (hpad ▸ hzero c (by simp))
      have hx' := hx
      rw [← hsz] at hx'
      rw [getD_of_lt hx' default, arithRow_eq ctx img hc _ _ (hrows x hx' hx)]
      have := hopx x hx
      cases hk : es[x].step.ins.opcode <;> simp_all [opTableIdx, TableKind.index]
  | set =>
    obtain ⟨hsz, hrows⟩ := hrel
    unfold TableKind.fill
    apply runs_spec ctx 8 _ _ _ (colsBlock_writesRows _ _) out hsize hout
    intro c hcc _
    rw [hsz, specColumn, ite_eq_right (by simp)]
    refine target_tableColumn _ es _ _ _ h c hh (fun x hx ↦ ?_) (hpad ▸ hzero c (by simp))
    have hx' : x < ctx.trace.set.size := hsz ▸ hx
    rw [getD_of_lt hx' default, setRowOf_eq ctx img hc _ _ (hrows x hx' hx)]
    have := hopx x hx
    cases hk : es[x].step.ins.opcode <;> simp_all [opTableIdx, TableKind.index]
  | deref =>
    obtain ⟨hsz, hrows⟩ := hrel
    unfold TableKind.fill
    apply runs_spec ctx 15 _ _ _ (colsBlock_writesRows _ _) out hsize hout
    intro c hcc _
    rw [hsz, specColumn, ite_eq_right (by simp)]
    refine target_tableColumn _ es _ _ _ h c hh (fun x hx ↦ ?_) (hpad ▸ hzero c (by simp))
    have hx' : x < ctx.trace.deref.size := hsz ▸ hx
    rw [getD_of_lt hx' default, derefRow_eq ctx img hc _ _ (hrows x hx' hx)]
    have := hopx x hx
    cases hk : es[x].step.ins.opcode <;> simp_all [opTableIdx, TableKind.index]
  | jump =>
    obtain ⟨hsz, hrows⟩ := hrel
    unfold TableKind.fill
    apply runs_spec ctx 14 _ _ _ (jumpBlock_writesRows ctx) out hsize hout
    intro c hcc _
    rw [hsz, specColumn, ite_eq_right (by simp)]
    refine target_tableColumn _ es _ _ _ h c hh (fun x hx ↦ ?_) (hpad ▸ hzero c (by simp))
    have hx' : x < ctx.trace.jump.size := hsz ▸ hx
    rw [getD_of_lt hx' default, jumpRowW_eq ctx img hc _ _ (hrows x hx' hx)]
    have := hopx x hx
    cases hk : es[x].step.ins.opcode <;> simp_all [opTableIdx, TableKind.index]
  | keccak =>
    obtain ⟨hsz, hrows⟩ := hrel
    unfold TableKind.fill
    apply runs_spec ctx keccakN _ _ _ (keccakBlock_writesRows ctx) out hsize hout
    intro c hcc hne
    have hnin : ¬ (keccakIn ≤ c ∧ c < keccakOut) := fun ⟨h₁, h₂⟩ ↦ by
      have := hin rfl c hcc h₁ h₂; simp_all
    have hrow : ∀ x (hx : x < es.size),
        (keccakRow ctx (ctx.trace.keccak.getD x default) (ctx.keccakInput x)
          (keccakF1600 (ctx.keccakInput x))).getD c 0 =
          (Entry.row (powIndex κ) img es[x]).getD c 0 := by
      intro x hx
      have hx' : x < ctx.trace.keccak.size := hsz ▸ hx
      obtain ⟨hk, hlanes⟩ := hrows x hx' hx
      rw [getD_of_lt hx' default]
      refine keccakRow_getD ctx img hc _ _ hk ?_ _ ?_ c hnin
      · have := hopx x hx
        cases hk : es[x].step.ins.opcode <;> simp_all [opTableIdx, TableKind.index]
      · unfold FillCtx.keccakInput
        apply Vector.ext
        intro l hl
        rw [Vector.getElem_ofFn, hlanes ⟨l, hl⟩]
        simp [Keccak.lane, Array.getD_eq_getD_getElem?, hl]
    rw [hsz, specColumn, hpad]
    by_cases ho : keccakOut ≤ c ∧ c < keccakInw
    · rw [ite_eq_left ⟨rfl, ho⟩]
      exact target_keccakOutColumn _ es _ _ h c hh ho hrow
    · rw [ite_eq_right (by simp [ho])]
      refine target_tableColumn _ es _ _ _ h c hh hrow ?_
      simp only [TableKind.padding, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
      split
      · simp
      · rfl

/-! ## A column depends on its own window only -/

/-- **A column of `runs`** is the same for any windows that give it one: it depends on no other window. -/
theorem runs_getD_congr (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N) (row : Nat → Array K)
    (hf : WritesRows row nRows f) {out out' : Array (Array K)} (hs : out.size = N) (hs' : out'.size = N)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height)
    (hout' : ∀ c (hc : c < out'.size), out'[c].isEmpty ∨ out'[c].size = ctx.height) {c : Nat} (hc : c < N)
    (hn : (out.getD c #[]).isEmpty = false) (hn' : (out'.getD c #[]).isEmpty = false) :
    (ctx.runs N nRows f out).getD c #[] = (ctx.runs N nRows f out').getD c #[] := by
  rw [runs_eq ctx N nRows f row hf out hs hout, runs_eq ctx N nRows f row hf out' hs' hout']
  have h1 : c < out.size := hs ▸ hc
  have h2 : c < out'.size := hs' ▸ hc
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2,
    Option.getD_some] at hn hn'
  have e1 : out[c] ≠ #[] := fun e => by simp [e] at hn
  have e2 : out'[c] ≠ #[] := fun e => by simp [e] at hn'
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_mapFinIdx, Array.getElem?_eq_getElem h1,
    Array.getElem?_eq_getElem h2, e1, e2]

/-- **A column of `runs`** that has a window is of the height. -/
theorem runs_getD_size (ctx : FillCtx) (N nRows : Nat) (f : Nat → Nat → Buf N → Buf N) (row : Nat → Array K)
    (hf : WritesRows row nRows f) {out : Array (Array K)} (hs : out.size = N)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height) {c : Nat} (hc : c < N)
    (hn : (out.getD c #[]).isEmpty = false) : ((ctx.runs N nRows f out).getD c #[]).size = ctx.height := by
  rw [runs_eq ctx N nRows f row hf out hs hout]
  have h1 : c < out.size := hs ▸ hc
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1, Option.getD_some] at hn
  have e1 : out[c] ≠ #[] := fun e => by simp [e] at hn
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_mapFinIdx, Array.getElem?_eq_getElem h1, e1]

/-- **A column of a table's fill** that has a window is of the height. -/
theorem fill_getD_size (t : TableKind) (ctx : FillCtx) {out : Array (Array K)}
    (hs : out.size = t.nCommittedColumns)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height) {c : Nat}
    (hc : c < t.nCommittedColumns) (hn : (out.getD c #[]).isEmpty = false) :
    ((t.fill ctx out).getD c #[]).size = ctx.height := by
  cases t with
  | arith isXor => exact runs_getD_size ctx 15 _ _ _ (colsBlock_writesRows _ _) hs hout hc hn
  | set => exact runs_getD_size ctx 8 _ _ _ (colsBlock_writesRows _ _) hs hout hc hn
  | deref => exact runs_getD_size ctx 15 _ _ _ (colsBlock_writesRows _ _) hs hout hc hn
  | jump => exact runs_getD_size ctx 14 _ _ _ (jumpBlock_writesRows ctx) hs hout hc hn
  | keccak => exact runs_getD_size ctx keccakN _ _ _ (keccakBlock_writesRows ctx) hs hout hc hn

/-- **A column of a table's fill** is the same for any windows that give it one. -/
theorem fill_getD_congr (t : TableKind) (ctx : FillCtx) {out out' : Array (Array K)}
    (hs : out.size = t.nCommittedColumns) (hs' : out'.size = t.nCommittedColumns)
    (hout : ∀ c (hc : c < out.size), out[c].isEmpty ∨ out[c].size = ctx.height)
    (hout' : ∀ c (hc : c < out'.size), out'[c].isEmpty ∨ out'[c].size = ctx.height) {c : Nat}
    (hc : c < t.nCommittedColumns) (hn : (out.getD c #[]).isEmpty = false)
    (hn' : (out'.getD c #[]).isEmpty = false) :
    (t.fill ctx out).getD c #[] = (t.fill ctx out').getD c #[] := by
  cases t with
  | arith isXor =>
    exact runs_getD_congr ctx 15 _ _ _ (colsBlock_writesRows _ _) hs hs' hout hout' hc hn hn'
  | set => exact runs_getD_congr ctx 8 _ _ _ (colsBlock_writesRows _ _) hs hs' hout hout' hc hn hn'
  | deref => exact runs_getD_congr ctx 15 _ _ _ (colsBlock_writesRows _ _) hs hs' hout hout' hc hn hn'
  | jump => exact runs_getD_congr ctx 14 _ _ _ (jumpBlock_writesRows ctx) hs hs' hout hout' hc hn hn'
  | keccak => exact runs_getD_congr ctx keccakN _ _ _ (keccakBlock_writesRows ctx) hs hs' hout hout' hc hn hn'

end ProverAsm.Model.Witness.Tables

end

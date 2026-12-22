module

public import ProverAsm.Bus.X64.LayoutTables.Tables.HFacts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts
public import ProverAsm.Bus.X64.LayoutTables.ContractForm

/-!
# `tables`' phase G: the facts at its cuts

Phase G's records (`GShape`): the five `Table`s done (`T5`, at the frames' 1176, 1032, 920, 88 and 1832), JUMP's
columns once `named` has run (872), JUMP's `Flushes` once `Flushes::default()` has run (280, the model's
`flushesJumpRs` built so far), and the forms the code holds on the frame for the next call (`GRecs.fs`: offset and
form). `GFacts` is `Stage` at those records, with `GP`: the result's buffer (ghost 22) and the columns `cols`
returned so far (ghosts from 31, `colsG`). The blocks the code is filling, which no record holds yet, are
`Stage`'s `pad`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-! ## The records -/

/-- The five `Table`s done before G: XOR, MUL, SET, DEREF, KECCAK. -/
structure T5 where
  xor : TableShape
  mul : TableShape
  set : TableShape
  deref : TableShape
  keccak : TableShape

def T5.blocks (t : T5) : List (BitVec 64 × Nat) :=
  t.xor.blocks ++ t.mul.blocks ++ t.set.blocks ++ t.deref.blocks ++ t.keccak.blocks

/-- The five `Table`s on the frame at `fr`. -/
def T5At (d : DataMem) (fr : BitVec 64) (t : T5) : Prop :=
  TableAt d (off fr 1176) (tab 0) t.xor ∧ TableAt d (off fr 1032) (tab 1) t.mul ∧
    TableAt d (off fr 920) (tab 2) t.set ∧ TableAt d (off fr 88) (tab 3) t.deref ∧
    TableAt d (off fr 1832) (tab 5) t.keccak

/-- What G has built at a cut: JUMP's columns (`named`), JUMP's `Flushes` so far, the forms on the frame, the
`Vec<Form>`s on the frame (offset, forms). -/
structure GRecs where
  named : Bool := false
  fl : Option FlushesRs := none
  fs : List (Nat × FormRs) := []
  vs : List (Nat × List FormRs) := []

/-- The memory of G's records. -/
structure GShape where
  t : T5
  cols : Buf
  names : List Buf
  fl : FlushesShape
  forms : List (Option Node)
  vecs : List FormsShape

/-- The blocks of the records `r` has. -/
def GShape.blocks (r : GRecs) (s : GShape) : List (BitVec 64 × Nat) :=
  (s.t.blocks ++ s.vecs.flatMap FormsShape.blocks) ++
    (if r.named then s.cols.block 24 ++ s.names.flatMap (·.block 1) else []) ++
    (if r.fl.isSome then s.fl.blocks else []) ++ s.forms.flatMap formBlocks

/-- A `Flushes`' two buffers below `2^63` bytes, as the `Flushes` methods' contracts need them. -/
abbrev FlCap (s : FlushesShape) : Prop := 24 * s.push.buf.cap < 2 ^ 63 ∧ 24 * s.pull.buf.cap < 2 ^ 63

/-- The `Vec<Form>`s `r` has on the frame at `fr`. -/
def VecsAt (r : GRecs) (d : DataMem) (fr : BitVec 64) (s : GShape) : Prop :=
  s.vecs.length = r.vs.length ∧
    ∀ i (h : i < r.vs.length) (h' : i < s.vecs.length), FormsAt d (off fr r.vs[i].1) r.vs[i].2 s.vecs[i]

/-- G's records on the frame at `fr`: the five `Table`s and the `Vec<Form>`s, JUMP's columns, JUMP's `Flushes`,
the forms. -/
def GAt (r : GRecs) (d : DataMem) (fr : BitVec 64) (s : GShape) : Prop :=
  (T5At d fr s.t ∧ VecsAt r d fr s) ∧ (r.named = true → ColumnsAt d (off fr 872) jumpColumnsRs s.cols s.names) ∧
    (∀ f, r.fl = some f → FlushesAt d (off fr 280) f s.fl ∧ FlCap s.fl) ∧ s.forms.length = r.fs.length ∧
    ∀ i (h : i < r.fs.length) (h' : i < s.forms.length), FormAt d (off fr r.fs[i].1) r.fs[i].2 s.forms[i]

/-- The frame's records `r` has (offset, bytes): the five `Table`s, JUMP's columns, JUMP's `Flushes`, the forms, the
`Vec<Form>`s. -/
def GRecs.recs (r : GRecs) : List (Nat × Nat) :=
  [(1176, 104), (1032, 104), (920, 104), (88, 104), (1832, 104)] ++ (if r.named then [(872, 24)] else []) ++
    (if r.fl.isSome then [(280, 48)] else []) ++ r.fs.map (fun f => (f.1, 24)) ++ r.vs.map fun v => (v.1, 24)

/-! ## The facts -/

/-- `flushes_jump`'s columns, as its two `cols` return them: `pc`, `fp`, `o_c`, `o_d`, `o_f`, `v_cond`, `v_pc`,
`v_fp`, `b`, then `cnt_c`, `cnt_d`, `cnt_f`, `cnt_bc`, `w`. -/
def colsG : List Nat :=
  cols jumpColumnsRs ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "b", "cnt_c", "cnt_d", "cnt_f",
    "cnt_bc", "w"]

theorem colsG_eq : colsG = [0, 1, 2, 3, 4, 5, 6, 7, 13, 8, 9, 10, 11, 12] := by decide

/-- The ghosts at G's cuts: the result's buffer, and the first `n` columns (ghosts from 31). -/
def GP (n : Nat) (g : Nat → BitVec 64) : Prop :=
  ResultBuf g ∧ ∀ i < n, g (31 + i) = BitVec.ofNat 64 (colsG.getD i 0)

/-- The blocks the code is filling: `malloc`'s, nonzero and 8-aligned. -/
def PadOk (pad : List (BitVec 64 × Nat)) : Prop := ∀ x ∈ pad, x.1 ≠ 0 ∧ x.1.toNat % 8 = 0

/-- **G's facts** in `d`: `Stage` at the records `r`, with the first `n` columns in their ghosts, the blocks `pad`
new besides (`PadOk`). -/
def GFacts [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Nat) (r : GRecs)
    (pad : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Stage rt σ0 m0 (GP n) (fun g s => (g 22, 624) :: s.blocks r) (GAt r) pad g d ∧ PadOk pad

/-- After a `malloc` of `n` bytes, its result the ghost `j`: null, or a new block of `n` bytes, 8-aligned, besides
`pad`. -/
def GMal [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (c : Nat) (r : GRecs)
    (pad : List (BitVec 64 × Nat)) (j n : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g j = 0 ∧ GFacts rt σ0 m0 c r pad g d) ∨
    (g j ≠ 0 ∧ (g j).toNat % 8 = 0 ∧ GFacts rt σ0 m0 c r (pad ++ [(g j, n)]) g d)

/-! ## Tables of names -/

/-- **A table of `&str`s at the label `l`**, its pairs `RefTableAt`'s and its names' bytes a table list's: the
`&str`s `xs` at their labels' addresses. -/
theorem strsAt_ref [Kraken.Labels] {σ : RtState} {S : Nat} {l : Label} {names rod : List (Label × List UInt8)}
    {xs : List String} {m : MachineData} (hr : RefTableAt σ S l (strRefs names) m)
    (hT : Statement.TablesAt m S rod) (hsub : ∀ t ∈ names, t ∈ rod)
    (hb : names.map (·.2) = xs.map (·.toUTF8.toList)) (hn : names.map (·.2.length) = xs.map (·.utf8ByteSize)) :
    StrsAt m.dmem (Kraken.label! l).toBitVec xs (names.map fun t => (Kraken.label! t.1).toBitVec) := by
  have hlen : names.length = xs.length := by simpa using congrArg List.length hb
  refine ⟨by simp [hlen], fun i hi hi' => ?_⟩
  have hi0 : i < names.length := by omega
  have e1 : names[i].2 = xs[i].toUTF8.toList := by
    have := congrArg (fun L => L[i]?) hb
    simpa [List.getElem?_map, hi, hi0] using this
  have e2 : names[i].2.length = xs[i].utf8ByteSize := by
    have := congrArg (fun L => L[i]?) hn
    simpa [List.getElem?_map, hi, hi0] using this
  obtain ⟨h1, h2⟩ := hr.2.2.2 i (by simp [strRefs, hi0])
  simp only [strRefs, List.getElem_map] at h1 h2
  rw [e2] at h2
  refine ⟨by simpa using h1, h2, ?_⟩
  simp only [List.getElem_map]
  rw [← e1]
  exact (hT names[i] (hsub _ (List.getElem_mem hi0))).1

/-- `JUMP_COLUMNS`' names, as `named` and the two `cols` read them. -/
theorem jumpColumnNames_utf8 :
    jumpColumnNames.map (·.2) = jumpColumnsRs.map (·.toUTF8.toList) ∧
      jumpColumnNames.map (·.2.length) = jumpColumnsRs.map (·.utf8ByteSize) := by
  decide +kernel

/-! ## The records across a step -/

theorem T5At.move {d d' : DataMem} {fr : BitVec 64} {t : T5} (h : T5At d fr t) (hb : Agree d d' t.blocks)
    (hr : ∀ o ∈ [1176, 1032, 920, 88, 1832], Same d d' (off fr o) (off fr o) 104) : T5At d' fr t := by
  obtain ⟨h0, h1, h2, h3, h5⟩ := h
  have hm : ∀ {l : List (BitVec 64 × Nat)}, (∀ x ∈ l, x ∈ t.blocks) → Agree d d' l := fun hl => hb.mono hl
  unfold T5.blocks at hm
  exact ⟨h0.move (hr 1176 (by simp)) (hm fun x hx => by simp [hx]),
    h1.move (hr 1032 (by simp)) (hm fun x hx => by simp [hx]),
    h2.move (hr 920 (by simp)) (hm fun x hx => by simp [hx]),
    h3.move (hr 88 (by simp)) (hm fun x hx => by simp [hx]),
    h5.move (hr 1832 (by simp)) (hm fun x hx => by simp [hx])⟩

/-- **G's records carried** by a change that keeps their frame bytes and their blocks. -/
theorem GAt.move {r : GRecs} {d d' : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s)
    (hb : Agree d d' (s.blocks r)) (hr : ∀ q ∈ r.recs, Same d d' (off fr q.1) (off fr q.1) q.2) :
    GAt r d' fr s := by
  obtain ⟨⟨ht, hvl, hvs⟩, hc, hf, hl, hfs⟩ := h
  have hm : ∀ {l : List (BitVec 64 × Nat)}, (∀ x ∈ l, x ∈ s.blocks r) → Agree d d' l := fun hl => hb.mono hl
  refine ⟨⟨ht.move (hm fun x hx => by simp [GShape.blocks, hx]) fun o ho => hr (o, 104) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [GRecs.recs]), hvl, fun i h h' => ?_⟩, fun hn => ?_,
    fun f hfl => ?_, hl, fun i h h' => ?_⟩
  · refine (hvs i h h').move (hr (r.vs[i].1, 24) (by
      simp only [GRecs.recs, List.mem_append, List.mem_map]
      exact .inr ⟨r.vs[i], List.getElem_mem h, rfl⟩)) (hm fun x hx => ?_)
    have : x ∈ s.vecs.flatMap FormsShape.blocks := List.mem_flatMap.mpr ⟨_, List.getElem_mem h', hx⟩
    simp only [GShape.blocks, List.mem_append]
    tauto
  · exact (hc hn).move (hr (872, 24) (by simp [GRecs.recs, hn])) (hm fun x hx => by
      simp only [GShape.blocks, hn, ite_true, List.mem_append] at hx ⊢; tauto)
  · have hs : r.fl.isSome = true := by rw [hfl]; rfl
    exact ⟨(hf f hfl).1.move (hr (280, 48) (by simp [GRecs.recs, hs])) (hm fun x hx => by
      simp only [GShape.blocks, hs, ite_true, List.mem_append]; tauto), (hf f hfl).2⟩
  · refine (hfs i h h').move (hr (r.fs[i].1, 24) (by
      simp only [GRecs.recs, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨r.fs[i], List.getElem_mem h, rfl⟩))) (hm fun x hx => ?_)
    simp only [GShape.blocks, List.mem_append, List.mem_flatMap]
    exact .inr ⟨s.forms[i], List.getElem_mem h', hx⟩

end

end ProverAsm.Bus.X64.LayoutTables.Tables

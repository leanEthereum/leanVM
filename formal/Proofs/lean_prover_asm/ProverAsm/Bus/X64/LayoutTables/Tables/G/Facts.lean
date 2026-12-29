module

public import ProverAsm.Bus.X64.LayoutTables.Tables.HFacts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts
public import ProverAsm.Bus.X64.LayoutTables.ContractForm

/-!
# `tables`' phases F and G: the facts at their cuts

The records (`GShape`) of a phase that builds a `Table` (F, G): the `Table`s done (`GRecs.ts`; G's five at the
frame's 1176, 1032, 920, 88 and 1832), the columns once `named` has run (G: JUMP's at 872), the `Flushes` once
`Flushes::default()` has run (G: at 280, the model's `flushesJumpRs` built so far), and the forms the code holds on
the frame for the next call (`GRecs.fs`: offset and form). `GFacts` is `Stage` at those records, with `GP`: the
result's buffer (ghost 22) and the columns `cols` returned so far (ghosts from 31, `GRecs.cl`). The blocks the code
is filling, which no record holds yet, are `Stage`'s `pad`. `GRecs`' defaults are G's layout.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- A `Flushes`' two buffers below `2^63` bytes, as the `Flushes` methods' contracts need them. -/
abbrev FlCap (s : FlushesShape) : Prop := 24 * s.push.buf.cap < 2 ^ 63 ∧ 24 * s.pull.buf.cap < 2 ^ 63

/-- A byte of the caller's is still data memory after calls that release at most the runtime's memory. -/
theorem Mine.getRt {σ0 : RtState} {S : Nat} {m0 : MachineData} {a : BitVec 64} (h : Mine σ0 S m0 a)
    {d' : DataMem} (hk : KeptRel (rtRel σ0.own) m0.dmem d') : (d'.get? a).isSome :=
  hk.getRt h.not_own0 h.1

/-! ## The records -/

/-- The `Table`s done before G (frame offset, index in `tablesRs`): XOR, MUL, SET, DEREF, KECCAK. -/
def tsG : List (Nat × Nat) := [(1176, 0), (1032, 1), (920, 2), (88, 3), (1832, 5)]

/-- `flushes_jump`'s columns, as its two `cols` return them: `pc`, `fp`, `o_c`, `o_d`, `o_f`, `v_cond`, `v_pc`,
`v_fp`, `b`, then `cnt_c`, `cnt_d`, `cnt_f`, `cnt_bc`, `w`. -/
def colsG : List Nat :=
  cols jumpColumnsRs ["pc", "fp", "o_c", "o_d", "o_f", "v_cond", "v_pc", "v_fp", "b", "cnt_c", "cnt_d", "cnt_f",
    "cnt_bc", "w"]

theorem colsG_eq : colsG = [0, 1, 2, 3, 4, 5, 6, 7, 13, 8, 9, 10, 11, 12] := by decide

/-- The `Table`s' blocks. -/
def tabsBlocks (t : List TableShape) : List (BitVec 64 × Nat) := t.flatMap TableShape.blocks

/-- The `Table`s `ts` (frame offset, index in `tablesRs`) on the frame at `fr`. -/
def TabsAt (d : DataMem) (fr : BitVec 64) (ts : List (Nat × Nat)) (t : List TableShape) : Prop :=
  t.length = ts.length ∧ ∀ i (h : i < ts.length) (h' : i < t.length), TableAt d (off fr ts[i].1) (tab ts[i].2) t[i]

/-- What a phase from F on has built at a cut. The phase's layout: the `Table`s done (`ts`), the offset `co` of the
columns `named` returns (the names `cn`), the offset `fo` of the `Flushes` under construction, the columns `cl`
`cols` returns (`GP`). What it holds: the columns (`named`), the `Flushes` so far, the forms on the frame, the
`Vec<Form>`s on the frame (offset, forms), and the frame offsets `hz` whose form or vector's forms have height `0`
(the height word `concat` and `add` read); whether the result's buffer is there yet (`buf`: from phase D's
`malloc(624)` on). When `cpo` is `some p`, the columns' header is split: their capacity at
`co`, their pointer at `p`, their length kept elsewhere (`ColumnsSplitAt`; phase B's KECCAK columns). The defaults
are G's (`flushes_jump`). -/
structure GRecs where
  ts : List (Nat × Nat) := tsG
  co : Nat := 872
  cn : List String := jumpColumnsRs
  cpo : Option Nat := none
  fo : Nat := 280
  cl : List Nat := colsG
  named : Bool := false
  fl : Option FlushesRs := none
  fs : List (Nat × FormRs) := []
  vs : List (Nat × List FormRs) := []
  hz : List Nat := []
  buf : Bool := true

/-- The result's buffer (ghost 22) as a block, once it is there. -/
@[simp] def GRecs.rb (r : GRecs) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) := if r.buf then [(g 22, 624)] else []

theorem GRecs.rb_eq {r : GRecs} {g g' : Nat → BitVec 64} (h : g' 22 = g 22) : r.rb g' = r.rb g := by
  simp only [GRecs.rb, h]

theorem GRecs.rb_true {r : GRecs} (h : r.buf = true) (g : Nat → BitVec 64) : r.rb g = [(g 22, 624)] := by
  simp only [GRecs.rb, h, ite_true]

theorem GRecs.rb_of {r r' : GRecs} (h : r'.buf = r.buf) (g : Nat → BitVec 64) : r'.rb g = r.rb g := by
  simp only [GRecs.rb, h]

/-- The memory of the records. -/
structure GShape where
  t : List TableShape
  cols : Buf
  names : List Buf
  fl : FlushesShape
  forms : List (Option Node)
  vecs : List FormsShape

/-- The blocks of the records `r` has. -/
def GShape.blocks (r : GRecs) (s : GShape) : List (BitVec 64 × Nat) :=
  (tabsBlocks s.t ++ s.vecs.flatMap FormsShape.blocks) ++
    (if r.named then s.cols.block 24 ++ s.names.flatMap (·.block 1) else []) ++
    (if r.fl.isSome then s.fl.blocks else []) ++ s.forms.flatMap formBlocks

/-- The `Vec<Form>`s `r` has on the frame at `fr`, those at an offset of `hz` holding forms of height `0`. -/
def VecsAt (r : GRecs) (d : DataMem) (fr : BitVec 64) (s : GShape) : Prop :=
  s.vecs.length = r.vs.length ∧
    ∀ i (h : i < r.vs.length) (h' : i < s.vecs.length), FormsAt d (off fr r.vs[i].1) r.vs[i].2 s.vecs[i] ∧
      (r.vs[i].1 ∈ r.hz → HeightsAt d s.vecs[i].buf.ptr r.vs[i].2.length 0)

/-- A `Vec<String>` holding the names `cs` whose capacity is at `ac` and pointer at `ap`, its length `cs.length`
kept elsewhere (a register); the buffer `b`, each name in its buffer `names[i]`. -/
def ColumnsSplitAt (d : DataMem) (ac ap : BitVec 64) (cs : List String) (b : Buf) (names : List Buf) : Prop :=
  (UsizeAt d ac b.cap ∧ UsizeAt d ap b.ptr.toNat ∧ cs.length ≤ b.cap ∧ b.cap < 2 ^ 63 ∧ b.ptr ≠ 0 ∧
    b.ptr.toNat % 8 = 0) ∧ names.length = cs.length ∧
    ∀ i (h : i < cs.length) (h' : i < names.length), StringAt d (off b.ptr (24 * i)) names[i] cs[i]

/-- The columns of `r` on the frame at `fr`: a `Vec<String>` at `co`, or split (`cpo`). -/
def GRecs.ColsAt (r : GRecs) (d : DataMem) (fr : BitVec 64) (s : GShape) : Prop :=
  match r.cpo with
  | none => ColumnsAt d (off fr r.co) r.cn s.cols s.names
  | some p => ColumnsSplitAt d (off fr r.co) (off fr p) r.cn s.cols s.names

/-- The frame bytes of the columns' header (offset, bytes). -/
def GRecs.colRecs (r : GRecs) : List (Nat × Nat) :=
  match r.cpo with
  | none => [(r.co, 24)]
  | some p => [(r.co, 8), (p, 8)]

/-- The records on the frame at `fr`: the `Table`s and the `Vec<Form>`s, the columns, the `Flushes`, the forms, those
at an offset of `hz` of height `0`. -/
def GAt (r : GRecs) (d : DataMem) (fr : BitVec 64) (s : GShape) : Prop :=
  (TabsAt d fr r.ts s.t ∧ VecsAt r d fr s) ∧ (r.named = true → r.ColsAt d fr s) ∧
    (∀ f, r.fl = some f → FlushesAt d (off fr r.fo) f s.fl ∧ FlCap s.fl) ∧ s.forms.length = r.fs.length ∧
    ∀ i (h : i < r.fs.length) (h' : i < s.forms.length), FormAt d (off fr r.fs[i].1) r.fs[i].2 s.forms[i] ∧
      (r.fs[i].1 ∈ r.hz → HeightsAt d (off fr r.fs[i].1) 1 0)

/-- The frame's records `r` has (offset, bytes): the `Table`s, the columns, the `Flushes`, the forms, the
`Vec<Form>`s. -/
def GRecs.recs (r : GRecs) : List (Nat × Nat) :=
  r.ts.map (fun q => (q.1, 104)) ++ (if r.named then r.colRecs else []) ++
    (if r.fl.isSome then [(r.fo, 48)] else []) ++ r.fs.map (fun f => (f.1, 24)) ++ r.vs.map fun v => (v.1, 24)

/-! ## The facts -/

/-- The ghosts at the cuts: the result's buffer once it is there (`buf`; before, ghost 22 is `0`, the base of the
cuts' empty region 6), and the first `n` columns of `cl` (ghosts from 31). -/
def GP (buf : Bool) (cl : List Nat) (n : Nat) (g : Nat → BitVec 64) : Prop :=
  (if buf then ResultBuf g else g 22 = 0) ∧ ∀ i < n, g (31 + i) = BitVec.ofNat 64 (cl.getD i 0)

/-- The blocks the code is filling: `malloc`'s, nonzero and 8-aligned. -/
def PadOk (pad : List (BitVec 64 × Nat)) : Prop := ∀ x ∈ pad, x.1 ≠ 0 ∧ x.1.toNat % 8 = 0

/-- **G's facts** in `d`: `Stage` at the records `r` and the result's buffer once it is there, with the first `n`
columns in their ghosts, the blocks `pad` new besides (`PadOk`). -/
def GFacts [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (n : Nat) (r : GRecs)
    (pad : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Stage rt σ0 m0 (GP r.buf r.cl n) (fun g s => r.rb g ++ s.blocks r) (GAt r) pad g d ∧ PadOk pad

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
  exact (hT names[i] (hsub _ (List.getElem_mem hi0))).1.1

/-- `JUMP_COLUMNS`' names, as `named` and the two `cols` read them. -/
theorem jumpColumnNames_utf8 :
    jumpColumnNames.map (·.2) = jumpColumnsRs.map (·.toUTF8.toList) ∧
      jumpColumnNames.map (·.2.length) = jumpColumnsRs.map (·.utf8ByteSize) := by
  decide +kernel

/-- `DEREF_COLUMNS`' names, as `named` and the two `cols` read them. -/
theorem derefColumnNames_utf8 :
    derefColumnNames.map (·.2) = derefColumnsRs.map (·.toUTF8.toList) ∧
      derefColumnNames.map (·.2.length) = derefColumnsRs.map (·.utf8ByteSize) := by
  decide +kernel

/-- `SET_COLUMNS`' names, as `named` and the two `cols` read them. -/
theorem setColumnNames_utf8 :
    setColumnNames.map (·.2) = setColumnsRs.map (·.toUTF8.toList) ∧
      setColumnNames.map (·.2.length) = setColumnsRs.map (·.utf8ByteSize) := by
  decide +kernel

/-! ## The records across a step -/

/-- **A vector's heights carried** by a change that keeps its blocks. -/
theorem HeightsAt.move_forms {d d' : DataMem} {a : BitVec 64} {fs : List FormRs} {s : FormsShape} {H : Nat}
    (hf : FormsAt d a fs s) (hg : Agree d d' s.blocks) (hh : HeightsAt d s.buf.ptr fs.length H) :
    HeightsAt d' s.buf.ptr fs.length H := fun i hi => by
  obtain ⟨h, hu, hle⟩ := hh i hi
  refine ⟨h, UsizeAt.move hu fun j hj => ?_, hle⟩
  obtain ⟨r, hr, hin⟩ := Buf.inElem (size := 24) (j := 8 + j) hf.1.2.2.2.1 hi (by omega)
  have := hg _ ⟨r, List.mem_append_left _ hr, hin⟩
  simpa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] using this

/-- **A form's height carried** by a change that keeps or moves its 24 bytes. -/
theorem HeightsAt.move_one {d d' : DataMem} {a a' : BitVec 64} {H : Nat} (hh : HeightsAt d a 1 H)
    (hs : Same d d' a a' 24) : HeightsAt d' a' 1 H := fun i hi => by
  obtain ⟨h, hu, hle⟩ := hh i hi
  obtain rfl : i = 0 := by omega
  exact ⟨h, UsizeAt.move hu (hs.sub (k := 8) (m := 8) (by omega)), hle⟩

/-- **A vector's heights from its forms'**. -/
theorem HeightsAt.of_ones {d : DataMem} {a : BitVec 64} {n H : Nat} (h : ∀ i < n, HeightsAt d (off a (24 * i)) 1 H) :
    HeightsAt d a n H := fun i hi => by
  obtain ⟨x, hu, hx⟩ := h i hi 0 (by decide)
  exact ⟨x, by simpa [off, BitVec.add_assoc, ← BitVec.ofNat_add] using hu, hx⟩

/-- **Split columns carried**: their two header words moved, the buffer's and the names' blocks unchanged. -/
theorem ColumnsSplitAt.move {d d' : DataMem} {ac ap ac' ap' : BitVec 64} {cs : List String} {b : Buf}
    {names : List Buf} (h : ColumnsSplitAt d ac ap cs b names) (hc : Same d d' ac ac' 8) (hp : Same d d' ap ap' 8)
    (hb : Agree d d' (b.block 24 ++ names.flatMap (·.block 1))) : ColumnsSplitAt d' ac' ap' cs b names := by
  obtain ⟨⟨h0, h8, hr⟩, hnl, hn⟩ := h
  exact ⟨⟨UsizeAt.move h0 hc, UsizeAt.move h8 hp, hr⟩, hnl, fun i hi hi' => (hn i hi hi').move
    (Same.of_agree (hb.mono fun r hr => List.mem_append_left _ hr) fun _ hj => Buf.inElem hr.1 hi hj)
    (hb.mono fun r hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hr⟩))⟩

/-- **A `Vec<String>` split**: its capacity and pointer copied to `ac` and `ap`, its blocks unchanged. -/
theorem ColumnsAt.split {d d' : DataMem} {a ac ap : BitVec 64} {cs : List String} {b : Buf} {names : List Buf}
    (h : ColumnsAt d a cs b names) (hc : Same d d' a ac 8) (hp : Same d d' (off a 8) ap 8)
    (hb : Agree d d' (b.block 24 ++ names.flatMap (·.block 1))) : ColumnsSplitAt d' ac ap cs b names := by
  obtain ⟨⟨h0, h8, -, hr⟩, hnl, hn⟩ := h
  exact ColumnsSplitAt.move ⟨⟨h0, h8, hr⟩, hnl, hn⟩ hc hp hb

theorem TabsAt.move {d d' : DataMem} {fr : BitVec 64} {ts : List (Nat × Nat)} {t : List TableShape}
    (h : TabsAt d fr ts t) (hb : Agree d d' (tabsBlocks t)) (hr : ∀ q ∈ ts, Same d d' (off fr q.1) (off fr q.1) 104) :
    TabsAt d' fr ts t :=
  ⟨h.1, fun i hi hi' => (h.2 i hi hi').move (hr _ (List.getElem_mem hi)) (hb.mono fun _ hx =>
    List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hx⟩)⟩

/-- `hz'` adds to `r`'s offsets of height `0` only offsets of no record. -/
def GRecs.HzOk (r : GRecs) (hz' : List Nat) : Prop :=
  ∀ o ∈ hz', o ∈ r.hz ∨ (∀ q ∈ r.fs, q.1 ≠ o) ∧ ∀ q ∈ r.vs, q.1 ≠ o

instance (r : GRecs) (hz' : List Nat) : Decidable (r.HzOk hz') := by unfold GRecs.HzOk; infer_instance

/-- **G's records with other offsets of height `0`**, none of them a new record's. -/
theorem GAt.setHz {r : GRecs} {d : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s) {hz : List Nat}
    (hok : r.HzOk hz) : GAt { r with hz := hz } d fr s := by
  obtain ⟨⟨h0, hvl, hvs⟩, h2, h3, h4, h5⟩ := h
  refine ⟨⟨h0, hvl, fun i hi hi' => ⟨(hvs i hi hi').1, fun hm => ?_⟩⟩, h2, h3, h4,
    fun i hi hi' => ⟨(h5 i hi hi').1, fun hm => ?_⟩⟩
  · rcases hok _ hm with h | ⟨-, h⟩
    · exact (hvs i hi hi').2 h
    · exact absurd rfl (h _ (List.getElem_mem hi))
  · rcases hok _ hm with h | ⟨h, -⟩
    · exact (h5 i hi hi').2 h
    · exact absurd rfl (h _ (List.getElem_mem hi))

/-- **G's records carried** by a change that keeps their frame bytes and their blocks. -/
theorem GAt.move {r : GRecs} {d d' : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s)
    (hb : Agree d d' (s.blocks r)) (hr : ∀ q ∈ r.recs, Same d d' (off fr q.1) (off fr q.1) q.2) :
    GAt r d' fr s := by
  obtain ⟨⟨ht, hvl, hvs⟩, hc, hf, hl, hfs⟩ := h
  have hm : ∀ {l : List (BitVec 64 × Nat)}, (∀ x ∈ l, x ∈ s.blocks r) → Agree d d' l := fun hl => hb.mono hl
  refine ⟨⟨ht.move (hm fun x hx => by simp [GShape.blocks, hx]) fun q hq => hr (q.1, 104) (by
      simp only [GRecs.recs, List.mem_append, List.mem_map]
      exact .inl (.inl (.inl (.inl ⟨q, hq, rfl⟩)))), hvl, fun i h h' => ?_⟩, fun hn => ?_,
    fun f hfl => ?_, hl, fun i h h' => ?_⟩
  · have hg : Agree d d' s.vecs[i].blocks := hm fun x hx => by
      have : x ∈ s.vecs.flatMap FormsShape.blocks := List.mem_flatMap.mpr ⟨_, List.getElem_mem h', hx⟩
      simp only [GShape.blocks, List.mem_append]
      tauto
    exact ⟨(hvs i h h').1.move (hr (r.vs[i].1, 24) (by
      simp only [GRecs.recs, List.mem_append, List.mem_map]
      exact .inr ⟨r.vs[i], List.getElem_mem h, rfl⟩)) hg, fun hz => HeightsAt.move_forms (hvs i h h').1 hg
          ((hvs i h h').2 hz)⟩
  · have hcb : Agree d d' (s.cols.block 24 ++ s.names.flatMap (·.block 1)) := hm fun x hx => by
      simp only [GShape.blocks, hn, ite_true, List.mem_append] at hx ⊢; tauto
    have hcr : ∀ q ∈ r.colRecs, Same d d' (off fr q.1) (off fr q.1) q.2 := fun q hq =>
      hr q (by simp only [GRecs.recs, hn, ite_true, List.mem_append]; exact .inl (.inl (.inl (.inr hq))))
    have hc' := hc hn
    unfold GRecs.ColsAt at hc' ⊢
    unfold GRecs.colRecs at hcr
    split at hc'
    · rename_i hcp
      simp only [hcp, List.mem_singleton, forall_eq] at hcr
      exact hc'.move hcr hcb
    · rename_i p hcp
      simp only [hcp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcr
      exact hc'.move hcr.1 hcr.2 hcb
  · have hs : r.fl.isSome = true := by rw [hfl]; rfl
    exact ⟨(hf f hfl).1.move (hr (r.fo, 48) (by simp [GRecs.recs, hs])) (hm fun x hx => by
      simp only [GShape.blocks, hs, ite_true, List.mem_append]; tauto), (hf f hfl).2⟩
  · have hs := hr (r.fs[i].1, 24) (by
      simp only [GRecs.recs, List.mem_append, List.mem_map]
      exact .inl (.inr ⟨r.fs[i], List.getElem_mem h, rfl⟩))
    refine ⟨(hfs i h h').1.move hs (hm fun x hx => ?_), fun hz => HeightsAt.move_one ((hfs i h h').2 hz) hs⟩
    simp only [GShape.blocks, List.mem_append, List.mem_flatMap]
    exact .inr ⟨s.forms[i], List.getElem_mem h', hx⟩

end

end ProverAsm.Bus.X64.LayoutTables.Tables

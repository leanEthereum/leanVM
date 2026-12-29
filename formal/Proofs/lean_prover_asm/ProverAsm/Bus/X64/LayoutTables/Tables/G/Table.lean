module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Vec
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.CutsTab
public import ProverAsm.Bus.X64.LayoutTables.Tables.HExit
public import ProverAsm.Bus.X64.LayoutTables.Tables.Drops

/-!
# `tables`' phases E and F: a `Table` built from the phase's records

A phase before G ends by moving its columns (`named`) and its `Flushes` into a `Table` on the frame. The code, from
cuts of G's shape (`cutG`, the ghosts of `CutsTab`):
- `g_tabMal`: a leaf that may move the columns and the `Flushes` to other frame offsets (`movedW`), then
  `malloc(24 · len)` for the padding, `len` the columns' length (a load the cut knows from the columns' record; the
  branch for `len = 0` is impossible);
- `g_tabNz`: the null test, the block among the blocks the code is filling (`TabB`);
- `g_tabSet`: `memset` of the padding's first `len - 1` elements (the branch for `len = 1` is impossible): `TabS`;
- `g_tabLast`: the last element a region (`TabL`);
- `g_table`: the leaf zeroes the last element and writes the `Table` at the frame's `to` (the columns copied, the
  padding's header, the `Flushes` copied, the opcode); the edge drops the last element's region. The `Table` is a
  record (`TabsAt`), the columns and the `Flushes` are not any more, and the records are the next phase's `r'`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier
open ProverX64V3Clmul.Verifier.LayoutTables

set_option Elab.async false

@[expose] public section

/-- The column count `len` (ghost 53) and the padding's bytes (54). -/
def TabG (len : Nat) (g : Nat → BitVec 64) : Prop := g 53 = BitVec.ofNat 64 len ∧ g 54 = BitVec.ofNat 64 (24 * len)

/-- After `malloc(24 · len)` for the padding (ghost 48): `GMal`. -/
def TabM [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (c : Nat) (r : GRecs) (len : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => GMal rt σ0 m0 c r [] 48 (24 * len) g d ∧ TabG len g

/-- The padding's block among the blocks the code is filling. -/
def TabB [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (c : Nat) (r : GRecs) (len : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => GFacts rt σ0 m0 c r [(g 48, 24 * len)] g d ∧ TabG len g

/-- After `memset`: the padding's first `len - 1` elements zero. -/
def TabS [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (c : Nat) (r : GRecs) (len : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => TabB rt σ0 m0 c r len g d ∧ BytesAt d.dmem (g 48) (List.replicate (24 * len - 24) 0)

/-- A region of the padding, base ghost `jb`, `o` bytes into the block: E's, F's and D's last element (ghost 55, 24
bytes before the block's end), C's whole block (ghost 48). -/
def TabL [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (c : Nat) (r : GRecs) (len jb o : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  fun g d => TabS rt σ0 m0 c r len g d ∧ g jb = g 48 + BitVec.ofNat 64 o

/-! ## Values -/

theorem binAdd64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

theorem binMul64 (a b : BitVec 64) : BinOp.apply .mul .W64 a b = a * b := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

theorem binSub64 (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]

/-- Adding `2 ^ 64 - 24`, 24 subtracted. -/
theorem add_neg24 {n : Nat} (hn : 24 ≤ n) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 18446744073709551592 = BitVec.ofNat 64 (n - 24) := by
  rw [show n = (n - 24) + 24 by omega, BitVec.ofNat_add, Nat.add_sub_cancel, BitVec.add_assoc,
    show BitVec.ofNat 64 24 + BitVec.ofNat 64 18446744073709551592 = 0#64 by decide, BitVec.add_zero]

theorem tabBytes_eval [Kraken.Labels] {env : Env} {o n : Nat} (h : env.load 0 o 8 = BitVec.ofNat 64 n) :
    (tabBytes o).eval env = BitVec.ofNat 64 (24 * n) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (env.load 0 o 8) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (env.load 0 o 8) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [binAdd64, binMul64, binMul64, h, BitVec.mul_assoc, ← BitVec.mul_add, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

theorem lastAt_eval [Kraken.Labels] {env : Env} {n : Nat} (h : env.vars 54 = BitVec.ofNat 64 (24 * n))
    (hn : 1 ≤ n) : lastAt.eval env = env.vars 48 + BitVec.ofNat 64 (24 * n - 24) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (BinOp.apply .add .W64 (env.vars 48)
    (env.vars 54)) = _
  rw [binAdd64, binAdd64, h, BitVec.add_comm, BitVec.add_assoc, add_neg24 (by omega)]

/-! ## Records -/

/-- **Split columns joined**: a `Vec<String>` whose capacity and pointer were kept apart (`ColumnsSplitAt`), the two
copied to `a'` and `a' + 8` and its length written at `a' + 16`, its blocks unchanged. -/
theorem ColumnsSplitAt.join {d d' : DataMem} {ac ap a' : BitVec 64} {cs : List String} {b : Buf} {names : List Buf}
    (h : ColumnsSplitAt d ac ap cs b names) (hc : Same d d' ac a' 8) (hp : Same d d' ap (off a' 8) 8)
    (hl : UsizeAt d' (off a' 16) cs.length) (hb : Agree d d' (b.block 24 ++ names.flatMap (·.block 1))) :
    ColumnsAt d' a' cs b names := by
  obtain ⟨⟨h0, h8, hle, hcap, hp0, hal⟩, hnl, hn⟩ := h
  exact ⟨⟨UsizeAt.move h0 hc, UsizeAt.move h8 hp, hl, hle, hcap, hp0, hal⟩, hnl, fun i hi hi' => (hn i hi hi').move
    (Same.of_agree (hb.mono fun r hr => List.mem_append_left _ hr) fun _ hj => Buf.inElem hle hi hj)
    (hb.mono fun r hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi', hr⟩))⟩

/-- The columns' header of `r` on the frame at `fr`, moved from `d` to `co` in `d'`: its 24 bytes copied, or, split
(`cpo`), its capacity and pointer copied and its length written. -/
def GRecs.ColsMoved (r : GRecs) (d d' : DataMem) (fr : BitVec 64) (co : Nat) : Prop :=
  match r.cpo with
  | none => Same d d' (off fr r.co) (off fr co) 24
  | some p => Same d d' (off fr r.co) (off fr co) 8 ∧ Same d d' (off fr p) (off fr (co + 8)) 8 ∧
      UsizeAt d' (off fr (co + 16)) r.cn.length

/-- **G's records with the columns and the `Flushes` moved**: the `Table`s kept, the columns' header at `co` (split
ones joined, `ColsMoved`), the `Flushes`' 48 bytes at `fo`, the blocks kept; no form or vector besides. -/
theorem GAt.moveCF {r : GRecs} {d d' : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s)
    (hn : r.named = true) {f : FlushesRs} (hf : r.fl = some f) (hfs : r.fs = []) (hvs : r.vs = [])
    (hb : Agree d d' (s.blocks r)) (ht : ∀ q ∈ r.ts, Same d d' (off fr q.1) (off fr q.1) 104) {co fo : Nat}
    (hc : r.ColsMoved d d' fr co) (hfl : Same d d' (off fr r.fo) (off fr fo) 48) :
    GAt { r with co := co, cpo := none, fo := fo } d' fr s := by
  obtain ⟨⟨ht0, hvl, -⟩, hcA, hfA, hl, -⟩ := h
  have hsub : ∀ {l : List (BitVec 64 × Nat)}, (∀ x ∈ l, x ∈ s.blocks r) → Agree d d' l := fun hl => hb.mono hl
  have hcb : Agree d d' (s.cols.block 24 ++ s.names.flatMap (·.block 1)) := hsub fun x hx => by
    simp only [GShape.blocks, hn, ite_true, List.mem_append] at hx ⊢; tauto
  have hcA' : ColumnsAt d' (off fr co) r.cn s.cols s.names := by
    have h1 := hcA hn
    unfold GRecs.ColsAt at h1
    unfold GRecs.ColsMoved at hc
    split at h1 <;> rename_i heq <;> simp only [heq] at hc
    · exact h1.move hc hcb
    · exact h1.join hc.1 (by rw [off_off]; exact hc.2.1) (by rw [off_off]; exact hc.2.2) hcb
  have hs : r.fl.isSome = true := by rw [hf]; rfl
  refine ⟨⟨ht0.move (hsub fun x hx => by simp [GShape.blocks, hx]) ht, hvl,
    fun i hi _ => absurd hi (by simp [hvs])⟩, fun _ => hcA', fun f' hf' => ?_, hl,
    fun i hi _ => absurd hi (by simp [hfs])⟩
  obtain rfl : f = f' := (Option.some.inj (hf'.symm.trans hf)).symm
  exact ⟨(hfA f hf).1.move hfl (hsub fun x hx => by
    simp only [GShape.blocks, hs, ite_true, List.mem_append]; tauto), (hfA f hf).2⟩

/-- **The `Table`s with one more.** -/
theorem TabsAt.snoc {d : DataMem} {fr : BitVec 64} {ts : List (Nat × Nat)} {t : List TableShape}
    (h : TabsAt d fr ts t) {o i : Nat} {x : TableShape} (hx : TableAt d (off fr o) (tab i) x) :
    TabsAt d fr (ts ++ [(o, i)]) (t ++ [x]) := by
  refine ⟨by simp [h.1], fun j hj hj' => ?_⟩
  simp only [List.length_append, List.length_singleton] at hj hj'
  rcases Nat.lt_or_ge j ts.length with h1 | h1
  · rw [List.getElem_append_left h1, List.getElem_append_left (show j < t.length by rw [h.1]; exact h1)]
    exact h.2 j h1 _
  · obtain rfl : j = ts.length := by omega
    rw [List.getElem_append_right (le_refl _), List.getElem_append_right (show t.length ≤ ts.length by rw [h.1])]
    simp only [Nat.sub_self, h.1, List.getElem_cons_zero]
    exact hx

/-- **The `Table`s in another order.** -/
theorem TabsAt.perm {d : DataMem} {fr : BitVec 64} {ts ts' : List (Nat × Nat)} {t : List TableShape}
    (h : TabsAt d fr ts t) (hp : ts.Perm ts') :
    ∃ t', TabsAt d fr ts' t' ∧ (tabsBlocks t').Perm (tabsBlocks t) := by
  have hF : List.Forall₂ (fun (q : Nat × Nat) x => TableAt d (off fr q.1) (tab q.2) x) ts t :=
    List.forall₂_iff_get.mpr ⟨h.1.symm, fun i h1 h2 => h.2 i h1 h2⟩
  obtain ⟨w, hw, hwp⟩ := List.perm_comp_forall₂ hp.symm hF
  obtain ⟨hwl, hwi⟩ := List.forall₂_iff_get.mp hw
  exact ⟨w, ⟨hwl.symm, fun i hi hi' => hwi i hi hi'⟩, hwp.flatMap_right _⟩

/-- **The columns, the `Flushes` and a padding a `Table`**: from records `r` whose columns are a `Vec<String>` at the
frame's `ot` and whose `Flushes` are at `ot + 48`, with the padding's header (`pad`'s length, the block `b`, the
length) at `ot + 24`, the padding `pad` in the block and the opcode at `ot + 96`, the records `r'`, the `Table` (index
`i` of `tablesRs`) among their `Table`s and the padding's block one of their blocks. -/
theorem GAt.toTable {r r' : GRecs} {d : DataMem} {fr : BitVec 64} {s : GShape} (h : GAt r d fr s)
    (hn : r.named = true) {f : FlushesRs} (hf : r.fl = some f) (hfs : r.fs = []) (hvs : r.vs = [])
    (hcpo : r.cpo = none) {ot i op : Nat} {pad : List E} {b : BitVec 64} (hco : r.co = ot) (hfo : r.fo = ot + 48)
    (htab : tab i = ⟨op, r.cn, pad, f⟩) (hl0 : pad.length ≠ 0) (hlen63 : pad.length < 2 ^ 63) (hb0 : b ≠ 0)
    (hb8 : b.toNat % 8 = 0)
    (hhd : UsizeAt d (off fr (ot + 24)) pad.length ∧ UsizeAt d (off fr (ot + 32)) b.toNat ∧
      UsizeAt d (off fr (ot + 40)) pad.length)
    (hpad : EsAt d b pad) (hop : UsizeAt d (off fr (ot + 96)) op) (hts' : r'.ts.Perm (r.ts ++ [(ot, i)]))
    (hn' : r'.named = false) (hf' : r'.fl = none) (hfs' : r'.fs = []) (hvs' : r'.vs = []) :
    ∃ s', GAt r' d fr s' ∧ (s.blocks r ++ [(b, 24 * pad.length)]).Perm (s'.blocks r') := by
  obtain ⟨⟨htA, hvl, -⟩, hcA, hfA, hfl, -⟩ := h
  have hsv : s.vecs = [] := List.eq_nil_of_length_eq_zero (by rw [hvl, hvs]; rfl)
  have hsf : s.forms = [] := List.eq_nil_of_length_eq_zero (by rw [hfl, hfs]; rfl)
  have hsome : r.fl.isSome = true := by rw [hf]; rfl
  have hcols : ColumnsAt d (off fr ot) r.cn s.cols s.names := by
    have h1 := hcA hn
    unfold GRecs.ColsAt at h1
    rw [hcpo, hco] at h1
    exact h1
  let x : TableShape := ⟨s.cols, s.names, ⟨pad.length, b⟩, s.fl⟩
  have hx : TableAt d (off fr ot) (tab i) x := by
    rw [htab]
    refine ⟨hcols, ⟨?_, ?_, ?_, le_rfl, hlen63, hb0, hb8⟩, hpad, ?_, ?_⟩
    · rw [off_off]; exact hhd.1
    · rw [off_off, off_off, show ot + 24 + 8 = ot + 32 by omega]; exact hhd.2.1
    · rw [off_off, off_off, show ot + 24 + 16 = ot + 40 by omega]; exact hhd.2.2
    · rw [off_off, ← hfo]; exact (hfA f hf).1
    · rw [off_off]; exact hop
  obtain ⟨t', ht', htp⟩ := (htA.snoc hx).perm hts'.symm
  refine ⟨⟨t', s.cols, s.names, s.fl, [], []⟩, ⟨⟨ht', by simp [hvs'], fun j hj => absurd hj (by simp [hvs'])⟩,
    fun h => absurd (hn'.symm.trans h) (by decide), fun f h => absurd (hf'.symm.trans h) (by simp),
    by simp [hfs'], fun j hj => absurd hj (by simp [hfs'])⟩, ?_⟩
  simp only [GShape.blocks, hn, hsome, hn', hf', hsv, hsf, ite_true, Option.isSome_none, Bool.false_eq_true,
    ite_false, List.flatMap_nil, List.append_nil]
  refine List.Perm.trans ?_ htp.symm
  simp only [tabsBlocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, x,
    TableShape.blocks, Buf.block, hl0, ite_false]
  refine List.perm_iff_count.mpr fun a => ?_
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **G's facts at other ghosts** that agree on those the facts read. -/
theorem GFacts.regh {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64}
    {d : MachineData} (h : GFacts rt σ0 m0 n r pad g d)
    (hg : ∀ j, (j = 22 ∨ (31 ≤ j ∧ j < 31 + n)) → g' j = g j) : GFacts rt σ0 m0 n r pad g' d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := h
  have h22 : g' 22 = g 22 := hg 22 (.inl rfl)
  refine ⟨⟨hdf, hP.keep hg, σ, s, hrt, ?_, ?_, hat⟩, hpad⟩
  · simpa only [GRecs.rb_eq h22] using hperm
  · simpa only [GRecs.rb_eq h22] using hnb

/-- **G's facts with other `cols` columns**, none of them in a ghost. -/
theorem GFacts.reset {n : Nat} {r : GRecs} {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (h : GFacts rt σ0 m0 n r pad g d) (cl : List Nat) :
    GFacts rt σ0 m0 0 { r with cl := cl } pad g d := by
  obtain ⟨⟨hdf, hP, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩ := h
  exact ⟨⟨hdf, ⟨hP.1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩, σ, s, hrt, hperm, hnb, hat⟩, hpad⟩

omit [Host] in
/-- G's ten regions and the label regions. -/
theorem len_rsLabs {buf : Bool} {labs : List (Label × Nat × Nat)} :
    (rsGb buf ++ labRs labs).length = 10 + labs.length := by
  rw [List.length_append, labRs, List.length_map]
  rfl

omit [Host] in
/-- Every cut of G has phase H's regions and labels first. -/
theorem std0_cutG {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat}
    {buf : Bool} {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} :
    Std0 (cutG i regs words bl ret buf labs bnds) = true := by
  cases labs <;> rfl

omit [Host] in
/-- A cut of G's regions from 7 up to its label regions' end are label regions. -/
theorem labReg_cutG {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {bl : List (Nat × Nat)} {ret : Nat}
    {buf : Bool} {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} {r : Nat} (h7 : 7 ≤ r)
    (hr : r < 10 + labs.length) : LabReg (cutG i regs words bl ret buf labs bnds) r = true := by
  unfold LabReg
  rcases Nat.lt_or_ge r 10 with h10 | h10
  · simp [h7, h10]
  cases labs with
  | nil => simp at hr; omega
  | cons q qs =>
    have hj : r - 10 < (q :: qs).length := by simp only [List.length_cons] at hr ⊢; omega
    have hd : (cutG i regs words bl ret buf (q :: qs) bnds).labels.drop 7 =
        (q :: qs).zipIdx.map fun (q, j) => (q.1, 10 + j) := List.drop_left' rfl
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq, hd, List.mem_map]
    exact .inr ⟨_, ⟨((q :: qs)[r - 10], r - 10), List.mem_zipIdx_iff_getElem?.mpr (by simp), rfl⟩,
      by simp only; omega⟩

/-- **A byte of a cut of G without blocks**: the caller's, or the result's buffer's once it is there. -/
theorem cutG_byte (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S) {i : Nat} {regs : List (Reg64 × Sym)}
    {words : List Write} {ret : Nat} {buf : Bool} {labs : List (Label × Nat × Nat)}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtT k S σ0 m0 (cutG i regs words [] ret buf labs) P g st)
    (hAl : LabsOk (cutG i regs words [] ret buf labs) = true) {d : MachineData} {r : Nat}
    {b : BitVec 64} {n : Nat} (hb : ((cutG i regs words [] ret buf labs).envAt k g d).regions[r]? = some (b, n))
    {j : Nat} (hj : j < n) :
    Mine σ0 S m0 (b + BitVec.ofNat 64 j) ∨ (buf = true ∧ InRange (g 22) 624 (b + BitVec.ofNat 64 j)) := by
  have hb' : ((cutG i regs words [] ret buf labs).regions g)[r]? = some (b, n) := hb
  have hlt : r < 10 + labs.length := by
    have h := regions_lt (B := (cutG i regs words [] ret buf labs).toCut) hb'
    rw [show (cutG i regs words [] ret buf labs).toCut.rs = _ from cutG_rs] at h
    simp only [List.length_append, labRs, List.length_map, List.length_nil, Nat.add_zero] at h
    have h10 : (rsGb buf).length = 10 := rfl
    omega
  rcases Nat.lt_or_ge r 6 with h6 | h6
  · exact .inl (reg_mine hpre hS hA std0_cutG h6 hb j hj)
  rcases Nat.eq_or_lt_of_le h6 with rfl | h7
  · rw [Cut.regions_get, show (cutG i regs words [] ret buf labs).toCut.rs = _ from cutG_rs,
      List.getElem?_append_left (by simp [rsGb]), show (rsGb buf)[6]? = some (22, rbSize buf) from rfl,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    cases buf
    · exact absurd hj (Nat.not_lt_zero _)
    · exact .inr ⟨rfl, inRange_add hj⟩
  · exact .inl (labG_mine hpre hA hAl cutG_take10 (labReg_cutG (by omega) hlt) hb' j hj)

/-! ## The steps -/

omit [Host] in
/-- A cut of G without blocks has G's ten regions and its label regions. -/
theorem cutG_len {i : Nat} {regs : List (Reg64 × Sym)} {words : List Write} {ret : Nat} {buf : Bool}
    {labs : List (Label × Nat × Nat)} {bnds : List (Sym × Nat)} :
    (cutG i regs words [] ret buf labs bnds).rs.length = 10 + labs.length := by
  rw [cutG_rs, ← List.append_assoc, List.append_nil, len_rsLabs]

/-- **`malloc(24 · len)` for a padding, the call**: from the leaf of a cut `A` of G (no blocks) at the call, its
records `r` kept (`hF1`), RDI `24 · len`, to `B`: `TabM`, the column count and the padding's bytes in ghosts 53 and
54 (`σs`, `hQ`), `malloc`'s result the ghost 48. -/
theorem g_tabMalCall (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {buf : Bool}
    {labs : List (Label × Nat × Nat)} {Sy : SState} {σs : List (Nat × Sym)}
    (hok : callOk2 σs [(.rax, 48)] [] (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [] retB buf labs)
      (10 + labs.length) Sy [(0, 0, 2064)] [] [] = true)
    (hcv : ((cutG iA regsA wA [] retA buf labs).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP σs (exOf [(.rax, 48)] []) (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [] retB buf labs)
        (10 + labs.length)) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) {c len : Nat} {r : GRecs} (hlen : 1 ≤ len)
    (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072) {P0 : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtT k S σ0 m0 (cutG iA regsA wA [] retA buf labs) P0 g st)
    {st1 : MachineState} (hm : Match ((cutG iA regsA wA [] retA buf labs).envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok ((cutG iA regsA wA [] retA buf labs).envAt k g st.data) k st1 (.call "malloc" iB))
    (hF1 : GFacts rt σ0 m0 c r [] g st1.data) (hrdi1 : (reg st1.data .rdi).toNat = 24 * len)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + c)) →
      gC σs [(.rax, 48)] [] ((cutG iA regsA wA [] retA buf labs).envAt k g st.data) d2 j' = g j')
    (hQ : ∀ d2, TabG len (gC σs [(.rax, 48)] [] ((cutG iA regsA wA [] retA buf labs).envAt k g st.data) d2))
    (hrb : r.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA [] retA buf labs) = true := by rfl)
    (hbn : BornG (cutG iA regsA wA [] retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [] retB buf labs)
      (TabM rt σ0 m0 c r len) g' st2) st1 :=
  g_mallocR (padF := fun _ => []) (Q := TabG len) hmal hSr hpre std0_cutG std0_cutG cutG_take10
    (by rw [cutG_rs, cutG_rs]) hAl rfl rfl hbn hA hm hpc hF1
    (fun s _ => cutG_born (fun h => by simp [GRecs.rb, hrb, h]) fun x hx => by simp [blksAt] at hx)
    (by rw [cutG_len]; exact hok) (by rw [cutG_len]; exact hcv) hrsp hrdi1 (by omega) hrec2 hg (fun _ => rfl)
    (fun _ => rfl) hQ

/-- **A leaf that moves the columns and the `Flushes`, then `malloc(24 · len)`**, from a cut `A` of G (no blocks)
whose records `r` are `Table`s, the columns and a `Flushes`, to `B`: the columns at `co`, the `Flushes` at `fo`,
the column count `len` (the columns' length, at the frame's `r.co + 16`) and the bytes in ghosts 53 and 54,
`malloc`'s result the ghost 48. -/
theorem g_tabMal (hp : Placed code k) (hmal : MallocSpec rt Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {cs : List Nat}
    {c1 c2 : List (SBool × Bool)} {S1 Sy : SState} {jz : Nat} {r : GRecs}
    (hw : run code jt cs iA (cutG iA regsA wA [] retA).S = some
      [⟨(SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 (r.co + 16) 8) (.load 0 (r.co + 16) 8)) (.lit 0), true) :: c1,
          S1, .at jz⟩,
        ⟨(SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 (r.co + 16) 8) (.load 0 (r.co + 16) 8)) (.lit 0), false) ::
          c2, Sy, .call "malloc" iB⟩])
    (hret : retA = iB)
    (hok : callOk2 (σTab (r.co + 16)) [(.rax, 48)] [] (cutG iA regsA wA [] retA) (cutG iB regsB wB [] retB) 10 Sy
      [(0, 0, 2064)] [] [] = true)
    (hcv : ((cutG iA regsA wA [] retA).dirty ++ [(0, 0, 2064)] ++ []).all
      (coveredP (σTab (r.co + 16)) (exOf [(.rax, 48)] []) (cutG iA regsA wA [] retA) (cutG iB regsB wB [] retB)
        10) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrdi : Sy.reg .rdi = some (tabBytes (r.co + 16)))
    (hn : r.named = true) {f : FlushesRs} (hf : r.fl = some f) (hfs : r.fs = []) (hvs : r.vs = [])
    (hcpo : r.cpo = none) (hlen : 1 ≤ r.cn.length) (hlen' : 24 * r.cn.length < 2 ^ 64)
    (hun : (r.ts.all fun q => untouched Sy 0 q.1 104) = true) (hts : ∀ q ∈ r.ts, q.1 + 104 ≤ 2072)
    {co fo : Nat} (hmc : movedW Sy r.co co 3 = true) (hmf : movedW Sy r.fo fo 6 = true)
    (hco : r.co + 24 ≤ 2072 ∧ co + 24 ≤ 2072) (hfo : r.fo + 48 ≤ 2072 ∧ fo + 48 ≤ 2072)
    (hrec2 : ∀ q ∈ ({ r with co := co, cpo := none, fo := fo } : GRecs).recs, q.1 + q.2 ≤ 2072)
    {c : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [] retA) (GFacts rt σ0 m0 c r []) g st)
    (hg : ∀ d2 j', (j' = 17 ∨ j' = 22 ∨ j' = 46 ∨ (31 ≤ j' ∧ j' < 31 + c)) →
      gC (σTab (r.co + 16)) [(.rax, 48)] [] ((cutG iA regsA wA [] retA).envAt k g st.data) d2 j' = g j')
    (hbuf : r.buf = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [] retB)
      (TabM rt σ0 m0 c { r with co := co, cpo := none, fo := fo } r.cn.length) g' st') st := by
  have hS : 2064 ≤ S := by omega
  have hA0 : Std0 (cutG iA regsA wA [] retA) = true := rfl
  have hb0 := frame_region (d := st.data) hA hA0
  set E0 := (cutG iA regsA wA [] retA).envAt k g st.data with hE0
  -- the column count, the columns' length
  obtain ⟨⟨-, -, σ, s, -, -, -, hat⟩, -⟩ := hA.p
  have hu : UsizeAt st.data.dmem (fr0 m0 + BitVec.ofNat 64 (r.co + 16)) r.cn.length := by
    have hcA := hat.2.1 hn
    unfold GRecs.ColsAt at hcA
    rw [hcpo] at hcA
    have := hcA.1.2.2.1
    rwa [off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have hlenL : E0.load 0 (r.co + 16) 8 = BitVec.ofNat 64 r.cn.length := by
    have hmap : Mapped E0.mem0 (E0.base 0 + BitVec.ofNat 64 (r.co + 16)) 8 := fun i hi => by
      show (st.data.dmem.get? _).isSome = true
      rw [Env.base_eq hb0, bytes_of_usizeAt hu i hi]
      rfl
    rw [load_word hmap, Env.base_eq hb0]
    exact word_of_usizeAt hu
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, by subst hret; rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- no columns: the columns' length is at least one
    exfalso
    have h0 : E0.load 0 (r.co + 16) 8 = 0 := (zero_test (.load 0 (r.co + 16) 8) hc.1).mp rfl
    rw [hlenL] at h0
    have h' : (BitVec.ofNat 64 r.cn.length).toNat = 0 := by rw [h0]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · have hwi := callOk2_within hok
    -- the leaf: the `Table`s left alone, the columns and the `Flushes` moved
    have hsame : ∀ {os od w}, movedW Sy os od w = true → os + 8 * w ≤ 2072 → od + 8 * w ≤ 2072 →
        Same st.data.dmem st1.data.dmem (off (fr0 m0) os) (off (fr0 m0) od) (8 * w) := by
      intro os od w h h1 h2
      simp only [movedW, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, hu⟩ | hcp
      · exact untouched_same hm hb0 h1 hu
      · have hmap : Mapped E0.mem0 (E0.base 0 + BitVec.ofNat 64 os) (8 * w) := fun j hj => by
          rw [Env.base_eq hb0, addr_add]
          exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
        have := copy_same hm hb0 h2 hcp hmap
        rwa [Env.base_eq hb0] at this
    have hF1 : GFacts rt σ0 m0 c { r with co := co, cpo := none, fo := fo } [] g st1.data :=
      GFacts.leafWith hpre hS hA hA0 hm hwi (fun h => .inl h) (fun x hx => by cases hx) rfl rfl fun s hat hag =>
        ⟨s, hat.moveCF hn hf hfs hvs hag (fun q hq => untouched_same hm hb0 (hts q hq)
          (List.all_eq_true.mp hun q hq)) (by unfold GRecs.ColsMoved; rw [hcpo]; exact hsame hmc (by omega) (by omega))
          (hsame hmf (by omega) (by omega)), .refl _⟩
    have hrdi1 : (reg st1.data .rdi).toNat = 24 * r.cn.length := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ hrdi, tabBytes_eval hlenL, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hlen']
    exact g_tabMalCall hmal hSr hpre hok hcv hrsp hlen hrec2 hA hm hpc hF1 hrdi1 hg
      (fun _ => ⟨hlenL, tabBytes_eval hlenL⟩) hbuf

/-- **`malloc`'s null test**, from a cut `A` of G (no blocks) to `B`, with the same label regions: a null block
stops at the error handler `l`; a block is among the blocks the code is filling. -/
theorem g_tabNz (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {buf : Bool}
    {labs : List (Label × Nat × Nat)} {cs : List Nat} {c1 c2 : List (SBool × Bool)} {S1 Sy : SState} {l : Label}
    (hw : run code jt cs iA (cutG iA regsA wA [] retA buf labs).S = some [⟨c1, S1, .call l retA⟩,
      ⟨(SBool.cmp .eq .W64 (.bin .and .W64 (.var 48) (.var 48)) (.lit 0), false) :: c2, Sy, .at iB⟩])
    (hl : l ∈ stopEntries)
    (hok : edgeOk2 [] (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [] retB buf labs) (10 + labs.length) Sy
      [] = true)
    (hwi : writesWithin Sy [] = true)
    (hcv : ((cutG iA regsA wA [] retA buf labs).dirty ++ []).all
      (coveredP [] [] (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [] retB buf labs) (10 + labs.length)) =
        true)
    {c len : Nat} {r : GRecs} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [] retA buf labs) (TabM rt σ0 m0 c r len) g st)
    (hrb : r.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA [] retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => AtStop st' ∨ ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [] retB buf labs)
      (TabB rt σ0 m0 c r len) g' st') st := by
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, _, hpc⟩ => .done _ (.inl (hpc.call_stop fun st h => ⟨_, hl, h⟩)),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr ⟨g, ?_⟩), trivial⟩
  have hnz : g 48 ≠ 0 := fun h0 => by
    have := (zero_test (.var 48) hc.1).mpr h0
    cases this
  obtain ⟨hM, hQ⟩ := hA.p
  have hF := (hM.resolve_left fun h => hnz h.1).2.2
  have hs := hm.sameOutside_within hA.wf hwi
  have hF' := hF.same (fun a _ => hs a fun ⟨q, hq, _⟩ => by cases hq) (hm.kept_ro hA.wf) hm.df
  exact g_drop (A := cutG iA regsA wA [] retA buf labs) (B := cutG iB regsB wB [] retB buf labs)
    (p := 10 + labs.length) hpre hS std0_cutG std0_cutG cutG_take10 (by omega)
    (by rw [cutG_rs, cutG_rs, List.take_of_length_le (Nat.le_of_eq (by rw [← List.append_assoc, List.append_nil,
        len_rsLabs]))]) hAl rfl rfl hA hF
    (cutG_born (fun h => by simp [GRecs.rb, hrb, h]) fun x hx => by simp [blksAt] at hx) hm hpc hok hcv
    ⟨hF', hQ⟩

/-- **`memset` of the padding's first `len - 1` elements, the call**: from the leaf of a cut `A` of G (no blocks)
past the null test, at the call of `memset` (RDI the block, RSI `0`, RDX `24 · len - 24`), to `B`: `memset` zeroes
the first `24 · len - 24` bytes. -/
theorem g_tabSetCall (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {buf : Bool}
    {labs : List (Label × Nat × Nat)} {Sy : SState}
    (hok : callOk2 [] [] [] (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [] retB buf labs)
        (10 + labs.length) Sy [(0, 0, 2064)] [] [] = true)
    (hcv : ((cutG iA regsA wA [] retA buf labs).dirty ++ [(0, 0, 2064)] ++ []).all
        (covered [] (exOf [] []) (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [] retB buf labs)) = true)
    (hregs : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.var 48) ∧ Sy.reg .rsi = some (.lit 0))
    {c len : Nat} {r : GRecs} (hlen : 2 ≤ len) (hlen' : 24 * len < 2 ^ 64)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [] retA buf labs) (TabB rt σ0 m0 c r len) g st) {st1 : MachineState}
    (hm : Match ((cutG iA regsA wA [] retA buf labs).envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok ((cutG iA regsA wA [] retA buf labs).envAt k g st.data) k st1 (.call "memset" iB))
    (hrdx : (reg st1.data .rdx).toNat = 24 * len - 24) (hrb : r.buf = buf := by rfl)
    (hAl : LabsOk (cutG iA regsA wA [] retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [] retB buf labs)
        (TabS rt σ0 m0 c r len) g' st') st1 := by
  have hS : 2064 ≤ S := by omega
  have hA0 : Std0 (cutG iA regsA wA [] retA buf labs) = true := std0_cutG
  have h17 := (base0 hA hA0).1
  set E0 := (cutG iA regsA wA [] retA buf labs).envAt k g st.data with hE0
  have hb0 := frame_region (d := st.data) hA hA0
  obtain ⟨-, h53, h54⟩ := hA.p
  -- the leaf writes the return address only; then `memset`
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 2064 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hregs.1]
    show E0.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]
    exact BitVec.add_zero _
  have hF1 := GFacts.leaf hpre hS (hA.reP (P' := GFacts rt σ0 m0 c r [(g 48, 24 * len)]) hA.p.1) hA0 hm
    (callOk2_within hok) (fun h => .inl h) hun hrec2
  obtain ⟨⟨hdf1, hP1, σ, s, hrt1, hperm1o, hnb1o, hat1⟩, hpad⟩ := hF1
  beta_reduce at hperm1o hnb1o
  have hperm1 := hperm1o
  have hnb1 := hnb1o
  simp only [List.singleton_append] at hperm1 hnb1
  have hB := hnb1 (g 48, 24 * len) (by simp)
  have hBnw : (g 48).toNat + 24 * len ≤ 2 ^ 64 := hB.2.1
  have hpw := live_pairwise hrt1 hperm1
  have hlive : ∀ x ∈ [(g 48, 24 * len)] ++ (r.rb g ++ s.blocks r), x ∈ σ.live := fun x hx =>
    hperm1.mem_iff.mpr (List.mem_append_left _ hx)
  have hrdi : reg st1.data .rdi = g 48 := hm.regs .rdi (.var 48) hregs.2.1
  have hrsi : reg st1.data .rsi = 0 := hm.regs .rsi (.lit 0) hregs.2.2
  have hPc : MemsetPre st1.data ∧ StackOk st1.data Sr ∧ st1.data.df = false := by
    refine ⟨⟨rtPre_callee_stackOk_rt (Sr := 0) (pre_rt hpre) (by omega) hrsp hk0, ?_, ?_, ?_⟩,
      rtPre_callee_stackOk_rt (pre_rt hpre) hSr hrsp hk0, hdf1⟩
    · show Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      exact fun i hi => hB.1 i (by omega)
    · show NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat
      rw [hrdi, hrdx]
      unfold NoWrap
      omega
    · show Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx, hrsp]
      refine apart_of_pt (by omega) (by decide) fun i hi j hj he =>
        NewBlk.not_mine (S := S) hB (show i < 24 * len by omega) ?_
      rw [he]
      exact frame_mine hpre hS (by omega)
  refine Eventually.mono (At2.call hA hm hpc hset hPc rfl
    (σ := []) (res := []) (resM := []) (p := 10 + labs.length) (lim := [(0, 0, 2064)]) (clim := []) (cp := [])
    (Rc := fun a => InRange (g 48) (24 * len - 24) a ∨ scratch st1.data Sr a) hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨⟨dm, ⟨_, hby, hso, hsav⟩, hsc⟩, hk2⟩, hdf2⟩
  simp only [hrdi, hrdx, hrsi] at hby hso
  -- the call's bytes: the block's first `24 · len - 24`, the callee's stack
  have hblkB : ∀ {p}, InRange (g 48) (24 * len - 24) p →
      InRange (g 48) (24 * len) p ∧ ∃ i < 24 * len, p = g 48 + BitVec.ofNat 64 i := fun {p} hp => by
    have hp' := (inRange_iff (by omega)).mp hp
    exact ⟨(inRange_iff hBnw).mpr ⟨hp'.1, by omega⟩,
      addr_of_range hp'.1 (by omega : p.toNat < (g 48).toNat + 24 * len)⟩
  have hscB : ∀ {p}, scratch st1.data Sr p → scratchRet m0 S p := fun h =>
    (rtPre_callee_scratch (pre_rt hpre) hSr hrsp h).2.1
  have hRc : ∀ {p}, InRange (g 48) (24 * len - 24) p ∨ scratch st1.data Sr p →
      ¬Mine σ0 S m0 p ∧ ¬InRegions (r.rb g ++ s.blocks r) p := fun {p} h => by
    rcases h with h | h
    · exact ⟨(newBlk_byte (S := S) hnb1 ⟨(g 48, 24 * len), by simp, (hblkB h).1⟩).2.2.1,
        not_in_rest hpw (fun x hx => (hnb1 x hx).2.1) (hblkB h).1⟩
    · refine ⟨fun hm => (callee_out hpre hSr hrsp h).2 hm rfl, fun ⟨x, hx, hxp⟩ => ?_⟩
      have hbx := hnb1 x (List.mem_cons_of_mem _ hx)
      have hxp' := (inRange_iff hbx.2.1).mp hxp
      obtain ⟨i, hi, rfl⟩ := addr_of_range hxp'.1 hxp'.2
      exact NewBlk.not_stack hpre hbx hi (hscB h)
  have hframe := hso.trans hsc
  refine ⟨⟨hframe.mono fun a h => .inr (.inl h), fun a h => ?_, fun r' b n hr i hi h => ?_, Kept.toRel hk2, hsav.1⟩,
    (fun c hc => by cases hc), fresh2_none
        (Nat.le_of_eq (by rw [cutG_rs, ← List.append_assoc, List.append_nil, len_rsLabs])), (fun q hq => by cases hq),
    alignedG_ok hpre hS std0_cutG cutG_take10 (show g 17 = _ from h17)
      (show g 46 = _ from g46_label hA hAl cutG_take10),
    fun a h => h.elim (fun h => .inl (covered_all (gC_gok _ _ _ _ _) hcv h)) (fun h => .inr (.inl h)),
    ⟨⟨⟨hdf2, hP1, σ, s, ?_, hperm1o, fun x hx => (hnb1o x hx).kept hk2, ?_⟩, hpad⟩, h53, h54⟩, fun i hi => ?_⟩
  · -- the call's bytes are outer memory or were not data memory
    rcases h with h | h
    · obtain ⟨-, i, hi, rfl⟩ := hblkB h
      exact (hB.2.2 i hi).1.imp_left .inl
    · exact .inl (callee_out hpre hSr hrsp h).1
  · -- and miss the regions
    rcases cutG_byte hpre hS hA hAl hr hi with hmn | ⟨hb1, h22⟩
    · exact (hRc h).1 hmn
    · exact (hRc h).2 ⟨(g 22, 624), by simp [GRecs.rb, hrb, hb1], h22⟩
  · exact RtOk.write hrt1 hframe hk2 (HoleKept.of_sameOutside hframe fun a h => h.elim
        (fun h => (hnb1 (g 48, 24 * len) (by simp)).1.isSome_of_inRange (hblkB h).1)
        fun h => hk0.getRt (rtPre_stack_ok (pre_rt hpre) (hscB h)).2
            (rtPre_stack_ok (pre_rt hpre) (hscB h)).1) fun a h => h.elim
      (fun h => safe_live hrt1 (hlive (g 48, 24 * len) (by simp)) (hblkB h).1)
      (fun h => safe_stack hpre hrt1 (hscB h))
  · refine hat1.move (fun p hp => hframe p fun h => (hRc h).2 (by
      obtain ⟨x, hx, hxa⟩ := hp
      exact ⟨x, List.mem_append_right _ hx, hxa⟩)) fun q hq i hi => hframe _ fun h => (hRc h).1 ?_
    rw [off, addr_add]
    exact frame_mine hpre hS (by have := hrec2 q hq; omega)
  · rw [hsc _ fun h => ?_]
    · exact hby i hi
    · exact NewBlk.not_stack hpre hB (show i < 24 * len by rw [List.length_replicate] at hi; omega) (hscB h)


/-- **`memset` of the padding's first `len - 1` elements**, from a cut `A` of G (no blocks) past the null test to
`B`: the branch for one element is impossible (`2 ≤ len`); then `g_tabSetCall`, RDX from the padding's bytes
(ghost 54). -/
theorem g_tabSet (hp : Placed code k) (hset : MemsetSpec Sr) (hSr : Sr + 2064 ≤ S) (hpre : TablesPreI rt S σ0 m0)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {buf : Bool}
    {labs : List (Label × Nat × Nat)} {cs : List Nat} {c1 c2 : List (SBool × Bool)} {S1 Sy : SState} {jz : Nat}
    (hw : run code jt cs iA (cutG iA regsA wA [] retA buf labs).S = some
      [⟨(SBool.cmp .eq .W64 (.var 53) (.lit 1), true) :: c1, S1, .at jz⟩,
        ⟨(SBool.cmp .eq .W64 (.var 53) (.lit 1), false) :: c2, Sy, .call "memset" iB⟩])
    (hret : retA = iB)
    (hok : callOk2 [] [] [] (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [] retB buf labs)
        (10 + labs.length) Sy [(0, 0, 2064)] [] [] = true)
    (hcv : ((cutG iA regsA wA [] retA buf labs).dirty ++ [(0, 0, 2064)] ++ []).all
        (covered [] (exOf [] []) (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [] retB buf labs)) = true)
    (hregs : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some (.var 48) ∧ Sy.reg .rsi = some (.lit 0) ∧
      Sy.reg .rdx = some (.bin .add .W64 (.var 54) (.lit 18446744073709551592)))
    {c len : Nat} {r : GRecs} (hlen : 2 ≤ len) (hlen' : 24 * len < 2 ^ 64)
    (hun : (r.recs.all fun q => untouched Sy 0 q.1 q.2) = true) (hrec2 : ∀ q ∈ r.recs, q.1 + q.2 ≤ 2072)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [] retA buf labs) (TabB rt σ0 m0 c r len) g st)
    (hrb : r.buf = buf := by rfl) (hAl : LabsOk (cutG iA regsA wA [] retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [] retB buf labs)
        (TabS rt σ0 m0 c r len) g' st') st := by
  obtain ⟨-, h53, h54⟩ := hA.p
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, by subst hret; rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- one element: `len` is at least two
    exfalso
    have h1 : g 53 = BitVec.ofNat 64 1 := (eq_test (.var 53) 1 hc.1).mp rfl
    rw [h53] at h1
    have := congrArg BitVec.toNat h1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine g_tabSetCall hset hSr hpre hok hcv ⟨hregs.1, hregs.2.1, hregs.2.2.1⟩ hlen hlen' hun hrec2 hA hm hpc ?_ hrb hAl
  rw [show reg st1.data .rdx = _ from hm.regs .rdx _ hregs.2.2.2]
  show (BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 18446744073709551592)).toNat = _
  rw [binAdd64, h54, add_neg24 (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

omit [Host] in
/-- `gOf` of one ghost: the others unchanged. -/
theorem gOf_ne [Kraken.Labels] {env : Env} {j : Nat} {v : Sym} {i : Nat} (h : i ≠ j) :
    gOf [(j, v)] env i = env.vars i := by
  have hb : (i == j) = false := beq_false_of_ne h
  simp [gOf, sv, List.lookup, hb, Sym.eval]

/-- **A range of the padding a region**, from a cut `A` of G (no blocks) after `memset` to `B`, its last region
(after `A`'s, born) the `sz` bytes `o` into the block, base ghost `jb` (`la`, the leaf's expression of it): E's, F's
and D's last element, C's whole block. Every other ghost the facts read is kept (`hjs`); `A`'s regions are positive
but for the result's buffer before it is there (`hpos`). -/
theorem g_tabLastR (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {buf : Bool}
    {labs : List (Label × Nat × Nat)} {cs : List Nat} {Sy : SState} {jb sz o : Nat} {la : Sym}
    (hw : run code jt cs iA (cutG iA regsA wA [] retA buf labs).S = some [⟨[], Sy, .at iB⟩])
    (hok : edgeOk2 [(jb, la)] (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [(jb, sz)] retB buf labs)
        (10 + labs.length) Sy [] = true)
    (hwi : writesWithin Sy [] = true)
    (hcv : ((cutG iA regsA wA [] retA buf labs).dirty ++ []).all
        (covered [(jb, la)] [] (cutG iA regsA wA [] retA buf labs) (cutG iB regsB wB [(jb, sz)] retB buf labs)) = true)
    {c len : Nat} {r : GRecs} (hosz : o + sz ≤ 24 * len) (hsz : 0 < sz)
    (hjs : (jb = 48 ∧ o = 0) ∨ (jb ≠ 22 ∧ jb ≠ 48 ∧ jb ≠ 53 ∧ jb ≠ 54 ∧ (jb < 31 ∨ 31 + c ≤ jb)))
    (hjA : ∀ q ∈ rsGb buf ++ labRs labs, q.1 ≠ jb) (hpos : ∀ q ∈ rsGb buf ++ labRs labs, 0 < q.2 ∨ q = (22, 0))
    {g : Nat → BitVec 64} {st : MachineState}
    (hla : ∀ env : Env, env.vars = g → la.eval env = g 48 + BitVec.ofNat 64 o)
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [] retA buf labs) (TabS rt σ0 m0 c r len) g st) (hrb : r.buf = buf := by rfl)
    (hAl : LabsOk (cutG iA regsA wA [] retA buf labs) = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [(jb, sz)] retB buf labs)
        (TabL rt σ0 m0 c r len jb o) g' st') st := by
  have hA0 : Std0 (cutG iA regsA wA [] retA buf labs) = true := std0_cutG
  have h17 := (base0 hA hA0).1
  set E0 := (cutG iA regsA wA [] retA buf labs).envAt k g st.data with hE0
  obtain ⟨⟨hF, h53, h54⟩, hby⟩ := hA.p
  have hF0 := hF
  obtain ⟨⟨-, hP0, σ, s, hrt, hperm, hnb, -⟩, -⟩ := hF0
  beta_reduce at hperm hnb
  have hB := hnb (g 48, 24 * len) (by simp)
  have hBnw : (g 48).toNat + 24 * len ≤ 2 ^ 64 := hB.2.1
  have hpw := live_pairwise hrt hperm
  simp only [List.singleton_append] at hpw
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  have hs := hm.sameOutside_within hA.wf hwi
  have hsame : ∀ a, st'.data.dmem.get? a = st.data.dmem.get? a := fun a => hs a fun ⟨q, hq, _⟩ => by cases hq
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  set g' := gOf [(jb, la)] E0 with hg'
  have hjb : g' jb = g 48 + BitVec.ofNat 64 o := by
    show (sv [(jb, la)] jb).eval E0 = _
    simp only [sv, List.lookup, beq_self_eq_true, Option.getD_some]
    exact hla E0 rfl
  have hne : ∀ j, j ≠ jb → g' j = g j := fun j h => gOf_ne h
  have hkeep : ∀ j, (j = 22 ∨ j = 48 ∨ j = 53 ∨ j = 54 ∨ (31 ≤ j ∧ j < 31 + c)) → g' j = g j := by
    intro j hj
    by_cases hj' : j = jb
    · subst hj'
      rcases hjs with ⟨rfl, rfl⟩ | h
      · simp [hjb]
      · omega
    · exact hne j hj'
  have hlastN : (g 48 + BitVec.ofNat 64 o).toNat = (g 48).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hF' : GFacts rt σ0 m0 c r [(g' 48, 24 * len)] g' st'.data := by
    rw [hkeep 48 (by omega)]
    exact (hF.same (fun a _ => hsame a) hk hm.df).regh fun j hj => hkeep j (by omega)
  have hbl : (rsGb buf ++ labRs labs).length = 10 + labs.length := len_rsLabs
  have hreq : ∀ r2 < 10 + labs.length, ((cutG iB regsB wB [(jb, sz)] retB buf labs).regions g')[r2]? =
      ((cutG iA regsA wA [] retA buf labs).regions g)[r2]? := by
    intro r2 hr2
    rw [Cut.regions_get, Cut.regions_get, show (cutG iB regsB wB [(jb, sz)] retB buf labs).toCut.rs = _ from cutG_rs,
      show (cutG iA regsA wA [] retA buf labs).toCut.rs = _ from cutG_rs, ← List.append_assoc, ← List.append_assoc,
          List.append_nil,
      List.getElem?_append_left (by omega)]
    cases hq : (rsGb buf ++ labRs labs)[r2]? with
    | none => rfl
    | some q => simp only [Option.map_some, hne q.1 (hjA q (List.mem_of_getElem? hq))]
  have hbp : ((cutG iB regsB wB [(jb, sz)] retB buf labs).regions g')[10 + labs.length]? = some (g' jb, sz) := by
    rw [Cut.regions_get, show (cutG iB regsB wB [(jb, sz)] retB buf labs).toCut.rs = _ from cutG_rs,
        ← List.append_assoc,
      List.getElem?_append_right (by omega), hbl, Nat.sub_self]
    rfl
  refine .done _ ⟨g', hA.next (B := (cutG iB regsB wB [(jb, sz)] retB buf labs)) hm hpc (σ := [(jb, la)])
      (p := 10 + labs.length)
    (lim := []) hok (fresh2_new (by rw [cutG_rs, ← List.append_assoc, List.length_append, hbl]; rfl)
      (by rw [cutG_born_eq]; simp) hbp (fun i hi => ?_) ?_ (fun r2 b2 n2 hne2 hb2 _ => ?_) fun i hi => ?_)
    (fun q hq => by cases hq)
    (alignedG_ok hpre hS std0_cutG cutG_take10
        (show g' 17 = _ from (hne 17 (hjA (17, 2072) (by simp [rsGb]))).trans h17)
      (show g' 46 = _ from (hne 46 (hjA (46, 32) (by simp [rsGb]))).trans (g46_label hA hAl cutG_take10)))
    (fun a h => h.elim (fun h => .inl (covered_all (fun _ _ => rfl) hcv h)) .inr)
    ⟨⟨⟨hF', (hkeep 53 (by omega)).trans h53, (hkeep 54 (by omega)).trans h54⟩, fun i hi =>
      (congrArg (fun x => st'.data.dmem.get? (x + BitVec.ofNat 64 i)) (hkeep 48 (by omega))).trans
        ((hsame _).trans (hby i hi))⟩,
      hjb.trans (congrArg (· + BitVec.ofNat 64 o) (hkeep 48 (by omega))).symm⟩⟩
  · -- the range is data memory
    rw [hjb, addr_add]
    exact hk _ (hB.1 (o + i) (by omega))
  · show NoWrap (g' jb) sz
    unfold NoWrap
    rw [hjb, hlastN]
    omega
  · -- apart from the other regions
    have hr2 : r2 < 10 + labs.length := by
      have := regions_lt (B := (cutG iB regsB wB [(jb, sz)] retB buf labs).toCut) hb2
      rw [show (cutG iB regsB wB [(jb, sz)] retB buf labs).toCut.rs = _ from cutG_rs, ← List.append_assoc,
          List.length_append, hbl] at this
      simp only [List.length_singleton] at this
      omega
    rw [hreq r2 hr2] at hb2
    have hb2' := hb2
    rw [Cut.regions_get, show (cutG iA regsA wA [] retA buf labs).toCut.rs = _ from cutG_rs, List.append_nil] at hb2'
    obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb2'
    cases hqe
    rcases hpos q (List.mem_of_getElem? hq) with hn2 | rfl
    · refine apart_of_pt hsz hn2 fun i hi j hj he => ?_
      have hblk : InRange (g 48) (24 * len) (g' jb + BitVec.ofNat 64 i) := by
        rw [hjb, addr_add]
        exact inRange_add (by omega)
      rcases cutG_byte (d := st.data) hpre hS hA hAl hb2 hj with hmn | ⟨hb1, h22⟩
      · rw [hjb, addr_add] at he
        exact NewBlk.not_mine (S := S) hB (show o + i < 24 * len by omega) (he ▸ hmn)
      · have h22m : (g 22, 624) ∈ r.rb g ++ s.blocks r := by
          simp [GRecs.rb, hrb, hb1]
        exact apart_ne (x := (g 48, 24 * len)) (y := (g 22, 624)) (List.rel_of_pairwise_cons hpw h22m) hBnw
          (hnb (g 22, 624) (List.mem_cons_of_mem _ h22m)).2.1 hblk (he ▸ h22)
    · -- the result's buffer before it is there: no bytes, at `0`; or a block apart from the padding
      show Apart (g' jb) sz (g 22) 0
      rw [hjb]
      cases hbf : r.buf
      · have h0 : g 22 = 0 := by simpa [GP, hbf] using hP0.1
        rw [h0]
        exact .inr (by simp)
      · have h22m : (g 22, 624) ∈ r.rb g ++ s.blocks r := by simp [GRecs.rb, hbf]
        have := List.rel_of_pairwise_cons hpw h22m
        unfold Apart at this ⊢
        dsimp only at this
        rw [hlastN]
        omega
  · -- handed out of the runtime's memory or unmapped memory
    rw [hjb, addr_add]
    rcases (hB.2.2 (o + i) (by omega)).1 with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- **The padding's last element a region**, from a cut `A` of G (no blocks, no label regions) after `memset` to
`B`, its region 10 the last 24 bytes of the block (ghost 55): `g_tabLastR`. -/
theorem g_tabLast (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {cs : List Nat}
    {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA [] retA).S = some [⟨[], Sy, .at iB⟩])
    (hok : edgeOk2 [(55, lastAt)] (cutG iA regsA wA [] retA) (cutG iB regsB wB [(55, 24)] retB) 10 Sy [] = true)
    (hwi : writesWithin Sy [] = true)
    (hcv : ((cutG iA regsA wA [] retA).dirty ++ []).all
      (covered [(55, lastAt)] [] (cutG iA regsA wA [] retA) (cutG iB regsB wB [(55, 24)] retB)) = true)
    {c len : Nat} {r : GRecs} (hlen : 2 ≤ len) (hc : c ≤ 24) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [] retA) (TabS rt σ0 m0 c r len) g st)
    (hbuf : r.buf = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [(55, 24)] retB)
      (TabL rt σ0 m0 c r len 55 (24 * len - 24)) g' st') st :=
  g_tabLastR hp hpre hS hw hok hwi hcv (by omega) (by decide) (.inr ⟨by decide, by decide, by decide,
    by decide, .inr (by omega)⟩) (by decide) (by decide)
    (fun env he => by rw [lastAt_eval (by rw [he]; exact hA.p.1.2.2) (by omega), he]) hA hbuf

/-- **The `Table` a record**, from a cut `A` of G with the padding's last element as region 10 to `B`: the leaf
zeroes the last element, copies the columns (from `r.co`) and the `Flushes` (from `r.fo`) to the frame's `ot`
and `ot + 48`, writes the padding's header (`len`, the block, `len`) at `ot + 24` and the opcode at `ot + 96`; the
edge drops region 10. The `Table` (index `i` of `tablesRs`) joins the records' `Table`s, in the order of `r'`. -/
theorem g_table (hp : Placed code k) (hpre : TablesPreI rt S σ0 m0) (hS : 2064 ≤ S)
    {iA iB retA retB : Nat} {regsA regsB : List (Reg64 × Sym)} {wA wB : List Write} {cs : List Nat}
    {Sy : SState}
    (hw : run code jt cs iA (cutG iA regsA wA [(55, 24)] retA).S = some [⟨[], Sy, .at iB⟩])
    (hok : edgeOk2 [] (cutG iA regsA wA [(55, 24)] retA) (cutG iB regsB wB [] retB) 10 Sy
      [(0, 0, 2064), (10, 0, 24)] = true)
    (hwi : writesWithin Sy [(0, 0, 2064), (10, 0, 24)] = true)
    (hcv : ((cutG iA regsA wA [(55, 24)] retA).dirty ++ [(0, 0, 2064), (10, 0, 24)]).all
      (coveredP [] [] (cutG iA regsA wA [(55, 24)] retA) (cutG iB regsB wB [] retB) 10) = true)
    {c len op i ot : Nat} {r r' : GRecs} {f : FlushesRs} (hn : r.named = true) (hf : r.fl = some f)
    (hfs : r.fs = []) (hvs : r.vs = []) (hcpo : r.cpo = none) (hlen : 2 ≤ len) (hlen63 : len < 2 ^ 63)
    (htab : tab i = ⟨op, r.cn, List.replicate len 0, f⟩) (hop : op < 2 ^ 64)
    (hto : ot + 104 ≤ 2064) (hco : r.co + 24 ≤ 2072) (hfo : r.fo + 48 ≤ 2072) (hts : ∀ q ∈ r.ts, q.1 + 104 ≤ 2072)
    (hun : (r.ts.all fun q => untouched Sy 0 q.1 104) = true)
    (hcp : copied Sy 0 ot 0 r.co 3 = true) (hcf : copied Sy 0 (ot + 48) 0 r.fo 6 = true)
    (hhd : ([(24, Sym.var 53), (32, .var 48), (40, .var 53), (96, .lit op)].all fun w =>
      wrote Sy 0 (ot + w.1) w.2) = true)
    (hz : ((List.range 3).all fun j => wrote Sy 10 (8 * j) (.lit 0)) = true)
    (hts' : r'.ts.Perm (r.ts ++ [(ot, i)])) (hn' : r'.named = false) (hf' : r'.fl = none) (hfs' : r'.fs = [])
    (hvs' : r'.vs = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtT k S σ0 m0 (cutG iA regsA wA [(55, 24)] retA) (TabL rt σ0 m0 c r len 55 (24 * len - 24)) g st)
    (hbuf : r.buf = true := by rfl) (hbuf' : r'.buf = true := by rfl) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtT k S σ0 m0 (cutG iB regsB wB [] retB)
      (GFacts rt σ0 m0 0 r' []) g' st') st := by
  have hA0 : Std0 (cutG iA regsA wA [(55, 24)] retA) = true := rfl
  set E0 := (cutG iA regsA wA [(55, 24)] retA).envAt k g st.data with hE0
  have hb0 := frame_region (d := st.data) hA hA0
  obtain ⟨⟨⟨hF, h53, h54⟩, hby⟩, h55⟩ := hA.p
  have hpk := hF.2 (g 48, 24 * len) (by simp)
  obtain ⟨⟨-, -, σ, s0, hrt, hperm, hnb, -⟩, -⟩ := hF
  beta_reduce at hperm hnb
  simp only [GRecs.rb_true hbuf, List.singleton_append] at hperm hnb
  have hB := hnb (g 48, 24 * len) (by simp)
  have hBnw : (g 48).toNat + 24 * len ≤ 2 ^ 64 := hB.2.1
  have hlast : (g 55).toNat = (g 48).toNat + (24 * len - 24) := by
    rw [h55]; exact toNat_add_ofNat _ _ (by omega)
  have hb10 : E0.regions[10]? = some (g 55, 24) := rfl
  have hsub : ∀ {a}, InRange (g 55) 24 a → InRange (g 48) (24 * len) a := fun {a} h => by
    have h' := (inRange_iff (by omega)).mp h
    exact (inRange_iff hBnw).mpr ⟨by omega, by omega⟩
  have hlim : ∀ {a}, InLim E0 [(0, 0, 2064), (10, 0, 24)] a →
      InLim E0 [(0, 0, 2064)] a ∨ InRegions [(g 48, 24 * len)] a := fun h =>
    (cutG_lim hA (by decide) h).imp_right fun ⟨x, hx, hxa⟩ => by
      simp only [blksAt, List.map_cons, List.map_nil, List.mem_singleton] at hx
      subst hx
      exact ⟨_, List.mem_singleton_self _, hsub hxa⟩
  refine At2.walk hp hA (cuts := cs) (jt := jt) hw ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hs1 := hm.sameOutside_within hA.wf hwi
  -- the padding: its first `24 · len - 24` bytes `memset`'s, the last element the leaf's
  have hpad : EsAt st1.data.dmem (g 48) (List.replicate len 0) := by
    refine ⟨by simp only [NoWrap, List.length_replicate]; omega, ?_⟩
    rw [zeros_bytes]
    intro j hj
    rw [List.length_replicate] at hj
    rw [List.getElem_replicate]
    by_cases hlo : j < 24 * len - 24
    · rw [hs1 _ fun hl => ?_]
      · exact (hby j (by rw [List.length_replicate]; exact hlo)).trans (by rw [List.getElem_replicate])
      · rcases cutG_lim hA (by decide) hl with h | ⟨y, hy, hya⟩
        · exact NewBlk.not_mine (S := S) hB hj (frame_write hpre hS hA hA0 h).1
        · simp only [blksAt, List.map_cons, List.map_nil, List.mem_singleton] at hy
          subst hy
          dsimp only at hya
          have h1 := ((inRange_iff (by rw [hlast]; omega)).mp hya).1
          rw [hlast, toNat_add_ofNat _ _ (by omega)] at h1
          omega
    · obtain ⟨q, t, ht', hij⟩ : ∃ q t, t < 8 ∧ j = 24 * len - 24 + 8 * q + t :=
        ⟨(j - (24 * len - 24)) / 8, (j - (24 * len - 24)) % 8, by omega, by omega⟩
      have hq : q < 3 := by omega
      have hwq := List.all_eq_true.mp hz q (List.mem_range.mpr hq)
      have := bytes_at hm hb10 (off := 8 * q) (w := 8) (v := .lit 0) (by omega) (wrote_spec hwq) t ht'
      rw [h55, addr_add, addr_add, show 24 * len - 24 + (8 * q + t) = j by omega] at this
      rw [this]
      simp [byteOf, Sym.eval]
  have hwr : ∀ w ∈ [(24, Sym.var 53), (32, .var 48), (40, .var 53), (96, .lit op)],
      UsizeAt st1.data.dmem (off (off (fr0 m0) ot) w.1) (w.2.eval E0).toNat := fun w hw' => by
    have hle : w.1 + 8 ≤ 104 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw'
      rcases hw' with rfl | rfl | rfl | rfl <;> simp
    rw [off_off]
    exact usize_leaf hm hb0 (by omega) (wrote_spec (List.all_eq_true.mp hhd w hw'))
  have h53n : ((Sym.var 53).eval E0).toNat = len := by
    show (g 53).toNat = len
    rw [h53, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcopy : ∀ {od os w}, copied Sy 0 od 0 os w = true → os + 8 * w ≤ 2072 → od + 8 * w ≤ 2072 →
      Same st.data.dmem st1.data.dmem (off (fr0 m0) os) (off (fr0 m0) od) (8 * w) := fun {od os w} h h1 h2 => by
    have hmap : Mapped E0.mem0 (E0.base 0 + BitVec.ofNat 64 os) (8 * w) := fun j hj => by
      rw [Env.base_eq hb0, addr_add]
      exact hA.wf.mapped 0 _ _ hb0 _ (by omega)
    have := copy_same hm hb0 h2 h hmap
    rwa [Env.base_eq hb0] at this
  -- the records: the `Table` joins the `Table`s
  have hF1 : GFacts rt σ0 m0 c { r' with cl := r.cl } [] g st1.data := by
    refine GFacts.leafWith hpre hS (hA.reP (P' := GFacts rt σ0 m0 c r [(g 48, 24 * len)]) hA.p.1.1.1) hA0 hm hwi
      hlim (fun x hx => by cases hx) rfl (hbuf'.trans hbuf.symm) fun s hat hag => ?_
    have hmv := hat.moveCF hn hf hfs hvs hag (fun q hq => untouched_same hm hb0 (hts q hq)
      (List.all_eq_true.mp hun q hq)) (co := ot) (fo := ot + 48)
      (by unfold GRecs.ColsMoved; rw [hcpo]; exact hcopy hcp hco (by omega)) (hcopy hcf hfo (by omega))
    have hwr' : ∀ {o : Nat} {v : Sym}, (o, v) ∈ [(24, Sym.var 53), (32, .var 48), (40, .var 53), (96, .lit op)] →
        UsizeAt st1.data.dmem (off (fr0 m0) (ot + o)) (v.eval E0).toNat := fun h => by
      rw [← off_off]; exact hwr _ h
    obtain ⟨s', hat', hp'⟩ := hmv.toTable (r' := r') hn hf hfs hvs rfl rfl rfl htab
      (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; exact hlen63) hpk.1 hpk.2
      ⟨by rw [List.length_replicate, ← h53n]; exact hwr' (by simp), hwr' (v := .var 48) (by simp),
        by rw [List.length_replicate, ← h53n]; exact hwr' (by simp)⟩ hpad
      (by rw [← show ((Sym.lit op).eval E0).toNat = op from Nat.mod_eq_of_lt hop]; exact hwr' (by simp))
      hts' hn' hf' hfs' hvs'
    refine ⟨s', hat', ?_⟩
    rw [List.length_replicate] at hp'
    exact List.perm_append_comm.trans hp'
  have hF2 : GFacts rt σ0 m0 0 r' [] g st1.data := hF1.reset r'.cl
  refine .done _ ⟨g, g_drop (B := cutG iB regsB wB [] retB) (p := 10) hpre hS hA0 rfl rfl (le_refl _) rfl rfl rfl
    rfl hA (hA.p.1.1.1) (fun j hj b sz hb i hi => ?_) hm hpc hok hcv hF2⟩
  rw [show (cutG iA regsA wA [(55, 24)] retA).born = [6, 10] from rfl, List.mem_cons, List.mem_singleton] at hj
  rcases hj with rfl | rfl
  · rw [show ((cutG iA regsA wA [(55, 24)] retA).regions g)[6]? = some (g 22, 624) from rfl, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨(g 22, 624), List.mem_append_right _ (by simp [GRecs.rb, hbuf]), inRange_add hi⟩
  · rw [show ((cutG iA regsA wA [(55, 24)] retA).regions g)[10]? = some (g 55, 24) from rfl, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨_, List.mem_append_left _ (List.mem_singleton_self _), ?_⟩
    rw [h55, addr_add]
    exact inRange_add (by omega)

end

end

end ProverAsm.Bus.X64.LayoutTables.Tables

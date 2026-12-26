module

public import ProverX64V3Clmul.Shim.Done
public import ProverAsm.Runtime.LibcWitness.Heap
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Shim.Cuts
public meta import ProverX64V3Clmul.Shim.Contracts

/-!
# `leanvm_prover_prove`: the witness's drop loops, their facts

The witness's elements, each a name (`String`) and its columns (`Vec<Vec<F192>>`), as `start` left
them (`Run.elem`, `Run.ef`); the blocks a loop cut still has to give back, element by element and
column by column (`Run.elems_succ`, `Run.cols_succ`); the facts at each cut of a loop (`LP`,
`ColAt`); and what every edge of a loop needs:

- `elem_load`, `col_load`: the words a walk reads of the element and of the column are `start`'s;
- `fresh2_blk`: regions of a cut placed in blocks still to give back (the element in the witness's
  buffer, the column in the columns' buffer) are new regions (`Fresh2`);
- `LF.mono`: the drop loops' facts across an edge that keeps the ghosts below `40` and from `47`.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

variable {Trace Block : Type}

namespace Run

/-- Element `i`'s address. -/
def elem (r : Run) (i : Nat) : BitVec 64 := BitVec.ofNat 64 r.wptr + BitVec.ofNat 64 (48 * i)

/-- Word `k` of element `i` after `start`. -/
def ef (r : Run) (i k : Nat) : Nat := fieldOf r.dh (r.elem i) k

/-- Element `i`'s columns' buffer. -/
def cv (r : Run) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (r.ef i 4)

/-- Element `i`'s column count. -/
def nc (r : Run) (i : Nat) : Nat := r.ef i 5

/-- Element `i`'s name's block. -/
def nameB (r : Run) (i : Nat) : List HeapBlock := vecBlock 1 (r.ef i 0) (r.ef i 1)

/-- Element `i`'s columns' buffer's block. -/
def colsB (r : Run) (i : Nat) : List HeapBlock := vecBlock 24 (r.ef i 3) (r.ef i 4)

/-- Column `j` of element `i`'s address. -/
def colA (r : Run) (i j : Nat) : BitVec 64 := r.cv i + BitVec.ofNat 64 (24 * j)

/-- Column `j` of element `i`'s block. -/
def col (r : Run) (i j : Nat) : List HeapBlock :=
  vecBlock 24 (fieldOf r.dh (r.colA i j) 0) (fieldOf r.dh (r.colA i j) 1)

/-- Element `i`'s columns from the `j`th. -/
def cols (r : Run) (i j : Nat) : List HeapBlock := innerBlocks r.dh (r.cv i) j (r.nc i - j)

/-- The blocks past element `i`. -/
def rest (r : Run) (i : Nat) : List HeapBlock := r.elems (i + 1) ++ r.wb ++ r.bl

/-- The witness's buffer's block. -/
def wblk (r : Run) : HeapBlock := (BitVec.ofNat 64 r.wptr, 48 * r.wcap)

/-- Element `i`'s columns' buffer's block. -/
def cblk (r : Run) (i : Nat) : HeapBlock := (r.cv i, 24 * r.ef i 3)

theorem elems_succ {r : Run} {i : Nat} (hi : i < r.wlen) :
    r.elems i = r.nameB i ++ r.cols i 0 ++ r.colsB i ++ r.elems (i + 1) := by
  unfold elems elemsBlocks
  rw [show r.wlen - i = r.wlen - (i + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]
  simp only [elemBlocks, nameB, cols, colsB, ef, elem, cv, nc, Nat.sub_zero,
    List.append_assoc]

theorem elems_wlen (r : Run) : r.elems r.wlen = [] := by
  simp [elems, elemsBlocks]

theorem cols_succ {r : Run} {i j : Nat} (hj : j < r.nc i) :
    r.cols i j = r.col i j ++ r.cols i (j + 1) := by
  unfold cols innerBlocks
  rw [show r.nc i - j = r.nc i - (j + 1) + 1 by omega, List.range'_succ, List.flatMap_cons]
  rfl

theorem cols_nc (r : Run) (i : Nat) : r.cols i (r.nc i) = [] := by
  simp [cols, innerBlocks]

theorem wb_eq {r : Run} (h : r.wcap ≠ 0) : r.wb = [r.wblk] := by
  simp [wb, wblk, vecBlock, h, Nat.mul_comm]

theorem colsB_eq {r : Run} {i : Nat} (h : r.ef i 3 ≠ 0) : r.colsB i = [r.cblk i] := by
  simp [colsB, cblk, cv, vecBlock, h]

end Run

/-- **The facts at a loop's cut on element `i`**: the drop loops' facts with the blocks `todo`,
the element's index (ghost `40`) and address (`41`). -/
structure LP [Kraken.Labels] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run)
    (st : Bool) (todo : List HeapBlock) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) :
    Prop where
  lf : LF C c x r st todo g d
  idx : g 40 = BitVec.ofNat 64 i
  elem : g 41 = r.elem i
  lt : i < r.wlen

/-- **Column `j`** of element `i`: the columns' buffer (ghost `43`), the columns left (`44`), the
column's buffer field (`45`) and its address (`46`). -/
structure ColAt (r : Run) (i j : Nat) (g : Nat → BitVec 64) : Prop where
  lt : j < r.nc i
  cv : g 43 = r.cv i
  left : g 44 = BitVec.ofNat 64 (r.nc i - j)
  field : g 45 = r.colA i j + 8#64
  addr : g 46 = r.colA i j

section
variable [Host] {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input}
  {R : BitVec 64 → Prop} {r : Run}

/-- The drop loops' facts across an edge that keeps the ghosts below `40` and from `47`. -/
theorem LF.mono {st : Bool} {todo todo' : List HeapBlock} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (h : LF C c x r st todo g d) (hrt : Rt c todo' r.dh d'.dmem)
    (hdf : d'.df = false)
    (hb : ∀ bs, bs.length ≤ c.cap → BytesAt d.dmem c.buf bs → BytesAt d'.dmem c.buf bs)
    (hg : ∀ j, (j < 40 ∨ 47 ≤ j) → g' j = g j) : LF C c x r st todo' g' d' where
  rt := hrt
  df := hdf
  wptr := (hg 21 (by omega)).trans h.wptr
  wlen := (hg 24 (by omega)).trans h.wlen
  wcap := (hg 25 (by omega)).trans h.wcap
  prog i hi := by rw [hg _ (by omega)]; exact h.prog i hi
  len := (hg 66 (by omega)).trans h.len
  fpc := (hg 67 (by omega)).trans h.fpc
  lt := h.lt
  status := by rw [hg 29 (by omega)]; exact h.status
  bytes bs hbs := let ⟨hl, hb'⟩ := h.bytes bs hbs; ⟨hl, hb bs hl hb'⟩

/-- A substitution of the loop's ghosts keeps the others. -/
theorem gOf_out [Kraken.Labels] {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ 40 ≤ q.1 && q.1 < 47))
    (env : Env) {j : Nat} (hj : j < 40 ∨ 47 ≤ j) : gOf σ env j = env.vars j := by
  have : σ.lookup j = none := by
    induction σ with
    | nil => rfl
    | cons q σ ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hσ
      obtain ⟨⟨h1, h2⟩, hσ⟩ := hσ
      have hne : (j == q.1) = false := by simp only [beq_eq_false_iff_ne]; omega
      simp only [List.lookup, hne]
      exact ih hσ
  simp only [gOf, sv, this]
  rfl

/-- The bytes of a block still to give back are `start`'s. -/
theorem Rt.bytes {todo : List HeapBlock} {dh d : DataMem} (h : Rt c todo dh d) {b : HeapBlock}
    (hb : b ∈ todo) {o : Nat} (ho : o < b.2) :
    d.get? (b.1 + BitVec.ofNat 64 o) = dh.get? (b.1 + BitVec.ofNat 64 o) :=
  let ⟨_, _, ht⟩ := h
  (ht.2 b hb).2.2.1 o ho

/-- A block still to give back does not wrap around. -/
theorem Rt.noWrap {todo : List HeapBlock} {dh d : DataMem} (h : Rt c todo dh d) {b : HeapBlock}
    (hb : b ∈ todo) : NoWrap b.1 b.2 :=
  let ⟨_, hn, ht⟩ := h
  (hn.2.1.2.2 b (ht.2 b hb).1).2.1

/-- An 8-byte load is the word `wordOf` reads. -/
theorem load8 [Kraken.Labels] (env : Env) (r off : Nat) :
    env.load r off 8 = BitVec.ofNat 64 (wordOf env.mem0 (env.base r + BitVec.ofNat 64 off) 8) := by
  rw [Env.load, ofBytes_natCast, BitVec.ofInt_natCast, LibcWitness.wordOf_eq_ofBytes]
  congr 3
  funext i
  rw [addr_add]

/-- The 8 bytes at `b + o` of a block still to give back, `o + 8` within it, are `start`'s. -/
theorem Rt.word {todo : List HeapBlock} {dh d : DataMem} (h : Rt c todo dh d) {b : HeapBlock}
    (hb : b ∈ todo) {o : Nat} (ho : o + 8 ≤ b.2) :
    wordOf d (b.1 + BitVec.ofNat 64 o) 8 = wordOf dh (b.1 + BitVec.ofNat 64 o) 8 :=
  wordOf_congr fun t ht ↦ by rw [addr_add, h.bytes hb (by omega)]

/-- The witness's buffer is a block when an element is left. -/
theorem RunOk.wcap_ne (hr : RunOk PR c x r) {i : Nat} (hi : i < r.wlen) : r.wcap ≠ 0 := by
  have := hr.wcap.1
  omega

/-- An element's columns' buffer is a block when a column is left. -/
theorem RunOk.ccap_ne (hr : RunOk PR c x r) {i j : Nat} (hi : i < r.wlen) (hj : j < r.nc i) :
    r.ef i 3 ≠ 0 := by
  have := hr.shape i hi
  simp only [Run.nc, Run.ef, Run.elem] at hj ⊢
  omega

/-- **The element's words**: word `k` of element `i`, its buffer still to give back. -/
theorem elem_load (hr : RunOk PR c x r) {todo : List HeapBlock} {d : MachineData}
    (hrt : Rt c todo r.dh d.dmem) (hwb : r.wb ⊆ todo) {i : Nat} (hi : i < r.wlen) {env : Env}
    (hmem : env.mem0 = d.dmem) (hbase : env.base 6 = r.elem i) {k off : Nat} (hoff : off = 8 * k)
    (hk : k < 6) : env.load 6 off 8 = BitVec.ofNat 64 (r.ef i k) := by
  subst hoff
  have hwbm : r.wblk ∈ todo := hwb (by rw [Run.wb_eq (hr.wcap_ne hi)]; exact List.mem_singleton_self _)
  have ha : r.elem i + BitVec.ofNat 64 (8 * k) = r.wblk.1 + BitVec.ofNat 64 (48 * i + 8 * k) := by
    simp only [Run.elem, Run.wblk, addr_add]
  have := hr.wcap.1
  rw [load8, hmem, hbase, ha, hrt.word hwbm (by simp only [Run.wblk]; omega), ← ha]
  rfl

/-- **The column's words**: word `k` of column `j` of element `i`, the columns' buffer still to
give back. -/
theorem col_load (hr : RunOk PR c x r) {todo : List HeapBlock} {d : MachineData}
    (hrt : Rt c todo r.dh d.dmem) {i j : Nat} (hi : i < r.wlen) (hj : j < r.nc i)
    (hcb : r.colsB i ⊆ todo) {env : Env} (hmem : env.mem0 = d.dmem)
    (hbase : env.base 7 = r.colA i j) {k off : Nat} (hoff : off = 8 * k) (hk : k < 3) :
    env.load 7 off 8 = BitVec.ofNat 64 (fieldOf r.dh (r.colA i j) k) := by
  subst hoff
  have hcm : r.cblk i ∈ todo :=
    hcb (by rw [Run.colsB_eq (hr.ccap_ne hi hj)]; exact List.mem_singleton_self _)
  have ha : r.colA i j + BitVec.ofNat 64 (8 * k) =
      (r.cblk i).1 + BitVec.ofNat 64 (24 * j + 8 * k) := by
    simp only [Run.colA, Run.cblk, addr_add]
  have := hr.shape i hi
  simp only [Run.nc, Run.ef, Run.elem] at hj this
  rw [load8, hmem, hbase, ha, hrt.word hcm (by simp only [Run.cblk, Run.ef, Run.elem]; omega), ← ha]
  rfl

omit [Host] in
/-- An 8-byte word read as `BitVec 64` is `0` exactly when it is. -/
theorem ofNat_word_eq0 (d : DataMem) (a : BitVec 64) :
    (BitVec.ofNat 64 (wordOf d a 8) = 0#64) ↔ wordOf d a 8 = 0 := by
  have := LibcWitness.wordOf_lt d a
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact this
  · intro h
    rw [h]

/-- **Regions placed in blocks still to give back are new regions**: each region of `B` from `6`
on is nonempty and lies in a block of `todo`, the blocks of two such regions distinct; `B`'s first
six regions are `A`'s. -/
theorem fresh2_blk (he : EntryHyp c x R) {A B : Cut2} (hrs : A.rs.take 6 = baseRs)
    (hlab : A.labels = labsIdx) {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {s : MachineState}
    (hA : At2 c.k c.m0 frameSize c.Out H A P g s (rtRel c.σ₀.own))
    (hb6 : ∀ r < 6, (B.regions g')[r]? = (A.envAt c.k g s.data).regions[r]?)
    (hborn : ∀ r, 6 ≤ r → r < B.rs.length → r ∈ B.born) {σ : RtState} {todo : List HeapBlock}
    {dh : DataMem} {d : MachineData} (hn : RtNow c σ d.dmem) (ht : TodoOk c σ todo dh d.dmem)
    (loc : Nat → HeapBlock × Nat)
    (hloc : ∀ r, 6 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → 0 < n ∧ (loc r).1 ∈ todo ∧
      (loc r).2 + n ≤ (loc r).1.2 ∧ b = (loc r).1.1 + BitVec.ofNat 64 (loc r).2)
    (hdist : ∀ r r2, 6 ≤ r → 6 ≤ r2 → r < B.rs.length → r2 < B.rs.length → r ≠ r2 →
      (loc r).1 ≠ (loc r2).1)
    {p : Nat} (hp : 6 ≤ p) : Fresh2 c.m0 d c.Out B g' p := by
  intro r hr b n hb
  obtain ⟨hn0, hbl, hfit, rfl⟩ := hloc r (by omega) b n hb
  obtain ⟨hlive, hfr, -⟩ := ht.2 _ hbl
  obtain ⟨hmap, hnw, -⟩ := hn.2.1.2.2 _ hlive
  have hrl : r < B.rs.length := regions_lt hb
  have hnwr : NoWrap ((loc r).1.1 + BitVec.ofNat 64 (loc r).2) n := hnw.shift hfit hn0
  -- The region's bytes are fresh.
  have hfresh : ∀ i < n, c.Fresh ((loc r).1.1 + BitVec.ofNat 64 (loc r).2 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by rw [addr_add]; exact hfr _ (by omega)
  refine ⟨hmap.shift hfit, hnwr, fun r2 b2 n2 hne hb2 _ ↦ ?_, fun hnb ↦ absurd (hborn r (by omega) hrl) hnb,
    fun _ i hi ↦ ?_⟩
  · -- The other region is nonempty, does not wrap and shares no byte with this one.
    have h2 : 0 < n2 ∧ NoWrap b2 n2 ∧ ∀ i < n, ∀ j < n2,
        (loc r).1.1 + BitVec.ofNat 64 (loc r).2 + BitVec.ofNat 64 i ≠ b2 + BitVec.ofNat 64 j := by
      by_cases h6 : r2 < 6
      · rw [hb6 r2 h6] at hb2
        have hrr : A.rs[r2]? = baseRs[r2]? := by rw [← hrs, List.getElem?_take_of_lt h6]
        have hpos : 0 < n2 := by
          have hb2' := hb2
          rw [show (A.envAt c.k g s.data).regions = A.regions g from rfl, Cut.regions_get, hrr]
            at hb2'
          interval_cases r2 <;> simp [baseRs] at hb2' <;> omega
        refine ⟨hpos, hA.wf.noWrap r2 b2 n2 hb2, fun i hi j hj he' ↦ ?_⟩
        exact (held_base he hrs hlab hA h6 hb2 hj).not_fresh (he' ▸ hfresh i hi)
      · obtain ⟨hn2, hbl2, hfit2, rfl⟩ := hloc r2 (by omega) b2 n2 hb2
        obtain ⟨hlive2, -, -⟩ := ht.2 _ hbl2
        refine ⟨hn2, (hn.2.1.2.2 _ hlive2).2.1.shift hfit2 hn2, fun i hi j hj he' ↦ ?_⟩
        rw [addr_add, addr_add] at he'
        exact live_apart hn.2.1 hlive hlive2 (hdist r r2 (by omega) (by omega) hrl
          (regions_lt hb2) hne.symm) (by omega) (by omega) he'
    exact ProverAsm.Runtime.LibcWitness.apart_of_disjoint hnwr h2.2.1 h2.1
      fun i hi j hj ↦ h2.2.2 i (by omega) j hj
  · rcases hfresh i hi with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

end

end

end ProverX64V3Clmul.Shim

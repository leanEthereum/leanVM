module

public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import ProverAsm.Bus.X64.Products.Chunks.Facts
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Runtime.Drain
public import ProverAsm.Runtime.Footprint

/-!
# `next_level`'s dispatch on the machine

`gkr::next_level(current, next)` (inlined in `prove_products_with`, from directive 678) writes the
products of `current`'s four-tuples to `next`: serially by `products_into` (`ProductsIntoSpec`) below
`8192` of them, else by `for_each_chunks_mut(next, 512, …)`, whose job (`NextLevelJobSpec`,
trampoline 5) the dispatch runs inline on one claim of every task (directive 723) or publishes on the
pool and drains (directive 748 to 853).

Task `t` writes chunk `t` of `next` (`ChunksView.put`), the products of its four-tuples
(`nextVals`). These are the level's products (`nextVals_eq`, `prodRow`), so they fill their chunks
(`nextVals_fits`) and a claim writes, at the destination's offset `k` of its chunks, byte `k % 24` of
product `k / 24` (`nextByte`, `byte_next`, `get?_nextEff`).

`next_site`: under the pool's contract for race-free jobs (`DrainSpecRaceFree`) and the job's
contract (`NextLevelJobSpec`), its other hypotheses from `ChunksView.admissible` (`Chunks/Facts`),
`drain` leaves the destination holding the level's products and every other byte as it was, outside
the scratch stack, the counter and the runtime's memory (`NextPost`); `next_inline` is the same for
the dispatcher's own call of the trampoline on one claim of every task. `NextPost.esAt`: the
destination's scalars are the products (`mulPairsA` twice).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.ProductsInto (prodRow prodRow_eq mulPairsA_twice)
open ProverAsm.Bus.X64.LayoutTables (E_toBytes_length)
open ProverAsm.Statement.Commit (off)
open Classical

@[expose] public section

/-! ## The model -/

/-- Task `t`'s products, as `NextLevelJobSpec` states them. -/
def nextVals (y : ChunksView) (cur : List E) (t : Nat) : List E :=
  (mulPairsA (mulPairsA (cur.toArray.extract (4 * (y.chunk t).1) (4 * ((y.chunk t).1 + (y.chunk t).2))))).toList

/-- **A chunk's products are the level's**: product `i` of chunk `t` is row `s + i`, `s` the chunk's
first. -/
theorem nextVals_eq (y : ChunksView) (cur : List E) (t : Nat)
    (h : 4 * ((y.chunk t).1 + (y.chunk t).2) ≤ cur.length) :
    nextVals y cur t = (List.range (y.chunk t).2).map fun i ↦ prodRow cur ((y.chunk t).1 + i) := by
  unfold nextVals
  generalize (y.chunk t).1 = s, (y.chunk t).2 = k at h ⊢
  have hL : (cur.toArray.extract (4 * s) (4 * (s + k))).toList = (cur.drop (4 * s)).take (4 * k) := by
    rw [Array.toList_extract, List.extract_eq_take_drop, List.toList_toArray,
      show 4 * (s + k) - 4 * s = 4 * k by omega]
  rw [← Array.toArray_toList (xs := cur.toArray.extract _ _), hL, mulPairsA_twice]
  have hlen : ((cur.drop (4 * s)).take (4 * k)).length = 4 * k := by
    simp only [List.length_take, List.length_drop]; omega
  rw [hlen, show 4 * k / 4 = k by omega]
  refine List.map_congr_left fun i hi ↦ ?_
  have hi := List.mem_range.mp hi
  have e : ∀ j < 4, ((cur.drop (4 * s)).take (4 * k)).getD (4 * i + j) 0 = cur.getD (4 * (s + i) + j) 0 :=
    fun j hj ↦ by
      have hlt : 4 * i + j < 4 * k := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hlt, ↓reduceIte,
        show 4 * s + (4 * i + j) = 4 * (s + i) + j by omega]
  rw [prodRow_eq, prodRow_eq, show 4 * i = 4 * i + 0 by omega, e 0 (by omega), e 1 (by omega), e 2 (by omega),
    e 3 (by omega), show 4 * (s + i) + 0 = 4 * (s + i) by omega]

/-- Byte `i` of scalars, 24 bytes each, is byte `i % 24` of scalar `i / 24`. -/
theorem flatMap_toBytes_getD : ∀ (xs : List E) (i : Nat), i < 24 * xs.length →
    (xs.flatMap E.toBytes).getD i 0 = (xs.getD (i / 24) 0).toBytes.getD (i % 24) 0
  | [], _, h => by simp at h
  | x :: xs, i, h => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases hi : i < 24
    · rw [List.getElem?_append_left (by rw [E_toBytes_length]; exact hi), Nat.div_eq_of_lt hi,
        Nat.mod_eq_of_lt hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
    · rw [List.getElem?_append_right (by rw [E_toBytes_length]; omega), E_toBytes_length,
        ← List.getD_eq_getElem?_getD, flatMap_toBytes_getD xs (i - 24) (by simp at h; omega),
        show (i - 24) / 24 = i / 24 - 1 by omega, show (i - 24) % 24 = i % 24 by omega,
        ← List.getD_eq_getElem?_getD]
      congr 1
      simp only [List.getD_eq_getElem?_getD]
      rw [show i / 24 = (i / 24 - 1) + 1 by omega, List.getElem?_cons_succ, Nat.add_sub_cancel]

/-- Product `q` of rows from `s`. -/
theorem getD_rows (cur : List E) (s k q : Nat) (hq : q < k) :
    ((List.range k).map fun i ↦ prodRow cur (s + i)).getD q 0 = prodRow cur (s + q) := by
  simp [List.getD_eq_getElem?_getD, hq]

/-- Byte `k` of the level's products: byte `k % 24` of product `k / 24`. -/
def nextByte (cur : List E) (k : Nat) : UInt8 := (prodRow cur (k / 24)).toBytes.getD (k % 24) 0

/-- The first scalar of the chunks from `t` on. -/
def cLo (y : ChunksView) (t : Nat) : Nat := min y.len (y.width * t)

theorem cLo_mono (y : ChunksView) {a b : Nat} (h : a ≤ b) : cLo y a ≤ cLo y b := by
  have := Nat.mul_le_mul_left y.width h
  simp only [cLo]; omega

theorem cLo_le (y : ChunksView) (t : Nat) : cLo y t ≤ y.len := Nat.min_le_left _ _

/-- Chunk `t` is empty, or the scalars from `cLo t` to `cLo (t + 1)`. -/
theorem chunk_cLo (y : ChunksView) (t : Nat) :
    ((y.chunk t).2 = 0 ∧ cLo y t = cLo y (t + 1)) ∨
      ((y.chunk t).1 = cLo y t ∧ (y.chunk t).1 + (y.chunk t).2 = cLo y (t + 1)) := by
  have h0 : y.width = 0 → y.width * t = 0 := fun h ↦ by rw [h, Nat.zero_mul]
  simp only [ChunksView.chunk, cLo, Nat.mul_succ]
  omega

/-- Task `t`'s products: as many as its chunk's scalars, when it is empty. -/
theorem nextVals_nil (y : ChunksView) (cur : List E) (t : Nat) (h : (y.chunk t).2 = 0) :
    nextVals y cur t = [] := by
  rw [nextVals, h, Nat.add_zero, Array.toList_eq_nil_iff, ← Array.size_eq_zero_iff,
    ProverAsm.Model.Gkr.size_mulPairsA, ProverAsm.Model.Gkr.size_mulPairsA, Array.size_extract]
  omega

/-- The bytes of the chunks from `s` to `e`: offsets from `24·cLo s` to `24·cLo e`. -/
def InChunks (y : ChunksView) (s e : Nat) (p : BitVec 64) : Prop :=
  24 * cLo y s ≤ (p - y.dst).toNat ∧ (p - y.dst).toNat < 24 * cLo y e

/-- The level's tasks fill their chunks (`ChunksView.Fits`). -/
theorem nextVals_fits (y : ChunksView) (cur : List E) (hcur : 4 * y.len ≤ cur.length) :
    y.Fits (nextVals y cur) := fun t ↦ by
  rcases chunk_cLo y t with ⟨h0, -⟩ | ⟨-, hc1⟩
  · rw [nextVals_nil y cur t h0, h0]; rfl
  · have := cLo_le y (t + 1)
    rw [nextVals_eq y cur t (by omega), List.length_map, List.length_range]

/-- Chunk `t`'s bytes are the chunks' from `t` to `t + 1`. -/
theorem chunkAt_iff (y : ChunksView) (t : Nat) (p : BitVec 64) : y.ChunkAt t p ↔ InChunks y t (t + 1) p := by
  rcases chunk_cLo y t with ⟨h0, he⟩ | ⟨hs, hc1⟩
  · simp only [ChunksView.ChunkAt, InChunks, h0, he]; omega
  · simp only [ChunksView.ChunkAt, InChunks, ← hc1, ← hs]

/-- **Task `t`'s byte** in its chunk is the level's products'. -/
theorem byte_next (y : ChunksView) (cur : List E) (hcur : 4 * y.len ≤ cur.length) {t : Nat} {p : BitVec 64}
    (h : y.ChunkAt t p) : y.byte (nextVals y cur) t p = nextByte cur (p - y.dst).toNat := by
  unfold ChunksView.ChunkAt at h
  rcases chunk_cLo y t with ⟨h0, -⟩ | ⟨-, hc1⟩
  · omega
  have hle := cLo_le y (t + 1)
  have hv := nextVals_eq y cur t (by omega)
  rw [ChunksView.byte, flatMap_toBytes_getD _ _ (by rw [hv, List.length_map, List.length_range]; omega), hv,
    getD_rows _ _ _ _ (by omega), nextByte,
    show (y.chunk t).1 + ((p - y.dst).toNat - 24 * (y.chunk t).1) / 24 = (p - y.dst).toNat / 24 by omega,
    show ((p - y.dst).toNat - 24 * (y.chunk t).1) % 24 = (p - y.dst).toNat % 24 by omega]

/-- **Task `t`** writes its chunk's bytes, those of the level's products. -/
theorem get?_nextTask (y : ChunksView) (cur : List E) (hcur : 4 * y.len ≤ cur.length)
    (hlt : y.dst.toNat + 24 * y.len < 2 ^ 64) (t : Nat) (d : DataMem) (p : BitVec 64) :
    (y.put (nextVals y cur) t d).get? p =
      if InChunks y t (t + 1) p then some (nextByte cur (p - y.dst).toNat) else d.get? p := by
  rw [ChunksView.get?_put (nextVals_fits y cur hcur) hlt]
  by_cases h : y.ChunkAt t p
  · rw [ite_eq_left h, ite_eq_left ((chunkAt_iff y t p).mp h), byte_next y cur hcur h]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h ((chunkAt_iff y t p).mpr h')]

/-- The tasks `s` to `s + m`, in order, write their chunks' bytes. -/
theorem get?_nextTasks (y : ChunksView) (cur : List E) (hcur : 4 * y.len ≤ cur.length)
    (hlt : y.dst.toNat + 24 * y.len < 2 ^ 64) (s : Nat) :
    ∀ (m : Nat) (d : DataMem) (p : BitVec 64),
      ((List.range' s m).foldl (fun d i ↦ y.put (nextVals y cur) i d) d).get? p =
        if InChunks y s (s + m) p then some (nextByte cur (p - y.dst).toNat) else d.get? p
  | 0, d, p => by
    rw [List.range'_zero, List.foldl_nil, ite_eq_right]
    simp only [InChunks, Nat.add_zero]
    omega
  | m + 1, d, p => by
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
      get?_nextTask y cur hcur hlt, get?_nextTasks y cur hcur hlt s m]
    have h1 := cLo_mono y (show s ≤ s + m by omega)
    have h2 := cLo_mono y (show s + m ≤ s + m + 1 by omega)
    rw [show s + 1 * m = s + m by omega, show s + (m + 1) = s + m + 1 by omega]
    by_cases ha : InChunks y (s + m) (s + m + 1) p
    · rw [ite_eq_left ha, ite_eq_left]
      simp only [InChunks] at ha ⊢; omega
    · rw [ite_eq_right ha]
      by_cases hb : InChunks y s (s + m) p
      · rw [ite_eq_left hb, ite_eq_left]
        simp only [InChunks] at hb ⊢; omega
      · rw [ite_eq_right hb, ite_eq_right]
        simp only [InChunks] at ha hb ⊢; omega

/-- **A claim** writes its chunks' bytes. -/
theorem get?_nextEff (y : ChunksView) (cur : List E) (hcur : 4 * y.len ≤ cur.length)
    (hlt : y.dst.toNat + 24 * y.len < 2 ^ 64) (c : Claim) (d : DataMem) (p : BitVec 64) :
    (y.eff (nextVals y cur) c d).get? p =
      if InChunks y c.start c.stop p then some (nextByte cur (p - y.dst).toNat) else d.get? p := by
  rw [ChunksView.eff_eq, get?_nextTasks y cur hcur hlt]
  by_cases h : c.start ≤ c.stop
  · rw [Nat.add_sub_cancel' h]
  · have : c.stop - c.start = 0 := by omega
    rw [this, Nat.add_zero]
    have e1 : ¬ InChunks y c.start c.start p := by simp only [InChunks]; omega
    have e2 : ¬ InChunks y c.start c.stop p := by
      have := cLo_mono y (show c.stop ≤ c.start by omega)
      simp only [InChunks] at *; omega
    rw [ite_eq_right e1, ite_eq_right e2]

/-- The chunks of all the tasks are the destination. -/
theorem inChunks_tasks {y : ChunksView} (hw : 0 < y.width) (p : BitVec 64) :
    InChunks y 0 y.tasks p ↔ y.Dst p := by
  have hc : cLo y y.tasks = y.len := by
    simp only [cLo, ChunksView.tasks]
    have h1 := Nat.div_add_mod (y.len + y.width - 1) y.width
    have h2 := Nat.mod_lt (y.len + y.width - 1) hw
    generalize y.width * ((y.len + y.width - 1) / y.width) = x at *
    omega
  have h0 : cLo y 0 = 0 := by simp [cLo]
  simp only [InChunks, ChunksView.Dst, InRange, hc, h0, Nat.mul_zero, Nat.zero_le, true_and]

/-! ## The site -/

/-- `next_level`'s job's invariant (`ChunksJobSpec`'s, with `NextLevelJobSpec`'s environment; `reads_esAt` gives
its `Reads` for the level's bytes). -/
def NextInv [Kraken.Labels] (y : ChunksView) (cp : BitVec 64) (cur : List E) (inputs : BitVec 64 → Prop)
    (d : DataMem) : Prop :=
  y.Inv d ∧ RodataIn d ∧ Reads inputs (fun d ↦ EsAt d cp cur) d ∧ ∀ p, inputs p ∨ RodataBytes p → ¬ y.Dst p

/-- The job's bytes. -/
def NextJ [Kraken.Labels] (y : ChunksView) (inputs : BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  y.J p ∨ RodataBytes p ∨ inputs p

/-- **The level is read from its bytes**: the job's environment `EsAt d cp cur` with `inputs` the
level's `24·|cur|` bytes (`Reads`). -/
theorem reads_esAt {d : DataMem} {cp : BitVec 64} {cur : List E} (h : EsAt d cp cur) :
    Reads (InRange cp (24 * cur.length)) (fun d ↦ EsAt d cp cur) d := by
  intro d' hd'
  refine ⟨h.1, fun i hi ↦ ?_⟩
  have hl : (cur.flatMap E.toBytes).length = 24 * cur.length := ChunksView.length_flatMap_toBytes cur
  rw [hd' _ ?_]
  · exact h.2 i hi
  · unfold InRange
    have := h.1
    unfold NoWrap at this
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The job the dispatch publishes. -/
def nextJob [Kraken.Labels] (y : ChunksView) (vt : BitVec 64) : Job :=
  ⟨y.data, vt, y.tasks, Kraken.label! (trampoline 5)⟩

/-- The destination after the dispatch: every byte of it the level's products', every other byte
as it was, outside the frame `F`; the callee-saved registers kept. -/
def NextPost (y : ChunksView) (cur : List E) (F : MachineData → BitVec 64 → Prop) (m m' : MachineData) :
    Prop :=
  (∀ p, ¬ F m p → m'.dmem.get? p = if y.Dst p then some (nextByte cur (p - y.dst).toNat) else m.dmem.get? p) ∧
    Saved m m' ∧ m'.df = false

/-- `NextLevelJobSpec`'s hypotheses on the view and its inputs. -/
structure NextOk [Kraken.Labels] (y : ChunksView) (a h cp : BitVec 64) (cur : List E) (inputs : BitVec 64 → Prop) :
    Prop where
  chain : y.chain = [(y.w0, a.toNat), (a, h.toNat), (h, cp.toNat), (off h 8, cur.length)]
  nw : NoWrap h 16
  rodata : ∀ p, inputs p → ¬ RodataBytes p
  width : y.width = 512
  align : y.dst.toNat % 8 = 0
  len : y.len = cur.length / 4
  small : 24 * cur.length < 2 ^ 63

/-- **`next_level`'s dispatch on the pool** (directives 748 to 853): under the pool's contract for
race-free jobs, the job's contract and the claims' footprints, `drain`, entered with the job
published, the counter at `0`, the job's invariant, the runtime's state and the workers' scratches in
place, the job's bytes and its stack off them, and its stack apart from the job's bytes, leaves the
destination holding the level's products (`NextPost`, outside `DrainFrame`), the runtime gone to
some `σ'` and `lines'` (`RtStep`). -/
theorem next_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) (hjob : NextLevelJobSpec rt S off cell) {y : ChunksView}
    {vt a h cp : BitVec 64} {cur : List E} {inputs : BitVec 64 → Prop} (hok : NextOk y a h cp cur inputs)
    (hcell : ∀ i < 8, ¬ y.Dst (cell + BitVec.ofNat 64 i)) {σ : RtState} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {T w0 : Nat} :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (nextJob y vt) cell 0 w0 m ∧ NextInv y cp cur inputs m.dmem ∧
        ProverAsm.Runtime.RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, NextJ y inputs p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ NextJ y inputs p)
      (fun m m' ↦ NextPost y cur (DrainFrame S σ T lines) m m' ∧
        ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m') := by
  have hcur : 4 * y.len ≤ cur.length := by rw [hok.len]; omega
  have hj := hjob y vt a h cp cur inputs hok.chain hok.nw hok.rodata hok.width hok.align hcur hok.small T tbs
  intro m hP
  have hlt := hP.2.1.1.2.2.1
  obtain ⟨hu, hh, hc, hinv, hrf, his, hrs, hff, hrace, hat, hcomm⟩ :=
    ChunksView.admissible (nextVals_fits y cur hcur) hlt hcell (fun d ↦ EsAt d cp cur) inputs
  refine (hd T _ 0 w0 _ Eq _ _ _ _ _ _ _ _ _ σ tbs lines _ hu hj hh hc hinv hrf his hrs hff hrace hat hcomm m
    ⟨hP.1, hP.2.1, allReady_true _ _ _ _, heapPre_nil, hP.2.2⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  refine ⟨hpc, hsp, ?_⟩
  obtain ⟨_, _, _, σ', lines', -, -, -, -, hstep, -⟩ := hpost.1
  obtain ⟨⟨cs, d, ht, rfl, hso⟩, hsv⟩ := hpost.inOrder hu hcomm
  refine ⟨⟨fun p hp ↦ ?_, hsv⟩, σ', lines', hstep⟩
  rw [hso p fun h ↦ hp (show DrainFrame S σ T lines m p from
      h.imp_right (·.imp_right (·.resolve_left id))), ChunksView.eff, ht.runClaims_loop, Nat.sub_zero]
  refine (get?_nextTasks y cur hcur hlt 0 _ m.dmem p).trans ?_
  rw [Nat.zero_add]
  have hiff := inChunks_tasks (y := y) (by rw [hok.width]; omega) p
  by_cases hD : y.Dst p
  · rw [ite_eq_left (hiff.mpr hD), ite_eq_left hD]
  · rw [ite_eq_right (fun h' ↦ hD (hiff.mp h')), ite_eq_right hD]

/-- The frame of the trampoline's own call (`RtFrame`), whatever the runtime's next state. -/
def InlineFrame (S : Nat) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (m : MachineData)
    (p : BitVec 64) : Prop :=
  scratch m S p ∨ RtMem σ T lines m.dmem p

/-- **`next_level`'s inline dispatch** (directive 723): the trampoline's own call on one claim of
every task, by worker `0`, leaves the destination holding the level's products (`NextPost`,
outside `InlineFrame`), the runtime gone to some `σ'` and `lines'` (`RtStep`). -/
theorem next_inline [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hjob : NextLevelJobSpec rt S off cell) {y : ChunksView} {vt a h cp : BitVec 64} {cur : List E}
    {inputs : BitVec 64 → Prop} (hok : NextOk y a h cp cur inputs) (hpos : 0 < y.len) {σ : RtState}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {T : Nat} (hT : 0 < T) :
    SpecOrStop (Kraken.label! (trampoline 5))
      (fun m ↦ ClaimPre S (nextJob y vt) cell (NextInv y cp cur inputs) (NextJ y inputs) (fun _ _ ↦ True)
          ⟨0, y.tasks, 0⟩ m ∧ ProverAsm.Runtime.RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        ∀ p, NextJ y inputs p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
      (fun m m' ↦ NextPost y cur (InlineFrame S σ T lines) m m' ∧
        ∃ σ' lines', RtStep rt T tbs off σ lines σ' lines' m m') := by
  have hcur : 4 * y.len ≤ cur.length := by rw [hok.len]; omega
  have hw : 0 < y.width := by rw [hok.width]; omega
  have hj := hjob y vt a h cp cur inputs hok.chain hok.nw hok.rodata hok.width hok.align hcur hok.small T tbs
  have htasks : 0 < y.tasks := by
    simp only [ChunksView.tasks]
    exact Nat.div_pos (by omega) hw
  intro m hP
  refine (hj ⟨0, y.tasks, 0⟩ ⟨htasks, le_rfl, hT⟩ σ lines m
    ⟨hP.1, heapPre_nil, hP.2.1, hP.2.2.1, hP.2.2.2⟩).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, rfl, hso⟩, hsv⟩, hstep, -⟩
  refine ⟨hpc, hsp, ⟨fun p hp ↦ ?_, hsv⟩, σ', lines', hstep⟩
  rw [hso p fun h ↦ hp (h.imp_right And.left)]
  refine (get?_nextEff y cur hcur hP.1.2.2.2.2.2.2.2.1.1.2.2.1 ⟨0, y.tasks, 0⟩ m.dmem p).trans ?_
  have hiff := inChunks_tasks (y := y) hw p
  by_cases hD : y.Dst p
  · rw [ite_eq_left (hiff.mpr hD), ite_eq_left hD]
  · rw [ite_eq_right (fun h' ↦ hD (hiff.mp h')), ite_eq_right hD]

/-- **The destination holds the level's products** (`mulPairsA` twice), when its bytes are outside
the frame. -/
theorem NextPost.esAt {y : ChunksView} {cur : List E} {F : MachineData → BitVec 64 → Prop}
    {m m' : MachineData} (h : NextPost y cur F m m') (hlen : y.len = cur.length / 4)
    (hnw : NoWrap y.dst (24 * y.len)) (hf : ∀ i < 24 * y.len, ¬ F m (y.dst + BitVec.ofNat 64 i)) :
    EsAt m'.dmem y.dst (mulPairsA (mulPairsA cur.toArray)).toList := by
  have hl : (mulPairsA (mulPairsA cur.toArray)).toList.length = y.len := by
    rw [mulPairsA_twice, List.length_map, List.length_range, hlen]
  refine ⟨by rw [hl]; exact hnw, fun i hi' ↦ ?_⟩
  have hi : i < 24 * y.len := by rwa [ChunksView.length_flatMap_toBytes, hl] at hi'
  have hk : (y.dst + BitVec.ofNat 64 i - y.dst).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hnw; simp only [NoWrap] at this; omega)
  rw [h.1 _ (hf i hi), ite_eq_left (by simp only [ChunksView.Dst, InRange]; rw [hk]; exact hi), hk]
  have hg : ((mulPairsA (mulPairsA cur.toArray)).toList.flatMap E.toBytes)[i] =
      ((mulPairsA (mulPairsA cur.toArray)).toList.flatMap E.toBytes).getD i 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
  have hr : ((List.range (cur.length / 4)).map (prodRow cur)).getD (i / 24) 0 = prodRow cur (i / 24) := by
    simp [List.getD_eq_getElem?_getD, show i / 24 < cur.length / 4 by omega]
  rw [hg, flatMap_toBytes_getD _ _ (by rw [hl]; exact hi), nextByte, mulPairsA_twice, hr]

end

end ProverAsm.Bus.X64.Products

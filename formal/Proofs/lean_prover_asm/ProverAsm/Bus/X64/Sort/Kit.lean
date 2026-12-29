module

public import ProverAsm.Contract.Sort.Specs
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Bus.X64.LayoutTables.Kit
public import ProverAsm.Bus.X64.Coarsen.Exit
public import ProverAsm.Bus.X64.Coarsen.Vec

/-!
# What the sorts' cut proofs share

A sort of `Contract.Sort` (`SortPre`/`SortPost`) as a table of cuts: the slice at RDI of `n` elements of `sz` bytes,
the function's frame `F` bytes below its return address (its pushes and a callee's return slot), the outer memory
`Out` the stack below the frame, the heap part `Hs` the slice. A function whose cuts write only the frame and the
slice meets `SortPost` at its return (`post_of`) when the slice then holds a sorted permutation.

- `entry_at`: the caller's state is at the entry cut `Cut2.entry F [] [] []`, the frame its one region.
- `fresh`: a cut's regions beyond the frame, each inside an area of `areas` (off the stack, data memory at the entry),
  are new at an edge.
- `leaf_fr`: across a leaf that writes only the frame, the runtime's invariant and the slice are kept.
- `leaf_elem`: across a leaf that writes one element of the slice, the runtime's invariant and the other elements kept
  (`ElemsAt.set`).
- `ElemAt.of_eq`: an element whose bytes agree is the same element; `PairAt`, `TripleAt` and `UsizeAt` are such.
- `end_cond`: the outer loop's test of the next element's address against the slice's end.
-/

namespace ProverAsm.Bus.X64.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverAsm.Commit.X64 (wfro_of)
open ProverAsm.Runtime.LibcWitness (gotSlots_post LiveApart.kept)

set_option Elab.async false

@[expose] public section

/-- A byte in a range is its base plus an index. -/
theorem inRange_elim' {b a : BitVec 64} {n : Nat} (h : InRange b n a) :
    ∃ i < n, a = b + BitVec.ofNat 64 i :=
  ⟨(a - b).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

/-! ## Values -/

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

/-- No byte lies in ranges that are empty. -/
theorem noLim [Kraken.Labels] {env : Env} {a : BitVec 64} {l : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ l, q.2.2 ≤ q.2.1) : ¬InLim env l a := fun ⟨q, hq, _, _, _, h1, h2⟩ => by
  have := hl q hq; omega

section
variable [Kraken.Labels] {E : Env}

theorem ev_ult (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval E = decide ((a.eval E).toNat < (b.eval E).toNat) := by
  show CmpOp.apply .ult .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low_W64, BitVec.ult]

theorem ev_eq (a b : Sym) : (SBool.cmp .eq .W64 a b).eval E = decide (a.eval E = b.eval E) := by
  show CmpOp.apply .eq .W64 (a.eval E) (b.eval E) = _
  simp only [CmpOp.apply, low_W64]
  by_cases h : a.eval E = b.eval E <;> simp [h]

@[simp] theorem ev_not (b : SBool) : (SBool.not b).eval E = !b.eval E := rfl
@[simp] theorem ev_load (r o n : Nat) : (Sym.load r o n).eval E = E.load r o n := rfl
@[simp] theorem ev_var (j : Nat) : (Sym.var j).eval E = E.vars j := rfl
@[simp] theorem ev_lit (n : Nat) : (Sym.lit n).eval E = BitVec.ofNat 64 n := rfl

theorem ev_add (a b : Sym) : (Sym.bin .add .W64 a b).eval E = a.eval E + b.eval E := by
  show BinOp.apply .add .W64 (a.eval E) (b.eval E) = _
  simp only [BinOp.apply, low_W64, ext_W64]

end

/-! ## Elements -/

/-- `At` reads only an element's `sz` bytes. -/
def Local {α : Type} (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) : Prop :=
  ∀ d d' a x, At d a x → (∀ i < sz, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → At d' a x

theorem usizeAt_local : Local UsizeAt 8 := fun _ _ _ _ h he => UsizeAt.of_eq h he

theorem pairAt_local : Local PairAt 16 := fun _ _ a _ h he =>
  ⟨UsizeAt.of_eq h.1 fun i hi => he i (by omega),
    UsizeAt.of_eq h.2 fun i hi => by rw [off, addr_add]; exact he _ (by omega)⟩

theorem tripleAt_local : Local TripleAt 24 := fun _ _ a _ h he =>
  ⟨UsizeAt.of_eq h.1 fun i hi => he i (by omega),
    UsizeAt.of_eq h.2.1 fun i hi => by rw [off, addr_add]; exact he _ (by omega),
    UsizeAt.of_eq h.2.2 fun i hi => by rw [off, addr_add]; exact he _ (by omega)⟩

theorem usizeEAt_local : Local UsizeEAt 32 := fun _ _ a _ h he =>
  ⟨UsizeAt.of_eq h.1 fun i hi => he i (by omega), fun i hi => by
    have hi' : i < 24 := by rw [LayoutTables.E_toBytes_length] at hi; exact hi
    have := h.2 i hi
    rw [off, addr_add] at this ⊢
    rw [he _ (by omega)]
    exact this⟩

/-- Elements in memory that agrees on their bytes. -/
theorem ElemsAt.of_eq {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} (hl : Local At sz)
    {d d' : DataMem} {v : BitVec 64} {xs : List α} (h : ElemsAt At sz d v xs)
    (he : ∀ i < sz * xs.length, d'.get? (v + BitVec.ofNat 64 i) = d.get? (v + BitVec.ofNat 64 i)) :
    ElemsAt At sz d' v xs := fun i hi =>
  hl _ _ _ _ (h i hi) fun t ht => by
    rw [off, addr_add]
    exact he _ (by have := Nat.mul_le_mul_left sz (show i + 1 ≤ xs.length by omega); rw [Nat.mul_succ] at this; omega)

/-- **An element stored**, the other elements' bytes kept. -/
theorem ElemsAt.set {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} (hl : Local At sz)
    {d d' : DataMem} {v : BitVec 64} {xs : List α} {i : Nat} {x : α} (h : ElemsAt At sz d v xs)
    (hw : At d' (off v (sz * i)) x)
    (he : ∀ t < sz * xs.length, (t < sz * i ∨ sz * i + sz ≤ t) →
      d'.get? (v + BitVec.ofNat 64 t) = d.get? (v + BitVec.ofNat 64 t)) :
    ElemsAt At sz d' v (xs.set i x) := by
  intro j hj
  rw [List.length_set] at hj
  by_cases hji : j = i
  · subst hji
    rw [List.getElem_set_self]
    exact hw
  · rw [List.getElem_set_ne (fun h => hji h.symm)]
    have hjl : sz * j + sz ≤ sz * xs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left sz hj
    refine hl _ _ _ _ (h j hj) fun t ht => ?_
    rw [off, addr_add]
    refine he _ (by omega) ?_
    rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
    · have : sz * j + sz ≤ sz * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left sz hlt
      exact .inl (by omega)
    · have : sz * i + sz ≤ sz * j := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left sz hgt
      exact .inr (by omega)

/-- **A slice split in two**: `A` at `v`, `B` after it. -/
theorem ElemsAt.append {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} {d : DataMem} {v : BitVec 64}
    {A B : List α} : ElemsAt At sz d v (A ++ B) ↔ ElemsAt At sz d v A ∧ ElemsAt At sz d (off v (sz * A.length)) B := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by simp; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (A.length + i) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      simp only [Nat.add_sub_cancel_left] at this
      rwa [off, addr_add, ← Nat.mul_add]
  · rintro ⟨h1, h2⟩ i hi
    by_cases hA : i < A.length
    · rw [List.getElem_append_left hA]; exact h1 i hA
    · rw [List.getElem_append_right (by omega)]
      have := h2 (i - A.length) (by simp at hi; omega)
      rwa [off, addr_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)] at this

/-! ## Words -/

/-- A `usize`'s value as a word. -/
theorem ofNat_toNat_of {x : BitVec 64} {v : Nat} (h : v < 2 ^ 64) (hx : x = BitVec.ofNat 64 v) :
    x.toNat = v := by
  rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem eq_ofNat_of {x : BitVec 64} {v : Nat} (h : v < 2 ^ 64) (hx : x.toNat = v) : x = BitVec.ofNat 64 v :=
  BitVec.eq_of_toNat_eq (by rw [hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h])

/-- A block's address, `32` below its `offset`'s. -/
theorem off32_back (x : BitVec 64) : x = off x 32 + BitVec.ofInt 64 (-32) := by
  rw [off, BitVec.add_assoc, show BitVec.ofNat 64 32 + BitVec.ofInt 64 (-32) = 0#64 by decide, BitVec.add_zero]

/-- **The outer loop's end test**: `v + sz i + sz` (ghost `a`) against the slice's end `v + sz n` (ghost `e`). -/
theorem end_cond [Kraken.Labels] {env : Env} {v : BitVec 64} {sz i n a e : Nat}
    (ha : env.vars a = v + BitVec.ofNat 64 (sz * i)) (he : env.vars e = v + BitVec.ofNat 64 (sz * n))
    (hn : sz * n < 2 ^ 64) (hi : i < n) (hsz : 0 < sz) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.var a) (.lit sz)) (.var e)).eval env = decide (i + 1 = n) := by
  simp only [SBool.eval, Sym.eval, Coarsen.eq64, Coarsen.add64]
  rw [ha, he, addr_add, show sz * i + sz = sz * (i + 1) by rw [Nat.mul_succ]]
  have hle : sz * (i + 1) ≤ sz * n := Nat.mul_le_mul_left sz hi
  by_cases h : i + 1 = n
  · subst h
    simp
  · rw [decide_eq_false h]
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.add_right_inj]
    intro hb
    have := congrArg BitVec.toNat hb
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact h (Nat.eq_of_mul_eq_mul_left hsz this)

/-! ## The frame and the outer memory -/

/-- The outer memory: the stack below the frame of `F` bytes. -/
def Out (S F : Nat) (m0 : MachineData) (a : BitVec 64) : Prop :=
  InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a

/-- The heap part: the slice's `sz n` bytes. -/
def Hs (m0 : MachineData) (sz n : Nat) : (Nat → BitVec 64) → BitVec 64 → Prop :=
  fun _ a => InRange (reg m0 .rdi) (sz * n) a

/-- A leaf's writes: region 0, the frame's `F + 8` bytes. -/
def Fr (F : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ F + 8)

/-- A cut's dirty ranges: region 0, the frame's `F` bytes below the return address. -/
def FrD (F : Nat) (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q => q.1 == 0 && decide (q.2.2 ≤ F)

/-- No stop: a run ends at its return only. -/
abbrev NoStop : MachineState → Prop := fun _ => False

/-- Where a run ends: the return with `SortPost`, or `Stp`. -/
def DoneS [Host] (Stp : MachineState → Prop) {α : Type} (rt : Runtime) (S : Nat) (σ : RtState)
    (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (Sorted : List α → Prop) (xs : List α) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ SortPost rt S σ At sz Sorted xs m0 st.data) ∨ Stp st

/-- Where a run ends: the return with `SortPost`, or a stop entry. -/
abbrev Done [Host] {α : Type} (rt : Runtime) (S : Nat) (σ : RtState) (At : DataMem → BitVec 64 → α → Prop) (sz : Nat)
    (Sorted : List α → Prop) (xs : List α) (m0 : MachineData) : MachineState → Prop :=
  DoneS AtStop rt S σ At sz Sorted xs m0

section
variable [Host] {α : Type} {rt : Runtime} {S F sz n0 : Nat} {σ : RtState} {At : DataMem → BitVec 64 → α → Prop}
  {xs : List α} {m0 : MachineData}

/-- The precondition, unpacked. -/
theorem pre_parts (hpre : SortPre rt S σ At sz n0 xs m0) :
    RtPre rt S σ m0 ∧ ElemsAt At sz m0.dmem (reg m0 .rdi) xs ∧ (reg m0 .rsi).toNat = xs.length ∧
      n0 ≤ xs.length ∧ (reg m0 .rdi).toNat + sz * xs.length < 2 ^ 64 ∧ sz * xs.length < 2 ^ 63 ∧
      Regions σ m0 S [(reg m0 .rdi, sz * xs.length)] ∧ m0.df = false :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8, _⟩ := hpre
  ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- RSP at the entry is 8 past a multiple of 16. -/
theorem pre_align (hpre : SortPre rt S σ At sz n0 xs m0) : (rspOf m0).toNat % 16 = 8 :=
  hpre.2.2.2.2.2.2.2.2

/-- The stack's bounds. -/
theorem stack_bounds (hpre : SortPre rt S σ At sz n0 xs m0) :
    S ≤ (rspOf m0).toNat ∧ (rspOf m0).toNat + 8 ≤ 2 ^ 64 :=
  ⟨hpre.1.1.1, hpre.1.1.2.1⟩

/-- The slice: off the stack, none of it the runtime's. -/
theorem slice_facts (hpre : SortPre rt S σ At sz n0 xs m0) :
    OffStack m0 S (reg m0 .rdi) (sz * xs.length) ∧ ∀ i < sz * xs.length, ¬σ.own (off (reg m0 .rdi) i) :=
  let h := (hpre.2.2.2.2.2.2.1.1 _ List.mem_cons_self); ⟨h.1, h.2.1⟩

/-- A slice byte is not the runtime's. -/
theorem slice_not_own (hpre : SortPre rt S σ At sz n0 xs m0) {i : Nat} (hi : i < sz * xs.length) :
    ¬σ.own (reg m0 .rdi + BitVec.ofNat 64 i) :=
  (slice_facts hpre).2 i hi

/-- The slice ends below `2^64`. -/
theorem slice_end (hpre : SortPre rt S σ At sz n0 xs m0) : (reg m0 .rdi).toNat + sz * xs.length < 2 ^ 64 :=
  hpre.2.2.2.2.1

/-- A slice byte's address. -/
theorem slice_addr (hpre : SortPre rt S σ At sz n0 xs m0) {i : Nat} (hi : i ≤ sz * xs.length) :
    (reg m0 .rdi + BitVec.ofNat 64 i).toNat = (reg m0 .rdi).toNat + i :=
  toNat_add_ofNat _ _ (by have := slice_end hpre; omega)

/-- Bytes of the slice are the heap part. -/
theorem slice_heap (hpre : SortPre rt S σ At sz n0 xs m0) {o n : Nat} (h : o + n ≤ sz * xs.length)
    (g' : Nat → BitVec 64) :
    ∀ j < n, Hs m0 sz xs.length g' (reg m0 .rdi + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  intro j hj
  have hend := slice_end hpre
  show InRange (reg m0 .rdi) (sz * xs.length) _
  rw [inRange_iff (by omega), addr_add, toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame byte: on the stack, not the runtime's. -/
theorem frame_not_own (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S) {a : BitVec 64}
    (h1 : (rspOf m0).toNat - F ≤ a.toNat) (h2 : a.toNat < (rspOf m0).toNat + 8) : ¬σ.own a := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  refine hpre.1.2.2.2.1 a ?_
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  omega

/-- An area off the stack is off the frame and the outer memory. -/
theorem off_frame (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S) {b : BitVec 64} {n : Nat}
    (h : OffStack m0 S b n) {i : Nat} (hi : i < n) :
    ¬((rspOf m0).toNat - F ≤ (b + BitVec.ofNat 64 i).toNat ∧ (b + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) ∧
      ¬Out S F m0 (b + BitVec.ofNat 64 i) := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨hnw, hap⟩ := h
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [rsp_sub hS0] at hap
  have ha : (b + BitVec.ofNat 64 i).toNat = b.toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨by rw [ha]; omega, fun hout => ?_⟩
  unfold Out at hout
  rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0, ha] at hout
  omega

/-- A slice byte is off the frame. -/
theorem slice_off_frame (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S) {i : Nat} (hi : i < sz * xs.length) :
    ¬((rspOf m0).toNat - F ≤ (reg m0 .rdi + BitVec.ofNat 64 i).toNat ∧
      (reg m0 .rdi + BitVec.ofNat 64 i).toNat < (rspOf m0).toNat + 8) :=
  (off_frame hpre hS (slice_facts hpre).1 hi).1

variable {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- The frame's base. -/
theorem base17 (hA : At2 k m0 F (Out S F m0) (Hs m0 sz xs.length) c P g st) :
    g 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [← hA.fixed.base, BitVec.add_sub_cancel]

/-- **A byte of a frame range.** -/
theorem inLim_fr (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out S F m0) (Hs m0 sz xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, F + 8))
    {lim : List (Nat × Nat × Nat)} (hl : Fr F lim = true) {a : BitVec 64}
    (h : InLim (c.envAt k g st.data) lim a) :
    (rspOf m0).toNat - F ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
  have hb' : (c.regions g)[q.1]? = some (b, n) := hb
  simp only [Fr, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  obtain ⟨hq0, hqF⟩ := hl q hq
  rw [hq0, Cut.regions_get, hrs0] at hb'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  rw [base17 hA, rsp_sub (by omega)] at h1 h2
  exact ⟨by omega, by omega⟩

/-- **The runtime and the slice across a leaf** that writes the frame only. -/
theorem leaf_fr (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S) (hloc : Local At sz)
    (hA : At2 k m0 F (Out S F m0) (Hs m0 sz xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, F + 8))
    {st' : MachineState} {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true) (hl : Fr F lim = true)
    (hinv : rt.Inv σ st.data.dmem) {L : List α} (hL : L.length = xs.length)
    (hv : ElemsAt At sz st.data.dmem (reg m0 .rdi) L) :
    rt.Inv σ st'.data.dmem ∧ ElemsAt At sz st'.data.dmem (reg m0 .rdi) L := by
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => ?_, ElemsAt.of_eq hloc hv fun i hi =>
    hso _ fun ha => slice_off_frame hpre hS (by rw [← hL]; exact hi) (inLim_fr hpre hS hA hrs0 hl ha)⟩
  obtain ⟨h1, h2⟩ := inLim_fr hpre hS hA hrs0 hl ha
  exact frame_not_own hpre hS h1 h2 ho

/-- **An element stored in the slice** by a leaf whose writes `lim` are element `p`'s bytes: the runtime's invariant and
the other elements kept. -/
theorem leaf_elem (hpre : SortPre rt S σ At sz n0 xs m0) (hloc : Local At sz)
    (hA : At2 k m0 F (Out S F m0) (Hs m0 sz xs.length) c P g st) {p : Nat} {L : List α} (hp : p < L.length)
    (hL : L.length = xs.length) {st' : MachineState} {Sy : SState} (hm : Match (c.envAt k g st.data) Sy st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hin : ∀ a, InLim (c.envAt k g st.data) lim a → ∃ t < sz, a = reg m0 .rdi + BitVec.ofNat 64 (sz * p + t))
    (hinv : rt.Inv σ st.data.dmem) (hv : ElemsAt At sz st.data.dmem (reg m0 .rdi) L) {x : α}
    (hx : At st'.data.dmem (off (reg m0 .rdi) (sz * p)) x) :
    rt.Inv σ st'.data.dmem ∧ ElemsAt At sz st'.data.dmem (reg m0 .rdi) (L.set p x) := by
  have hend := slice_end hpre
  have hpl : sz * p + sz ≤ sz * xs.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left sz (by omega)
  have hso := hm.sameOutside_within hA.wf hw
  refine ⟨rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => ?_, ElemsAt.set hloc hv hx fun t ht hout =>
    hso _ fun ha => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hin a ha
    exact slice_not_own hpre (by omega) ho
  · obtain ⟨t', ht', he⟩ := hin _ ha
    rw [hL] at ht
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **The return's postcondition**, from a cut whose dirty ranges are the frame's (`FrD`) and an exit that writes only the
slice besides: the slice holds `L`, a permutation of `xs` with `Sorted L`. -/
theorem post_of {Sorted : List α → Prop} (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S)
    (hA : At2 k m0 F (Out S F m0) (Hs m0 sz xs.length) c P g st) (hrs0 : c.rs[0]? = some (17, F + 8))
    (hd : FrD F c.dirty = true) {lim : List (Nat × Nat × Nat)}
    (hlim : ∀ a, InLim (c.envAt k g st.data) lim a → InRange (reg m0 .rdi) (sz * xs.length) a)
    {d : MachineData} (hsv : Saved m0 d) (hdf : d.df = false) (hk : Kept m0.dmem d.dmem)
    (hso : SameOutside m0.dmem d.dmem (fun q => InLim (c.envAt k g st.data) (c.dirty ++ lim) q ∨
      Hs m0 sz xs.length g q ∨ Out S F m0 q ∨ Unm m0 q))
    (hinv : rt.Inv σ d.dmem) {L : List α} (hv : ElemsAt At sz d.dmem (reg m0 .rdi) L)
    (hperm : L.Perm xs) (hsort : Sorted L) : SortPost rt S σ At sz Sorted xs m0 d := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hrt := hpre.1
  have hsame : SameOutside m0.dmem d.dmem (fun p ↦ σ.own p ∨ scratch m0 S p ∨
      InRange (reg m0 .rdi) (sz * xs.length) p ∨ (m0.dmem.get? p).isNone) := hso.mono fun a h => by
    rcases h with h | h | h | h
    · rcases inLim_append.mp h with h | h
      swap
      · exact .inr (.inr (.inl (hlim a h)))
      obtain ⟨q, hq, b, n, hb, h1, h2⟩ := h
      simp only [FrD, List.all_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
      obtain ⟨hq0, hqF⟩ := hd q hq
      have hb' : (c.regions g)[q.1]? = some (b, n) := hb
      rw [hq0, Cut.regions_get, hrs0] at hb'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      rw [base17 hA, rsp_sub (by omega)] at h1 h2
      refine .inr (.inl ?_)
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
      omega
    · exact .inr (.inr (.inl h))
    · refine .inr (.inl ?_)
      unfold Out at h
      unfold scratch
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at h ⊢
      omega
    · exact .inr (.inr (.inr h))
  have hgot := (hpre.2.2.2.2.2.2.1.1 _ List.mem_cons_self).2.2
  refine ⟨σ, L, ⟨⟨hsv.1, fun p _ => hsv.2 p⟩, hinv, LiveApart.kept hrt.2.2.1 hk, hsame, fun a h => .inl h,
    gotSlots_post hrt.2.2.2.2.1 hrt.2.2.2.2.2 hsame hgot (fun _ h => .inl h) hrt.2.2.2.2.1.2.1, rfl, rfl⟩, rfl,
    fun a ha ho => ?_, hv, hperm, hsort, hdf⟩
  obtain ⟨i, hi, rfl⟩ := inRange_elim' ha
  exact slice_not_own hpre hi ho

/-- **A cut's regions beyond the frame are new at an edge**: each inside an area `x` of `areas` (off the stack, data
memory at the entry), apart from the others unless both are read-only. -/
theorem fresh (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S) {areas : List (BitVec 64 × Nat)}
    (har : ∀ x ∈ areas, OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8)) (hborn : B.born = [])
    (hx : ∀ r b n, 1 ≤ r → (B.regions g')[r]? = some (b, n) →
      0 < n ∧ ∃ x ∈ areas, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o)
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) :
    Fresh2 m0 d (Out S F m0) B g' 1 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  intro r hr b n hb
  obtain ⟨hn, x, hxm, o, ho, rfl⟩ := hx r b n hr hb
  obtain ⟨hoff, hmapx⟩ := har x hxm
  have hnw := hoff.1
  have hapS := hoff.2
  unfold NoWrap at hnw
  unfold Apart at hapS
  rw [rsp_sub hS0] at hapS
  have hb' : (x.1 + BitVec.ofNat 64 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun i hi => hk _ (by rw [addr_add]; exact hmapx _ (by omega)),
    by unfold NoWrap; rw [hb']; omega, fun r2 b2 n2 hne hb2 hro' => ?_, fun _ i hi hout => ?_,
    fun h => by rw [hborn] at h; cases h⟩
  · by_cases h2 : 1 ≤ r2
    · exact hap r r2 _ _ b2 n2 hr h2 (Ne.symm hne) hb hb2 hro'
    · obtain rfl : r2 = 0 := by omega
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rw [hb', rsp_sub (by omega)]
      omega
  · rw [addr_add] at hout
    exact (off_frame hpre hS hoff (i := o + i) (by omega)).2 hout

/-- **A cut's regions beyond the frame are new at an edge, some born on the stack**: a region not born inside an area
of `areas` (off the stack, data memory at the entry), a born one inside the stack below the frame (the outer memory);
two of one kind apart unless both are read-only. -/
theorem fresh_born (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S) {areas : List (BitVec 64 × Nat)}
    (har : ∀ x ∈ areas, OffStack m0 S x.1 x.2 ∧ Mapped m0.dmem x.1 x.2) {B : Cut2}
    {g' : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem)
    (h0 : (B.regions g')[0]? = some (rspOf m0 - BitVec.ofNat 64 F, F + 8))
    (hx : ∀ r b n, 1 ≤ r → (B.regions g')[r]? = some (b, n) → 0 < n ∧
      (r ∉ B.born → ∃ x ∈ areas, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o) ∧
      (r ∈ B.born → ∃ o, o + n ≤ S - F ∧ b = rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 o))
    (hap : ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → (r ∈ B.born ↔ r2 ∈ B.born) →
      Apart b n b2 n2) :
    Fresh2 m0 d (Out S F m0) B g' 1 := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hsb : ∀ o, o ≤ S → (rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - S + o :=
    fun o ho => by rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0]
  -- where each region lies: a born one on the stack below the frame, another off the stack
  have hwhere : ∀ r b n, 1 ≤ r → (B.regions g')[r]? = some (b, n) →
      (r ∈ B.born ∧ (rspOf m0).toNat - S ≤ b.toNat ∧ b.toNat + n ≤ (rspOf m0).toNat - F) ∨
      (r ∉ B.born ∧ OffStack m0 S b n ∧ ∃ x ∈ areas, ∃ o, o + n ≤ x.2 ∧ b = x.1 + BitVec.ofNat 64 o) := by
    intro r b n hr hb
    obtain ⟨hn, hnb, hbb⟩ := hx r b n hr hb
    by_cases hrb : r ∈ B.born
    · obtain ⟨o, ho, rfl⟩ := hbb hrb
      exact .inl ⟨hrb, by rw [hsb o (by omega)]; omega, by rw [hsb o (by omega)]; omega⟩
    · obtain ⟨x, hxm, o, ho, rfl⟩ := hnb hrb
      obtain ⟨⟨hnw, hapS⟩, -⟩ := har x hxm
      unfold NoWrap at hnw
      unfold Apart at hapS
      have hb' : (x.1 + BitVec.ofNat 64 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
      refine .inr ⟨hrb, ⟨by unfold NoWrap; rw [hb']; omega, ?_⟩, x, hxm, o, ho, rfl⟩
      unfold Apart
      rw [hb']
      omega
  intro r hr b n hb
  obtain ⟨hn, hnb, hbb⟩ := hx r b n hr hb
  have hap' : ∀ r2 b2 n2, r2 ≠ r → (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) →
      Apart b n b2 n2 := fun r2 b2 n2 hne hb2 hro' => by
    by_cases h2 : 1 ≤ r2
    · by_cases hk2 : r ∈ B.born ↔ r2 ∈ B.born
      · exact hap r r2 _ _ b2 n2 hr h2 (Ne.symm hne) hb hb2 hro' hk2
      · rcases hwhere r b n hr hb with ⟨h1, h2', h3⟩ | ⟨h1, ⟨-, h2'⟩, -⟩ <;>
          rcases hwhere r2 b2 n2 h2 hb2 with ⟨h1', h2'', h3'⟩ | ⟨h1', ⟨-, h2''⟩, -⟩
        · exact absurd (iff_of_true h1 h1') hk2
        · unfold Apart at h2'' ⊢; rw [rsp_sub hS0] at h2''; omega
        · unfold Apart at h2' ⊢; rw [rsp_sub hS0] at h2'; omega
        · exact absurd (iff_of_false h1 h1') hk2
    · obtain rfl : r2 = 0 := by omega
      rw [h0, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb2
      unfold Apart
      rw [rsp_sub (by omega)]
      rcases hwhere r b n hr hb with ⟨-, h2', h3⟩ | ⟨-, ⟨-, h2'⟩, -⟩
      · omega
      · unfold Apart at h2'; rw [rsp_sub hS0] at h2'; omega
  by_cases hrb : r ∈ B.born
  · obtain ⟨o, ho, rfl⟩ := hbb hrb
    refine ⟨fun i hi => ?_, by unfold NoWrap; rw [hsb o (by omega)]; omega, hap', fun h => absurd hrb h,
      fun _ i hi => .inl ?_⟩
    · rw [addr_add]
      exact hk _ (hpre.1.1.2.2 (o + i) (by omega))
    · unfold Out
      rw [inRange_iff (by rw [rsp_sub hS0]; omega), addr_add, hsb _ (by omega), rsp_sub hS0]
      omega
  · obtain ⟨x, hxm, o, ho, rfl⟩ := hnb hrb
    obtain ⟨hoff, hmapx⟩ := har x hxm
    have hnw := hoff.1
    unfold NoWrap at hnw
    have hb' : (x.1 + BitVec.ofNat 64 o).toNat = x.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    refine ⟨fun i hi => hk _ (by rw [addr_add]; exact hmapx _ (by omega)), by unfold NoWrap; rw [hb']; omega, hap',
      fun _ i hi hout => ?_, fun h => absurd h hrb⟩
    rw [addr_add] at hout
    exact (off_frame hpre hS hoff (i := o + i) (by omega)).2 hout

/-- The entry's ghosts. -/
abbrev g0 (m0 : MachineData) (F : Nat) : Nat → BitVec 64 := entryG m0 F []

theorem g0_reg (r : Reg64) : g0 m0 F r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 F r

theorem g0_17 : g0 m0 F 17 = rspOf m0 - BitVec.ofNat 64 F := by
  rw [g0, entryG_low (by decide)]; rfl

/-- **At the entry**: the frame its one region. -/
theorem entry_at (hpre : SortPre rt S σ At sz n0 xs m0) (hS : F ≤ S) :
    At2 k m0 F (Out S F m0) (Hs m0 sz xs.length) (Cut2.entry F [] [] []) (fun _ d => d.df = false) (g0 m0 F)
      ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_bounds hpre
  have hF := rsp_sub (x := rspOf m0) (n := F) (by omega)
  have hrs : ((Cut2.entry F [] [] []).envAt k (g0 m0 F) m0).regions = [(rspOf m0 - BitVec.ofNat 64 F, F + 8)] := by
    show [(g0 m0 F 17, F + 8)] = _
    rw [g0_17]
  have hfr : ∀ i < F + 8, (rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - F + i :=
    fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hF]
  refine At2.entry2 (wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_) (fun w hw => by cases hw)
    (fun r b n hr i hi hout => ?_) hpre.2.2.2.2.2.2.2.1
  · rw [hrs, List.mem_singleton] at hx
    subst hx
    unfold NoWrap; rw [hF]; omega
  · rw [hrs, List.mem_singleton] at hx
    subst hx
    intro i hi
    have := hpre.1.1.2.2 (S - F + i) (by omega)
    have he : rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - F + i) =
        rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 i := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [rsp_sub hS0]; omega), rsp_sub hS0, hfr i hi]
      omega
    rwa [he] at this
  · rw [hrs]; exact List.pairwise_singleton _ _
  · have hr' : ((Cut2.entry F [] [] []).envAt k (g0 m0 F) m0).regions[r]? = some (b, n) := hr
    rw [hrs] at hr'
    unfold Out at hout
    rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at hout
    match r, hr' with
    | 0, hr' =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
      obtain ⟨rfl, rfl⟩ := hr'
      rw [hfr i hi] at hout; omega

end

end

end ProverAsm.Bus.X64.Sort

module

public import ProverAsm.Commit.X64.StandardLoopExec
public import ProverAsm.Commit.X64.StandardMath

/-!
# `standard`'s rows

From `memcpy`'s return (`AtB26`) to the scaling (`AtB41`, `.LBB615_36`): the rows' block `P` holds the rows
`rawW dim j` end to end, row `j` from word `aOf dim j` (`Rows`).

The nested loop: at a row's head (`b30`, `RowHead i`) the code makes row `i + 1` from row `i`, one word per
iteration of `b33` to `b32` (`RowIn i k`): entry `k + 1` of row `i` times itself plus the row's first. The bounds
checks hold since a row has at least two entries, and `grow_one` is never called since the vector's length stays below
its capacity `nOf dim`. Below two rows `b26` goes straight to the scaling.

Frame words (`Slots`): `comOffs` set before the loop, `rowOffs` at each row's head, `456(%rsp)` the vector's length.
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustc NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Commit.X64 ProverAsm.FieldE

@[expose] public section

/-- Row `i`'s first word in the vector, `Σ_{t<i} (dim - t)`. -/
def aOf (dim i : Nat) : Nat := ((List.range i).map (dim - ·)).sum

/-- **The vector's rows** below `i` and the first `k` entries of row `i`: entry `t` of row `j` at word
`aOf dim j + t` of `P`. -/
def Rows (d : DataMem) (P : BitVec 64) (dim i k : Nat) : Prop :=
  ∀ j t, (j < i ∧ t < dim - j ∨ j = i ∧ t < k) →
    W d (P + BitVec.ofNat 64 (8 * (aOf dim j + t))) ((rawW dim j).getD t 0)

/-- Frame words: for each `(o, x)` of `os` and `xs`, the word at `o` from the frame's base is `x`. -/
def Slots (d : DataMem) (m0 : MachineData) (os : List Nat) (xs : List (BitVec 64)) : Prop :=
  ∀ p ∈ os.zip xs, W d (fbase m0 + BitVec.ofNat 64 p.1) p.2

/-- The frame words set before the loop. -/
def comOffs : List Nat := [8, 96, 104, 176, 184, 200, 440, 448]

/-- Their values: the basis, `8 dim`, `dim + 1`, the field's `27` (16 bytes), the result's address, the vector's
capacity and pointer. -/
def comVals (dim : Nat) (B P out : BitVec 64) : List (BitVec 64) :=
  [B, BitVec.ofNat 64 (8 * dim), BitVec.ofNat 64 (dim + 1), BitVec.ofNat 64 27, 0#64, out, BitVec.ofNat 64 (nOf dim), P]

/-- The frame words set at a row's head. -/
def rowOffs : List Nat := [16, 24, 32, 48, 56, 64, 72, 80, 112]

/-- Their values at row `i`, of length `L = dim - i` from word `a = aOf dim i`. -/
def rowVals (dim i : Nat) : List (BitVec 64) :=
  [BitVec.ofNat 64 (dim - i), BitVec.ofNat 64 (i + 1), BitVec.ofNat 64 (aOf dim i), BitVec.ofNat 64 (dim - i - 1),
    BitVec.ofNat 64 (i + 2), BitVec.ofNat 64 (8 * aOf dim i), BitVec.ofNat 64 (8 * (dim - i)),
    BitVec.ofNat 64 (dim - i - 1), BitVec.ofNat 64 (aOf dim i + 1)]

section
variable [Kraken.Labels]

/-- **Along the rows**: `Core`, the basis's block and the vector's, live. -/
structure RowsSt (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
    (B P : BitVec 64) (d : MachineData) : Prop extends Core rt S σ0 dim m0 σ d where
  blkB : Blk σ0 m0 σ B (8 * dim)
  blkP : Blk σ0 m0 σ P (8 * nOf dim)
  live : σ.live = (P, 8 * nOf dim) :: (B, 8 * dim) :: σ0.live

variable [Host]

variable (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (dim : Nat) (m0 : MachineData) (σ : RtState)
  (B P : BitVec 64)

/-- **At a row's head** (`b30`): rows `0` to `i` written, row `i + 1` to make, `i + 2 ≤ dim`. -/
structure RowHead (i : Nat) (st : MachineState) : Prop extends RowsSt rt S σ0 dim m0 σ B P st.data where
  pc : st.pc = Host.addrOf (k + b30Offset)
  com : Slots st.data.dmem m0 comOffs (comVals dim B P (reg m0 .rdi))
  s456 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 456) (BitVec.ofNat 64 (aOf dim (i + 1)))
  rows : Rows st.data.dmem P dim (i + 1) 0
  lt : i + 2 ≤ dim
  rax : reg st.data .rax = BitVec.ofNat 64 (aOf dim i)
  rcx : reg st.data .rcx = P
  rdx : reg st.data .rdx = BitVec.ofNat 64 (8 * (dim - i))
  rsi : reg st.data .rsi = BitVec.ofNat 64 (dim - i)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (i + 1)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (dim - i - 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (aOf dim (i + 1))
  r14 : reg st.data .r14 = BitVec.ofNat 64 (aOf dim i + 1)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (8 * aOf dim i)

/-- **In a row**: entry `j` of row `i + 1` to make, `j + 1 < dim - i`; the row's words in the frame. -/
structure RowAt (i j : Nat) (d : MachineData) : Prop extends RowsSt rt S σ0 dim m0 σ B P d where
  com : Slots d.dmem m0 comOffs (comVals dim B P (reg m0 .rdi))
  row : Slots d.dmem m0 rowOffs (rowVals dim i)
  s456 : W d.dmem (fbase m0 + BitVec.ofNat 64 456) (BitVec.ofNat 64 (aOf dim (i + 1) + j))
  rows : Rows d.dmem P dim (i + 1) j
  lt : i + 2 ≤ dim
  jlt : j + 1 < dim - i
  rax : reg d .rax = BitVec.ofNat 64 (aOf dim i)
  rcx : reg d .rcx = P
  rsi : reg d .rsi = BitVec.ofNat 64 (dim - i)
  rdi : reg d .rdi = BitVec.ofNat 64 (i + 1)
  rbp : reg d .rbp = BitVec.ofNat 64 (dim - i - 1 - j)
  r13 : reg d .r13 = BitVec.ofNat 64 (aOf dim (i + 1) + j)
  r14 : reg d .r14 = BitVec.ofNat 64 (aOf dim i + 1 + j)
  r15 : reg d .r15 = BitVec.ofNat 64 (8 * (aOf dim i + j))

/-- **At the inner loop's head** (`b33`). -/
structure RowIn (i j : Nat) (st : MachineState) : Prop extends RowAt rt S σ0 dim m0 σ B P i j st.data where
  pc : st.pc = Host.addrOf (k + b33Offset)

/-- **At the product** (`b32`): entry `j + 1` of row `i` in RBX, it plus the row's first in R12. -/
structure AtMul (i j : Nat) (st : MachineState) : Prop extends RowAt rt S σ0 dim m0 σ B P i j st.data where
  pc : st.pc = Host.addrOf (k + b32Offset)
  rbx : reg st.data .rbx = (rawW dim i).getD (j + 1) 0
  r12 : reg st.data .r12 = (rawW dim i).getD 0 0 ^^^ (rawW dim i).getD (j + 1) 0

/-- **At a row's end** (`b29`): rows `0` to `i + 1` written. -/
structure RowEnd (i : Nat) (st : MachineState) : Prop extends RowsSt rt S σ0 dim m0 σ B P st.data where
  pc : st.pc = Host.addrOf (k + b29Offset)
  com : Slots st.data.dmem m0 comOffs (comVals dim B P (reg m0 .rdi))
  row : Slots st.data.dmem m0 rowOffs (rowVals dim i)
  s456 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 456) (BitVec.ofNat 64 (aOf dim (i + 1 + 1)))
  rows : Rows st.data.dmem P dim (i + 1 + 1) 0
  lt : i + 2 ≤ dim
  rax : reg st.data .rax = BitVec.ofNat 64 (aOf dim i)
  rcx : reg st.data .rcx = P
  rsi : reg st.data .rsi = BitVec.ofNat 64 (dim - i)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (i + 1)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (aOf dim (i + 1 + 1))

/-- **The rows written** (`b41`, `.LBB615_36`): the vector's `nOf dim` words, the rows, at `P` in RCX. -/
structure AtB41 (st : MachineState) : Prop extends RowsSt rt S σ0 dim m0 σ B P st.data where
  pc : st.pc = Host.addrOf (k + b41Offset)
  slotB : W st.data.dmem (fbase m0 + BitVec.ofNat 64 8) B
  s200 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 200) (reg m0 .rdi)
  s440 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 440) (BitVec.ofNat 64 (nOf dim))
  s448 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 448) P
  s456 : W st.data.dmem (fbase m0 + BitVec.ofNat 64 456) (BitVec.ofNat 64 (nOf dim))
  rows : Rows st.data.dmem P dim dim 0
  rcx : reg st.data .rcx = P
  r12 : reg st.data .r12 = BitVec.ofNat 64 (8 * dim)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (nOf dim)

end

end

/-! ## The rows' arithmetic -/

public section

theorem aOf_succ (dim i : Nat) : aOf dim (i + 1) = aOf dim i + (dim - i) := by
  simp [aOf, List.range_succ]

theorem aOf_mono (dim : Nat) {i i' : Nat} (h : i ≤ i') : aOf dim i ≤ aOf dim i' := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [aOf_succ]; omega

theorem aOf_self : ∀ d < 64, aOf d d = nOf d := by decide +kernel

/-- Entry `t < dim - j` of row `j < dim` is a word of the vector. -/
theorem aOf_lt {dim j t : Nat} (hd : dim < 64) (hj : j < dim) (ht : t < dim - j) : aOf dim j + t < nOf dim := by
  have := aOf_mono dim (show j + 1 ≤ dim by omega)
  rw [aOf_succ, aOf_self dim hd] at this
  omega

theorem rawW_zero_getD {dim t : Nat} (ht : t < dim) : (rawW dim 0).getD t 0 = 1#64 <<< t := by
  simp [rawW, basisW, List.getD_eq_getElem?_getD, ht]

/-- **Entry `t` of row `i + 1`**: entry `t + 1` of row `i` times itself plus the row's first. -/
theorem rawW_succ_getD {dim i t : Nat} (ht : t + 1 < (rawW dim i).length) :
    (rawW dim (i + 1)).getD t 0 =
      mul64 ((rawW dim i).getD (t + 1) 0) ((rawW dim i).getD (t + 1) 0 ^^^ (rawW dim i).getD 0 0) := by
  rw [rawW]
  cases h : rawW dim i with
  | nil => rw [h] at ht; simp at ht
  | cons a l =>
    rw [h] at ht
    simp only [List.length_cons] at ht
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < l.length by omega)]

/-- The vector's words below `aOf dim i + k` hold the rows. -/
theorem Rows.keep {d d' : DataMem} {P : BitVec 64} {dim i k : Nat} (h : Rows d P dim i k)
    (hw : ∀ n < aOf dim i + k, ∀ x, W d (P + BitVec.ofNat 64 (8 * n)) x → W d' (P + BitVec.ofNat 64 (8 * n)) x) :
    Rows d' P dim i k := fun j t ht => hw _ (by
  rcases ht with ⟨hj, ht⟩ | ⟨rfl, ht⟩
  · have := aOf_mono dim (show j + 1 ≤ i by omega)
    rw [aOf_succ] at this
    omega
  · omega) _ (h j t ht)

/-- **A word written**: entry `k` of row `i`, at word `aOf dim i + k`. -/
theorem Rows.write {d d' : DataMem} {P : BitVec 64} {dim i k : Nat} (h : Rows d P dim i k)
    (hw : ∀ n < aOf dim i + k, ∀ x, W d (P + BitVec.ofNat 64 (8 * n)) x → W d' (P + BitVec.ofNat 64 (8 * n)) x)
    (hn : W d' (P + BitVec.ofNat 64 (8 * (aOf dim i + k))) ((rawW dim i).getD k 0)) :
    Rows d' P dim i (k + 1) := fun j t ht => by
  rcases ht with ht | ⟨rfl, ht⟩
  · exact (h.keep hw) j t (.inl ht)
  · rcases Nat.lt_or_ge t k with htk | htk
    · exact (h.keep hw) j t (.inr ⟨rfl, htk⟩)
    · rw [show t = k by omega]; exact hn

/-- A row complete is the next row with none of its entries. -/
theorem Rows.next {d : DataMem} {P : BitVec 64} {dim i : Nat} (h : Rows d P dim i (dim - i)) :
    Rows d P dim (i + 1) 0 := fun j t ht => h j t (by
  rcases ht with ⟨hj, ht⟩ | ⟨-, ht⟩
  · rcases Nat.lt_or_ge j i with h' | h'
    · exact .inl ⟨h', ht⟩
    · obtain rfl : j = i := by omega
      exact .inr ⟨rfl, ht⟩
  · omega)

/-- The basis copied is row `0`. -/
theorem Rows.init {d : DataMem} {P : BitVec 64} {dim : Nat} (h : Filled d P dim) : Rows d P dim 1 0 :=
  fun j t ht => by
    rcases ht with ⟨hj, ht⟩ | ⟨-, ht⟩
    · obtain rfl : j = 0 := by omega
      rw [rawW_zero_getD (by omega), show aOf dim 0 = 0 from rfl, Nat.zero_add]
      exact h t (by omega)
    · omega

/-! ## Words -/

theorem ult_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem eq_ofNat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
    rw [ofNat_eq_iff ha hb]
    exact h

theorem add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem sub_ofNat {a b : Nat} (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Adding `2 ^ 64 - c` is subtracting `c`. -/
theorem add_neg_ofNat {a c n : Nat} (hn : n + c = 2 ^ 64) (h : c ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 n = BitVec.ofNat 64 (a - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem mul8_ofNat (a : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * a) := by
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

end

/-! ## Frame words and the vector's along a block -/

public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {dim : Nat} {m0 : MachineData}

omit [Kraken.Labels] in
theorem Slots.get {d : DataMem} {os : List Nat} {xs : List (BitVec 64)} (h : Slots d m0 os xs) {o : Nat}
    {x : BitVec 64} (hp : (o, x) ∈ os.zip xs) : W d (fbase m0 + BitVec.ofNat 64 o) x := h _ hp

omit [Kraken.Labels] in
/-- Frame words kept where memory is the same. -/
theorem Slots.keep {d d' : DataMem} {R : BitVec 64 → Prop} {os : List Nat} {xs : List (BitVec 64)}
    (h : Slots d m0 os xs) (hs : SameOutside d d' R)
    (hR : ∀ o ∈ os, ∀ i < 8, ¬ R (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) : Slots d' m0 os xs :=
  fun p hp => W_keep (h p hp) hs (hR p.1 (List.of_mem_zip hp).1)

/-- **Frame words a block does not write** are kept. -/
theorem Slots.keep_block {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d') (hwf : env.WFRo)
    (hb : env.regions[0]? = some (frameLo m0, 6648)) (hnw : (frameLo m0).toNat + 6648 ≤ 2 ^ 64)
    {os : List Nat} {xs : List (BitVec 64)} (h : Slots env.mem0 m0 os xs)
    (hos : os.all (fun o => decide (o + 8 ≤ 6640) &&
      S'.mem.all (fun w => w.r == 0 && (decide (w.off + w.n ≤ 8 + o) || decide (16 + o ≤ w.off)))) = true) :
    Slots d'.dmem m0 os xs := fun p hp => by
  have ho := List.all_eq_true.mp hos p.1 (List.of_mem_zip hp).1
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at ho
  exact W_frame_block hm hwf hb hnw ho.1 (fun w hw => ⟨(ho.2 w hw).1, (ho.2 w hw).2⟩) (h p hp)

/-- Memory after a block whose writes are in region 0 from `lo` to `L` or in region 1. -/
theorem same_of_writes2 {env : Env} {S' : SState} {m : MachineData} (hm : Match env S' m) (hwf : env.WFRo)
    {a b : BitVec 64} {n0 n1 lo L : Nat} (h0 : env.regions[0]? = some (a, n0))
    (h1 : env.regions[1]? = some (b, n1)) (hL : a.toNat + L ≤ 2 ^ 64)
    (h : S'.mem.all (fun w => (w.r == 0 && decide (lo ≤ w.off) && decide (w.off + w.n ≤ L)) ||
      (w.r == 1 && decide (w.off + w.n ≤ n1))) = true) :
    SameOutside env.mem0 m.dmem (fun p => InRange (a + BitVec.ofNat 64 lo) (L - lo) p ∨ InRange b n1 p) := by
  intro p hp
  refine hm.get?_mem0_ro hwf fun ⟨w, hw, b', sz, hb', h1', h2'⟩ => hp ?_
  have := List.all_eq_true.mp h w hw
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with ⟨⟨hr0, hlo⟩, hle⟩ | ⟨hr1, hle⟩
  · rw [hr0, h0] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    left
    rw [inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hr1, h1] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    right
    rw [inRange_iff (hwf.noWrap 1 _ _ h1)]
    omega

omit [Kraken.Labels] in
/-- A window of a block is a region a block may write. -/
theorem Blk.wrOk {P : BitVec 64} {N o n : Nat} {d : DataMem} (hb : Blk σ0 m0 σ P N) (hm : Mapped d P N)
    (ho : o + n ≤ N) (hn : 0 < n) : WrOk σ0 m0 d (P + BitVec.ofNat 64 o, n) := by
  have hw := hb.nowrap
  unfold NoWrap at hw
  refine ⟨fun i hi => by rw [addr_add]; exact hm _ (by omega), ?_, hn, fun i hi => .inl ?_⟩
  · show _ + _ ≤ _
    rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega
  · rw [addr_add]; exact hb.fresh _ (by omega)

/-- A window of a block is apart from the frame. -/
theorem Blk.apart_frame (c : Env0 rt S σ0 dim m0) {P : BitVec 64} {N o n : Nat} (hb : Blk σ0 m0 σ P N)
    (ho : o + n ≤ N) (hn : 0 < n) : Apart (frameLo m0) 6648 (P + BitVec.ofNat 64 o) n := by
  have hw := hb.nowrap
  unfold NoWrap at hw
  have hlo := c.frameLo_toNat
  have := c.rsp
  have := c.hS
  refine apart_fresh (by unfold NoWrap; rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega)
    (by unfold NoWrap; omega) hn (by decide) (fun i hi => ?_) fun i hi => c.frame_byte hi
  rw [addr_add]; exact hb.fresh _ (by omega)

omit [Kraken.Labels] in
/-- Two windows of a block apart in it are apart. -/
theorem Blk.apart_words {P : BitVec 64} {N o n o' n' : Nat} (hb : Blk σ0 m0 σ P N) (ho : o + n ≤ N)
    (ho' : o' + n' ≤ N) (hn : 0 < n) (hn' : 0 < n') (h : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (P + BitVec.ofNat 64 o) n (P + BitVec.ofNat 64 o') n' := by
  have hw := hb.nowrap
  unfold NoWrap at hw
  unfold Apart
  rw [Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- A frame word is none of a block's window. -/
theorem Blk.frame_word_not (c : Env0 rt S σ0 dim m0) {P : BitVec 64} {N o n : Nat} (hb : Blk σ0 m0 σ P N)
    (ho : o + n ≤ N) {o' : Nat} (ho' : o' + 8 ≤ 6640) :
    ∀ i < 8, ¬ InRange (P + BitVec.ofNat 64 o) n (fbase m0 + BitVec.ofNat 64 o' + BitVec.ofNat 64 i) := by
  intro i hi hin
  obtain ⟨t, ht, he⟩ := addr_of_inRange hin
  have h1 : fbase m0 + BitVec.ofNat 64 o' + BitVec.ofNat 64 i = frameLo m0 + BitVec.ofNat 64 (8 + o' + i) := by
    rw [addr_add, ← frame_addr, Nat.add_assoc]
  exact fresh_not_frame c (hb.fresh (o + t) (by omega)) (j := 8 + o' + i) (by omega)
    ((addr_add _ _ _).symm.trans (he.symm.trans h1))

/-- A word of a block is none of the frame. -/
theorem Blk.word_not_frame (c : Env0 rt S σ0 dim m0) {P : BitVec 64} {N o : Nat} (hb : Blk σ0 m0 σ P N)
    (ho : o + 8 ≤ N) : ∀ i < 8, ¬ InRange (frameLo m0) 6648 (P + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hin
  obtain ⟨t, ht, he⟩ := addr_of_inRange hin
  rw [addr_add] at he
  exact fresh_not_frame c (hb.fresh _ (by omega)) ht he

/-- A frame word is none of the frame's bytes from `lo` to `L` when it ends below `lo` or starts from `L`. -/
theorem frame_word_out (c : Env0 rt S σ0 dim m0) {lo L o : Nat} (hlL : lo ≤ L) (hL : L ≤ 6640) (ho : o + 8 ≤ 6640)
    (h : 16 + o ≤ lo ∨ L ≤ 8 + o) :
    ∀ i < 8, ¬ InRange (frameLo m0 + BitVec.ofNat 64 lo) (L - lo) (fbase m0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  intro i hi hin
  have hlo := c.frameLo_toNat
  have := c.rsp
  have := c.hS
  rw [addr_add, ← frame_addr, inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega),
    Sym.toNat_add_ofNat _ _ (by omega), Sym.toNat_add_ofNat _ _ (by omega)] at hin
  omega

/-- **`Core` across a block** that writes frame bytes from `lo ≥ 16` to `L ≤ 6592` and a window of a live block. -/
theorem core_heap (c : Env0 rt S σ0 dim m0) {d d' : MachineData} (hc : Core rt S σ0 dim m0 σ d) {lo L : Nat}
    (hlo : 16 ≤ lo) (hlL : lo ≤ L) (hL : L ≤ 6592) {P : BitVec 64} {N o : Nat} (hb : Blk σ0 m0 σ P N) (ho : o + 8 ≤ N)
    (hs : SameOutside d.dmem d'.dmem
      (fun p => InRange (frameLo m0 + BitVec.ofNat 64 lo) (L - lo) p ∨ InRange (P + BitVec.ofNat 64 o) 8 p))
    (hk : Kept d.dmem d'.dmem) (hrsp : rspOf d' = fbase m0) (hdf : d'.df = false) : Core rt S σ0 dim m0 σ d' := by
  have hlo' := c.frameLo_toNat
  have hr := c.rsp
  have hS := c.hS
  have keep : ∀ o', (16 + o' ≤ lo ∨ L ≤ 8 + o') → o' + 8 ≤ 6640 → ∀ x,
      W d.dmem (fbase m0 + BitVec.ofNat 64 o') x → W d'.dmem (fbase m0 + BitVec.ofNat 64 o') x :=
    fun o' h1 h2 x hx => W_keep hx hs fun i hi hin => hin.elim (frame_word_out c hlL (by omega) h2 h1 i hi)
      (hb.frame_word_not c ho h2 i hi)
  refine ⟨hrsp, traj_write hc.traj c.entry hs hk fun p hp => ?_, by
      simpa using keep 0 (.inl (by omega)) (by omega) _ (by simpa using hc.hdim),
    ⟨keep _ (.inr (by omega)) (by omega) _ hc.pushed.rbx, keep _ (.inr (by omega)) (by omega) _ hc.pushed.r12,
      keep _ (.inr (by omega)) (by omega) _ hc.pushed.r13, keep _ (.inr (by omega)) (by omega) _ hc.pushed.r14,
      keep _ (.inr (by omega)) (by omega) _ hc.pushed.r15, keep _ (.inr (by omega)) (by omega) _ hc.pushed.rbp⟩,
    hdf⟩
  rcases hp with hp | hp
  · left
    rw [inRange_iff (by rw [Sym.toNat_add_ofNat _ _ (by omega)]; omega), Sym.toNat_add_ofNat _ _ (by omega)] at hp
    exact scratch_of_sub hr.1 (by omega) (by omega)
  · exact .inr (.inr (window_bytes hb ho hp))

/-- A word of a block that a frame-only block's writes do not cover is kept. -/
theorem Blk.keep_frame (c : Env0 rt S σ0 dim m0) {P : BitVec 64} {N : Nat} (hb : Blk σ0 m0 σ P N) {d d' : DataMem}
    (hs : SameOutside d d' (InRange (frameLo m0) 6648)) {n : Nat} (hn : 8 * n + 8 ≤ N) {x : BitVec 64}
    (h : W d (P + BitVec.ofNat 64 (8 * n)) x) : W d' (P + BitVec.ofNat 64 (8 * n)) x :=
  W_keep h hs (hb.word_not_frame c hn)

end

end

end ProverAsm.Commit.X64.Standard

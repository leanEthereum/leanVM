module

public import ProverAsm.Bus.X64.Balance.Steps.GroupScan
public import ProverAsm.Bus.X64.Balance.Steps.Reserve

/-!
# `prove_balance`'s groups: a group's blocks collected

From the shape's first block `j` (1835) the code collects the blocks of the shape into the group's
`Vec<&LeafBlock>` (`blocks.iter().filter(..).collect()`, directives 1835 to 1871): `malloc(32)` (1835) for a buffer
of four pointers, block `j`'s address its first (1836, 1838). Past `j` the loop's head (1846, 1849) reads block `n`
(1853): a block of another shape moves on (1849); one of the shape is pushed at the buffer's slot `len` (1871), after
`do_reserve_and_handle` (1867) when the buffer is full. Past the last block the code sorts the pointers by their
blocks' `offset`s, below 21 by `insertion_sort_shift_left` (2249), else by `driftsort_main` (2254), and below two not
at all (1884); with only block `j` it goes straight to `filled`'s `malloc(88)` (1896).

The `Vec` is at `272(%rsp)`, as the shapes' was: its capacity (ghost 1034), its buffer (1035), the newest of the blocks;
its length at `608(%rsp)` (1076). It holds the addresses of shape `i`'s blocks before block `n` (`refs`, `ptrs`).
Past the loop the buffer is at `160(%rsp)` (1020), the capacity at `96(%rsp)` (1012).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq mul_eq)
open ProverAsm.Contract.Sort (ElemsAt)
open ProverAsm.Model.Sort (stableSort)
open ProverAsm.Statement.RawVec

@[expose] public section

/-- Shape `i`'s blocks among the first `n` of `ks`: their indices, in order. -/
def refs (ks : List (Nat × Nat)) (i n : Nat) : List Nat :=
  (List.range n).filter fun j => ks.getD j (0, 0) = (shapesOf ks).getD i (0, 0)

/-- The addresses of the blocks at `p` of the indices `js`. -/
def ptrs (p : BitVec 64) (js : List Nat) : List Nat := js.map fun j => (off p (88 * j)).toNat

/-- **The group's `Vec<&LeafBlock>`** of capacity `cap` at the buffer `b`, the newest of the blocks `L` (the older
`L1` under the groups' context): the pointers `xs`, at least one, at most `cap`. -/
def GrpV (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List Nat) (p : BitVec 64) (ks : List (Nat × Nat)) (b : BitVec 64)
    (cap : Nat) (xs : List Nat) : Prop :=
  ∃ L1, L = (b, 8 * cap) :: L1 ∧ GCtx L1 g d w i Ln ns p ks ∧ 0 < xs.length ∧ xs.length ≤ cap ∧
    8 * cap < 2 ^ 63 ∧ NoWrap b (8 * cap) ∧ ElemsAt UsizeAt 8 d.dmem b xs

/-- **The loop past `n` blocks**: the `Vec` (ghosts 1034, 1035, 1076) holding shape `i`'s blocks before `n`; the
buffer in RAX (31), the shape's `kappa` in RBX (32), the blocks' end in R12 (33). -/
def GrpR (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List Nat) (p : BitVec 64) (ks : List (Nat × Nat)) (cap n : Nat) : Prop :=
  GrpV L g d w i Ln ns p ks (g 1035) cap (ptrs p (refs ks i n)) ∧ g 1034 = BitVec.ofNat 64 cap ∧
    g 1076 = BitVec.ofNat 64 (refs ks i n).length ∧ g 31 = g 1035 ∧
    g 32 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 33 = off p (88 * ks.length)

/-- **After `malloc(32)`** (1836): its result in RAX (ghost 31), the newest block unless null; `kappa` in RBX (32),
the end in R12 (33), block `j + 1` in R13 (34), `rows` in R14 (35), block `j` in R15 (36). -/
def Q1836 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks j L1, L = got (g 31) 32 ++ L1 ∧ GCtx L1 g d w i Ln ns p ks ∧ j < ks.length ∧
    (∀ j' < j, ks.getD j' (0, 0) ≠ (shapesOf ks).getD i (0, 0)) ∧ ks.getD j (0, 0) = (shapesOf ks).getD i (0, 0) ∧
    g 32 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 33 = off p (88 * ks.length) ∧
    g 34 = off p (88 * (j + 1)) ∧ g 35 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2 ∧ g 36 = off p (88 * j)

/-- **The group's buffer** (1838), region 7 (ghost 109), the newest block; `kappa` in RBX (31), the end in R12 (32),
block `j + 1` in R13 (33), `rows` in R14 (34), block `j` in R15 (35). -/
def Q1838 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks j L1, L = (g 109, 32) :: L1 ∧ GCtx L1 g d w i Ln ns p ks ∧ j < ks.length ∧
    (∀ j' < j, ks.getD j' (0, 0) ≠ (shapesOf ks).getD i (0, 0)) ∧ ks.getD j (0, 0) = (shapesOf ks).getD i (0, 0) ∧
    g 31 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 32 = off p (88 * ks.length) ∧
    g 33 = off p (88 * (j + 1)) ∧ g 34 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2 ∧ g 35 = off p (88 * j)

/-- **The loop's test** (1849): past `n` blocks (`GrpR`), block `n` in R13 (34), `rows` in R14 (35). -/
def Q1849 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap n, GrpR L g d w i Ln ns p ks cap n ∧ n ≤ ks.length ∧ g 34 = off p (88 * n) ∧
    g 35 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2

/-- **The loop's head** (1846): as at its test, block `n` one of the blocks. -/
def Q1846 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap n, GrpR L g d w i Ln ns p ks cap n ∧ n < ks.length ∧ g 34 = off p (88 * n) ∧
    g 35 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2

/-- **Block `n` read** (1853), region 7 (ghost 100); `rows` in R14 (34). -/
def Q1853 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap n, GrpR L g d w i Ln ns p ks cap n ∧ n < ks.length ∧ g 100 = off p (88 * n) ∧
    g 34 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2

/-- **The buffer full** (1867), block `n` of the shape: `do_reserve_and_handle(&vec.buf, len, 1)` with the pointers'
alignment `8` and size `8` (RDI 35, RSI 34, RDX 33, RCX 32, R8 36); `kappa` in RBX (31), the end in R12 (37), block
`n + 1` in R13 (38), `rows` in R14 (39), block `n` in R15 (40). -/
def Q1867 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks n, GrpV L g d w i Ln ns p ks (g 1035) (refs ks i n).length (ptrs p (refs ks i n)) ∧
    n < ks.length ∧ ks.getD n (0, 0) = (shapesOf ks).getD i (0, 0) ∧
    g 1034 = BitVec.ofNat 64 (refs ks i n).length ∧ g 1076 = BitVec.ofNat 64 (refs ks i n).length ∧
    g 31 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 32 = BitVec.ofNat 64 8 ∧ g 33 = BitVec.ofNat 64 1 ∧
    g 34 = BitVec.ofNat 64 (refs ks i n).length ∧ g 35 = g 17 + BitVec.ofNat 64 280 ∧ g 36 = BitVec.ofNat 64 8 ∧
    g 37 = off p (88 * ks.length) ∧ g 38 = off p (88 * (n + 1)) ∧
    g 39 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2 ∧ g 40 = off p (88 * n)

/-- **Room for block `n`** (1868, after `do_reserve_and_handle`), block `n` of the shape: the `Vec` of capacity
`cap` past its length; `kappa` in RBX (31), the end in R12 (32), block `n + 1` in R13 (33), `rows` in R14 (34), block
`n` in R15 (35). -/
def Q1868 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap n, GrpV L g d w i Ln ns p ks (g 1035) cap (ptrs p (refs ks i n)) ∧ n < ks.length ∧
    ks.getD n (0, 0) = (shapesOf ks).getD i (0, 0) ∧ (refs ks i n).length < cap ∧ g 1034 = BitVec.ofNat 64 cap ∧
    g 1076 = BitVec.ofNat 64 (refs ks i n).length ∧ g 31 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧
    g 32 = off p (88 * ks.length) ∧ g 33 = off p (88 * (n + 1)) ∧
    g 34 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2 ∧ g 35 = off p (88 * n)

/-- **Block `n`'s slot** (1871), block `n` of the shape and room for it: the slot `buf + 8 len`, region 7 (ghost 110);
the buffer in RAX (40), `len` in RCX (41), `kappa` in RBX (31), the end in R12 (32), block `n + 1` in R13 (33),
`rows` in R14 (34), block `n` in R15 (35). -/
def Q1871 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap n, GrpV L g d w i Ln ns p ks (g 1035) cap (ptrs p (refs ks i n)) ∧ n < ks.length ∧
    ks.getD n (0, 0) = (shapesOf ks).getD i (0, 0) ∧ (refs ks i n).length < cap ∧ g 1034 = BitVec.ofNat 64 cap ∧
    g 1076 = BitVec.ofNat 64 (refs ks i n).length ∧ g 40 = g 1035 ∧ g 41 = BitVec.ofNat 64 (refs ks i n).length ∧
    g 110 = off (g 1035) (8 * (refs ks i n).length) ∧ g 31 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧
    g 32 = off p (88 * ks.length) ∧ g 33 = off p (88 * (n + 1)) ∧
    g 34 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2 ∧ g 35 = off p (88 * n)

/-- **`filled`'s `malloc(88)` with one block** (1896), block `j` the shape's only one: the size in RDI (31), block
`j` in R15 (32); the group's `Vec` of capacity 4 at `160(%rsp)` (1020). -/
def Q1896 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks j, GrpV L g d w i Ln ns p ks (g 1020) 4 (ptrs p (refs ks i ks.length)) ∧
    refs ks i ks.length = [j] ∧ g 31 = BitVec.ofNat 64 88 ∧ g 32 = off p (88 * j)

/-- **Shape `i`'s blocks collected**, past the loop: the group's `Vec` at `160(%rsp)` (ghost 1020) of capacity `cap`
(`96(%rsp)`, 1012) holding the pointers `xs`, their count at `608(%rsp)` (1076). -/
def GrpDone (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List Nat) (p : BitVec 64) (ks : List (Nat × Nat)) (cap : Nat)
    (xs : List Nat) : Prop :=
  GrpV L g d w i Ln ns p ks (g 1020) cap xs ∧ g 1012 = BitVec.ofNat 64 cap ∧ g 1076 = BitVec.ofNat 64 xs.length

/-- **A sort by offset** of the group's `len` pointers, `lo ≤ len < hi` (2249: `insertion_sort_shift_left` from 2;
2254: `driftsort_main` from 21): `len` in RSI (31), the buffer in RDI (32). -/
def QSortG (lo hi : Nat) : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap, GrpDone L g d w i Ln ns p ks cap (ptrs p (refs ks i ks.length)) ∧
    lo ≤ (refs ks i ks.length).length ∧ (refs ks i ks.length).length < hi ∧
    g 31 = BitVec.ofNat 64 (refs ks i ks.length).length ∧ g 32 = g 1020

/-- **`insertion_sort_shift_left<&LeafBlock>`** (2249): 2 to 20 pointers. -/
def Q2249 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := QSortG 2 21

/-- **`driftsort_main<&LeafBlock>`** (2254): 21 or more pointers. -/
def Q2254 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := QSortG 21 (2 ^ 64)

/-- `key` gives the `offset`s (at `32`) of the blocks at `ps` in `d`. -/
def OffKey (d : DataMem) (ps : List Nat) (key : Nat → Nat) : Prop :=
  ∀ q ∈ ps, UsizeAt d (off (BitVec.ofNat 64 q) 32) (key q)

/-- `xs` is `ps` stably sorted by their blocks' `offset`s in `d`. -/
def OffSorted (d : DataMem) (xs ps : List Nat) : Prop :=
  ∃ key, OffKey d ps key ∧ xs = stableSort key ps

/-- The word at a block's `offset`. -/
def offKey (d : DataMem) (q : Nat) : Nat := (word d (off (BitVec.ofNat 64 q) 32)).toNat

/-- **Shape `i`'s blocks sorted by offset** (1884): the group's `Vec` holding them, so sorted. -/
def Q1884 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs, GrpDone L g d w i Ln ns p ks cap xs ∧ OffSorted d.dmem xs (ptrs p (refs ks i ks.length))

/-! ## Shape `i`'s blocks -/

/-- Shape `i`'s blocks among one more block. -/
theorem refs_succ (ks : List (Nat × Nat)) (i n : Nat) : refs ks i (n + 1) = refs ks i n ++
    if ks.getD n (0, 0) = (shapesOf ks).getD i (0, 0) then [n] else [] := by
  unfold refs
  rw [List.range_succ, List.filter_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  split <;> simp_all

/-- None of shape `i` before `n`. -/
theorem refs_none {ks : List (Nat × Nat)} {i : Nat} :
    ∀ {n : Nat}, (∀ j' < n, ks.getD j' (0, 0) ≠ (shapesOf ks).getD i (0, 0)) → refs ks i n = []
  | 0, _ => rfl
  | n + 1, h => by
    rw [refs_succ, refs_none fun j' hj' => h j' (by omega), ite_eq_right (h n (by omega))]
    rfl

/-- Shape `i`'s first block, `j`. -/
theorem refs_first {ks : List (Nat × Nat)} {i j : Nat}
    (hnone : ∀ j' < j, ks.getD j' (0, 0) ≠ (shapesOf ks).getD i (0, 0))
    (heq : ks.getD j (0, 0) = (shapesOf ks).getD i (0, 0)) : refs ks i (j + 1) = [j] := by
  rw [refs_succ, refs_none hnone, ite_eq_left heq]
  rfl

/-- One more pointer. -/
theorem elems_snoc {d : DataMem} {b : BitVec 64} {xs : List Nat} {x : Nat} (h : ElemsAt UsizeAt 8 d b xs)
    (hx : UsizeAt d (off b (8 * xs.length)) x) : ElemsAt UsizeAt 8 d b (xs ++ [x]) := fun t ht => by
  rw [List.length_append, List.length_singleton] at ht
  rcases Nat.lt_or_ge t xs.length with h' | h'
  · rw [List.getElem_append_left h']
    exact h t h'
  · obtain rfl : t = xs.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hx

/-- `imul $8` of a count. -/
theorem mul8 (n : Nat) :
    BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * n) := by
  rw [mul_eq, ← BitVec.ofNat_mul, Nat.mul_comm]

/-- The group's `Vec` where the blocks' bytes are kept, the ghosts the groups' context reads as they were. -/
theorem GrpV.keep {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List Nat} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (h : GrpV L g d w i Ln ns p ks b cap xs) (hg : ∀ j ∈ gctxG, g' j = g j)
    (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) : GrpV L g' d' w i Ln ns p ks b cap xs := by
  obtain ⟨L1, hL, hc, h0, hle, h63, hnw, he⟩ := h
  have hnw' := hnw
  unfold NoWrap at hnw'
  refine ⟨L1, hL, hc.keep hg fun q hq => hk q (hL ▸ InBlk.cons hq _), h0, hle, h63, hnw, fun t ht =>
    UsizeAt.of_eq (he t ht) fun u hu => ?_⟩
  rw [off_add_ofNat]
  exact hk _ ⟨(b, 8 * cap), hL ▸ List.mem_cons_self, by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega,
    by dsimp only; rw [toNat_add_ofNat _ _ (by omega)]; omega⟩

/-- The ghosts the loop's facts read. -/
def grpG : List Nat := gctxG ++ [31, 32, 33, 1034, 1035, 1076]

/-- The loop's facts where the blocks' bytes are kept, the ghosts they read as they were. -/
theorem GrpR.keep {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List Nat} {p : BitVec 64} {ks : List (Nat × Nat)} {cap n : Nat}
    (h : GrpR L g d w i Ln ns p ks cap n) (hg : ∀ j ∈ grpG, g' j = g j)
    (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) : GrpR L g' d' w i Ln ns p ks cap n := by
  obtain ⟨hv, h34, h76, h31, h32, h33⟩ := h
  have e : ∀ j, j ∈ [31, 32, 33, 1034, 1035, 1076] → g' j = g j := fun j hj =>
    hg j (List.mem_append_right _ hj)
  rw [← e 1035 (by simp)] at hv
  exact ⟨hv.keep (fun j hj => hg j (List.mem_append_left _ hj)) hk, (e 1034 (by simp)).trans h34,
    (e 1076 (by simp)).trans h76, by rw [e 31 (by simp), e 1035 (by simp)]; exact h31,
    (e 32 (by simp)).trans h32, (e 33 (by simp)).trans h33⟩

/-- An edge's ghosts that `σl` leaves as they were. -/
theorem grp_keep [Kraken.Labels] {A B : Cut2} {Sy : SState} {σl : List (Nat × Sym)} (hσ : sigmaOf A B Sy = σl)
    (h : grpG.all (fun j => sv σl j == .var j) = true) (env : Env) :
    ∀ j ∈ grpG, gOf (sigmaOf A B Sy) env j = env.vars j := fun j hj => by
  rw [gOf_sv hσ, beq_iff_eq.mp (List.all_eq_true.mp h j hj)]
  rfl

/-- Block `n`'s 88 bytes lie in a block of the groups' context's blocks. -/
theorem gctx_region {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List Nat} {p : BitVec 64} {ks : List (Nat × Nat)}
    (hc : GCtx L g d w i Ln ns p ks) {n : Nat} (hn : n < ks.length) :
    ∃ x ∈ L, x.1.toNat ≤ (off p (88 * n)).toNat ∧ (off p (88 * n)).toNat + 88 ≤ x.1.toNat + x.2 := by
  obtain ⟨⟨L0, cap, hL, hblks, -⟩, -⟩ := hc
  exact blk_region (fun x hx => by rw [hL]; simp [hx]) hblks hn

theorem ptrs_length (p : BitVec 64) (js : List Nat) : (ptrs p js).length = js.length := List.length_map _

/-- One pointer is sorted. -/
theorem offSorted_one {d : DataMem} {xs : List Nat} {key : Nat → Nat} (h : xs.length = 1) (hk : OffKey d xs key) :
    OffSorted d xs xs :=
  ⟨key, hk, by match xs, h with | [x], _ => simp [stableSort]⟩

/-- The blocks' array, in a block older than the group's buffer. -/
theorem GrpV.arr1 {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List Nat} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (h : GrpV L g d w i Ln ns p ks b cap xs) :
    ∃ L1, L = (b, 8 * cap) :: L1 ∧ InL L1 p (88 * ks.length) := by
  obtain ⟨L1, hL, ⟨⟨L0, cap0, hL1, hblks, -⟩, -⟩, -⟩ := h
  obtain ⟨x, hx, h1, h2⟩ := hblks.2.1
  exact ⟨L1, hL, x, by rw [hL1]; simp [hx], h1, h2⟩

/-- The blocks' array, in a block of the group's `Vec`'s blocks. -/
theorem GrpV.arr {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List Nat} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (h : GrpV L g d w i Ln ns p ks b cap xs) : InL L p (88 * ks.length) := by
  obtain ⟨L1, hL, x, hx, h1, h2⟩ := h.arr1
  exact ⟨x, by rw [hL]; exact List.mem_cons_of_mem _ hx, h1, h2⟩

/-- The pointers increase. -/
theorem ptrs_lt {p : BitVec 64} {N n : Nat} (hnw : NoWrap p (88 * N)) (hn : n ≤ N) (ks : List (Nat × Nat))
    (i : Nat) : (ptrs p (refs ks i n)).Pairwise (· < ·) := by
  unfold ptrs refs
  rw [List.pairwise_map]
  unfold NoWrap at hnw
  refine List.Pairwise.imp_of_mem (fun {x y} hx hy hxy => ?_) (List.pairwise_lt_range.filter _)
  have hx' := List.mem_range.mp (List.mem_filter.mp hx).1
  have hy' := List.mem_range.mp (List.mem_filter.mp hy).1
  rw [off_toNat (by omega), off_toNat (by omega)]
  omega

/-- **The blocks' `offset`s**, each a `usize` of a block of `L`. -/
theorem offKey_of {σ0 σ : RtState} {m0 d : MachineData} {L : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d L)
    {p : BitVec 64} {N : Nat} (hin : InL L p (88 * N)) (hnw : NoWrap p (88 * N)) {n : Nat} (hn : n ≤ N)
    (ks : List (Nat × Nat)) (i : Nat) : OffKey d.dmem (ptrs p (refs ks i n)) (offKey d.dmem) := by
  intro q hq
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  have hj' := List.mem_range.mp (List.mem_filter.mp hj).1
  obtain ⟨x, hx, h1, h2⟩ := hin
  have hnw' := hnw
  unfold NoWrap at hnw'
  unfold offKey
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine usizeAt_of_bytes fun t ht => Sym.get?_of_word (fun u hu => ?_) ht
  rw [off_add_ofNat, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine (blk_byte hB ⟨x, hx, ?_, ?_⟩).2.2 <;> rw [← off, off_toNat (by omega)] <;> omega

/-- The blocks' array does not wrap. -/
theorem GrpV.nw {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List Nat} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (h : GrpV L g d w i Ln ns p ks b cap xs) : NoWrap p (88 * ks.length) := by
  obtain ⟨L1, -, ⟨⟨L0, cap0, -, hblks, -⟩, -⟩, -⟩ := h
  exact hblks.1.1

/-- Block `n` at the blocks' end: past the last. -/
theorem GrpV.last {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List Nat} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (h : GrpV L g d w i Ln ns p ks b cap xs) {n : Nat} (hn : n ≤ ks.length)
    (he : off p (88 * n) = off p (88 * ks.length)) : n = ks.length := by
  have hnw := h.nw
  unfold NoWrap at hnw
  have := off_inj (by omega) (by omega) he
  omega

/-- Block `n` before the blocks' end: one of them. -/
theorem GrpV.next {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List Nat} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (_ : GrpV L g d w i Ln ns p ks b cap xs) {n : Nat} (hn : n ≤ ks.length)
    (he : off p (88 * n) ≠ off p (88 * ks.length)) : n < ks.length :=
  Nat.lt_of_le_of_ne hn fun h' => he (by rw [h'])

/-- `len + 1` of the pushed count. -/
theorem inc_len {x : BitVec 64} {n : Nat} (h : x = BitVec.ofNat 64 n) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) := by
  rw [add_eq, h, BitVec.ofNat_add]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **`malloc(32)`** (1835 to 1836), the group's buffer. -/
theorem e1835_1836 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1835 (BaseB rt S σ0 m0 a c1835 Q1835) g st)
    {lf : Leaf} (hok : leafOk c1835 (.callTo
      { B := c1836, p := 7, res := [(.rax, 31)], σ := some [(32, .var 31)], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 32)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (c1835.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 1836) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1836
      (BaseB rt S σ0 m0 a c1836 Q1836) g' st2) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma rfl hok
  have hws := leafOk_call_ws rfl hok
  have h32 : g 32 = BitVec.ofNat 64 32 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h32, _⟩ := hA.p
    exact h32
  have hrsA : c1835.rs = rsF ++ [] := (List.append_nil _).symm
  have hrs : c1836.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1836.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1836.rs.length - 7)).all c1836.born.contains = true := by decide
  have hbd : c1836.bounds = alignF ++ [] := (List.append_nil _).symm
  have hrdi : (reg st1.data .rdi).toNat = 32 := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 32) (by simp))]
    show (g 32).toNat = 32
    rw [h32]
    rfl
  refine (alloc_stepB h hSr hA hrsA rfl hok hl hstop rfl rfl hrs hpos hborn hbd
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
    (fun σ => hmal σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; decide, h2⟩) (n := 32) (by decide)
    (al := MallocAligned 32) (fun _ _ hq => by rw [hrdi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ σ1 L hs1 hreg hq hs2 hkeep _
  have hk0 := blk_kept h hS hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
    (by unfold limOf; rw [hws]; rfl)
  have hσ' : sigmaOf c1835 c1836 lf.S (exOf [(.rax, 31)] []) = [(32, .var 31)] := hσ
  have hg : ∀ j, j ≠ 31 → gC (sigmaOf c1835 c1836 lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] []
      (c1835.envAt k g st.data) st2.data j = (sv [(32, .var 31)] j).eval (c1835.envAt k g st.data) :=
    fun j hj => by
      rw [hσ', gC_sv]
      simp only [List.find?]
      split <;> simp_all
  obtain ⟨w, i, Ln, ns, p, ks, j, hc, hj, hnone, heq, h31, -, h33, h34, h35, h36⟩ := hq
  have hc' := hc.keep (g' := gC (sigmaOf c1835 c1836 lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] []
      (c1835.envAt k g st.data) st2.data) (d' := st2.data)
    (fun j hj => by
      simp only [gctxG, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hg _ (by decide))
    (fun q hq => (hkeep q hq).trans (hk0 q hq))
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, j, L,
    congrArg (fun x => got x 32 ++ L) (gC_rax _ 31 _ _).symm, hc', hj, hnone, heq, (hg 32 (by decide)).trans h31, (hg 33 (by decide)).trans h33,
    (hg 34 (by decide)).trans h34, (hg 35 (by decide)).trans h35, (hg 36 (by decide)).trans h36⟩

/-- **The group's buffer nonnull** (1836 to 1838). -/
theorem e1836_1838 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1836 (BaseB rt S σ0 m0 a c1836 Q1836) g st)
    {lf : Leaf} (hok : leafOk c1836 (.edge c1838 7 (some [(109, .var 31), (31, .var 32), (32, .var 33),
      (33, .var 34), (34, .var 35), (35, .var 36)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1836.envAt k g st.data) k st') (hnz : g 31 ≠ 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1838 (BaseB rt S σ0 m0 a c1838 Q1838)
      (gOf (sigmaOf c1836 c1838 lf.S) (c1836.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1836.rs = rsF ++ [] := (List.append_nil _).symm
  have hrs : c1838.rs = rsF ++ [(109, 32)] := rfl
  have hpos : c1838.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1838.rs.length - 7)).all c1838.born.contains = true := by decide
  have hbd : c1838.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, j, L1, hL, hc, hj, hnone, heq, h32, h33, h34, h35, h36⟩ := hq
  have hgot : got (g 31) 32 = [(g 31, 32)] := by unfold got; split <;> simp_all
  rw [hgot] at hL
  have hc' := hc.keep (gctx_keep hσ (by decide) (c1836.envAt k g st.data)) fun q hq =>
    hk q (by rw [hL]; exact InBlk.cons hq _)
  set g' := gOf (sigmaOf c1836 c1838 lf.S) (c1836.envAt k g st.data) with hg'
  have g109 : g' 109 = g 31 := by rw [hg', hσ]; rfl
  refine ⟨fun r b n h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, j, L1, by rw [g109, hL]; rfl, hc', hj, hnone, heq,
    by rw [hg', hσ]; exact h32, by rw [hg', hσ]; exact h33, by rw [hg', hσ]; exact h34, by rw [hg', hσ]; exact h35,
    by rw [hg', hσ]; exact h36⟩
  obtain rfl := only7 rfl h7 hb
  rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  exact ⟨(g 31, 32), by rw [hL]; exact List.mem_cons_self, by rw [g109], by rw [g109]⟩

/-- **Block `j` the group's first** (from 1838): an edge that writes block `j`'s address at the buffer's start and, but
for the frame, nothing else; the `Vec` of capacity 4 holding it, the ghosts the groups' context reads as they were. -/
theorem grp_first (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1838 (BaseB rt S σ0 m0 a c1838 Q1838) g st)
    {B : Cut2} {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write}
    (hok : leafOk c1838 (.edge B 7 (some σl) (some wl)) lf = true) {st' : MachineState}
    (hl : lf.Holds (c1838.envAt k g st.data) k st')
    (h7 : (limOf lf.S).all (fun r => r.1 == 0 || r == (7, 0, 8)) = true)
    (hu : Newest lf.S.mem ⟨7, 0, 8, .var 35⟩ = true) (hg : gctxG.all (fun j => sv σl j == .var j) = true)
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hs' : StateB rt σ0 m0 a σ L st'.data)
    (hreg : RegOk σ0 S m0 c1838 entryB g L) (hq : Q1838 σ L g st.data) :
    ∃ w i Ln ns p ks j, GrpV L (gOf (sigmaOf c1838 B lf.S) (c1838.envAt k g st.data)) st'.data w i Ln ns p ks
      (g 109) 4 (ptrs p (refs ks i (j + 1))) ∧ j < ks.length ∧ refs ks i (j + 1) = [j] ∧
      g 31 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 32 = off p (88 * ks.length) ∧
      g 33 = off p (88 * (j + 1)) ∧ g 34 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2 ∧
      g 35 = off p (88 * j) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  obtain ⟨w, i, Ln, ns, p, ks, j, L1, hL, hc, hj, hnone, heq, h31, h32, h33, h34, h35⟩ := hq
  have hB := hs'.2.2.1
  rw [hL] at hB
  have hk : ∀ q, InBlk L1 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim (hL ▸ InBlk.cons hq _) fun r hr hr0 b sz hb => by
      have hnh := not_head hB hq
      dsimp only at hnh
      have h7r := List.all_eq_true.mp h7 r hr
      simp only [Bool.or_eq_true, beq_iff_eq, hr0, false_or] at h7r
      subst h7r
      rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only
      omega
  have hnw : NoWrap (g 109) 32 := (hB.2 _ List.mem_cons_self).2.1.2.1
  have hr : refs ks i (j + 1) = [j] := refs_first hnone heq
  have u := usize_w hl.1 (region7 rfl g : (c1838.envAt k g st.data).regions[7]? = some (g 109, 32)) (o := 0)
    (by decide) (v := .var 35) hu
  have e35 : (Sym.var 35).eval (c1838.envAt k g st.data) = g 35 := rfl
  rw [e35, h35] at u
  refine ⟨w, i, Ln, ns, p, ks, j, ⟨L1, hL, hc.keep (gctx_keep hσ hg (c1838.envAt k g st.data)) hk,
    by rw [hr]; simp [ptrs], by rw [hr]; simp [ptrs], by decide, hnw, ?_⟩, hj, hr, h31, h32, h33, h34, h35⟩
  rw [hr]
  intro t ht
  obtain rfl : t = 0 := by simpa [ptrs] using ht
  exact u

/-- **More blocks** (1838 to 1846): the `Vec` of capacity 4 holding block `j`, the loop past it. -/
theorem e1838_1846 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1838 (BaseB rt S σ0 m0 a c1838 Q1838) g st)
    {lf : Leaf} (hok : leafOk c1838 (.edge c1846 7 (some [(31, .ptr 7 0), (32, .var 31), (33, .var 32),
      (34, .var 33), (35, .var 34), (1034, .lit 4), (1035, .ptr 7 0), (1076, .lit 1)]) (some [⟨0, 616, 8, .lit 1⟩,
      ⟨0, 296, 8, .lit 1⟩, ⟨0, 288, 8, .ptr 7 0⟩, ⟨0, 280, 8, .lit 4⟩, ⟨7, 0, 8, .var 35⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1838.envAt k g st.data) k st') (hne : g 33 ≠ g 32) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1846 (BaseB rt S σ0 m0 a c1846 Q1846)
      (gOf (sigmaOf c1838 c1846 lf.S) (c1838.envAt k g st.data)) st' := by
  obtain ⟨hσ, -, -⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrs : c1846.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1846.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1846.rs.length - 7)).all c1846.born.contains = true := by decide
  have hbd : c1846.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, j, hV, hj, hr, h31, h32, h33, h34, h35⟩ := grp_first h hS hA hok hl
    (by unfold limOf; rw [hm]; decide) (by rw [hm]; decide) (by decide) hs' hreg hq
  set g' := gOf (sigmaOf c1838 c1846 lf.S) (c1838.envAt k g st.data) with hg'
  have hbuf : (Sym.ptr 7 0).eval (c1838.envAt k g st.data) = g 109 := by
    show (c1838.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region7 rfl g)]
    exact BitVec.add_zero _
  have g1035 : g' 1035 = g 109 := by rw [hg', hσ]; exact hbuf
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, 4, j + 1,
    ⟨by rw [g1035]; exact hV, by rw [hg', hσ]; rfl, by rw [hr, hg', hσ]; rfl,
      by rw [g1035, hg', hσ]; exact hbuf, by rw [hg', hσ]; exact h31, by rw [hg', hσ]; exact h32⟩,
    hV.next hj (by rw [← h33, ← h32]; exact hne), by rw [hg', hσ]; exact h33, by rw [hg', hσ]; exact h34⟩

/-- **Block `j` the shape's only one** (1838 to 1896): the `Vec` of capacity 4 holding it, `filled`'s `malloc(88)`. -/
theorem e1838_1896 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1838 (BaseB rt S σ0 m0 a c1838 Q1838) g st)
    {lf : Leaf} (hok : leafOk c1838 (.edge c1896 7 (some [(31, .lit 88), (32, .var 35), (1020, .ptr 7 0)])
      (some [⟨0, 168, 8, .ptr 7 0⟩, ⟨0, 296, 8, .lit 1⟩, ⟨0, 288, 8, .ptr 7 0⟩, ⟨0, 280, 8, .lit 4⟩,
        ⟨7, 0, 8, .var 35⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1838.envAt k g st.data) k st') (heq : g 33 = g 32) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1896 (BaseB rt S σ0 m0 a c1896 Q1896)
      (gOf (sigmaOf c1838 c1896 lf.S) (c1838.envAt k g st.data)) st' := by
  obtain ⟨hσ, -, -⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrs : c1896.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1896.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1896.rs.length - 7)).all c1896.born.contains = true := by decide
  have hbd : c1896.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, j, hV, hj, hr, -, h32, h33, -, h35⟩ := grp_first h hS hA hok hl
    (by unfold limOf; rw [hm]; decide) (by rw [hm]; decide) (by decide) hs' hreg hq
  have hlast : j + 1 = ks.length := hV.last hj (by rw [← h33, ← h32]; exact heq)
  rw [hlast] at hV hr
  set g' := gOf (sigmaOf c1838 c1896 lf.S) (c1838.envAt k g st.data) with hg'
  have g1020 : g' 1020 = g 109 := by
    rw [hg', hσ]
    show (c1838.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region7 rfl g)]
    exact BitVec.add_zero _
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, j, by rw [g1020]; exact hV, hr,
    by rw [hg', hσ]; rfl, by rw [hg', hσ]; exact h35⟩

/-- **The loop's next block** (to 1853), from a cut `A` with the frame's regions only whose facts give the loop's
past `n` blocks, `n` one of them. -/
theorem e_1853 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {A : Cut2}
    {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop} (hrsA : A.rs = rsF ++ [])
    (hlabA : A.labels = labsF) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st)
    {lf : Leaf} (hok : leafOk A (.edge c1853 7 (some [(34, .var 35), (100, .var 34)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st')
    (hQ : ∀ σ L, Q σ L g st.data → ∃ w i Ln ns p ks cap n, GrpR L g st.data w i Ln ns p ks cap n ∧ n < ks.length ∧
      g 34 = off p (88 * n) ∧ g 35 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1853 (BaseB rt S σ0 m0 a c1853 Q1853)
      (gOf (sigmaOf A c1853 lf.S) (A.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrs : c1853.rs = rsF ++ [(100, 88)] := rfl
  have hpos : c1853.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1853.rs.length - 7)).all c1853.born.contains = true := by decide
  have hbd : c1853.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hR, hn, h34, h35⟩ := hQ σ L hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  set g' := gOf (sigmaOf A c1853 lf.S) (A.envAt k g st.data) with hg'
  have g100 : g' 100 = off p (88 * n) := by rw [hg', hσ]; exact h34
  have hR' := hR.keep (grp_keep hσ (by decide) (A.envAt k g st.data)) hk
  obtain ⟨⟨L1, hL, hc, -⟩, -⟩ := hR
  refine ⟨fun r b m h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, n, hR', hn, g100, by rw [hg', hσ]; exact h35⟩
  obtain rfl := only7 rfl h7 hb
  rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [g100]
  obtain ⟨x, hx, h1, h2⟩ := gctx_region hc hn
  exact ⟨x, by rw [hL]; exact List.mem_cons_of_mem _ hx, h1, h2⟩

/-- **Block `n` not of the shape** (1853 to 1849). -/
theorem e1853_1849 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1853 (BaseB rt S σ0 m0 a c1853 Q1853) g st)
    {lf : Leaf} (hok : leafOk c1853 (.edge c1849 7 (some [(34, .ptr 7 88), (35, .var 34)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1853.envAt k g st.data) k st')
    (hc : (c1853.envAt k g st.data).load 7 40 8 ≠ g 32 ∨ (c1853.envAt k g st.data).load 7 48 8 ≠ g 34) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1849 (BaseB rt S σ0 m0 a c1849 Q1849)
      (gOf (sigmaOf c1853 c1849 lf.S) (c1853.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1853.rs = rsF ++ [(100, 88)] := rfl
  have hrs : c1849.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1849.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1849.rs.length - 7)).all c1849.born.contains = true := by decide
  have hbd : c1849.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hR, hn, h100, h34⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  have hR' := hR.keep (grp_keep hσ (by decide) (c1853.envAt k g st.data)) hk
  obtain ⟨⟨L1, -, ⟨⟨L0, cap0, -, hblks, -⟩, -⟩, -⟩, -, -, -, h32, -⟩ := hR
  have hb7 : (c1853.envAt k g st.data).base 7 = off p (88 * n) := by
    rw [Env.base_eq (region7 rfl g)]
    exact h100
  obtain ⟨hk40, hk48⟩ := kr_load (env := c1853.envAt k g st.data) hblks.scan hn hb7
  have hne : ks.getD n (0, 0) ≠ (shapesOf ks).getD i (0, 0) := fun he => by
    rw [hk40, hk48, h32, h34, he] at hc
    simp at hc
  have hr : refs ks i (n + 1) = refs ks i n := by rw [refs_succ, ite_eq_right hne, List.append_nil]
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, n + 1, by unfold GrpR; rw [hr]; exact hR',
    hn, ?_, by rw [hσ]; exact h34⟩
  rw [hσ]
  show (c1853.envAt k g st.data).base 7 + BitVec.ofInt 64 88 = _
  rw [hb7]
  exact off_add88 p n

/-- **Block `n` of the shape, room for it** (1853 to 1871): its slot. -/
theorem e1853_1871 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1853 (BaseB rt S σ0 m0 a c1853 Q1853) g st)
    {lf : Leaf} (hok : leafOk c1853 (.edge c1871 7 (some [(40, .var 31), (31, .var 32), (41, .var 1076),
      (32, .var 33), (33, .ptr 7 88), (35, .ptr 7 0),
      (110, .bin .add .W64 (.var 31) (.bin .mul .W64 (.var 1076) (.lit 8)))]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1853.envAt k g st.data) k st')
    (hne : g 1076 ≠ g 1034) (he1 : (c1853.envAt k g st.data).load 7 40 8 = g 32)
    (he2 : (c1853.envAt k g st.data).load 7 48 8 = g 34) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871)
      (gOf (sigmaOf c1853 c1871 lf.S) (c1853.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1853.rs = rsF ++ [(100, 88)] := rfl
  have hrs : c1871.rs = rsF ++ [(110, 8)] := rfl
  have hpos : c1871.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1871.rs.length - 7)).all c1871.born.contains = true := by decide
  have hbd : c1871.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hR, hn, h100, h34⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  obtain ⟨hV, h1034, h1076, h31, h32, h33⟩ := hR
  have hV' := hV.keep (gctx_keep hσ (by decide) (c1853.envAt k g st.data)) hk
  obtain ⟨L1, hL, ⟨⟨L0, cap0, -, hblks, -, hwl, -, -, hpr, -⟩, hi, -⟩, -, hle, h63, hnw, -⟩ := hV
  have hb7 : (c1853.envAt k g st.data).base 7 = off p (88 * n) := by
    rw [Env.base_eq (region7 rfl g)]
    exact h100
  obtain ⟨hk40, hk48⟩ := kr_load (env := c1853.envAt k g st.data) hblks.scan hn hb7
  have heq : ks.getD n (0, 0) = (shapesOf ks).getD i (0, 0) :=
    pair_eq ⟨(hblks.1.2 n hn).1.1, (hblks.1.2 n hn).2.1⟩ (hpr.lt (by omega))
      (by rw [← hk40, he1, h32]) (by rw [← hk48, he2, h34])
  set len := (refs ks i n).length with hlen
  have hplen : (ptrs p (refs ks i n)).length = len := List.length_map _
  rw [hplen] at hle
  have hlt : len < cap := by
    refine Nat.lt_of_le_of_ne hle fun he => hne ?_
    rw [h1076, h1034, he]
  set g' := gOf (sigmaOf c1853 c1871 lf.S) (c1853.envAt k g st.data) with hg'
  have g1035 : g' 1035 = g 1035 := by rw [hg', hσ]; rfl
  have g40 : g' 40 = g 1035 := by rw [hg', hσ]; exact h31
  have g41 : g' 41 = BitVec.ofNat 64 len := by rw [hg', hσ]; exact h1076
  have g110 : g' 110 = off (g 1035) (8 * len) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 31) (BinOp.apply .mul .W64 (g 1076) (BitVec.ofNat 64 8)) = _
    rw [h31, h1076, mul8, add_eq]
  have hnw' := hnw
  unfold NoWrap at hnw'
  refine ⟨fun r b m h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne' hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne', fun q hq => ?_,
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, n, by rw [g1035]; exact hV', hn, heq, hlt,
    by rw [hg', hσ]; exact h1034, by rw [hg', hσ]; exact h1076, by rw [g40, g1035], g41, by rw [g110, g1035],
    by rw [hg', hσ]; exact h32, by rw [hg', hσ]; exact h33, ?_, by rw [hg', hσ]; exact h34, ?_⟩
  · obtain rfl := only7 rfl h7 hb
    rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨_, hL ▸ List.mem_cons_self, ?_, ?_⟩ <;> rw [g110, off_toNat (by omega)] <;> dsimp only <;> omega
  · rw [show c1871.aliases = [(Sym.bin .add .W64 (.var 40) (.bin .mul .W64 (.var 41) (.lit 8)), 7, 0)] from rfl,
      List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 40) (BinOp.apply .mul .W64 (g' 41) (BitVec.ofNat 64 8)) =
      (c1871.envAt k g' st'.data).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq (region7 rfl g'), g40, g41, mul8, add_eq, g110]
    exact (BitVec.add_zero _).symm
  · rw [hg', hσ]
    show (c1853.envAt k g st.data).base 7 + BitVec.ofInt 64 88 = _
    rw [hb7]
    exact off_add88 p n
  · rw [hg', hσ]
    show (c1853.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [hb7]
    exact BitVec.add_zero _

/-- **Block `n` of the shape, the buffer full** (1853 to 1867): `do_reserve_and_handle(&vec.buf, len, 1)`. -/
theorem e1853_1867 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1853 (BaseB rt S σ0 m0 a c1853 Q1853) g st)
    {lf : Leaf} (hok : leafOk c1853 (.edge c1867 7 (some [(31, .var 32), (32, .lit 8), (33, .lit 1),
      (34, .var 1076), (35, .ptr 0 280), (36, .lit 8), (37, .var 33), (38, .ptr 7 88), (39, .var 34),
      (40, .ptr 7 0)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1853.envAt k g st.data) k st')
    (heqc : g 1076 = g 1034) (he1 : (c1853.envAt k g st.data).load 7 40 8 = g 32)
    (he2 : (c1853.envAt k g st.data).load 7 48 8 = g 34) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1867 (BaseB rt S σ0 m0 a c1867 Q1867)
      (gOf (sigmaOf c1853 c1867 lf.S) (c1853.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1853.rs = rsF ++ [(100, 88)] := rfl
  have hrs : c1867.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1867.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1867.rs.length - 7)).all c1867.born.contains = true := by decide
  have hbd : c1867.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hR, hn, h100, h34⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  obtain ⟨hV, h1034, h1076, h31, h32, h33⟩ := hR
  have hV' := hV.keep (gctx_keep hσ (by decide) (c1853.envAt k g st.data)) hk
  obtain ⟨L1, -, ⟨⟨L0, cap0, -, hblks, -, hwl, -, -, hpr, -⟩, hi, -⟩, -, hle, h63, -, -⟩ := hV
  have hb7 : (c1853.envAt k g st.data).base 7 = off p (88 * n) := by
    rw [Env.base_eq (region7 rfl g)]
    exact h100
  obtain ⟨hk40, hk48⟩ := kr_load (env := c1853.envAt k g st.data) hblks.scan hn hb7
  have heq : ks.getD n (0, 0) = (shapesOf ks).getD i (0, 0) :=
    pair_eq ⟨(hblks.1.2 n hn).1.1, (hblks.1.2 n hn).2.1⟩ (hpr.lt (by omega))
      (by rw [← hk40, he1, h32]) (by rw [← hk48, he2, h34])
  have hplen : (ptrs p (refs ks i n)).length = (refs ks i n).length := List.length_map _
  rw [hplen] at hle
  have hcap : cap = (refs ks i n).length := by
    have := congrArg BitVec.toNat (h1034.symm.trans (heqc.symm.trans h1076))
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
    exact this
  subst hcap
  have hb0 : (c1853.envAt k g st.data).regions[0]? = some (g 17, fsz + 72) := rfl
  set g' := gOf (sigmaOf c1853 c1867 lf.S) (c1853.envAt k g st.data) with hg'
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, n,
    by rw [show g' 1035 = g 1035 by rw [hg', hσ]; rfl]; exact hV', hn, heq,
    by rw [hg', hσ]; exact h1034, by rw [hg', hσ]; exact h1076, by rw [hg', hσ]; exact h32, by rw [hg', hσ]; rfl,
    by rw [hg', hσ]; rfl, by rw [hg', hσ]; exact h1076, ?_, by rw [hg', hσ]; rfl, by rw [hg', hσ]; exact h33, ?_,
    by rw [hg', hσ]; exact h34, ?_⟩
  · rw [show g' 35 = (c1853.envAt k g st.data).base 0 + BitVec.ofInt 64 280 by rw [hg', hσ]; rfl, Env.base_eq hb0,
      show g' 17 = g 17 by rw [hg', hσ]; rfl]
    rfl
  · rw [hg', hσ]
    show (c1853.envAt k g st.data).base 7 + BitVec.ofInt 64 88 = _
    rw [hb7]
    exact off_add88 p n
  · rw [hg', hσ]
    show (c1853.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [hb7]
    exact BitVec.add_zero _

/-- **Block `n` pushed** (from 1871): an edge that writes the pointer at the slot and, but for the frame, nothing
else; the `Vec` holding shape `i`'s blocks up to `n`, the ghosts the groups' context reads as they were. -/
theorem grp_push (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871) g st)
    {B : Cut2} {lf : Leaf} {σl : List (Nat × Sym)} {wl : List Write}
    (hok : leafOk c1871 (.edge B 7 (some σl) (some wl)) lf = true) {st' : MachineState}
    (hl : lf.Holds (c1871.envAt k g st.data) k st')
    (h7 : (limOf lf.S).all (fun r => r.1 == 0 || r == (7, 0, 8)) = true)
    (hu : Newest lf.S.mem ⟨7, 0, 8, .var 35⟩ = true) (hg : gctxG.all (fun j => sv σl j == .var j) = true)
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hs' : StateB rt σ0 m0 a σ L st'.data)
    (hreg : RegOk σ0 S m0 c1871 entryB g L) (hq : Q1871 σ L g st.data) :
    ∃ w i Ln ns p ks cap n, GrpV L (gOf (sigmaOf c1871 B lf.S) (c1871.envAt k g st.data)) st'.data w i Ln ns p ks
      (g 1035) cap (ptrs p (refs ks i (n + 1))) ∧ n < ks.length ∧
      (refs ks i (n + 1)).length = (refs ks i n).length + 1 ∧ g 1034 = BitVec.ofNat 64 cap ∧
      g 41 = BitVec.ofNat 64 (refs ks i n).length ∧ g 40 = g 1035 ∧
      g 31 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).1 ∧ g 32 = off p (88 * ks.length) ∧
      g 33 = off p (88 * (n + 1)) ∧ g 34 = BitVec.ofNat 64 ((shapesOf ks).getD i (0, 0)).2 := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hV, hn, heq, hlt, h1034, -, h40, h41, h110, h31, h32, h33, h34, h35⟩ := hq
  obtain ⟨L1, hL, hc, h0, hle, h63, hnw, he⟩ := hV
  have hB := hs'.2.2.1
  rw [hL] at hB
  have hnw' := hnw
  unfold NoWrap at hnw'
  set len := (refs ks i n).length with hlen
  have hplen : (ptrs p (refs ks i n)).length = len := ptrs_length _ _
  have h110n : (g 110).toNat = (g 1035).toNat + 8 * len := by rw [h110]; exact off_toNat (by omega)
  have hb7 : (c1871.envAt k g st.data).regions[7]? = some (g 110, 8) := region7 rfl g
  -- the bytes but the slot's are kept
  have hk : ∀ q, InBlk L q → ¬((g 110).toNat ≤ q.toNat ∧ q.toNat < (g 110).toNat + 8) →
      st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hlt' =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr hr0 b sz hb => by
      have h7r := List.all_eq_true.mp h7 r hr
      simp only [Bool.or_eq_true, beq_iff_eq, hr0, false_or] at h7r
      subst h7r
      rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only
      omega
  have hk1 : ∀ q, InBlk L1 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    refine hk q (hL ▸ InBlk.cons hq _) ?_
    have := not_head hB hq
    dsimp only at this
    rw [h110n]
    omega
  have hr : refs ks i (n + 1) = refs ks i n ++ [n] := by rw [refs_succ, ite_eq_left heq]
  have hp : ptrs p (refs ks i (n + 1)) = ptrs p (refs ks i n) ++ [(off p (88 * n)).toNat] := by
    rw [hr, ptrs, List.map_append]
    rfl
  have u := usize_w hl.1 hb7 (o := 0) (by decide) (v := .var 35) hu
  have e35 : (Sym.var 35).eval (c1871.envAt k g st.data) = g 35 := rfl
  rw [e35, h35] at u
  refine ⟨w, i, Ln, ns, p, ks, cap, n, ⟨L1, hL, hc.keep (gctx_keep hσ hg (c1871.envAt k g st.data)) hk1,
      by rw [hp]; simp, by rw [hp, List.length_append, hplen, List.length_singleton]; omega, h63, hnw, ?_⟩,
    hn, by rw [hr, List.length_append, List.length_singleton], h1034, h41, h40, h31, h32, h33, h34⟩
  rw [hp]
  refine elems_snoc (fun t ht => UsizeAt.of_eq (he t ht) fun u hu => ?_) ?_
  · rw [off_add_ofNat]
    rw [hplen] at ht
    have h1 := toNat_add_ofNat (g 1035) (8 * t + u) (by omega)
    exact hk _ ⟨(g 1035, 8 * cap), hL ▸ List.mem_cons_self, by dsimp only; rw [h1]; omega,
      by dsimp only; rw [h1]; omega⟩ (by rw [h1, h110n]; omega)
  · rw [hplen, ← h110]
    simpa using u

/-- **Block `n` pushed** (1871 to 1846): the length one more, the next block one of the blocks. -/
theorem e1871_1846 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871) g st)
    {lf : Leaf} (hok : leafOk c1871 (.edge c1846 7 (some [(31, .var 40), (32, .var 31), (33, .var 32),
      (34, .var 33), (35, .var 34), (1076, .bin .add .W64 (.var 41) (.lit 1))])
      (some [⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
        ⟨7, 0, 8, .var 35⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1871.envAt k g st.data) k st') (hne : g 33 ≠ g 32) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1846 (BaseB rt S σ0 m0 a c1846 Q1846)
      (gOf (sigmaOf c1871 c1846 lf.S) (c1871.envAt k g st.data)) st' := by
  obtain ⟨hσ, -, -⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrs : c1846.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1846.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1846.rs.length - 7)).all c1846.born.contains = true := by decide
  have hbd : c1846.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hV, hn, hlen, h1034, h41, h40, h31, h32, h33, h34⟩ := grp_push h hS hA hok hl
    (by unfold limOf; rw [hm]; decide) (by rw [hm]; decide) (by decide) hs' hreg hq
  set g' := gOf (sigmaOf c1871 c1846 lf.S) (c1871.envAt k g st.data) with hg'
  have g1035 : g' 1035 = g 1035 := by rw [hg', hσ]; rfl
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, n + 1,
    ⟨by rw [g1035]; exact hV, by rw [hg', hσ]; exact h1034, ?_, by rw [g1035, hg', hσ]; exact h40,
      by rw [hg', hσ]; exact h31, by rw [hg', hσ]; exact h32⟩,
    hV.next hn (by rw [← h33, ← h32]; exact hne), by rw [hg', hσ]; exact h33, by rw [hg', hσ]; exact h34⟩
  rw [hlen, hg', hσ]
  exact inc_len h41

/-- **The blocks scanned** (1849 to a sort, 2249 or 2254): past the last block, `lo ≤ len < hi`. -/
theorem e1849_sort (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1849 (BaseB rt S σ0 m0 a c1849 Q1849) g st)
    {B : Cut2} (hrs : B.rs = rsF ++ []) (hpos : B.rs.all (0 < ·.2) = true)
    (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true) (hbd : B.bounds = alignF ++ [])
    (hal : B.aliases = []) {lo hi : Nat}
    {lf : Leaf} (hok : leafOk c1849 (.edge B 7 (some [(31, .var 1076), (32, .var 1035), (1012, .var 1034),
      (1020, .var 1035)]) (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1849.envAt k g st.data) k st') (heq : g 34 = g 33)
    (hl1 : lo ≤ (g 1076).toNat) (hl2 : (g 1076).toNat < hi) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B (QSortG lo hi))
      (gOf (sigmaOf c1849 B lf.S) (c1849.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hlen : B.rs.length = 7 := by rw [hrs]; rfl
  refine edge_step h hS hA rfl rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, ⟨hV, h1034, h1076, -, -, h33⟩, hn, h34, -⟩ := hq
  obtain rfl := hV.last hn (h34.symm.trans (heq.trans h33))
  have hV' := hV.keep (gctx_keep hσ (by decide) (c1849.envAt k g st.data)) hk
  obtain ⟨-, -, -, -, hle, h63, -⟩ := hV
  rw [ptrs_length] at hle
  rw [h1076, toNat_ofNat_lt (by omega)] at hl1 hl2
  set g' := gOf (sigmaOf c1849 B lf.S) (c1849.envAt k g st.data) with hg'
  have g1020 : g' 1020 = g 1035 := by rw [hg', hσ]; rfl
  exact ⟨fun r b n h7 hb => (no_new hlen h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlen h7 hb).elim,
    (fun _ hq => by rw [hal] at hq; cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap,
    ⟨by rw [g1020]; exact hV', by rw [hg', hσ]; exact h1034, by rw [ptrs_length, hg', hσ]; exact h1076⟩, hl1, hl2,
    by rw [hg', hσ]; exact h1076, by rw [g1020, hg', hσ]; rfl⟩

/-- **The blocks scanned, one of the shape** (1849 to 1884): no sort. -/
theorem e1849_1884 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1849 (BaseB rt S σ0 m0 a c1849 Q1849) g st)
    {lf : Leaf} (hok : leafOk c1849 (.edge c1884 7 (some [(1012, .var 1034), (1020, .var 1035)])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1849.envAt k g st.data) k st') (heq : g 34 = g 33)
    (hl2 : (g 1076).toNat < 2) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1884 (BaseB rt S σ0 m0 a c1884 Q1884)
      (gOf (sigmaOf c1849 c1884 lf.S) (c1849.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1884.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1884.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1884.rs.length - 7)).all c1884.born.contains = true := by decide
  have hbd : c1884.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, ⟨hV, h1034, h1076, -, -, h33⟩, hn, h34, -⟩ := hq
  obtain rfl := hV.last hn (h34.symm.trans (heq.trans h33))
  have hV' := hV.keep (gctx_keep hσ (by decide) (c1849.envAt k g st.data)) hk
  obtain ⟨-, -, -, h0, hle, h63, -⟩ := hV
  rw [ptrs_length] at hle h0
  rw [h1076, toNat_ofNat_lt (by omega)] at hl2
  set g' := gOf (sigmaOf c1849 c1884 lf.S) (c1849.envAt k g st.data) with hg'
  have g1020 : g' 1020 = g 1035 := by rw [hg', hσ]; rfl
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, _,
    ⟨by rw [g1020]; exact hV', by rw [hg', hσ]; exact h1034, by rw [ptrs_length, hg', hσ]; exact h1076⟩,
    offSorted_one (by rw [ptrs_length]; omega) (offKey_of hs'.2.2.1 hV'.arr hV'.nw (Nat.le_refl _) ks i)⟩

/-- **The last block pushed** (1871 to a sort, 2249 or 2254): `lo ≤ len < hi`. -/
theorem e1871_sort (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871) g st)
    {B : Cut2} (hrs : B.rs = rsF ++ []) (hpos : B.rs.all (0 < ·.2) = true)
    (hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true) (hbd : B.bounds = alignF ++ [])
    (hal : B.aliases = []) {lo hi : Nat}
    {lf : Leaf} (hok : leafOk c1871 (.edge B 7 (some [(31, .bin .add .W64 (.var 41) (.lit 1)), (32, .var 1035),
      (1012, .var 1034), (1020, .var 1035), (1076, .bin .add .W64 (.var 41) (.lit 1))])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩, ⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
        ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1871.envAt k g st.data) k st') (heq : g 33 = g 32)
    (hl1 : lo ≤ (BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 1)).toNat)
    (hl2 : (BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 1)).toNat < hi) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) B (BaseB rt S σ0 m0 a B (QSortG lo hi))
      (gOf (sigmaOf c1871 B lf.S) (c1871.envAt k g st.data)) st' := by
  obtain ⟨hσ, -, -⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hlen : B.rs.length = 7 := by rw [hrs]; rfl
  refine edge_step h hS hA rfl rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hV, hn, hln, h1034, h41, -, -, h32, h33, -⟩ := grp_push h hS hA hok hl
    (by unfold limOf; rw [hm]; decide) (by rw [hm]; decide) (by decide) hs' hreg hq
  have hlast : n + 1 = ks.length := hV.last hn (h33.symm.trans (heq.trans h32))
  rw [hlast] at hV hln
  obtain ⟨-, -, -, -, hle, h63, -⟩ := id hV
  rw [ptrs_length] at hle
  rw [inc_len h41, ← hln, toNat_ofNat_lt (by omega)] at hl1 hl2
  set g' := gOf (sigmaOf c1871 B lf.S) (c1871.envAt k g st.data) with hg'
  have g1020 : g' 1020 = g 1035 := by rw [hg', hσ]; rfl
  exact ⟨fun r b n h7 hb => (no_new hlen h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlen h7 hb).elim,
    (fun _ hq => by rw [hal] at hq; cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap,
    ⟨by rw [g1020]; exact hV, by rw [hg', hσ]; exact h1034, by rw [ptrs_length, hln, hg', hσ]; exact inc_len h41⟩,
    hl1, hl2, by rw [hln, hg', hσ]; exact inc_len h41, by rw [g1020, hg', hσ]; rfl⟩

/-- **The last block pushed, the shape's one** (1871 to 1884): no sort. -/
theorem e1871_1884 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871) g st)
    {lf : Leaf} (hok : leafOk c1871 (.edge c1884 7 (some [(1012, .var 1034), (1020, .var 1035),
      (1076, .bin .add .W64 (.var 41) (.lit 1))])
      (some [⟨0, 168, 8, .var 1035⟩, ⟨0, 104, 8, .var 1034⟩, ⟨0, 296, 8, .bin .add .W64 (.var 41) (.lit 1)⟩,
        ⟨0, 616, 8, .bin .add .W64 (.var 41) (.lit 1)⟩, ⟨7, 0, 8, .var 35⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1871.envAt k g st.data) k st') (heq : g 33 = g 32)
    (hl2 : (BinOp.apply .add .W64 (g 41) (BitVec.ofNat 64 1)).toNat < 2) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1884 (BaseB rt S σ0 m0 a c1884 Q1884)
      (gOf (sigmaOf c1871 c1884 lf.S) (c1871.envAt k g st.data)) st' := by
  obtain ⟨hσ, -, -⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrs : c1884.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1884.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1884.rs.length - 7)).all c1884.born.contains = true := by decide
  have hbd : c1884.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hV, hn, hln, h1034, h41, -, -, h32, h33, -⟩ := grp_push h hS hA hok hl
    (by unfold limOf; rw [hm]; decide) (by rw [hm]; decide) (by decide) hs' hreg hq
  have hlast : n + 1 = ks.length := hV.last hn (h33.symm.trans (heq.trans h32))
  rw [hlast] at hV hln
  obtain ⟨-, -, -, -, hle, h63, -⟩ := id hV
  rw [ptrs_length] at hle
  rw [inc_len h41, ← hln, toNat_ofNat_lt (by omega)] at hl2
  set g' := gOf (sigmaOf c1871 c1884 lf.S) (c1871.envAt k g st.data) with hg'
  have g1020 : g' 1020 = g 1035 := by rw [hg', hσ]; rfl
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, _,
    ⟨by rw [g1020]; exact hV, by rw [hg', hσ]; exact h1034, by rw [ptrs_length, hln, hg', hσ]; exact inc_len h41⟩,
    offSorted_one (by rw [ptrs_length]; omega) (offKey_of hs'.2.2.1 hV.arr hV.nw (Nat.le_refl _) ks i)⟩

/-- **The shape's first block** (`c1835`): after `malloc(32)`, at 1836. -/
theorem step_c1835 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1835 (BaseB rt S σ0 m0 a c1835 Q1835) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1836
      (BaseB rt S σ0 m0 a c1836 Q1836) g st) st := by
  have hw := w1835_ok
  rw [w1835] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1835 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1835_1836 h hSr hmal hA h1 hl rfl, trivial⟩

/-- **After `malloc(32)`** (`c1836`): a null buffer stops at `handle_alloc_error`, else 1838. -/
theorem step_c1836 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1836 (BaseB rt S σ0 m0 a c1836 Q1836) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1838 (BaseB rt S σ0 m0 a c1838 Q1838) g st) st := by
  have hw := w1836_ok
  rw [w1836] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1836 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, e1836_1838 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1))⟩), trivial⟩

/-- **The group's buffer** (`c1838`): block `j` the only one (1896), or the loop (1846). -/
theorem step_c1838 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1838 (BaseB rt S σ0 m0 a c1838 Q1838) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1896 (BaseB rt S σ0 m0 a c1896 Q1896) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1846 (BaseB rt S σ0 m0 a c1846 Q1846) g st) st := by
  have hw := w1838_ok
  rw [w1838] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1838 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1838_1896 h hS hA h1 hl (c_eq_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr (e1838_1846 h hS hA h2 hl (c_eq_f hl.2.1.1))⟩, trivial⟩

/-- **The loop's head** (`c1846`): block `n` read. -/
theorem step_c1846 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1846 (BaseB rt S σ0 m0 a c1846 Q1846) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1853 (BaseB rt S σ0 m0 a c1853 Q1853) g st) st := by
  have hw := w1846_ok
  rw [w1846] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1846 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e_1853 (A := c1846) (Q := Q1846) h hS (List.append_nil _).symm rfl hA h1 hl
      fun _ _ hq => hq⟩, trivial⟩

/-- **The loop's test** (`c1849`): past the last block to a sort (2254, 2249) or none (1884), else block `n`
(1853). -/
theorem step_c1849 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1849 (BaseB rt S σ0 m0 a c1849 Q1849) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2254 (BaseB rt S σ0 m0 a c2254 Q2254) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2249 (BaseB rt S σ0 m0 a c2249 Q2249) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1884 (BaseB rt S σ0 m0 a c1884 Q1884) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1853 (BaseB rt S σ0 m0 a c1853 Q1853) g st) st := by
  have hw := w1849_ok
  rw [w1849] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3, h4⟩ := hw
  have e2254 := fun st' => e1849_sort (st' := st') (B := c2254) (lo := 21) (hi := 2 ^ 64) h hS hA
    (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl h1
  have e2249 := fun st' => e1849_sort (st' := st') (B := c2249) (lo := 2) (hi := 21) h hS hA
    (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl h2
  refine At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1849 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e2254 st' hl (c_eq_t hl.2.1.2.2.1) (Nat.le_of_not_lt (c_nlt_t hl.2.1.1))
        (g 1076).isLt)⟩,
     fun st' hl => .done _ ⟨_, .inr (.inl (e2249 st' hl (c_eq_t hl.2.1.2.2.1)
        (Nat.le_of_not_lt (c_nlt_t hl.2.1.2.1)) (c_nlt_f hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (.inl (e1849_1884 h hS hA h3 hl (c_eq_t hl.2.1.2.1)
        (c_nlt_f hl.2.1.1))))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (.inr (e_1853 (A := c1849) (Q := Q1849) h hS (List.append_nil _).symm rfl hA h4 hl
        fun _ _ hq => by
          obtain ⟨w, i, Ln, ns, p, ks, cap, n, hR, hn, h34, h35⟩ := hq
          exact ⟨w, i, Ln, ns, p, ks, cap, n, hR, hR.1.next hn (by
            rw [← h34, ← hR.2.2.2.2.2]; exact c_eq_f hl.2.1.1), h34, h35⟩)))⟩, trivial⟩

/-- **Block `n` read** (`c1853`): not of the shape (1849), of it with room (1871), or the buffer full (1867). -/
theorem step_c1853 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1853 (BaseB rt S σ0 m0 a c1853 Q1853) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1849 (BaseB rt S σ0 m0 a c1849 Q1849) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1867 (BaseB rt S σ0 m0 a c1867 Q1867) g st) st := by
  have hw := w1853_ok
  rw [w1853] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3, h4⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1853 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1853_1849 h hS hA h1 hl (.inl (c_ne_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inl (e1853_1849 h hS hA h2 hl (.inr (c_ne_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inl (e1853_1871 h hS hA h3 hl (c_ne_t hl.2.1.1) (c_ne_f hl.2.1.2.2.1)
        (c_ne_f hl.2.1.2.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (e1853_1867 h hS hA h4 hl (c_ne_f hl.2.1.1) (c_ne_f hl.2.1.2.2.1)
        (c_ne_f hl.2.1.2.1)))⟩, trivial⟩

/-- **Block `n`'s slot** (`c1871`): the next block (1846), or past the last to a sort (2254, 2249) or none (1884). -/
theorem step_c1871 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1846 (BaseB rt S σ0 m0 a c1846 Q1846) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2254 (BaseB rt S σ0 m0 a c2254 Q2254) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2249 (BaseB rt S σ0 m0 a c2249 Q2249) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1884 (BaseB rt S σ0 m0 a c1884 Q1884) g st) st := by
  have hw := w1871_ok
  rw [w1871] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2, h3, h4⟩ := hw
  have e2254 := fun st' => e1871_sort (st' := st') (B := c2254) (lo := 21) (hi := 2 ^ 64) h hS hA
    (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl h2
  have e2249 := fun st' => e1871_sort (st' := st') (B := c2249) (lo := 2) (hi := 21) h hS hA
    (List.append_nil _).symm (by decide) (by decide) (List.append_nil _).symm rfl h3
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1871 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1871_1846 h hS hA h1 hl (c_ne_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inl (e2254 st' hl (c_ne_f hl.2.1.2.2.1) (Nat.le_of_not_lt (c_nlt_t hl.2.1.1))
        (BitVec.isLt _)))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (.inl (e2249 st' hl (c_ne_f hl.2.1.2.2.1)
        (Nat.le_of_not_lt (c_nlt_t hl.2.1.2.1)) (c_nlt_f hl.2.1.1))))⟩,
     fun st' hl => .done _ ⟨_, .inr (.inr (.inr (e1871_1884 h hS hA h4 hl (c_ne_f hl.2.1.2.1)
        (c_nlt_f hl.2.1.1))))⟩, trivial⟩

/-- The call at 1867: `do_reserve_and_handle`, the `Vec`'s capacity and buffer its memory results. -/
def cb1867 : CallB :=
  { B := c1868, p := 7, res := [], resM := [(0, 280, 1034), (0, 288, 1035)], clim := [(0, 280, 296)],
    σ := some [(32, .var 37), (33, .var 38), (34, .var 39), (35, .var 40)], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, .var 35), (.rsi, .var 34), (.rdx, .var 33), (.rcx, .var 32), (.r8, .var 36)] }

/-- **`do_reserve_and_handle` at 1867**: after it, room for block `n`'s pointer (`c1868`), or a stop. -/
theorem e1867_1868 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hres : ReserveSpecFor coreReserveSym 8 8 true rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1867 (BaseB rt S σ0 m0 a c1867 Q1867) g st)
    {lf : Leaf} (hok : leafOk c1867 (.callTo cb1867) lf = true) {st1 : MachineState}
    (hl : lf.Holds (c1867.envAt k g st.data) k st1) (hstop : lf.stop = .call coreReserveSym 1868) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1868
      (BaseB rt S σ0 m0 a c1868 Q1868) g' st2) ∨ AtStop st2) st1 := by
  have hσ := leafOk_call_sigma (c := cb1867) rfl hok
  obtain ⟨-, -, -, -, -, -, w, i, Ln, ns, p, ks, n, -, -, -, h1034, -, -, h32, h33, h34, h35, h36, -⟩ := hA.p
  have hregs : ∀ r v, (r, v) ∈ cb1867.args → reg st1.data r = v.eval (c1867.envAt k g st.data) := fun r v hr =>
    hl.1.regs r _ (leafOk_call_arg hok hr)
  refine reserve_stepB h hSr hres hA rfl rfl (by decide) (by decide) hok hl hstop rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun σ L hq => ?_) (by rw [hregs .rdi (.var 35) (by simp [cb1867])]; exact h35)
    (by rw [hregs .rsi (.var 34) (by simp [cb1867])]; exact h34.trans h1034.symm)
    (by rw [hregs .rdx (.var 33) (by simp [cb1867])]; exact h33)
    (by rw [hregs .rcx (.var 32) (by simp [cb1867])]; exact h32)
    (by rw [hregs .r8 (.var 36) (by simp [cb1867])]; exact h36) ?_
  · obtain ⟨w, i, Ln, ns, p, ks, n, ⟨L1, hL, -, h0, -, h63, -⟩, -, -, h1034, -⟩ := hq
    rw [ptrs_length] at h0
    exact ⟨_, L1, hL, h1034, h0, h63⟩
  intro st2 σ σ' L len L0 h' hq hLe h1034' hs2 hkeep hkB hroom hcap' hby hnwN g1034 g1035
  obtain ⟨w, i, Ln, ns, p, ks, n, hV, hn, heq, h1034, h1076, h31, -, -, -, -, -, h37, h38, h39, h40⟩ := hq
  obtain ⟨-, -, -, -, -, -, -, he1⟩ := hV.keep (g' := g) (fun _ _ => rfl) hkB
  obtain ⟨L1, hL, hc, h0, -, -, -, -⟩ := hV
  rw [ptrs_length] at h0
  have hl8 : (refs ks i n).length = len := by
    obtain ⟨h1, -⟩ := List.cons.inj (hLe.symm.trans hL)
    have := (Prod.mk.inj h1).2
    omega
  obtain rfl : L1 = L0 := (List.cons.inj (hLe.symm.trans hL)).2.symm
  set g' := cb1867.ghosts c1867 lf.S (c1867.envAt k g st.data) st2.data with hg'
  have gv : ∀ j, g' j = gC [(32, .var 37), (33, .var 38), (34, .var 39), (35, .var 40)] []
      [(0, 280, 1034), (0, 288, 1035)] (c1867.envAt k g st.data) st2.data j := fun j => by
    show gC (sigmaOf c1867 cb1867.B lf.S (exOf cb1867.res cb1867.resM)) cb1867.res cb1867.resM _ _ j = _
    rw [hσ]
    rfl
  have hgc : ∀ j ∈ gctxG, g' j = g j := fun j hj => by
    simp only [gctxG, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [gv] <;> rfl
  refine ⟨w, i, Ln, ns, p, ks, h'.cap.toNat, n, ⟨L1, by rw [g1035], hc.keep hgc hkeep,
      by rw [ptrs_length]; omega, by rw [ptrs_length]; omega, hcap', by rw [g1035]; exact hnwN, ?_⟩, hn, heq,
    by omega, g1034, by rw [gv]; exact h1076, by rw [gv]; exact h31, by rw [gv]; exact h37, by rw [gv]; exact h38,
    by rw [gv]; exact h39, by rw [gv]; exact h40⟩
  rw [g1035]
  intro t ht
  rw [ptrs_length] at ht
  exact UsizeAt.of_bytesOf hby (by omega) (he1 t (by rw [ptrs_length]; omega))

/-- **Room for block `n`** (1868 to 1871): its slot. -/
theorem e1868_1871 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1868 (BaseB rt S σ0 m0 a c1868 Q1868) g st)
    {lf : Leaf} (hok : leafOk c1868 (.edge c1871 7 (some [(40, .var 1035), (41, .var 1076),
      (110, .bin .add .W64 (.var 1035) (.bin .mul .W64 (.var 1076) (.lit 8)))]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1868.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871)
      (gOf (sigmaOf c1868 c1871 lf.S) (c1868.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrs : c1871.rs = rsF ++ [(110, 8)] := rfl
  have hpos : c1871.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1871.rs.length - 7)).all c1871.born.contains = true := by decide
  have hbd : c1871.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA rfl rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, n, hV, hn, heq, hlt, h1034, h1076, h31, h32, h33, h34, h35⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  have hV' := hV.keep (gctx_keep hσ (by decide) (c1868.envAt k g st.data)) hk
  obtain ⟨L1, hL, -, -, -, -, hnw, -⟩ := hV
  set len := (refs ks i n).length with hlen
  set g' := gOf (sigmaOf c1868 c1871 lf.S) (c1868.envAt k g st.data) with hg'
  have g1035 : g' 1035 = g 1035 := by rw [hg', hσ]; rfl
  have g40 : g' 40 = g 1035 := by rw [hg', hσ]; rfl
  have g41 : g' 41 = BitVec.ofNat 64 len := by rw [hg', hσ]; exact h1076
  have g110 : g' 110 = off (g 1035) (8 * len) := by
    rw [hg', hσ]
    show BinOp.apply .add .W64 (g 1035) (BinOp.apply .mul .W64 (g 1076) (BitVec.ofNat 64 8)) = _
    rw [h1076, mul8, add_eq]
  have hnw' := hnw
  unfold NoWrap at hnw'
  refine ⟨fun r b m h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne' hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne', fun q hq => ?_,
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, n, by rw [g1035]; exact hV', hn, heq, hlt,
    by rw [hg', hσ]; exact h1034, by rw [hg', hσ]; exact h1076, by rw [g40, g1035], g41, by rw [g110, g1035],
    by rw [hg', hσ]; exact h31, by rw [hg', hσ]; exact h32, by rw [hg', hσ]; exact h33, by rw [hg', hσ]; exact h34,
    by rw [hg', hσ]; exact h35⟩
  · obtain rfl := only7 rfl h7 hb
    rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨_, hL ▸ List.mem_cons_self, ?_, ?_⟩ <;> rw [g110, off_toNat (by omega)] <;> dsimp only <;> omega
  · rw [show c1871.aliases = [(Sym.bin .add .W64 (.var 40) (.bin .mul .W64 (.var 41) (.lit 8)), 7, 0)] from rfl,
      List.mem_singleton] at hq
    subst hq
    show BinOp.apply .add .W64 (g' 40) (BinOp.apply .mul .W64 (g' 41) (BitVec.ofNat 64 8)) =
      (c1871.envAt k g' st'.data).base 7 + BitVec.ofInt 64 0
    rw [Env.base_eq (region7 rfl g'), g40, g41, mul8, add_eq, g110]
    exact (BitVec.add_zero _).symm

/-- **The buffer full** (`c1867`): after `do_reserve_and_handle`, room for block `n`, or a stop. -/
theorem step_c1867 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hres : ReserveSpecFor coreReserveSym 8 8 true rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1867 (BaseB rt S σ0 m0 a c1867 Q1867) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g, At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1868
      (BaseB rt S σ0 m0 a c1868 Q1868) g st) ∨ AtStop st) st := by
  have hw := w1867_ok
  rw [w1867] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1867 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1867_1868 h hSr hres hA h1 hl rfl, trivial⟩

/-- **Room for block `n`** (`c1868`): its slot. -/
theorem step_c1868 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1868 (BaseB rt S σ0 m0 a c1868 Q1868) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1871 (BaseB rt S σ0 m0 a c1871 Q1871) g st) st := by
  have hw := w1868_ok
  rw [w1868] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1868 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1868_1871 h hS hA h1 hl⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps

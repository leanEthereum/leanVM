module

public import ProverAsm.Bus.X64.Balance.Steps.Empty
public import ProverAsm.Bus.X64.Balance.Steps.Null
public import ProverAsm.Commit.X64.Arith

/-!
# `prove_balance`'s shapes: the pairs pushed

From the shapes' block (1598) the code pushes the first chunked block's `(kappa, rows)` and walks the rest of the
blocks (the loop's head 1605, `Q1605`), pushing each chunked block's pair (`Vec::push`): block `i` read (1608,
`Q1608`); its pair stored at the buffer's next slot, region 7 (1625, `Q1625`), unless the buffer is full, when
`do_reserve_and_handle` grows it first (1620, `Q1620`; after it 1621, `Q1621`).

The shapes' `Vec` is at `272(%rsp)`: its capacity `cap` (ghost 1034) and buffer (1035), a block of `16 cap` bytes, the
newest of the blocks `L`; its length in RBX. The buffer holds the pairs of the chunked blocks before `i` (`chunk`,
`PairsAt`). The blocks' array lies in the older blocks `L0` (`Blks`).
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Bus.X64.LayoutOf.DyingNext (cmp_eq cmp_ult add_eq)

@[expose] public section

/-- The chunked blocks' `(kappa, rows)`, in order. -/
def chunk (ks : List (Nat × Nat)) : List (Nat × Nat) := ks.filter fun x ↦ Model.Bus.Leaves.chunked ≤ x.1

/-- The pairs `ys` in the buffer at `b`, 16 bytes each, `kappa` first. -/
def PairsAt (d : DataMem) (b : BitVec 64) (ys : List (Nat × Nat)) : Prop :=
  NoWrap b (16 * ys.length) ∧ ∀ j < ys.length, UsizeAt d (off b (16 * j)) (ys.getD j (0, 0)).1 ∧
    UsizeAt d (off b (16 * j + 8)) (ys.getD j (0, 0)).2

/-- The blocks' `(kappa, rows)` at `p`, in a block of `L`, `i` of them read. -/
def Blks (L : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (ks : List (Nat × Nat)) (i : Nat) : Prop :=
  KRAt d p ks ∧ InL L p (88 * ks.length) ∧ i ≤ ks.length

/-- **The shapes' `Vec`** of capacity `cap` at the buffer `b`, the newest of the blocks `L` (`L0` the older): the
blocks' array in `L0`, past `i` blocks, the buffer holding their chunked pairs, at least one, at most `cap`. -/
def ShapesV (L L0 : List (BitVec 64 × Nat)) (d : DataMem) (b : BitVec 64) (cap : Nat) (p : BitVec 64)
    (ks : List (Nat × Nat)) (i : Nat) : Prop :=
  L = (b, 16 * cap) :: L0 ∧ Blks L0 d p ks i ∧ 0 < (chunk (ks.take i)).length ∧ (chunk (ks.take i)).length ≤ cap ∧
    16 * cap < 2 ^ 63 ∧ PairsAt d b (chunk (ks.take i))

/-- **The pushes' head** (1605): the buffer in RAX (ghost 31) and the `Vec`'s slot (1035), its capacity (1034), its
length in RBX (32); R12 (33) at block `i`, R13 (34) past the last. -/
def Q1605 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks i cap, ShapesV L L0 d.dmem (g 1035) cap p ks i ∧ g 31 = g 1035 ∧ g 1034 = BitVec.ofNat 64 cap ∧
    g 32 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧ g 33 = off p (88 * i) ∧ g 34 = off p (88 * ks.length) ∧
    g 35 + 2#64 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧ BlkG g p ks

/-- **Block `i` read** (1608): region 7 (ghost 100), R13 (33) past the last. -/
def Q1608 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks i cap, ShapesV L L0 d.dmem (g 1035) cap p ks i ∧ i < ks.length ∧ g 31 = g 1035 ∧
    g 1034 = BitVec.ofNat 64 cap ∧ g 32 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧ g 100 = off p (88 * i) ∧
    g 33 = off p (88 * ks.length) ∧ g 34 + 2#64 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧ BlkG g p ks

/-- **The buffer full** (1620), block `i` chunked: `do_reserve_and_handle(&vec.buf, len, 1)` with the pairs' alignment
`8` and size `16` (RDI 35, RSI 34, RDX 33, RCX 32, R8 37); the length in RBX (31), block `i`'s `kappa` in RBP (36) and
`rows` in R15 (41), R12 (38) at block `i + 1`, R13 (39) past the last. -/
def Q1620 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks i, ShapesV L L0 d.dmem (g 1035) (chunk (ks.take i)).length p ks i ∧ i < ks.length ∧
    4 ≤ (ks.getD i (0, 0)).1 ∧ g 1034 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧
    g 31 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧ g 34 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧
    g 32 = BitVec.ofNat 64 8 ∧ g 33 = BitVec.ofNat 64 1 ∧ g 37 = BitVec.ofNat 64 16 ∧
    g 35 = g 17 + BitVec.ofNat 64 280 ∧ g 36 = BitVec.ofNat 64 (ks.getD i (0, 0)).1 ∧
    g 41 = BitVec.ofNat 64 (ks.getD i (0, 0)).2 ∧ g 38 = off p (88 * (i + 1)) ∧ g 39 = off p (88 * ks.length) ∧
    g 40 + 2#64 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧ BlkG g p ks

/-- **Room for block `i`'s pair** (1621, after `do_reserve_and_handle`): the `Vec` of capacity `cap` past its
length; the length in RBX (31), `kappa` in RBP (32), `rows` in R15 (36), R12 (33) at block `i + 1`, R13 (34) past the
last. -/
def Q1621 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ L0 p ks i cap, ShapesV L L0 d.dmem (g 1035) cap p ks i ∧ i < ks.length ∧ 4 ≤ (ks.getD i (0, 0)).1 ∧
    (chunk (ks.take i)).length < cap ∧ g 1034 = BitVec.ofNat 64 cap ∧
    g 31 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧ g 32 = BitVec.ofNat 64 (ks.getD i (0, 0)).1 ∧
    g 36 = BitVec.ofNat 64 (ks.getD i (0, 0)).2 ∧ g 33 = off p (88 * (i + 1)) ∧ g 34 = off p (88 * ks.length) ∧
    g 35 + 2#64 = BitVec.ofNat 64 (chunk (ks.take i)).length ∧ BlkG g p ks

/-- **Block `i`'s pair stored** (1625) at the buffer's slot `len`, region 7 (ghost 102): the buffer in RAX (40). -/
def Q1625 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun σ L g d =>
  Q1621 σ L g d ∧ g 40 = g 1035 ∧ g 102 = off (g 1035) (16 * (g 31).toNat)

/-! ## Pairs and blocks -/

/-- The chunked blocks of one more block. -/
theorem chunk_take_succ {ks : List (Nat × Nat)} {i : Nat} (hi : i < ks.length) :
    chunk (ks.take (i + 1)) = chunk (ks.take i) ++ if 4 ≤ (ks.getD i (0, 0)).1 then [ks.getD i (0, 0)] else [] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, chunk, List.filter_append, ← chunk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil, Model.Bus.Leaves.chunked]
  split <;> simp_all

/-- The chunked blocks before the first chunked one: none. -/
theorem chunk_none {ks : List (Nat × Nat)} {i : Nat} (h : ∀ j < i, (ks.getD j (0, 0)).1 < 4) :
    chunk (ks.take i) = [] := by
  refine List.filter_eq_nil_iff.mpr fun x hx => ?_
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have hj' : j < i := by rw [List.length_take] at hj; omega
  have := h j hj'
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take] at hj; omega),
    Option.getD_some] at this
  rw [List.getElem_take]
  simp only [decide_eq_true_eq]
  exact Nat.not_le.mpr this

theorem off_add_ofNat (b : BitVec 64) (o t : Nat) : off b o + BitVec.ofNat 64 t = b + BitVec.ofNat 64 (o + t) := by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The pairs where their bytes are kept. -/
theorem PairsAt.keep {d d' : DataMem} {b : BitVec 64} {ys : List (Nat × Nat)} (h : PairsAt d b ys)
    (hk : ∀ o < 16 * ys.length, d'.get? (b + BitVec.ofNat 64 o) = d.get? (b + BitVec.ofNat 64 o)) :
    PairsAt d' b ys := by
  refine ⟨h.1, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 j hj
  exact ⟨UsizeAt.of_eq h1 fun t ht => by rw [off_add_ofNat]; exact hk _ (by omega),
    UsizeAt.of_eq h2 fun t ht => by rw [off_add_ofNat]; exact hk _ (by omega)⟩

/-- One more pair. -/
theorem PairsAt.snoc {d : DataMem} {b : BitVec 64} {ys : List (Nat × Nat)} (h : PairsAt d b ys) {y : Nat × Nat}
    (hnw : NoWrap b (16 * (ys.length + 1))) (h1 : UsizeAt d (off b (16 * ys.length)) y.1)
    (h2 : UsizeAt d (off b (16 * ys.length + 8)) y.2) : PairsAt d b (ys ++ [y]) := by
  refine ⟨by rw [List.length_append, List.length_singleton]; exact hnw, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j ys.length with hj' | hj'
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj', ← List.getD_eq_getElem?_getD]
    exact h.2 j hj'
  · obtain rfl : j = ys.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact ⟨h1, h2⟩

/-- A byte of a block of `L0` is none of the newest block's, `L = x :: L0`'s blocks apart. -/
theorem not_head {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData} {x : BitVec 64 × Nat}
    {L0 : List (BitVec 64 × Nat)} (hB : Blocks σ0 m0 σ d (x :: L0)) {q : BitVec 64} (hq : InBlk L0 q) :
    ¬(x.1.toNat ≤ q.toNat ∧ q.toNat < x.1.toNat + x.2) := fun ⟨h1, h2⟩ => by
  obtain ⟨y, hy, h3, h4⟩ := hq
  have hap := (List.pairwise_cons.mp hB.1).1 y hy
  unfold Apart at hap
  omega

/-- A byte of the older blocks is one of the blocks'. -/
theorem InBlk.cons {L0 : List (BitVec 64 × Nat)} {q : BitVec 64} (h : InBlk L0 q) (x : BitVec 64 × Nat) :
    InBlk (x :: L0) q :=
  let ⟨y, hy, h1, h2⟩ := h
  ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩

/-- **The shapes' `Vec` where the blocks' bytes are kept.** -/
theorem ShapesV.keep {L L0 : List (BitVec 64 × Nat)} {d d' : DataMem} {b : BitVec 64} {cap : Nat} {p : BitVec 64}
    {ks : List (Nat × Nat)} {i : Nat} (h : ShapesV L L0 d b cap p ks i)
    (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) : ShapesV L L0 d' b cap p ks i := by
  obtain ⟨hL, ⟨hkr, hin, hi⟩, h0, hc, h63, hpr⟩ := h
  have hk0 : ∀ q, InBlk L0 q → d'.get? q = d.get? q := fun q hq => hk q (hL ▸ InBlk.cons hq _)
  have hsc := Scan.keep (i := 0) ⟨hkr, hin, Nat.zero_le _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ hk0
  refine ⟨hL, ⟨hsc.1, hin, hi⟩, h0, hc, h63, hpr.keep fun o ho => hk _ ?_⟩
  have hnw := hpr.1
  refine InL.byte ⟨(b, 16 * cap), by rw [hL]; exact List.mem_cons_self, Nat.le_refl _, ?_⟩ hnw ho
  dsimp only
  omega

/-- `n` below `2 ^ 64` is the value of its word. -/
theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- `shl $4` of a length. -/
theorem shl4_ofNat {n : Nat} (h : 16 * n < 2 ^ 64) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [ProverAsm.Commit.X64.shl4_toNat (by rw [toNat_ofNat_lt (by omega)]; exact h), toNat_ofNat_lt (by omega),
    toNat_ofNat_lt h]

/-- The shapes' `Vec` past one more block, its pairs as they were. -/
theorem ShapesV.next {L L0 : List (BitVec 64 × Nat)} {d : DataMem} {b : BitVec 64} {cap : Nat} {p : BitVec 64}
    {ks : List (Nat × Nat)} {i : Nat} (h : ShapesV L L0 d b cap p ks i) (hi : i < ks.length)
    (hy : chunk (ks.take (i + 1)) = chunk (ks.take i)) : ShapesV L L0 d b cap p ks (i + 1) := by
  obtain ⟨hL, ⟨hkr, hin, -⟩, h0, hc, h63, hpr⟩ := h
  exact ⟨hL, ⟨hkr, hin, hi⟩, hy ▸ h0, hy ▸ hc, h63, hy ▸ hpr⟩

/-- The blocks' array as a scan of no blocks, for `kr_load`. -/
theorem Blks.scan {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)} {i : Nat}
    (h : Blks L d p ks i) : Scan L d p ks 0 :=
  ⟨h.1, h.2.1, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The buffer slot of `c1625`'s region 7 written: `buf + 16 len`. -/
theorem slot_eq {buf : BitVec 64} {n : Nat} (h : 16 * n < 2 ^ 64) :
    BinOp.apply .add .W64 buf (BinOp.apply .shl .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4)) = off buf (16 * n) := by
  rw [add_eq, shl4_ofNat h]

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A leaf's writes keep a block's byte** that none of its writes outside the frame reaches. -/
theorem kept_out (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) H A P g st)
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryB g L) (hB : Blocks σ0 m0 σ st'.data L)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin Sy lim = true) (hl : LimOk A entryB lim = true) {q : BitVec 64} (hq : InBlk L q)
    (hout : ∀ r ∈ lim, r.1 ≠ 0 → ∀ b sz, (A.regions g)[r.1]? = some (b, sz) →
      ¬(b.toNat + r.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + r.2.2)) :
    st'.data.dmem.get? q = st.data.dmem.get? q :=
  hm.sameOutside_within hA.wf hw q fun ⟨r, hr, b, sz, hb, h1, h2⟩ => by
    by_cases hr0 : r.1 = 0
    · have hrl := List.all_eq_true.mp hl r hr
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrl
      have h2416 : r.2.2 ≤ 2416 := by
        rcases hrl.1 with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · simp [hr0] at h
      have hs := frame_write h hS hreg hr0 h2416 ⟨r, List.mem_singleton_self _, b, sz, hb, h1, h2⟩
      exact not_src (stack_entry h hs).1 (stack_entry h hs).2 (blk_byte hB hq).1
    · exact hout r hr hr0 b sz hb ⟨h1, h2⟩


/-- **The first pair pushed** (1598 to 1605): the shapes' block the `Vec`'s buffer, of capacity 4, holding block `i`'s
pair, the first chunked block's. -/
theorem e1598_1605 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1598 (BaseB rt S σ0 m0 a c1598 Q1598) g st)
    {lf : Leaf} (hok : leafOk c1598 (.edge c1605 7 (some [(31, .ptr 7 0), (32, .lit 1), (33, .var 32), (34, .var 33),
      (35, .lit 18446744073709551615), (1034, .lit 4), (1035, .ptr 7 0)]) (some [⟨0, 296, 8, .lit 1⟩, ⟨0, 288, 8,
      .ptr 7 0⟩, ⟨0, 280, 8, .lit 4⟩, ⟨7, 8, 8, .var 34⟩, ⟨7, 0, 8, .var 31⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1598.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605)
      (gOf (sigmaOf c1598 c1605 lf.S) (c1598.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1598.rs = rsF ++ [(101, 64)] := rfl
  have hlabA : c1598.labels = labsF := rfl
  have hrs : c1605.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1605.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1605.rs.length - 7)).all c1605.born.contains = true := by decide
  have hbd : c1605.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, hL, hsc, hi, hk4, h31, h34, h32, h33, hbg⟩ := hq
  have hb7 : (c1598.envAt k g st.data).regions[7]? = some (g 101, 64) := region7 rfl g
  have hB := hs'.2.2.1
  rw [hL] at hB
  have hk : ∀ q, InBlk L0 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim (hL ▸ InBlk.cons hq _) fun r hr hr0 b sz hb => by
      have hnh := not_head hB hq
      dsimp only at hnh
      simp only [limOf, hm, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hr0
      · exact absurd rfl hr0
      · exact absurd rfl hr0
      · rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only
        omega
      · rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only
        omega
  obtain ⟨⟨hnw, hkr⟩, hin, -, hnone⟩ := hsc.keep hk
  have hnwB : NoWrap (g 101) 64 := (hB.2 _ List.mem_cons_self).2.1.2.1
  have hbuf : (Sym.ptr 7 0).eval (c1598.envAt k g st.data) = g 101 := by
    show (c1598.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb7]
    exact BitVec.add_zero _
  have h1035 : gOf (sigmaOf c1598 c1605 lf.S) (c1598.envAt k g st.data) 1035 = g 101 := by rw [hσ]; exact hbuf
  have hch : chunk (ks.take (i + 1)) = [ks.getD i (0, 0)] := by
    rw [chunk_take_succ hi, chunk_none hnone]
    simp only [hk4, ↓reduceIte, List.nil_append]
  obtain ⟨hkap, hrow⟩ := hkr i hi
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, i + 1, 4,
    ⟨by rw [hL, h1035], ⟨⟨hnw, hkr⟩, hin, hi⟩, by rw [hch, List.length_singleton]; decide,
      by rw [hch, List.length_singleton]; decide, by decide, ?_⟩,
    by rw [h1035]; rw [hσ]; exact hbuf, by rw [hσ]; rfl, by rw [hch, List.length_singleton]; rw [hσ]; rfl,
    by rw [← h32]; rw [hσ]; rfl, by rw [← h33]; rw [hσ]; rfl, by
      rw [hch, List.length_singleton, show gOf (sigmaOf c1598 c1605 lf.S) (c1598.envAt k g st.data) 35 =
        BitVec.ofNat 64 18446744073709551615 by rw [hσ]; rfl]
      decide, hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩
  rw [hch, h1035]
  refine ⟨by unfold NoWrap at hnwB ⊢; rw [List.length_singleton]; omega, fun j hj => ?_⟩
  obtain rfl : j = 0 := by simpa using hj
  have e31 : (Sym.var 31).eval (c1598.envAt k g st.data) = g 31 := rfl
  have e34 : (Sym.var 34).eval (c1598.envAt k g st.data) = g 34 := rfl
  have u1 := usize_w hl.1 hb7 (o := 0) (by decide) (v := .var 31) (by rw [hm]; decide)
  have u2 := usize_w hl.1 hb7 (o := 8) (by decide) (v := .var 34) (by rw [hm]; decide)
  rw [e31, h31, toNat_ofNat_lt hkap.1] at u1
  rw [e34, h34, toNat_ofNat_lt hrow.1] at u2
  exact ⟨u1, u2⟩

/-- **The next block** (1605 to 1608): block `i` read, region 7, `i` below the blocks' count. -/
theorem e1605_1608 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1605 (BaseB rt S σ0 m0 a c1605 Q1605) g st)
    {lf : Leaf} (hok : leafOk c1605 (.edge c1608 7 (some [(100, .var 33), (33, .var 34), (34, .var 35)])
      (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1605.envAt k g st.data) k st') (hne : g 33 ≠ g 34) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1608 (BaseB rt S σ0 m0 a c1608 Q1608)
      (gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hm := leafOk_edge_ws hok
  have hrsA : c1605.rs = rsF ++ [] := (List.append_nil _).symm
  have hlabA : c1605.labels = labsF := rfl
  have hrs : c1608.rs = rsF ++ [(100, 88)] := rfl
  have hpos : c1608.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1608.rs.length - 7)).all c1608.born.contains = true := by decide
  have hbd : c1608.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA hlabA hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨L0, p, ks, i, cap, hV, h31, h1034, h32, h33, h34, h35, hbg⟩ := hq
  have hk : ∀ q, InBlk L q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    kept_out h hS hA hreg hs'.2.2.1 hl.1 hw hlim hq fun r hr => by simp [limOf, hm] at hr
  have hV' := hV.keep hk
  obtain ⟨hL, ⟨⟨hnw, -⟩, ⟨x, hx, hx1, hx2⟩, hil⟩, -⟩ := hV
  unfold NoWrap at hnw
  have hi : i < ks.length := by
    rcases Nat.lt_or_ge i ks.length with h' | h'
    · exact h'
    · exact absurd (by rw [h33, h34, show i = ks.length by omega]) hne
  have h100 : gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data) 100 = g 33 := by rw [hσ]; rfl
  have h33' : gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data) 33 = g 34 := by rw [hσ]; rfl
  refine ⟨fun r b n h7 hb => ?_, fun r r2 b n b2 n2 h7 h72 hne' hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne',
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), L0, p, ks, i, cap, ?_, hi, ?_, ?_, ?_, ?_, ?_,
    by rw [show gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data) 34 = g 35 by rw [hσ]; rfl]; exact h35,
    hbg.keep (by rw [hσ]; rfl) (by rw [hσ]; rfl)⟩
  · obtain rfl := only7 rfl h7 hb
    rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    refine ⟨x, hL ▸ List.mem_cons_of_mem _ hx, ?_, ?_⟩ <;> rw [h100, h33, off_toNat (by omega)] <;> omega
  · rwa [show gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data) 1035 = g 1035 by rw [hσ]; rfl]
  · rw [show gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data) 1035 = g 1035 by rw [hσ]; rfl,
      show gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data) 31 = g 31 by rw [hσ]; rfl]
    exact h31
  · rw [show gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data) 1034 = g 1034 by rw [hσ]; rfl]; exact h1034
  · rw [show gOf (sigmaOf c1605 c1608 lf.S) (c1605.envAt k g st.data) 32 = g 32 by rw [hσ]; rfl]; exact h32
  · rw [h100]; exact h33
  · rw [h33']; exact h34

end

end

end ProverAsm.Bus.X64.Balance.Steps

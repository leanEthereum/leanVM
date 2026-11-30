module

public import X86.Pilot.GetOrInsertOk
public import X86.Pilot.GetOrInsertModel
public import X86.Pilot.RustAllocKit
public import X86.Spec.EnvKit
public import X86.Cfg.Tac

/-!
# `cpu::hints::WordMap::get_or_insert`: contract, invariants

`get_or_insert(&mut self, key, value)` (`crates/stable_prover/lean_vm_core/src/cpu/hints.rs`): RDI the map, RSI the
key, EDX the value. The map's header is `Vec { cap, ptr, len: n }` then the entry count `len`; the binary keeps
`cap = n` (a `vec![None; size]`). More than half full after an insertion, it allocates a table of `max (2 n) 16`
slots (`__rust_alloc`, alignment 8, a trap on null), zeroes its tags, puts every old entry back by `slot`, frees the
old block (if `cap ≠ 0`); then the key's slot by `slot`, its value, or the value put there. The model is
`GetOrInsertModel`'s. The frame (`G`, 168 below the entry RSP) is 16-byte aligned: `slot`'s and the allocator's
return slot at 8, locals from 16, the pushes from 120, the return address at 168.
-/

namespace X86.Pilot.GetOrInsert

open X86.Sym X86.Code.F.Get_or_insert_9a0e55ef X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
  X86.Pilot.GetOrInsertOk X86.Cfg

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def keyOf (m : MachineData) : BitVec 64 := reg m .rsi
/-- The value, a `u32`. -/
def valOf (m : MachineData) : BitVec 64 := UnOp.apply .trunc .W32 (reg m .rdx)
def capW (m : MachineData) : BitVec 64 := word m.dmem (selfOf m)
def ptrW (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 8)
def nW (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 16)
def lenW (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 24)
def nOf (m : MachineData) : Nat := (nW m).toNat
def lenOf (m : MachineData) : Nat := (lenW m).toNat
/-- The table. -/
def tOf (m : MachineData) : Tbl := view m.dmem (ptrW m)
/-- The rehash's size. -/
def szOf (m : MachineData) : Nat := newSize (nOf m)
/-- The size after the rehash, if any. -/
def nnOf (m : MachineData) : Nat := n1 (nOf m) (lenOf m)
def grOf (m : MachineData) : Prop := grows (nOf m) (lenOf m)

/-- The walks' frame. -/
def G (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 168

/-- The caller's words: the pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(120, reg m .rbx), (128, reg m .r12), (136, reg m .r13), (144, reg m .r14), (152, reg m .r15), (160, reg m .rbp),
    (168, word m.dmem (rspOf m))]

/-- `slot`'s largest table the rehash may double. -/
def magic : Nat := 192153584101141162

section
variable [AllocModel]

/-- A nonempty table: nonnull, data memory, not wrapping, apart from the stack, the registry and the header; the live
block of `24 n` bytes; every tag 0 or 1. -/
structure TblOk (m : MachineData) : Prop where
  map : Mapped m.dmem (ptrW m) (24 * nOf m)
  nw : NoWrap (ptrW m) (24 * nOf m)
  tW : Apart (ptrW m) (24 * nOf m) (WR 160 m) (stack + 200)
  tG : Apart (ptrW m) (24 * nOf m) base size
  th : Apart (ptrW m) (24 * nOf m) (selfOf m) 32
  live : live m.dmem (ptrW m) = some (24 * nOf m)
  tags : TagsOk m.dmem (ptrW m) (nOf m)
  nz : ptrW m ≠ 0

/-- The precondition: the stack `__rust_alloc` and the frame use (`RStk 160`), RSP `8 mod 16`; the header data
memory, not wrapping, apart from the stack and the registry; `cap = n`, a power of two or 0, at most `magic` (else
a trap); `len < 2^62` and at least the full slots; a nonempty table `TblOk`. -/
structure Pre (m : MachineData) : Prop where
  stk : RStk 160 m
  al : (rspOf m).toNat % 16 = 8
  hMap : Mapped m.dmem (selfOf m) 32
  hNw : NoWrap (selfOf m) 32
  hW : Apart (selfOf m) 32 (WR 160 m) (stack + 200)
  hG : Apart (selfOf m) 32 base size
  cap : capW m = nW m
  pow : nOf m ≠ 0 → nOf m = 2 ^ (nOf m).log2
  big : nOf m ≤ magic
  lenB : lenOf m < 2 ^ 62
  cnt : cntT (tOf m) (nOf m) ≤ lenOf m
  tbl : nOf m ≠ 0 → TblOk m

/-- What the function writes: the header, the old and the new table, the registry, the stack below the return
address. -/
def Wr (m : MachineData) (Q : BitVec 64) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 32 q ∨ InRange (ptrW m) (24 * nOf m) q ∨ InRange Q (24 * nnOf m) q ∨ InRange base size q ∨
    InRange (WR 160 m) (stack + 192) q

/-- The new table's block, as the registry and data memory see it. -/
def Blk (m : MachineData) (d : DataMem) (Q : BitVec 64) : Prop :=
  (grOf m → Fresh m.dmem d Q (24 * nnOf m) ∧ live d Q = some (24 * nnOf m) ∧
      (nOf m ≠ 0 → live d (ptrW m) = none ∧ ∀ i < 24 * nOf m, d.get? (ptrW m + BitVec.ofNat 64 i) = none) ∧
      ∀ q, q ≠ Q → (nOf m = 0 ∨ q ≠ ptrW m) → live d q = live m.dmem q) ∧
    (¬grOf m → Q = ptrW m ∧ ∀ q, live d q = live m.dmem q)

def qOut (m m' : MachineData) : BitVec 64 := word m'.dmem (selfOf m + BitVec.ofNat 64 8)

/-- The postcondition: the header `cap = n` the size after the rehash, `ptr` the table (`qOut`), `len` the model's;
the table the model's, its tags 0 or 1; EAX the value; the block (`Blk`); every byte outside `Wr` as it was; the
callee-saved registers and DF kept, every byte outside the old table that was data memory still is. -/
def Post (m m' : MachineData) : Prop :=
  word m'.dmem (selfOf m) = BitVec.ofNat 64 (nnOf m) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (nnOf m) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 24) = BitVec.ofNat 64 (lenOut (tOf m) (nOf m) (lenOf m) (keyOf m)) ∧
    reg m' .rax = valOut (tOf m) (nOf m) (lenOf m) (keyOf m) (valOf m) ∧
    TagsOk m'.dmem (qOut m m') (nnOf m) ∧
    (∀ j < nnOf m, view m'.dmem (qOut m m') j = tblOut (tOf m) (nOf m) (lenOf m) (keyOf m) (valOf m) j) ∧
    Mapped m'.dmem (qOut m m') (24 * nnOf m) ∧ NoWrap (qOut m m') (24 * nnOf m) ∧ Blk m m'.dmem (qOut m m') ∧
    SameOutside m.dmem m'.dmem (Wr m (qOut m m')) ∧ SavedOut m m' (InRange (ptrW m) (24 * nOf m))

/-- The places as numbers. -/
structure Geo (m : MachineData) : Prop where
  g : (G m).toNat = (rspOf m).toNat - 168
  w : (WR 160 m).toNat = (rspOf m).toNat - (stack + 192)
  r : (R 160 m).toNat = (rspOf m).toNat - 160
  lo : stack + 192 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64
  al : (rspOf m).toNat % 16 = 8

theorem Pre.geo {m : MachineData} (hpre : Pre m) : Geo m := by
  obtain ⟨hW, hR⟩ := hpre.stk.nat
  have hs := hpre.stk.sp
  have w0 := hpre.stk.wNw
  unfold NoWrap at w0
  exact ⟨toNat_below (by omega), hW, hR, by omega, by omega, hpre.al⟩

/-- A part of the stack: mapped (through `Kept`), not wrapping. -/
theorem stk {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {b : BitVec 64} {n : Nat}
    (h1 : (WR 160 m).toNat ≤ b.toNat) (h2 : b.toNat + n ≤ (WR 160 m).toNat + (stack + 200)) :
    Mapped d b n ∧ NoWrap b n :=
  part_ok hpre.stk.wMap hpre.stk.wNw hk h1 h2

/-- A byte of the stack below the return address lies in `Wr`. -/
theorem wr_stk {m : MachineData} (hpre : Pre m) (Q : BitVec 64) {q : BitVec 64}
    (h1 : (WR 160 m).toNat ≤ q.toNat) (h2 : q.toNat < (WR 160 m).toNat + (stack + 192)) : Wr m Q q :=
  .inr (.inr (.inr (.inr ((inRange_iff (hpre.stk.wNw.mono (by omega))).mpr ⟨h1, h2⟩))))

end

/-! ## Sizes -/

theorem newSize_pow {n : Nat} (h : n = 0 ∨ n = 2 ^ n.log2) : ∃ e, newSize n = 2 ^ e := by
  unfold newSize
  rcases h with rfl | h
  · exact ⟨4, rfl⟩
  · rcases Nat.lt_or_ge (2 * n) 16 with h16 | h16
    · exact ⟨4, by rw [Nat.max_eq_right (by omega)]⟩
    · refine ⟨n.log2 + 1, ?_⟩
      rw [Nat.max_eq_left h16, Nat.pow_succ, ← h, Nat.mul_comm]

theorem pow_log2 {n e : Nat} (h : n = 2 ^ e) : n = 2 ^ n.log2 := by
  rw [h, Nat.log2_two_pow]

/-- The size after the rehash, if any: at least 2, a power of two, its bytes below `2^63`. -/
theorem nn_ok {n len : Nat} (hp : n ≠ 0 → n = 2 ^ n.log2) (hb : n ≤ magic) :
    2 ≤ n1 n len ∧ n1 n len = 2 ^ (n1 n len).log2 ∧ 24 * n1 n len < 2 ^ 63 ∧ n ≤ n1 n len := by
  unfold n1 magic at *
  by_cases hg : grows n len
  · simp only [hg, ↓reduceIte]
    obtain ⟨e, he⟩ := newSize_pow (n := n) (if h0 : n = 0 then .inl h0 else .inr (hp h0))
    refine ⟨?_, pow_log2 he, ?_, ?_⟩ <;> unfold newSize <;> omega
  · simp only [hg, ↓reduceIte]
    unfold grows at hg
    exact ⟨by omega, hp (by omega), by omega, Nat.le_refl _⟩

theorem nnOf_ok [AllocModel] {m : MachineData} (hpre : Pre m) :
    2 ≤ nnOf m ∧ nnOf m = 2 ^ (nnOf m).log2 ∧ 24 * nnOf m < 2 ^ 63 ∧ nOf m ≤ nnOf m :=
  nn_ok hpre.pow hpre.big

/-! ## Memory -/

/-- **A narrow word of a region after a walk**: the symbolic value the walk leaves there. -/
theorem match_wordN [Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (hwf : env.WF)
    {r o w sz sz' : Nat} {b : BitVec 64} (hr : S.regions[r]? = some sz) (hb : env.regions[r]? = some (b, sz'))
    (hle : o + w ≤ sz) (hw : w ≤ 8) : wordN m.dmem (b + BitVec.ofNat 64 o) w = (loadSym S.mem r o w).eval env := by
  have h := hm.read hwf hr hle hw
  rw [Env.base_eq hb] at h
  unfold wordN
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A word's low four bytes. -/
theorem wordN4_word {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    wordN d a 4 = X86.Sym.bytesOf (word d a) 0 4 := by
  have hb : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some ((d.get? (a + BitVec.ofNat 64 i)).getD 0) := by
    intro i hi
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
    rw [hy]
    rfl
  unfold wordN X86.Sym.bytesOf
  rw [loadInt_of_get? _ _ 4 _ hb, Option.getD_some, word_eq hm, ofBytes_natCast, BitVec.ofInt_natCast]
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, Nat.ofBytes, List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  have b0 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 0)).getD 0)
  have b1 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 1)).getD 0)
  have b2 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 2)).getD 0)
  have b3 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 3)).getD 0)
  have b4 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 4)).getD 0)
  have b5 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 5)).getD 0)
  have b6 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 6)).getD 0)
  have b7 := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 7)).getD 0)
  simp only [Nat.reducePow] at b0 b1 b2 b3 b4 b5 b6 b7
  congr 1
  omega

/-- A tag word 0 or 1: its low byte the same. -/
theorem wordN1_tag {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 1 = BitVec.ofNat 64 v := by
  have hb : ∀ i < 1, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 256 ^ i)) :=
    fun i hi => by
      have e := byteOf_word hm h (i := i) (by omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
      rw [hy] at e ⊢
      rw [← e]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 1 _ hb, Option.getD_some]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

theorem trunc_trunc (x : BitVec 64) :
    UnOp.apply .trunc .W32 (UnOp.apply .trunc .W32 x) = UnOp.apply .trunc .W32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, ext, low, Width.bits, BitVec.toNat_setWidth]
  omega

/-- The view reads only the slot's bytes. -/
theorem view_congr {d d' : DataMem} {P : BitVec 64} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {j : Nat}
    (hX : ∀ b < 24, ¬X (P + BitVec.ofNat 64 (24 * j + b))) : view d' P j = view d P j := by
  have h0 : tagAt d' P j = tagAt d P j := hf.word fun b hb => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hX b (by omega)
  have h8 : word d' (P + BitVec.ofNat 64 (24 * j + 8)) = word d (P + BitVec.ofNat 64 (24 * j + 8)) :=
    hf.word fun b hb => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 8 + b = 24 * j + (8 + b) by omega]
      exact hX _ (by omega)
  have h16 : wordN d' (P + BitVec.ofNat 64 (24 * j + 16)) 4 = wordN d (P + BitVec.ofNat 64 (24 * j + 16)) 4 :=
    hf.wordN fun b hb => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 * j + 16 + b = 24 * j + (16 + b) by omega]
      exact hX _ (by omega)
  unfold view
  rw [h0, h8, h16]

theorem tag_congr {d d' : DataMem} {P : BitVec 64} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {j : Nat}
    (hX : ∀ b < 24, ¬X (P + BitVec.ofNat 64 (24 * j + b))) : tagAt d' P j = tagAt d P j :=
  hf.word fun b hb => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hX b (by omega)

end

end X86.Pilot.GetOrInsert

module

public import ProverX64V3Clmul.KeccakGkr.Blocks
public import ProverX64V3Clmul.KeccakGkr.DropSkipBlock

/-!
# The reduction's slots, `Slot<(Box<SkipBlock>, Vec<[u64; 7]>)>`, and what their drops free

`prover::Layer::skip_sums` reduces with `parallel::map_reduce_with_state`, whose slots hold a
worker's state, a `Box<SkipBlock>`, and its accumulator, a `Vec<[u64; 7]>`: 128 bytes each, the box
at byte 0, the vector's capacity at byte 8 (`-1`, a capacity no vector has, marks an empty slot)
and its buffer at byte 16. The drops of a vector of slots (`DropVec`) and of an iterator over them
(`DropMap`) free, for each full slot in turn, the box's three vectors' buffers with a nonzero
capacity, the box, and the accumulator's buffer if its capacity is not zero (`SlotV.blocks`), then
the slots' own buffer.

- `SlotV`, `SlotV.blocks`, `upTo`: the slots and the blocks freed for the first `i`.
- `SlotOk`: slot `i`'s words in memory, and, if it is full, its box's vectors and the blocks it
  frees live.
- `SlotsPre`: what both drops need of the slots: each `SlotOk`, the blocks they free distinct, the
  slots' buffer live and holding them, and every live block apart from the drop's stack.
-/

namespace ProverX64V3Clmul.KeccakGkr.DropSlots

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr.DropSkipBlock

@[expose] public section

/-- The capacity of an empty slot. -/
abbrev noneCap : BitVec 64 := BitVec.ofNat 64 18446744073709551615

/-- A vector's buffer as a list: empty if its capacity is zero. -/
def vbl (v : VecBuf) : List (BitVec 64 × Nat) := if v.cap = 0 then [] else [(v.buf, v.n)]

/-- A slot: its box (`nBox` bytes, the `SkipBlock`'s vectors `v1`, `v2`, `v3`) and its
accumulator's capacity and buffer (`n` bytes). -/
structure SlotV where
  box : BitVec 64
  cap : BitVec 64
  buf : BitVec 64
  n : Nat
  nBox : Nat
  v1 : VecBuf
  v2 : VecBuf
  v3 : VecBuf

/-- The accumulator's buffer as a list. -/
def SlotV.bufl (s : SlotV) : List (BitVec 64 × Nat) := if s.cap = 0 then [] else [(s.buf, s.n)]

/-- The blocks a slot's drop frees, in order: none for an empty slot. -/
def SlotV.blocks (s : SlotV) : List (BitVec 64 × Nat) :=
  if s.cap = noneCap then [] else vbl s.v1 ++ vbl s.v2 ++ vbl s.v3 ++ [(s.box, s.nBox)] ++ s.bufl

/-- The blocks the first `i` slots' drops free. -/
def upTo (slots : Nat → SlotV) (i : Nat) : List (BitVec 64 × Nat) :=
  (List.range i).flatMap fun j ↦ (slots j).blocks

/-- A vector's words in the `SkipBlock` whose vectors start at `h`, at byte `o` of them. -/
def VecWords (d : DataMem) (h : BitVec 64) (v : VecBuf) (o : Nat) : Prop :=
  KeccakF.WordAt d (h + BitVec.ofNat 64 o) v.cap ∧ KeccakF.WordAt d (h + BitVec.ofNat 64 (o + 8)) v.buf

/-- **Slot `i` at `p + 128 i`**: its box, capacity and buffer words; if it is full, its box a live
block of at least `30088` bytes holding the three vectors' words at byte `30016`, and each block it
frees live. -/
def SlotOk (σ : RtState) (d : DataMem) (p : BitVec 64) (i : Nat) (s : SlotV) : Prop :=
  let b := p + BitVec.ofNat 64 (128 * i)
  KeccakF.WordAt d (b + BitVec.ofNat 64 0) s.box ∧ KeccakF.WordAt d (b + BitVec.ofNat 64 8) s.cap ∧
    KeccakF.WordAt d (b + BitVec.ofNat 64 16) s.buf ∧
    (s.cap ≠ noneCap → (s.box, s.nBox) ∈ σ.live ∧ 30088 ≤ s.nBox ∧
      VecWords d (s.box + 30016#64) s.v1 0 ∧ VecWords d (s.box + 30016#64) s.v2 24 ∧
      VecWords d (s.box + 30016#64) s.v3 48 ∧ ∀ b ∈ s.blocks, b ∈ σ.live)

/-- **The slots**, `len` of them at `p` in the live block `(buf, nOut)`, for a drop whose stack is
the `T` bytes below RSP and the return address: each `SlotOk`; the blocks their drops free distinct
and other than the slots' buffer; every live block apart from the stack. -/
structure SlotsPre (σ : RtState) (m : MachineData) (T : Nat) (buf p : BitVec 64) (len nOut : Nat)
    (slots : Nat → SlotV) : Prop where
  ok : ∀ i < len, SlotOk σ m.dmem p i (slots i)
  nodup : (upTo slots len).Nodup
  out : 0 < len → (buf, nOut) ∈ σ.live ∧ buf.toNat ≤ p.toNat ∧ p.toNat + 128 * len ≤ buf.toNat + nOut ∧
    (buf, nOut) ∉ upTo slots len
  stack : ∀ b ∈ σ.live, Apart b.1 b.2 (rspOf m - BitVec.ofNat 64 T) (T + 8)

end

public section

theorem upTo_succ (slots : Nat → SlotV) (i : Nat) :
    upTo slots (i + 1) = upTo slots i ++ (slots i).blocks := by
  simp [upTo, List.range_succ, List.flatMap_append]

theorem upTo_prefix (slots : Nat → SlotV) {i j : Nat} (h : i ≤ j) : upTo slots i <+: upTo slots j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [upTo_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem mem_upTo {slots : Nat → SlotV} {len : Nat} {b : BitVec 64 × Nat} (h : b ∈ upTo slots len) :
    ∃ i < len, b ∈ (slots i).blocks := by
  simp only [upTo, List.mem_flatMap, List.mem_range] at h
  exact h

theorem SlotV.blocks_none {s : SlotV} (h : s.cap = noneCap) : s.blocks = [] := by
  simp [SlotV.blocks, h]

theorem SlotV.blocks_some {s : SlotV} (h : s.cap ≠ noneCap) :
    s.blocks = vbl s.v1 ++ vbl s.v2 ++ vbl s.v3 ++ [(s.box, s.nBox)] ++ s.bufl := by
  simp [SlotV.blocks, h]

theorem vbl_zero {v : VecBuf} (h : v.cap = 0) : vbl v = [] := by simp [vbl, h]

theorem vbl_ne {v : VecBuf} (h : v.cap ≠ 0) : vbl v = [(v.buf, v.n)] := by
  unfold vbl
  split
  · exact absurd ‹_› h
  · rfl

theorem bufl_zero {s : SlotV} (h : s.cap = 0) : s.bufl = [] := by simp [SlotV.bufl, h]

theorem bufl_ne {s : SlotV} (h : s.cap ≠ 0) : s.bufl = [(s.buf, s.n)] := by
  unfold SlotV.bufl
  split
  · exact absurd ‹_› h
  · rfl

/-- The blocks the drops free are live. -/
theorem SlotsPre.live {σ : RtState} {m : MachineData} {T : Nat} {buf p : BitVec 64} {len nOut : Nat}
    {slots : Nat → SlotV} (P : SlotsPre σ m T buf p len nOut slots) {b : BitVec 64 × Nat}
    (hb : b ∈ upTo slots len) : b ∈ σ.live := by
  obtain ⟨i, hi, hb⟩ := mem_upTo hb
  have hc : (slots i).cap ≠ noneCap := fun h ↦ by rw [SlotV.blocks_none h] at hb; cases hb
  exact ((P.ok i hi).2.2.2 hc).2.2.2.2.2 b hb

/-- A block freed after the blocks `d`, `d ++ b :: r` a prefix of distinct blocks, is not among `d`. -/
theorem not_mem_of_prefix {d r l : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (hp : d ++ b :: r <+: l) (hn : l.Nodup) : b ∉ d := by
  obtain ⟨t, ht⟩ := hp
  have hn' : (d ++ b :: (r ++ t)).Nodup := by rw [← ht] at hn; simpa using hn
  rw [List.nodup_append] at hn'
  exact fun h ↦ hn'.2.2 b h b List.mem_cons_self rfl

end

end ProverX64V3Clmul.KeccakGkr.DropSlots

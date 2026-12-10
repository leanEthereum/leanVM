/-
  LeanVM.Guest.B1.Sig.SpRows

  leanSPHINCS's one-block hashes as one row's output: the tweakable hash, a chain, a tree node, a
  FORS node and the encoding's digits.
-/

module

public import LeanVM.Guest.B1.Sig.WotsChain
public import LeanVM.Guest.B1.Sig.KBlock
public import Statement.LeanSphincs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# leanSPHINCS's hashes as rows

Every leanSPHINCS hash the check makes in one row is `Th(P, ADRS, x)` of a short `x`: Keccak-256 of
`P ‖ ADRS ‖ x`, one block, whose first 18 bytes are the output value of the padded block's
permutation (`sp_th_kstep`). So a chain is `kWalk` over its steps' prefixes (`sp_chain_kWalk`), a
tree node and a FORS node are one `kstep` (`sp_treeNode_kstep`, `sp_forsNode_kstep`), and the
encoding's digits are the nibbles of the encoding row's output value (`sp_digits_nibbles`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak LeanVM.Guest Sphincs

@[expose] public section

/-- **The command `c`'s prefix is `pre`**: `c` is a `KECCAK` whose cells and immediate give the
40-byte prefix `pre` (`RowPrefix`). -/
def CmdPre {X : Type} (ρ : X → E) (c : LeanVM.Guest.Ref.Cmd X) (pre : List UInt8) : Prop :=
  match c with
  | .keccak ins _ imm f => RowPrefix f (Core.cells13 (ins.map (LeanVM.Guest.Ref.Tm.eval ρ))) (K.ofBits imm) pre
  | _ => False

/-- **A slot's bytes**: its first cell's sixteen and its second's first two are its value. -/
theorem slotOf_bytes {a b : E} {u : List UInt8} (h : SlotOf a b u) : a.toBytes ++ b.toBytes.take 2 = u := by
  have hl := h.length
  apply List.ext_getElem (by simp [E.toBytes, K.toBytes, length_wordBytes, hl])
  intro k h1 h2
  rw [hl] at h2
  simp only [E.toBytes, K.toBytes, wordBytes_eq_map, h.lo, h.hi, h.last, List.map_cons, List.range_succ,
    List.range_zero, List.map_nil, List.nil_append, List.cons_append, List.take_succ_cons, List.take_zero]
  interval_cases k <;> simp [byteOf_valueWindow, List.getD_eq_getElem?_getD, hl]

/-- **A row writing a truncated slot**: its two output cells hold its output's value. -/
theorem writes_slot {f : KeccakFlags} (hst : f.st = false) (hsw : f.sw = none) (hw0 : f.w0 = true)
    (hw1 : f.w1 = true) (htr : f.trunc = true) {o : KeccakState} {a b : E}
    (h : Core.KeccakWrites f o [a, b]) : SlotOf a b (outputValue o) := by
  unfold Core.KeccakWrites at h
  rw [ite_eq_right (by simp [hst]), hsw] at h
  obtain ⟨e0, e1⟩ := h
  have a0 := e0 hw0
  have a1 := e1 hw1
  rw [htr] at a1
  simp only [List.getD_cons_zero, List.getD_cons_succ] at a0 a1
  rw [a0, a1]
  exact slotOf_output _

/-- **A row writing a stream's window**: the window holds its output's value. -/
theorem writes_sw {f : KeccakFlags} (hst : f.st = false) {c : Fin 8} (hsw : f.sw = some c)
    {o : KeccakState} {a b : E} (h : Core.KeccakWrites f o [a, b]) : streamWindow c a b = outputValue o := by
  unfold Core.KeccakWrites at h
  rw [ite_eq_right (by simp [hst]), hsw] at h
  simpa using h

@[simp] theorem length_bigEndian (w x : ℕ) : (bigEndian w x).length = w := by simp [bigEndian]

@[simp] theorem length_address (layer tree type keyPair w2 w3 : ℕ) :
    (address layer tree type keyPair w2 w3).length = 22 := by
  simp [address]

/-- **Keccak-256 of a message shorter than a block**, in `Id`: the digest of one permutation of
its padded block. -/
theorem sp_keccak_one (data : Bytes) (h : data.length < 136) :
    Id.run (Sphincs.keccak (m := Id) keccakF1600 data) =
      digestBytes (digestOf (keccakF1600 (xorRate zeroState (padBlock data)))) := by
  rw [← keccak256_one data h]
  rfl

/-- **`Th(P, ADRS, x)` is one step**: the output value of `P ‖ ADRS ‖ x`'s padded block. -/
theorem sp_th_kstep {P adr x : Bytes} (h : (P ++ adr ++ x).length < 136) :
    Id.run (tweakableHash (m := Id) keccakF1600 P adr x) = kstep (P ++ adr) x := by
  show (Id.run (Sphincs.keccak (m := Id) keccakF1600 (P ++ adr ++ x))).take valueBytes = _
  rw [sp_keccak_one _ h, kstep, outputValue_eq_take]
  rfl

/-- **A chain is its steps' walk**, from a value of 18 bytes, over `P ‖ ADRS(chain i, step j)`. -/
theorem sp_chain_kWalk {P : Bytes} (hP : P.length = 18) (layer tree leaf i : ℕ) :
    ∀ (n start : ℕ) (x : Bytes), x.length = 18 →
      Id.run (chain (m := Id) keccakF1600 P layer tree leaf i x start (start + n)) =
        kWalk (fun j => P ++ address layer tree AddressType.chain leaf i j) start n x
  | 0, start, x, _ => by simp [chain, kWalk]
  | n + 1, start, x, hx => by
    have e := sp_chain_kWalk hP layer tree leaf i n (start + 1)
      (kstep (P ++ address layer tree AddressType.chain leaf i start) x) (length_outputValue _)
    rw [show start + 1 + n = start + (n + 1) by omega] at e
    rw [kWalk, ← e]
    simp only [chain, show start + (n + 1) - start = n + 1 by omega,
      show start + (n + 1) - (start + 1) = n by omega, List.range'_succ, List.foldlM_cons]
    rw [← sp_th_kstep (by simp [hP, hx])]
    rfl

theorem zipIdx_map_range {α : Type} (n : ℕ) (g : ℕ → α) :
    ((List.range n).map g).zipIdx = (List.range n).map fun i => (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

/-- A tree node, over two children's 36 bytes. -/
theorem sp_treeNode_kstep {P : Bytes} (hP : P.length = 18) (layer tree z i : ℕ) {x : Bytes}
    (hx : x.length = 36) :
    Id.run (treeNode (m := Id) keccakF1600 P layer tree z i x) =
      kstep (P ++ address layer tree AddressType.tree 0 z i) x :=
  sp_th_kstep (by simp [hP, hx])

/-- A FORS node or leaf, over at most 36 bytes. -/
theorem sp_forsNode_kstep {P : Bytes} (hP : P.length = 18) (tree leaf c z i : ℕ) {x : Bytes}
    (hx : x.length ≤ 36) :
    Id.run (forsNode (m := Id) keccakF1600 P tree leaf c z i x) =
      kstep (P ++ address 0 tree AddressType.forsTree leaf z (c * 2 ^ (forsTreeHeight - z) + i)) x :=
  sp_th_kstep (by simp [hP]; omega)

/-! ## The digits -/

theorem foldl_toNat (b : Bytes) : ∀ init : ℕ,
    b.foldl (fun v byte => 256 * v + byte.toNat) init = init * 256 ^ b.length + toNat b := by
  induction b with
  | nil => intro; simp [toNat]
  | cons c b ih =>
    intro init
    simp only [List.foldl_cons, toNat]
    rw [ih, ih (256 * 0 + c.toNat), List.length_cons, pow_succ]
    ring

theorem toNat_append (a b : Bytes) : toNat (a ++ b) = toNat a * 256 ^ b.length + toNat b := by
  simp only [toNat, List.foldl_append]
  exact foldl_toNat b _

theorem toNat_lt (a : Bytes) : toNat a < 256 ^ a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [toNat]
  | append_singleton a c ih =>
    have hc : toNat [c] = c.toNat := by simp [toNat]
    rw [toNat_append, hc]
    simp only [List.length_append, List.length_singleton, pow_one]
    rw [pow_succ]
    have := c.toNat_lt
    nlinarith

/-- Byte `k` of a big-endian number. -/
theorem toNat_div_mod (d : Bytes) {k : ℕ} (hk : k < d.length) :
    toNat d / 256 ^ (d.length - 1 - k) % 256 = (d[k]).toNat := by
  have e : d = (d.take k ++ [d[k]]) ++ d.drop (k + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have hl : (d.drop (k + 1)).length = d.length - 1 - k := by simp; omega
  have h1 := toNat_lt (d.drop (k + 1))
  rw [hl] at h1
  have h2 : toNat d = (toNat (d.take k) * 256 + d[k].toNat) * 256 ^ (d.length - 1 - k) +
      toNat (d.drop (k + 1)) := by
    conv_lhs => rw [e]
    rw [toNat_append, toNat_append, hl]
    simp [toNat]
  rw [h2]
  have hA : 0 < 256 ^ (d.length - 1 - k) := by positivity
  generalize 256 ^ (d.length - 1 - k) = A at h1 hA ⊢
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt h1, Nat.zero_add]
  have := d[k].toNat_lt
  omega

/-- Nibble `i` of a byte string: byte `i / 2`'s high nibble at `i` even, else its low. -/
def nibble (o : Bytes) (i : ℕ) : ℕ :=
  if i % 2 = 0 then (o.getD (i / 2) 0).toNat / 16 else (o.getD (i / 2) 0).toNat % 16

/-- **The digits are the nibbles of the encoding row's output value**. -/
theorem sp_digits_nibbles {P : Bytes} (layer tree leaf : ℕ) {M counter : Bytes}
    (h : (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter).length < 136) :
    Id.run (digits (m := Id) keccakF1600 P layer tree leaf M counter) =
      (List.range chainCount).map (nibble (outputValue (keccakF1600 (xorRate zeroState
        (padBlock (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter)))))) := by
  show (List.range chainCount).map (fun i => toNat (Id.run (Sphincs.keccak (m := Id) keccakF1600
    (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter))) / 2 ^ (256 - 4 * (i + 1)) % 16) = _
  rw [sp_keccak_one _ h]
  generalize keccakF1600 (xorRate zeroState _) = o
  refine List.map_congr_left fun i hi => ?_
  have hi : i < 36 := List.mem_range.mp hi
  have hd := length_digestBytes (digestOf o)
  have hk : i / 2 < (digestBytes (digestOf o)).length := by omega
  have hb := toNat_div_mod (digestBytes (digestOf o)) hk
  rw [hd] at hb
  have hv : (outputValue o).getD (i / 2) 0 = (digestBytes (digestOf o))[i / 2] := by
    rw [outputValue_eq_take, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
      List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [nibble, hv, ← hb]
  generalize toNat (digestBytes (digestOf o)) = h
  have hA : (2 : ℕ) ^ (8 * (32 - 1 - i / 2)) = 256 ^ (32 - 1 - i / 2) := by rw [pow_mul]; norm_num
  split
  · rw [show 256 - 4 * (i + 1) = 8 * (32 - 1 - i / 2) + 4 by omega, pow_add, hA, ← Nat.div_div_eq_div_mul]
    generalize h / 256 ^ (32 - 1 - i / 2) = x
    norm_num
    omega
  · rw [show 256 - 4 * (i + 1) = 8 * (32 - 1 - i / 2) by omega, hA]
    generalize h / 256 ^ (32 - 1 - i / 2) = x
    omega

end
end LeanVM.Guest.B1.Sig

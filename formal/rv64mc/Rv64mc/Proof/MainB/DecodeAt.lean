/-
  Rv64mc.Proof.MainB.DecodeAt

  `main`'s decoder invariant (`MainDecode.Tracks`) at the machine's reader, for `main`'s no-abort proof. `DecodeAt
  words s pos ptr len`: `main` is in the decoder's state `s`, its reader (`Input`, a slice) at word `pos` of the
  input, pointer `ptr = inputBase + 8 pos` and words left `len`, and `Tracks words s (words.drop pos)`. It holds at
  the entry from `MainPre` (`DecodeAt.start`); a read of `k` words that the decoder's `step` makes moves the reader
  by `8 k` bytes and `k` words (`DecodeAt.advance`, one word `DecodeAt.advance1`); the word at the reader is the
  input's (`DecodeAt.getMem`); the reader is empty exactly when the words left are none (`DecodeAt.len_eq_zero`); an
  abort of the decoder is on an input that does not decode (`DecodeAt.abort`); and a count the decoder bounds by the
  words left (`MainDecode.Tracks.*_le`) is below `2^16` on an input of fewer words (`count_lt`).

  ## Main definitions

  * `DecodeAt`

  ## Main results

  * `DecodeAt.start`, `DecodeAt.len_toNat`, `DecodeAt.ptr_toNat`, `DecodeAt.len_eq_zero`, `DecodeAt.getMem`,
    `DecodeAt.advance`, `DecodeAt.advance1`, `DecodeAt.abort`, `count_lt`; the reads `DecodeAt.read_count`,
    `read_code`, `read_leaf`, `read_streamCount`, `read_phaseCount`, `read_paths`, `read_sibCount`
-/

import Rv64mc.Model.Extra.MainDecode
import Rv64mc.Final.MainSpec

namespace Rv64mc.Proof.MainB

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Rv64mc.MainDecode

/-- **The decoder's invariant at `main`'s reader**: the decoder in state `s` at word `pos` of the input (at most
    `inputCapacity` words), the reader's pointer `ptr` at that word and its words left `len`. -/
def DecodeAt (words : List Word) (s : St) (pos : Nat) (ptr len : Word) : Prop :=
  ptr = inputBase + BitVec.ofNat 64 (8 * pos) ∧ len = BitVec.ofNat 64 (words.length - pos) ∧ pos ≤ words.length ∧
    words.length ≤ inputCapacity ∧ Tracks words s (words.drop pos)

section

variable {words : List Word} {s : St} {pos : Nat} {ptr len : Word}

/-- **At `main`'s entry** the reader is the whole input: from `inputBase`, `a0` words. -/
theorem DecodeAt.start {env : Env} {regs : Reg → Word} {m : MachineState} (h : MainPre env words regs m) :
    DecodeAt words .count 0 inputBase (regs .x10) :=
  ⟨by simp, by rw [h.1]; rfl, Nat.zero_le _, h.2.1, Tracks.start words⟩

theorem DecodeAt.len_toNat (h : DecodeAt words s pos ptr len) : len.toNat = words.length - pos := by
  have := h.2.2.2.1; unfold inputCapacity at this
  rw [h.2.1, BitVec.toNat_ofNat]; omega

theorem DecodeAt.ptr_toNat (h : DecodeAt words s pos ptr len) : ptr.toNat = 0x10000000 + 8 * pos := by
  have := h.2.2.1; have := h.2.2.2.1; unfold inputCapacity at this
  rw [h.1, BitVec.toNat_add, BitVec.toNat_ofNat, show inputBase.toNat = 0x10000000 from rfl]
  omega

/-- The reader is empty exactly when no word is left. -/
theorem DecodeAt.len_eq_zero (h : DecodeAt words s pos ptr len) : len = 0#64 ↔ words.drop pos = [] := by
  rw [List.drop_eq_nil_iff, ← BitVec.toNat_inj, h.len_toNat]
  have := h.2.2.1; simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega

/-- **The word `k` past the reader** is the input's word `pos + k`, the input as `MainPre` places it. -/
theorem DecodeAt.getMem {m : MachineState} {k : Nat} (h : DecodeAt words s pos ptr len)
    (hm : ∀ i (h : i < words.length), m.getMem (inputBase + BitVec.ofNat 64 (8 * i)) = words[i])
    (hk : pos + k < words.length) : m.getMem (ptr + BitVec.ofNat 64 (8 * k)) = words[pos + k] := by
  rw [← hm _ hk, h.1, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- **A read of `k` words**: a step of the decoder to `words.drop (pos + k)` moves the reader `8 k` bytes on. -/
theorem DecodeAt.advance {s' : St} {k : Nat} (h : DecodeAt words s pos ptr len) (hk : pos + k ≤ words.length)
    (e : MainDecode.step s (words.drop pos) = .next s' (words.drop (pos + k))) :
    DecodeAt words s' (pos + k) (ptr + BitVec.ofNat 64 (8 * k)) (len - BitVec.ofNat 64 k) := by
  refine ⟨?_, ?_, hk, h.2.2.2.1, h.2.2.2.2.next e⟩
  · rw [h.1, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
  · have : words.length - pos = words.length - (pos + k) + k := by omega
    rw [h.2.1, this, BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- **A read of one word**: the decoder's step on the word at the reader. -/
theorem DecodeAt.advance1 {s' : St} (h : DecodeAt words s pos ptr len) (hp : pos < words.length)
    (e : MainDecode.step s (words[pos] :: words.drop (pos + 1)) = .next s' (words.drop (pos + 1))) :
    DecodeAt words s' (pos + 1) (ptr + 8#64) (len - 1#64) :=
  h.advance hp (by rw [List.drop_eq_getElem_cons hp]; exact e)

/-- The bytecode's count read. -/
theorem DecodeAt.read_count (h : DecodeAt words .count pos ptr len) (hp : pos < words.length) :
    DecodeAt words (.code words[pos].toNat) (pos + 1) (ptr + 8#64) (len - 1#64) :=
  h.advance1 hp rfl

/-- The bytecode's `n` words read, when they are there (`input.words(n)` aborts otherwise). -/
theorem DecodeAt.read_code {n : Nat} (h : DecodeAt words (.code n) pos ptr len) (hn : pos + n ≤ words.length) :
    DecodeAt words (.pub (((words.drop pos).take n).map BF64.ofBitVec)) (pos + n)
      (ptr + BitVec.ofNat 64 (8 * n)) (len - BitVec.ofNat 64 n) :=
  h.advance hn (by
    simp only [MainDecode.step, List.length_drop, List.drop_drop, show n ≤ words.length - pos by omega, ↓reduceIte])

/-- A leaf's `l` words read, when they are there. -/
theorem DecodeAt.read_leaf {q : Loop} {idx l : Nat} (h : DecodeAt words (.leaf q idx l) pos ptr len)
    (hn : pos + l ≤ words.length) :
    DecodeAt words (.sibCount q idx (((words.drop pos).take l).map BF64.ofBitVec)) (pos + l)
      (ptr + BitVec.ofNat 64 (8 * l)) (len - BitVec.ofNat 64 l) :=
  h.advance hn (by
    simp only [MainDecode.step, List.length_drop, List.drop_drop, show l ≤ words.length - pos by omega, ↓reduceIte])

/-- The stream's count read. -/
theorem DecodeAt.read_streamCount {bc : List K} {pi : Digest} (h : DecodeAt words (.streamCount bc pi) pos ptr len)
    (hp : pos < words.length) :
    DecodeAt words (.stream bc pi words[pos].toNat []) (pos + 1) (ptr + 8#64) (len - 1#64) :=
  h.advance1 hp rfl

/-- The phases' count read. -/
theorem DecodeAt.read_phaseCount {hd : Head} (h : DecodeAt words (.phaseCount hd) pos ptr len)
    (hp : pos < words.length) :
    DecodeAt words (.phase hd words[pos].toNat []) (pos + 1) (ptr + 8#64) (len - 1#64) :=
  h.advance1 hp rfl

/-- A phase's paths' count read. -/
theorem DecodeAt.read_paths {hd : Head} {n : Nat} {acc : List (List Opening)}
    (h : DecodeAt words (.phase hd (n + 1) acc) pos ptr len) (hp : pos < words.length) :
    DecodeAt words (.path ⟨hd, n, acc, words[pos].toNat, []⟩) (pos + 1) (ptr + 8#64) (len - 1#64) :=
  h.advance1 hp rfl

/-- A path's siblings' count read. -/
theorem DecodeAt.read_sibCount {q : Loop} {idx : Nat} {leaf : List K}
    (h : DecodeAt words (.sibCount q idx leaf) pos ptr len) (hp : pos < words.length) :
    DecodeAt words (.sib q idx leaf words[pos].toNat []) (pos + 1) (ptr + 8#64) (len - 1#64) :=
  h.advance1 hp rfl

/-- **An abort of the decoder is on an input that does not decode** (`MainStopB`'s second conjunct). -/
theorem DecodeAt.abort (h : DecodeAt words s pos ptr len) (e : MainDecode.step s (words.drop pos) = .abort) :
    decodeInput words = none :=
  h.2.2.2.2.abort e

/-- **A count bounded by the words left is below `2^16`** on an input of fewer than `maxInputWords` words. -/
theorem count_lt {n : Nat} (hw : words.length < maxInputWords)
    (hn : n ≤ (words.drop pos).length) : n < 2 ^ 16 := by
  unfold maxInputWords at hw; rw [List.length_drop] at hn; omega

end

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.start' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.start

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.len_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.len_toNat

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.ptr_toNat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.ptr_toNat

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.len_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.len_eq_zero

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.getMem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.getMem

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.advance

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.advance1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.advance1

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.abort

/-- info: 'Rv64mc.Proof.MainB.count_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.count_lt

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.read_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.read_count

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.read_code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.read_code

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.read_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.read_leaf

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.read_streamCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.read_streamCount

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.read_phaseCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.read_phaseCount

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.read_paths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.read_paths

/-- info: 'Rv64mc.Proof.MainB.DecodeAt.read_sibCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.DecodeAt.read_sibCount

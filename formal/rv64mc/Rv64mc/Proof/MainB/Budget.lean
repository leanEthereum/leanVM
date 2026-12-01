/-
  Rv64mc.Proof.MainB.Budget

  `main`'s heap accounting on an input that decodes. `main` reserves a buffer as soon as it has read a count, before
  it reads the items, so its use of the heap runs ahead of its reads; `owe s` is what the decoder in state `s` has
  reserved and not yet read (16 bytes a scalar, 24 a phase, 56 a path, 8 a leaf word, 32 a sibling), and `need s`
  the words it still has to read for them. The invariant a cut carries is `NEXT + 64 (words left) ≤ Tb + owe s`
  (`Bud`): every read of a word gives back 64 bytes, every reservation of `c` bytes and its rounding is paid by the
  count read just before it and raises `owe` by `c`. On a decodable input `owe s ≤ 24 · need s ≤ 24 · (words left)`
  (`Tracks.owe_le`), so `NEXT ≤ Tb` at every cut, and `Tb + wB` fits below the heap's end (`tb_wB`).

  `Tb` holds `Bytecode::new`'s `nbBudget` for any count below `2^16` (`nb_le`) and `64` bytes for each of fewer than
  `2^16` words left. `main`'s whole budget from `NEXT = heapStart` is `Tb - heapStart + wB`, below
  `heapEnd - heapStart` (`mainB_heap`), not below `2^30`.

  ## Main definitions

  * `owe`, `need`, `Tb`, `nbMax`

  ## Main results

  * `eats_cont_stream`, `owe_le_need`, `Tracks.need_le`, `Tracks.owe_le`, `nb_le`, `tb_wB`, `mainB_heap`
-/

import Rv64mc.Proof.MainB.DecodeAt
import Rv64mc.Proof.WalkB.Defs
import Rv64mc.Proof.Bytecode.BytecodeNewPartsB

namespace Rv64mc.Proof.MainB

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.MainDecode

/-- **What the decoder in state `s` has reserved and not yet read**, in bytes. -/
def owe : St → Nat
  | .stream _ _ n _ => 16 * n
  | .phase _ n _ => 24 * n
  | .path q => 24 * q.phases + 56 * q.paths
  | .leaf q _ l => 24 * q.phases + 56 * q.paths + 8 * l
  | .sibCount q _ _ => 24 * q.phases + 56 * q.paths
  | .sib q _ _ h _ => 24 * q.phases + 56 * q.paths + 32 * h
  | _ => 0

/-- **The words the decoder in state `s` has still to read** for what it reserved. -/
def need : St → Nat
  | .stream _ _ n _ => 2 * n
  | .phase _ n _ => n
  | .path q => q.phases + 3 * q.paths
  | .leaf q _ l => q.phases + 3 * q.paths + l + 1
  | .sibCount q _ _ => q.phases + 3 * q.paths + 1
  | .sib q _ _ h _ => q.phases + 3 * q.paths + 4 * h
  | _ => 0

theorem owe_le_need (s : St) : owe s ≤ 24 * need s := by
  cases s <;> simp only [owe, need] <;> omega

theorem eats_mono {α : Type} {c d : Nat} {x : Reader α} (h : Eats c x) (hd : d ≤ c) : Eats d x :=
  fun ws a ws' e => by have := h ws a ws' e; omega

theorem eats_readMany {α : Type} {c : Nat} {item : Reader α} (h : Eats c item) (n : Nat) :
    Eats (c * n) (readMany item n) :=
  fun ws xs ws' e => readMany_eats h n ws xs ws' e

theorem eats_phasesK (h : Head) (n : Nat) (acc : List (List Opening)) : Eats n (phasesK h n acc) := by
  unfold phasesK
  simpa using eats_bind (eats_readMany (eats_readList eats_readOpening) n) fun _ => eats_pure _

theorem eats_pathsK (q : Loop) : Eats (q.phases + 3 * q.paths) (pathsK q) := by
  unfold pathsK
  exact eats_mono (eats_bind (eats_readMany eats_readOpening q.paths) fun ys =>
    eats_phasesK q.head q.phases (q.acc ++ [q.pacc ++ ys])) (by omega)

theorem eats_pathsK_push (q : Loop) (idx : Nat) (leaf : List K) (path : List Digest) :
    Eats (q.phases + 3 * q.paths) (pathsK (q.push idx leaf path)) :=
  eats_pathsK _

/-- **`cont s` reads at least `need s` words** whenever it succeeds, in the states that reserve. -/
theorem eats_cont_stream (bc : List K) (pi : Digest) (n : Nat) (acc : List E) :
    Eats (need (.stream bc pi n acc)) (cont (.stream bc pi n acc)) := by
  simp only [cont, streamK, need]
  exact eats_mono (eats_bind (eats_readMany eats_readScalar n) fun _ =>
    eats_bind (eats_readList (eats_readList eats_readOpening)) fun _ => eats_pure _) (by omega)

theorem eats_cont_leaf (q : Loop) (idx l : Nat) : Eats (need (.leaf q idx l)) (cont (.leaf q idx l)) := by
  simp only [cont, need]
  exact eats_mono (eats_bind (eats_readMany eats_readK l) fun leaf =>
    eats_bind (eats_readList eats_readDigest) fun path => eats_pathsK_push q idx _ path) (by omega)

theorem eats_cont_sibCount (q : Loop) (idx : Nat) (leaf : List K) :
    Eats (need (.sibCount q idx leaf)) (cont (.sibCount q idx leaf)) := by
  simp only [cont, need]
  exact eats_mono (eats_bind (eats_readList eats_readDigest) fun path => eats_pathsK_push q idx leaf path)
    (by omega)

theorem eats_cont_sib (q : Loop) (idx : Nat) (leaf : List K) (h : Nat) (sacc : List Digest) :
    Eats (need (.sib q idx leaf h sacc)) (cont (.sib q idx leaf h sacc)) := by
  simp only [cont, sibsK, need]
  exact eats_mono (eats_bind (eats_readMany eats_readDigest h) fun zs => eats_pathsK_push q idx leaf _)
    (by omega)

theorem eats_le {α : Type} {c : Nat} {x : Reader α} {r : List Word} {a : α} (h : Eats c x)
    (e : x.run r = some (a, [])) : c ≤ r.length := by
  have := h r a [] e; simp at this; omega

/-- **On a decodable input, what is left to read is there.** -/
theorem Tracks.need_le {words : List Word} {s : St} {r : List Word} (h : Tracks words s r)
    (hd : decodeInput words ≠ none) : need s ≤ r.length := by
  cases e : decodeInput words with
  | none => exact absurd e hd
  | some v =>
    have e2 := finish_some (h ▸ e)
    cases s with
    | stream bc pi n acc => exact eats_le (eats_cont_stream bc pi n acc) e2
    | phase hh n acc => exact eats_le (eats_phasesK hh n acc) e2
    | path q => exact eats_le (eats_pathsK q) e2
    | leaf q idx l => exact eats_le (eats_cont_leaf q idx l) e2
    | sibCount q idx leaf => exact eats_le (eats_cont_sibCount q idx leaf) e2
    | sib q idx leaf n sacc => exact eats_le (eats_cont_sib q idx leaf n sacc) e2
    | _ => exact Nat.zero_le _

/-- **On a decodable input, what is reserved is paid for** by the words left. -/
theorem Tracks.owe_le {words : List Word} {s : St} {r : List Word} (h : Tracks words s r)
    (hd : decodeInput words ≠ none) : owe s ≤ 24 * r.length :=
  (owe_le_need s).trans (Nat.mul_le_mul_left _ (Tracks.need_le h hd))

/-! ## The constants -/

/-- `Bytecode::new`'s budget for any count below `2^16`. -/
def nbMax : Nat := 140000000

/-- **The bound on `NEXT + 64 (words left) - owe`** at every cut from `Bytecode::new`'s return on. -/
def Tb : Nat := 0x20000000 + nbMax + 64 * 2 ^ 16

theorem Tb_val : Tb = 681065216 := rfl

/-- `Bytecode::new`'s `nbBudget` at a count below `2^16`. -/
theorem nb_le {n : Nat} (h : n < 2 ^ 16) :
    32 * n + 58 + Bytecode.BytecodeNewB.nbTail n ≤ nbMax := by
  simp only [Bytecode.BytecodeNewB.nbTail, Bytecode.BytecodeNewB.nbK, Bytecode.BytecodeNewB.pot, nbMax]
  omega

/-- **`walk`'s budget fits above `Tb`.** -/
theorem tb_wB : Tb + WalkB.wB ≤ 0x78000000 := by
  rw [Tb_val, WalkB.k_vals.2.2.2.2.2.2.2.2.2.2.2]; norm_num

/-- **`main`'s whole budget**, from `NEXT = heapStart`, within the heap (`heapEnd - heapStart`). -/
theorem mainB_heap : (Tb - 0x20000000) + WalkB.wB ≤ 0x78000000 - 0x20000000 := by
  rw [Tb_val, WalkB.k_vals.2.2.2.2.2.2.2.2.2.2.2]; norm_num

end Rv64mc.Proof.MainB

/-- info: 'Rv64mc.Proof.MainB.Tracks.owe_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.Tracks.owe_le

/-- info: 'Rv64mc.Proof.MainB.nb_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.nb_le

/-- info: 'Rv64mc.Proof.MainB.tb_wB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.tb_wB

/-- info: 'Rv64mc.Proof.MainB.mainB_heap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.MainB.mainB_heap

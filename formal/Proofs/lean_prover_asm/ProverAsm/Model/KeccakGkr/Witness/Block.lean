module

public import ProverAsm.Model.KeccakGkr.Witness.Model

/-!
# One block's rounds and writes

`block` (`witness.rs:220`) interleaves its rounds' pure computation with stores into its slot and
commits. Here:

* `states inputs r`: the loop's `(state, u)` after `r` rounds, and `image inputs r`, what round `r`
  stores (the input state for `r = 0`);
* `block_eq`: `block` is the loop over the rounds `0 .. last` of `roundEff`, round `r`'s store and,
  at a segment's start, its commit;
* `block_mwrites`: `block` writes its slot's rounds and its commits' footprints, given what each
  commit writes.
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- The state of `block`'s loop, `(state, u)`, after `r` rounds. -/
def states (inputs : Array KeccakState) : Nat → Buf × Buf
  | 0 => (sliceIn inputs, fun _ ↦ 0)
  | r + 1 =>
    let u := linearB (states inputs r).1 (states inputs r).2
    (iota (r + 1) (chi u (states inputs r).1), u)

/-- What round `r` stores: the input state for `r = 0`, else the state χ is applied to. -/
def image (inputs : Array KeccakState) (r : Nat) : Buf :=
  if r = 0 then (states inputs 0).1 else (states inputs r).2

/-- Round `r`'s effect on memory: its store, then its commit if a segment starts there. -/
def roundEff (depth : Nat) (inputs : Array KeccakState) (slot : Option Slot)
    (commit : Nat → Nat → Buf → Mem → Mem) (r : Nat) (s : Mem) : Mem :=
  if r % depth = 0 ∧ r < 24 then lanesOut commit (r / depth) (states inputs r).1
    (store slot r (image inputs r) s)
  else store slot r (image inputs r) s

/-- `block`'s last round: all `24` with a slot, else the last committed state's. -/
def lastRound (depth : Nat) (slot : Option Slot) : Nat := if slot.isSome then 24 else 24 - depth

/-- One step of `block`'s loop. -/
def blockStep (depth : Nat) (slot : Option Slot) (commit : Nat → Nat → Buf → Mem → Mem)
    (acc : Buf × Buf × Mem) (round : Nat) : Buf × Buf × Mem :=
  let u := linearB acc.1 acc.2.1
  let s := store slot round u acc.2.2
  let st := iota round (chi u acc.1)
  (st, u, if round % depth = 0 ∧ round < 24 then lanesOut commit (round / depth) st s else s)

theorem blockStep_loop (depth : Nat) (inputs : Array KeccakState) (slot : Option Slot)
    (commit : Nat → Nat → Buf → Mem → Mem) (s : Mem) : ∀ L : Nat,
    (List.range' 1 L).foldl (blockStep depth slot commit) ((states inputs 0).1, fun _ ↦ 0, s) =
      ((states inputs L).1, (states inputs L).2,
        (List.range' 1 L).foldl (fun s r ↦ roundEff depth inputs slot commit r s) s)
  | 0 => rfl
  | L + 1 => by
    rw [List.range'_concat, List.foldl_append, List.foldl_append, blockStep_loop _ _ _ _ _ L]
    simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul, Nat.add_comm 1 L]
    simp only [blockStep, states, roundEff, image, Nat.add_one_ne_zero, ↓reduceIte]

/-- **`block` is its rounds' effects in order.** -/
theorem block_eq (depth : Nat) (inputs : Array KeccakState) (slot : Option Slot)
    (commit : Nat → Nat → Buf → Mem → Mem) (s : Mem) :
    block depth inputs slot commit s =
      (List.range (lastRound depth slot + 1)).foldl
        (fun s r ↦ roundEff depth inputs slot commit r s) s := by
  have h : block depth inputs slot commit s =
      ((List.range' 1 (lastRound depth slot)).foldl (blockStep depth slot commit)
        ((states inputs 0).1, fun _ ↦ 0,
          lanesOut commit 0 (states inputs 0).1 (store slot 0 (states inputs 0).1 s))).2.2 := rfl
  rw [h, blockStep_loop, List.range_eq_range', List.range'_succ, List.foldl_cons]
  simp [roundEff, image]

/-- `lanesOut` writes its commits' footprints. -/
theorem lanesOut_mwrites {commit : Nat → Nat → Buf → Mem → Mem} {m : Nat} {st : Buf}
    {Cc : Nat → Nat → Nat → Prop} {vc ve : Buf}
    (hc : ∀ lane < 25, ∀ w < 8, MWrites (Cc (25 * m + lane) w) vc (fun _ ↦ False) ve
      (commit (25 * m + lane) w (transpose64 fun z ↦ st (8 * (64 * lane + z) + w)))) :
    MWrites (fun p ↦ ∃ lane < 25, ∃ w < 8, Cc (25 * m + lane) w p) vc (fun _ ↦ False) ve
      (lanesOut commit m st) := by
  refine (MWrites.range _ (fun _ _ ↦ ∃ w < 8, False) _ 25 fun lane hl ↦
    (MWrites.range _ (fun _ _ ↦ False) _ 8 fun w hw ↦ hc lane hl w hw)).congr
    (fun p ↦ Iff.rfl) (fun p ↦ by simp)

/-- `store` writes its round's words into the slot. -/
theorem store_mwrites {slot : Option Slot} {r : Nat} {words : Buf} {vc ve : Buf}
    (hs : ∀ sl, slot = some sl → ∀ k < 12800, words k = ve (sl.base + r * sl.stride + k)) :
    MWrites (fun _ ↦ False) vc
      (fun p ↦ ∃ sl, slot = some sl ∧ ∃ k < 12800, p = sl.base + r * sl.stride + k) ve
      (store slot r words) := by
  cases slot with
  | none => exact mwrites_id.congr (fun _ ↦ Iff.rfl) (fun p ↦ by simp)
  | some sl =>
    exact (mwrites_ext (writes_range_upd 12800 _ _ (hs sl rfl))).congr (fun _ ↦ Iff.rfl)
      (fun p ↦ by simp)

/-- **`block` writes its slot's rounds and its commits' footprints**, given what each commit
writes and that the stored words are `ve`'s. -/
theorem block_mwrites {depth : Nat} {inputs : Array KeccakState} {slot : Option Slot}
    {commit : Nat → Nat → Buf → Mem → Mem} {Cc : Nat → Nat → Nat → Prop} {vc ve : Buf}
    (hc : ∀ r < lastRound depth slot + 1, r % depth = 0 → r < 24 → ∀ lane < 25, ∀ w < 8,
      MWrites (Cc (25 * (r / depth) + lane) w) vc (fun _ ↦ False) ve
        (commit (25 * (r / depth) + lane) w
          (transpose64 fun z ↦ (states inputs r).1 (8 * (64 * lane + z) + w))))
    (hs : ∀ sl, slot = some sl → ∀ r < lastRound depth slot + 1, ∀ k < 12800,
      image inputs r k = ve (sl.base + r * sl.stride + k)) :
    MWrites
      (fun p ↦ ∃ r < lastRound depth slot + 1, (r % depth = 0 ∧ r < 24) ∧
        ∃ lane < 25, ∃ w < 8, Cc (25 * (r / depth) + lane) w p) vc
      (fun p ↦ ∃ r < lastRound depth slot + 1,
        ∃ sl, slot = some sl ∧ ∃ k < 12800, p = sl.base + r * sl.stride + k) ve
      (block depth inputs slot commit) := by
  have h : block depth inputs slot commit = fun s ↦
      (List.range (lastRound depth slot + 1)).foldl
        (fun s r ↦ roundEff depth inputs slot commit r s) s :=
    funext (block_eq depth inputs slot commit)
  rw [h]
  refine MWrites.range _ _ (fun s r ↦ roundEff depth inputs slot commit r s) _ fun r hr ↦ ?_
  have hst := store_mwrites (vc := vc) (r := r) (words := image inputs r)
    fun sl hsl k hk ↦ hs sl hsl r hr k hk
  by_cases hcond : r % depth = 0 ∧ r < 24
  · have e : (fun m ↦ roundEff depth inputs slot commit r m) = fun m ↦
        lanesOut commit (r / depth) (states inputs r).1 (store slot r (image inputs r) m) :=
      funext fun m ↦ by simp only [roundEff, hcond, and_self, ↓reduceIte]
    rw [e]
    exact (hst.comp (lanesOut_mwrites (hc r hr hcond.1 hcond.2))).congr
      (fun p ↦ by simp [hcond]) (fun p ↦ by simp)
  · have e : (fun m ↦ roundEff depth inputs slot commit r m) = fun m ↦
        store slot r (image inputs r) m :=
      funext fun m ↦ by simp only [roundEff, hcond, ↓reduceIte]
    rw [e]
    exact hst.congr (fun p ↦ by simp [hcond]) (fun p ↦ Iff.rfl)

end

end ProverAsm.Model.KeccakGkr.Witness

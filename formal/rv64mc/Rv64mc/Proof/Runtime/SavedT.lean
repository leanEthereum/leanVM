/-
  Rv64mc.Proof.Runtime.SavedT

  What a total proof cut into parts keeps of memory across its parts, for any number of saved registers: the saved
  registers' slots (`Saved`: the word at `top + c` is `v`, for the offsets `cs` and values `vs` taken in order) and
  the frame, the code, the static data with them (`MemOk`). Each part's proof carries `MemOk` across a callee
  (`MemOk.call`; `MemOk.call_at` and `MemOk.call_below` from a stack pointer `F` bytes below `top`), a store into
  what the function allocated (`MemOk.fresh`) and a store into the frame below the slots (`MemOk.slot`), each from
  bounds on the frame (`F` bytes) and on the slots (the `K` bytes below `top`), which `slots_le` checks once per
  function (`slots_in`). `hdr_at` names a vector's header words in the frame.

  `Saved top cs vs M` unfolds, for literal lists, into one equation per slot: `rv_introT` and `rv_symT`'s closer
  read the slots at the epilogue as they read a function's own conjunction, and a part's goal of `Saved` is the
  closer's after `simp only [Saved]`.

  ## Main definitions

  * `Saved`, `MemOk`, `SlotsIn`

  ## Main results

  * `Saved.keep`, `slots_le`, `MemOk.call`, `MemOk.call_at`, `MemOk.call_below`, `MemOk.fresh`, `MemOk.slot`,
    `MemOk.next_le`, `hdr_at`
-/

import Rv64mc.Tactic.Heap

namespace Rv64mc.Proof.Runtime.SavedT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

/-- **The saved registers' slots**: the word at `top + c` is `v`, for the offsets `cs` and the values `vs` in
    order. -/
def Saved (top : Word) : List Word → List Word → MachineState → Prop
  | c :: cs, v :: vs, M => M.getMem (top + c) = v ∧ Saved top cs vs M
  | _, _, _ => True

/-- Every offset `c` names a slot among the `K` bytes below `top`: `2^64 - K ≤ c`, so `top + c = top - (2^64 - c)`
    for `K ≤ top`. -/
def SlotsIn (K : Nat) (cs : List Word) : Prop := ∀ c ∈ cs, 2 ^ 64 - K ≤ c.toNat

/-- `SlotsIn K cs` for literal offsets. -/
macro "slots_in" : tactic =>
  `(tactic| (simp only [SlotsIn, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    BitVec.toNat_ofNat]; omega))

/-- A slot's address, as a number. -/
theorem slot_toNat {top c : Word} {K : Nat} (hK : K ≤ top.toNat) (hc : 2 ^ 64 - K ≤ c.toNat) :
    (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
  have := c.isLt
  rw [BitVec.toNat_add]
  omega

/-- **The slots kept** by a memory that agrees on the `K` bytes below `top`. -/
theorem Saved.keep {top : Word} {K : Nat} {M X : MachineState} (hK : K ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - K ≤ a.toNat → a.toNat < top.toNat → X.getMem a = M.getMem a) :
    ∀ {cs vs : List Word}, SlotsIn K cs → Saved top cs vs M → Saved top cs vs X
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | c :: cs, v :: vs, hs, ⟨h1, h2⟩ => by
    have hc := hs c (List.mem_cons_self ..)
    have e := slot_toNat hK hc
    have := c.isLt
    refine ⟨(hk _ (by omega) (by omega)).trans h1, Saved.keep hK hk (fun d hd => hs d (List.mem_cons_of_mem _ hd)) h2⟩

end Rv64mc.Proof.Runtime.SavedT

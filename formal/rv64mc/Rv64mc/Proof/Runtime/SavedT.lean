/-
  Rv64mc.Proof.Runtime.SavedT

  The saved registers' slots a proof cut into parts keeps across its parts (`Saved`: the word at `top + c` is `v`, for
  the offsets `cs` and values `vs` taken in order), each offset among the `K` bytes below `top` (`SlotsIn`), kept
  by a memory that agrees on those bytes (`Saved.keep`).

  `Saved top cs vs M` unfolds, for literal lists, into one equation per slot: `rv_introT` and `rv_symT`'s closer
  read the slots at the epilogue as they read a function's own conjunction, and a part's goal of `Saved` is the
  closer's after `simp only [Saved]`.

  ## Main definitions

  * `Saved`, `SlotsIn`

  ## Main results

  * `slot_toNat`, `Saved.keep`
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

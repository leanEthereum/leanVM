/-
  LeanVM.Guest.B1.Fs.PermKeccak

  `fs_perm`'s `KECCAK` atom is exact when its words are the carried sponge's permutation.
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefKeccakSteps
public import LeanVM.Guest.B1.Fs.Templates

/-!
# The permutation of the carried sponge, exact

`plainOut_perm`: the plain output over the waiting scalars' message words (`permMsgs`), continuing the carried state,
is the carried sponge's permutation `Fs.perm`. `keccakExact_perm`: `fs_perm`'s atom (`permA`) is exact on a table
whose token words name the carried state and its permutation, writing the permutation's challenge cell and second
cell (`powCell`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Guest.EndExec

@[expose] public section

/-- **The plain output over the waiting scalars is the carried sponge's permutation.** -/
theorem plainOut_perm {s : Fs} (hlen : s.pend.length ≤ 4) :
    plainOut fsFlags (cells9 (permMsgs s.pend)) 0 s.state = s.perm := by
  have hcells : ∀ c : Fin 9, cells9 (permMsgs s.pend) c = (rateOf s.pend).getD c 0 := fun c ↦ by
    rw [cells9, permMsgs, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rcases Nat.lt_or_ge c.val 8 with hc | hc
    · rw [List.getElem?_append_left (by simp [rateOf]; omega)]
    · have : c.val = 8 := by omega
      rw [this, List.getElem?_append_right (by simp [rateOf])]
      simp [rateOf]
  have hrate : ∀ c : Fin 9, c.val < 8 → cells9 (permMsgs s.pend) c = Keccak.rateCell s.pend c := fun c hc ↦ by
    rw [hcells, rateOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc]
    rfl
  have h8 : cells9 (permMsgs s.pend) 8 = 0 := by
    rw [hcells]
    simp [rateOf]
  have hc : fsFlags.cont = true := by decide
  have hodd : fsFlags.odd = false := by decide
  unfold plainOut Fs.perm
  rw [ite_eq_left hc, hodd, Keccak.withImmediate_zero, Keccak.messageState_duplex hlen hrate h8]

/-- **`fs_perm`'s atom is exact**: over the waiting scalars' message words, its token naming the carried state, it
writes the permutation's challenge cell and second cell and a token naming the permutation. -/
theorem keccakExact_perm {rd : Reader} {σ : Val} {msgs : List V} {tok c d t' : V} {s : Fs}
    (hlen : s.pend.length ≤ 4) (hm : msgs.map σ = permMsgs s.pend) (ht : rd.TokenOf (σ tok) s.state)
    (hc : σ c = challengeOf s.perm) (hd : σ d = powCell s.perm) (ht' : rd.TokenOf (σ t') s.perm) :
    KeccakExact rd σ (.keccak msgs tok [c, d, t'] 0 fsFlags) := by
  have ho : plainOut fsFlags (cells9 (msgs.map σ)) 0 s.state = s.perm := by rw [hm, plainOut_perm hlen]
  refine keccakExact_plain fsFlags_plain (by decide) (fun _ ↦ ht) (fun h ↦ absurd h (by decide)) (fun _ ↦ ?_)
    (fun _ ↦ ?_) (fun _ ↦ ?_)
  · rw [ho]
    exact hc
  · rw [ho]
    exact hd
  · rw [ho]
    exact ht'

end
end LeanVM.Guest.B1

/-
  Guest.Functions.KeccakGkr.FsComplete

  The sponge templates, completely: on an evaluated valuation (`ForwardEval.Good`), `fs_next`,
  `challenge_from_state` and a `KECCAK` atom hold once their words are in memory.
-/

module

public import Guest.Functions.ForwardEval.Eval
public import Guest.Functions.FiatShamir.Templates
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The sponge templates, completely

* `fsNext_complete`: `fs_next`'s word read from memory (not a store), so the word is the
  memory's, its packed cells the scalar's rate cells (`Keccak.scalarCells`), and the template
  holds.
* `permA_complete`: `fs_perm`'s `KECCAK` atom holds once the oracle gives its thirteen outputs the
  cells of `permOf` of the thirteen words it reads, the honest permutation's.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Transcript
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem rdAt_load {p : E} {k : ℕ} {v : E} (h : LoadHolds rd p k v) : rdAt rd p k = v := by
  unfold rdAt; rw [h.2]; rfl

/-- **`fs_pack` on an evaluated valuation**: its honest values. -/
theorem fsPack_vals_of_good {x : V} {b t : ℕ} (hg : ∀ s ∈ fsPackT x b t, GoodS rd S w σ s) :
    FsPackOk σ x b t := by
  simp only [fsPackT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, GoodS, Good] at hg
  exact hg

/-- **`fs_next` on an evaluated valuation**: the word read from memory, its packed cells the
scalar's rate cells, and the template holds. -/
theorem fsNext_complete {cur : V} {off b : ℕ} (hg : ∀ s ∈ fsNextT cur off b, GoodS rd S w σ s)
    (hnS : Atom.load (.n b) cur off ∉ S) {v : E} (hv : LoadHolds rd (σ cur) off v) :
    σ (.n b) = v ∧ (σ (.n (b + 1)), σ (.n (b + 2))) = Keccak.scalarCells v dsObserve ∧
      ∀ {next : Prop} {kret : List E → Prop},
        next → Stmt.HoldsList C rd σ (fsNextT cur off b) next kret := by
  have hl : GoodS rd S w σ (.atom (.load (.n b) cur off)) := hg _ (List.mem_cons_self ..)
  have hp : ∀ s ∈ fsPackT (.n b) (b + 1) dsObserve, GoodS rd S w σ s :=
    fun s hs ↦ hg s (List.mem_cons_of_mem _ hs)
  simp only [GoodS, Good] at hl
  have eb : σ (.n b) = v := by
    rcases hl with h | h
    · exact absurd h hnS
    · rw [h, rdAt_load hv]
  have hok := fsPack_vals_of_good hp
  refine ⟨eb, ?_, fun {next kret} hn ↦ ?_⟩
  · rw [← eb]; exact fsPackT_cells hok
  · exact (holds_fsNextT cur off b next kret).2 ⟨⟨by rw [eb]; exact hv, hok⟩, hn⟩

/-- **`fs_perm`'s `KECCAK` atom on an evaluated valuation** holds once its value slots are zero:
the evaluator computes its outputs from the cells it reads. -/
theorem keccakA_complete {ins outs : List V} {z : ℕ} (hi : ins.length = 13) (ho : outs.length = 13)
    (hg : Good rd S w σ (.keccak (ins ++ zeroSlots z) outs fsFlags))
    (hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0) :
    (Atom.keccak (ins ++ zeroSlots z) outs fsFlags).Holds rd σ := by
  have hl : ((ins ++ zeroSlots z).map σ).length = 17 := by simp [hi, zeroSlots]
  have hz' : ∀ k : Fin 4, ((ins ++ zeroSlots z).map σ).getD (13 + k.val) 0 = 0 := by
    intro k
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; omega), Option.getD_some,
      List.getElem_map, List.getElem_append_right (by omega)]
    match k with
    | 0 => simpa [hi, zeroSlots] using hz.1
    | 1 => simpa [hi, zeroSlots] using hz.2
    | 2 => simpa [hi, zeroSlots] using hz.1
    | 3 => simpa [hi, zeroSlots] using hz.2
  obtain ⟨input, hin, -⟩ := (keccakHolds_fs (ins := (ins ++ zeroSlots z).map σ)
    (outs := (List.finRange 13).map (cellsOfState (permOf ((ins ++ zeroSlots z).map σ)) false))).mpr
    ⟨hz', fun c ↦ by simp [List.getD_eq_getElem?_getD]⟩
  refine holds_of_good hg ?_
  simp only [Side, hin]
  simp [ho, keccakOutCount, KeccakFlagBits.written]

end
end LeanVM.Guest.Functions.VerifySub

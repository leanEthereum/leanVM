/-
  LeanVM.Guest.B1.Main.Loops

  B1 for `main`'s loop helpers: the vocabulary of their checks by evaluation, and a two-digest hash
  in a block; the children's loop (`main_loop4`) in `Loop4`, the raw signatures' (`main_loop2`,
  `main_loop3`) in `Loops2`.
-/

module

public import LeanVM.Guest.B1.Digest.LoopsDefs
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.B1.Digest.Lists
public import LeanVM.Guest.B1.Main.LoopsShared

/-!
# `main`'s loops

Each helper's body (`loopPre`) is checked by evaluation (`l5Ok` in `Loop4`; the raw signatures'
`l3Ok`, `l4Ok` in `Loops2`), and its run at `x` gives one iteration's facts (`LoopsC`: `RawXStepC`, `RawSStepC`,
`KidStepC`) and the run at `x·g` (`loop_stepF`). `pairHashOk`: a two-digest hash in a block, its
digest loaded (`pairHash_sound`, on a table's reader).

-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

/-! ## A two-digest hash in a block -/

/-- The chain of `keccak([a, b], [c, d])`: four cells, `64` bytes, fresh. -/
noncomputable def pairSpec (a b c d : V) (atoms : List Atom) : ChainSpec :=
  ⟨[some a, some b, some c, some d], 64, true, none, keccakBlocks atoms⟩

/-- `keccak([a, b], [c, d])` writing the digest's two words, loaded into `p[0]`, `p[1]`. -/
noncomputable def pairHashOk (atoms : List Atom) (a b c d p : V) : Bool :=
  (pairSpec a b c d atoms).check atoms && (pairSpec a b c d atoms).lastOuts.length == 2 &&
    atoms.any (isLoadAt ((pairSpec a b c d atoms).lastOuts.getD 0 default) p 0) &&
    atoms.any (isLoadAt ((pairSpec a b c d atoms).lastOuts.getD 1 default) p 1)

/-- **`keccak([a, b], [c, d])`, its digest at `p`**, on a table's reader. -/
theorem pairHash_sound {rd : Reader} (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {σ : Val}
    {atoms : List Atom} {a b c d p : V} (h : pairHashOk atoms a b c d p = true)
    (hat : ∀ x ∈ atoms, x.Holds rd σ) :
    LoadHolds rd (σ p) 0 (digestHalves (keccak256 (cellsBytes [σ a, σ b, σ c, σ d]))).1 ∧
      LoadHolds rd (σ p) 1 (digestHalves (keccak256 (cellsBytes [σ a, σ b, σ c, σ d]))).2 := by
  simp only [pairHashOk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hc, hl⟩, h0⟩, h1⟩ := h
  have hs := (ChainSpec.check_parts hc).1
  simp only [ChainSpec.shapeOk, pairSpec, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs
  have hH : HashR rd [σ a, σ b, σ c, σ d] ((pairSpec a b c d atoms).lastOuts.map σ) := by
    have := ChainSpec.chainR hc hat
    simp only [ChainSpec.words, ChainSpec.vals, pairSpec, ↓reduceIte, List.map_cons, List.map_nil, srcVal,
      Option.map_none] at this
    rw [HashR, show 16 * [σ a, σ b, σ c, σ d].length / rate + 1 = 64 / rate + 1 from rfl, ← hs.1.1.1]
    exact this
  have hd := HashR.sound hf hrows hH (.inr (by rw [List.length_map, hl]))
  obtain ⟨o0, o1, he⟩ : ∃ o0 o1, (pairSpec a b c d atoms).lastOuts = [o0, o1] := by
    match (pairSpec a b c d atoms).lastOuts, hl with
    | [o0, o1], _ => exact ⟨o0, o1, rfl⟩
  rw [he] at hd h0 h1
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, digestCells, List.take_succ_cons,
    List.take_zero, List.cons.injEq, and_true] at hd
  have l0 := load_sound h0 hat
  have l1 := load_sound h1 hat
  simp only [List.getD_cons_zero, List.getD_cons_succ] at l0 l1
  rw [hd.1] at l0
  rw [hd.2] at l1
  exact ⟨l0, l1⟩

/-! ## `main_loop4`: the children -/

def isLoad (atoms : List Atom) (x p : V) (o : ℕ) : Bool := atoms.any (isLoadAt x p o)

/-- `x` is a touch cell loaded through `p` (`assert_gpow`). -/
def isTouch (atoms : List Atom) (x p : V) : Bool := atoms.any fun a => decide (a = .touch x p)

theorem touch_sound {rd : Reader} {σ : Val} {atoms : List Atom} {x p : V}
    (h : isTouch atoms x p = true) (hat : ∀ a ∈ atoms, a.Holds rd σ) : LoadHolds rd (σ p) 0 (σ x) := by
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp h
  rw [decide_eq_true_eq] at he
  subst he
  exact hat _ ha

end
end LeanVM.Guest.B1.Main

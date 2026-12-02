/-
  LeanVM.Guest.B1.Fs.TailRoundP

  B1 for `opening_tail_round`: one round of a degree-two closing sumcheck with its one-bit grind,
  its meaning, and the proof that it computes it in every program that finds it, wherever the
  inlined `grind_check` of one bit is sound. No guest data but its core module.
-/

module

public import LeanVM.Guest.CoreFind
public import LeanVM.Guest.B1.Bits.Grind
public import LeanVM.Guest.B1.Fs.Templates
public import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
public import LeanVM.Guest.Pack.P45.Core

/-!
# `opening_tail_round` (TRIAGE G)

`opening_tail_round(fs0..fs4, cursor, claim, tabs)` (`guests/lean_ethereum.py`) reads `c0`, `c2`
and the nonce `n` at the cursor, absorbs `c0`, `c2`, then grinds (`fs_grind_squeeze` at
`ROUND2_GRIND_BITS`, `grindingBits 2 = 1` bit: the nonce absorbed, the permutation, `grind_check`
inlined on its lane `1`) and takes its challenge `r`; `h(0) + h(1) = claim` fixes the linear
coefficient, so it returns the capacity after the grind, the cursor three words on,
`h(r) = c0 + r (claim + (1 + r) c2)` and `r`. That is one plain round of `sumcheck _ 3`.

Its body (`otrBody`, by kernel evaluation): the capacity copied, the three stream words read and
packed (`fs_next` twice, `fs_absorb_nonce`'s pack), two zero cells, the permutation, `grind_check`
of one bit on its output `25` (`gcInlineT 1 37`), the outputs. `opening_tail_round_holdsP`: on a
reader where that grind is sound (`GcSoundOn rd 1`), the relation gives the meaning wherever the
window tables are at `tabs`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `ROUND2_GRIND_BITS`: the grind of a round of degree two, `grindingBits 2`. -/
abbrev tailGrind : ℕ := grindingBits 2

theorem tailGrind_eq : tailGrind = 1 := by decide

/-- **`opening_tail_round(fs0..fs4, cursor, claim, tabs)`**, where the window tables are at `tabs`:
the three stream words `c0`, `c2`, `n` at the cursor; `c0`, `c2` absorbed on the carried capacity,
the grind of `n` passing and drawing `r`; it returns the capacity after it, the cursor three words
on, `c0 + r (claim + (1 + r) c2)` and `r`. -/
def MeaningOpeningTailRound (rd : Reader) : List E → List E → Prop
  | [f0, f1, f2, f3, f4, cur, claim, tabs], rets =>
      WinTabs rd tabs →
      ∃ c0 c2 n : E, ReadsAt rd cur [c0, c2, n] ∧
        let s := (⟨[f0, f1, f2, f3, f4], []⟩ : Fs).absorbAll [c0, c2] dsObserve
        s.GrindOk tailGrind n ∧
        rets = (s.grindSqueeze tailGrind n).2.cap ++ [cur * gen ^ 3,
          c0 + (s.grindSqueeze tailGrind n).1 * (claim + (1 + (s.grindSqueeze tailGrind n).1) * c2),
          (s.grindSqueeze tailGrind n).1]
  | _, _ => False

/-- `opening_tail_round`'s function in `P` is its meaning, wherever `grind_check` of one bit is
sound. -/
def opening_tail_round_SpecP (P : Program) : Prop :=
  ∀ (rd : Reader), GcSoundOn rd 1 → ∀ (args rets : List E),
    P.Rel rd "opening_tail_round" args rets → MeaningOpeningTailRound rd args rets

/-- The round's polynomial at `r`, in the guest's form. -/
theorem tail_eval (c0 c2 claim r : E) :
    c0 + r * (claim + (1 + r) * c2) = polyEval [c0, claim + sumE [c2], c2] r := by
  simp only [polyEval, List.foldr, sumE, List.foldl, zero_add, zero_mul]
  ring

/-- The sponge of the round: two scalars waiting on the capacity. -/
theorem tail_sponge (cap : List E) (c0 c2 : E) :
    (⟨cap, []⟩ : Fs).absorbAll [c0, c2] dsObserve = ⟨cap, [(c0, dsObserve), (c2, dsObserve)]⟩ := by
  rw [absorbAll_short _ _ _ (by simp)]
  rfl

/-! ## The body -/

/-- The capacity copied, the three words read and packed, the zero cells, the permutation. -/
def otrHead : List Stmt :=
  (List.range 5).map (fun k ↦ .atom (.copy (.n (8 + k)) (.n k))) ++
    fsNextT (.n 5) 0 13 ++ fsNextT (.n 5) 1 16 ++ fsNonceT (.n 5) 2 19 ++
    [.atom (.const (.n 22) (word 0 0)), .atom (.const (.n 23) (word 0 0)),
      keccakA ([14, 15, 17, 18, 20, 21, 22, 23, 8, 9, 10, 11, 12].map V.n)
        ((List.range 13).map fun k ↦ .n (24 + k))]

/-- The outputs: the capacity, the cursor `·g^3`, the claim, the challenge. -/
def otrTailA : List Stmt :=
  (List.range 5).map (fun k ↦ .atom (.copy (.n (101 + k)) (.n (32 + k)))) ++
    [.atom (.const (.n 106) (word 8 0)), .atom (.mul (.n 107) (.n 5) (.n 106)),
      .atom (.copy (.n 108) (.n 107)), .atom (.const (.n 109) (word 1 0)),
      .atom (.add (.n 110) (.n 109) (.n 24)), .atom (.mul (.n 111) (.n 110) (.n 16)),
      .atom (.add (.n 112) (.n 6) (.n 111)), .atom (.mul (.n 113) (.n 24) (.n 112)),
      .atom (.add (.n 114) (.n 13) (.n 113)), .atom (.copy (.n 115) (.n 24))]

/-- The returns. -/
def otrVs : List V := [101, 102, 103, 104, 105, 108, 114, 115].map V.n

/-- The outputs, then the return. -/
def otrTail : List Stmt := otrTailA ++ [.ret otrVs]

/-- `opening_tail_round`'s body: the head, `grind_check` of one bit on cell `25`, the tail. -/
def otrBody : List Stmt := otrHead ++ gcInlineT 1 37 (.n 25) (.n 7) ++ otrTail

set_option maxRecDepth 100000 in
theorem otr_body : (Fn.«opening_tail_round».core).body = otrBody := stmtsEqb_sound (by decide +kernel)

theorem otr_params : (Fn.«opening_tail_round».core).params = (List.range 8).map V.n := rfl

theorem word_eight : word 8 0 = gen ^ 3 := word_two_pow (a := 3) (by decide)

/-! ## Soundness -/

/-- **`opening_tail_round` is its meaning**, in every program that finds it, wherever `grind_check`
of one bit is sound. -/
theorem opening_tail_round_holdsP (P : Program)
    [Finds P "opening_tail_round" Fn.«opening_tail_round».core] : opening_tail_round_SpecP P := by
  intro rd hG args rets h
  rw [rel_iff_sem (Finds.find (P := P) (fn := Fn.«opening_tail_round».core)), otr_body,
    otr_params] at h
  obtain ⟨σ, rfl, h⟩ := h
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, MeaningOpeningTailRound]
  intro ht
  simp only [otrBody, otrHead, holdsList_append, holds_fsNextT, holds_fsNonceT] at h
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, keccakA, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e8, e9, e10, e11, e12, ⟨l13, p13⟩, ⟨l16, p16⟩, ⟨l19, p19⟩, e22, e23, kc, h⟩ := h
  obtain ⟨pow, h⟩ := hG ht h
  simp only [otrTail, otrTailA, otrVs, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨e101, e102, e103, e104, e105, e106, e107, e108, e109, e110, e111, e112, e113, e114,
    e115, hret⟩ := h
  set c0 := σ (.n 13)
  set c2 := σ (.n 16)
  set n := σ (.n 19)
  set s := (⟨[σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)], []⟩ : Fs).absorbAll [c0, c2]
    dsObserve with hs
  have hs' : s = ⟨[σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)],
      [(c0, dsObserve), (c2, dsObserve)]⟩ := tail_sponge _ _ _
  -- the nonce's permutation
  have hN : s.nonceState n = permOf [c0, word 0 1, c2, word 0 1, n, word 0 4, 0, 0,
      σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] := by
    rw [hs']
    simp [Fs.nonceState, Fs.absorb, rateScalars, perm_eq_cells, pendCells, scalarCells_eq,
      word_dsObserve]
    rfl
  obtain ⟨p13a, p13b⟩ := p13
  obtain ⟨p16a, p16b⟩ := p16
  obtain ⟨p19a, p19b⟩ := p19
  have hins : List.map σ [V.n 14, V.n 15, V.n 17, V.n 18, V.n 20, V.n 21, V.n 22, V.n 23, V.n 8, V.n 9,
      V.n 10, V.n 11, V.n 12] = [c0, word 0 1, c2, word 0 1, n, word 0 4, 0, 0,
      σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] := by
    simp only [List.map_cons, List.map_nil]
    rw [p13a, p13b, p16a, p16b, p19a, p19b, e22, e23, e8, e9, e10, e11, e12, word_zero,
      word_dsObserve]
    rfl
  have oK := (keccakA_perm (rd := rd) kc).2.2
  rw [hins, ← hN] at oK
  have oK' : ∀ k (hk : k < 13), σ (.n (24 + k)) = cellsOfState (s.nonceState n) false ⟨k, hk⟩ :=
    fun k hk ↦ by
      have h := outs_eq oK ⟨k, hk⟩ (by simp [hk])
      interval_cases k <;> simpa using h
  obtain ⟨gok, hα, hs3⟩ := grindSqueeze_cells (s := s) (bits := tailGrind) (by decide) n _ _
    (oK' 0 (by decide)) (oK' 1 (by decide)) (by rw [tailGrind_eq]; exact pow)
  refine ⟨c0, c2, n, ?_, gok, ?_⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    interval_cases k
    · simpa using l13
    · simpa using l16
    · simpa using l19
  · rw [← hret, hα, hs3]
    have hcap : capOf (s.nonceState n) =
        [σ (.n 32), σ (.n 33), σ (.n 34), σ (.n 35), σ (.n 36)] := by
      rw [oK' 8 (by decide), oK' 9 (by decide), oK' 10 (by decide), oK' 11 (by decide),
        oK' 12 (by decide)]
      rfl
    simp only [hcap, e101, e102, e103, e104, e105, e108, e107, e106, word_eight, e114, e113, e112,
      e111, e110, e109, e115, word_one, List.cons_append, List.nil_append]

end
end LeanVM.Guest.B1

/-
  LeanVM.Guest.CoreKeccak

  Tokens in the core semantics: a `more` `KECCAK`'s token names its output, and a linked one
  reading it continues that output.
-/

module

public import LeanVM.Guest.Core
import LeanVM.Parameters.Generator
import Mathlib.Tactic

/-!
# Tokens in the core semantics

A `KECCAK` atom holds at some position `p` of the table (`KeccakAt`). Its tokens make sponge
chains local: a `more` atom's third output word names its own output (`KeccakAt.tokenOf_more`),
and a linked atom whose token word names `S` continues `S` (`KeccakAt.prev_of_tokenOf`): its token
is `g^p` and the name `g^(q + 1)`, both exponents below `2^30 + 1` in a table of at most `2^30`
rows, so `p = q + 1` and the state it continues is row `q`'s output.
-/

namespace LeanVM.Guest.Core

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- A `more` `KECCAK` at position `p` writes a token naming its output. -/
theorem KeccakAt.tokenOf_more {rd : Reader} {p imm : Nat} {msgs outs : List E} {tok : E}
    {flags : KeccakFlags} (hp : p < rd.rows) (h : KeccakAt rd p msgs tok outs imm flags)
    (hmore : flags.more = true) : rd.TokenOf (outs.getD 2 0) (rd.out p) :=
  ⟨p, hp, h.2.2.2 hmore, rfl⟩

/-- **A linked `KECCAK` whose token names `S` continues `S`.** -/
theorem KeccakAt.prev_of_tokenOf {rd : Reader} (hrows : rd.rows ≤ 2 ^ 30) {p imm : Nat}
    {msgs outs : List E} {tok : E} {flags : KeccakFlags} {S : KeccakState} (hp : p < rd.rows)
    (h : KeccakAt rd p msgs tok outs imm flags) (hlink : flags.linked = true)
    (ht : rd.TokenOf tok S) : rd.prev p = S := by
  obtain ⟨q, hq, rfl, rfl⟩ := ht
  have hK : addressOfIndex (q + 1) = addressOfIndex p := congrArg E.c0 (h.2.1 hlink)
  have hpq : q + 1 = p := LeanVM.Parameters.gpow_injOn (by simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) hK
  subst hpq
  simp [Reader.prev]

/-- **A linked `KECCAK`'s output**, its token naming `S`: Keccak-f[1600] of the input its message,
`S` and some hinted value form. -/
theorem KeccakAt.out_of_tokenOf {rd : Reader} (hrows : rd.rows ≤ 2 ^ 30) {p imm : Nat}
    {msgs outs : List E} {tok : E} {flags : KeccakFlags} {S : KeccakState} (hp : p < rd.rows)
    (h : KeccakAt rd p msgs tok outs imm flags) (hlink : flags.linked = true)
    (ht : rd.TokenOf tok S) :
    ∃ (v : Vector UInt8 18) (input : KeccakState),
      keccakInput flags (cellsOf flags msgs) (K.ofBits imm) S v.toList = some input ∧
        rd.out p = keccakF1600 input := by
  rw [← h.prev_of_tokenOf hrows hp hlink ht]
  exact h.1

end

end LeanVM.Guest.Core

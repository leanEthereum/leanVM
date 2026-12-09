/-
  LeanVM.Guest.Value.KeccakChain

  A `KECCAK` atom of the core semantics as the absorption of a block, a duplex step, and its
  output cells as a digest's: the step from `KeccakAt` to the sponge models.
-/

module

public import LeanVM.Guest.CoreKeccak
public import LeanVM.Guest.Value.KeccakSponge
public import LeanVM.Guest.Value.KeccakDuplex

/-!
# `KECCAK` atoms as sponge steps

A `KECCAK` atom holds at a position of the table (`KeccakAt`, `Core.lean`): its output is
Keccak-f[1600] of its input, which for a plain block (`plainFlags`) is its message's state, the
state its token names added under `cont` (`KeccakAt.out_plain`). With its message cells those of a
block (`blockMsg`), a sponge block is `absorbBlock` of the state its token names
(`KeccakAt.out_cont`), a fresh one `absorbBlock` of the zero state (`KeccakAt.out_fresh`), and the
duplex step over a sponge's waiting scalars its `duplex` (`KeccakAt.out_duplex`). Its output cells
are the digest's two cells (`KeccakAt.first`, `KeccakAt.second_full`) or a slot's
(`KeccakAt.second_trunc`). A chain of them feeds `chain_absorb` (`KeccakSponge.lean`) one block at
a time.
-/

namespace LeanVM.Guest.Core

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak

@[expose] public section

variable {rd : Reader} {p imm : Nat} {msgs outs : List E} {tok : E} {flags : KeccakFlags}

/-- A plain block reads all nine of its message cells. -/
theorem cellsOf_plain (hf : plainFlags flags = true) : cellsOf flags msgs = cells9 msgs := by
  simp only [plainFlags, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
  funext c
  simp [cellsOf, KeccakFlagBits.skips, hf]

/-- **A plain block's output**: Keccak-f[1600] of its message's state, the state it continues
added under `cont`. -/
theorem KeccakAt.out_plain (h : KeccakAt rd p msgs tok outs imm flags) (hf : plainFlags flags = true) :
    rd.out p = keccakF1600 (if flags.cont then
      addStates (messageState (withImmediate (cells9 msgs) (K.ofBits imm)) flags.odd) (rd.prev p)
      else messageState (withImmediate (cells9 msgs) (K.ofBits imm)) flags.odd) := by
  obtain ⟨v, input, hi, ho⟩ := h.1
  rw [keccakInput_plain hf, cellsOf_plain hf] at hi
  rw [ho, Option.some.inj hi]

/-- **A sponge block absorbs its cells into the state its token names.** -/
theorem KeccakAt.out_cont (hrows : rd.rows ≤ 2 ^ 30) (hp : p < rd.rows)
    (h : KeccakAt rd p msgs tok outs imm flags) (hf : plainFlags flags = true)
    (hc : flags.cont = true) {odd : Bool} (hodd : flags.odd = odd)
    {S : KeccakState} (ht : rd.TokenOf tok S) {blk : List E}
    (hcells : withImmediate (cells9 msgs) (K.ofBits imm) = blockMsg blk) :
    rd.out p = absorbBlock S (blockBytes odd blk) := by
  have hlink : flags.linked = true := by simp [KeccakFlagBits.linked, hc]
  rw [h.out_plain hf, ite_eq_left hc, h.prev_of_tokenOf hrows hp hlink ht, hcells, hodd, keccak_cont]

/-- **A fresh block absorbs its cells into the zero state.** -/
theorem KeccakAt.out_fresh (h : KeccakAt rd p msgs tok outs imm flags) (hf : plainFlags flags = true)
    (hc : flags.cont = false) {odd : Bool} (hodd : flags.odd = odd) {blk : List E}
    (hcells : withImmediate (cells9 msgs) (K.ofBits imm) = blockMsg blk) :
    rd.out p = absorbBlock zeroState (blockBytes odd blk) := by
  rw [h.out_plain hf, ite_eq_right (by simp [hc]), hcells, hodd, keccak_fresh]

/-- **The duplex step is the sponge's `duplex`**: a sponge block in the even layout continuing the
state `S` its token names, its cells `0..7` the waiting scalars' rate cells and cell `8` zero. -/
theorem KeccakAt.out_duplex (hrows : rd.rows ≤ 2 ^ 30) (hp : p < rd.rows)
    (h : KeccakAt rd p msgs tok outs imm flags) (hf : plainFlags flags = true)
    (hc : flags.cont = true) (hodd : flags.odd = false) {S : KeccakState}
    (ht : rd.TokenOf tok S) {pending : List (E × Nat)} (hlen : pending.length ≤ 4)
    (hrate : ∀ c : Fin 9, c.val < 8 →
      withImmediate (cells9 msgs) (K.ofBits imm) c = rateCell pending c)
    (h8 : withImmediate (cells9 msgs) (K.ofBits imm) 8 = 0) :
    rd.out p = keccakF1600 (Compile.duplexInput ⟨S, pending, none⟩) := by
  have hlink : flags.linked = true := by simp [KeccakFlagBits.linked, hc]
  rw [h.out_plain hf, ite_eq_left hc, h.prev_of_tokenOf hrows hp hlink ht, hodd,
    messageState_duplex hlen hrate h8]

/-- Under `w0` and no stream write the first output word is the digest's first cell. -/
theorem KeccakAt.first (h : KeccakAt rd p msgs tok outs imm flags) (hsw : flags.sw = none)
    (hw0 : flags.w0 = true) : outs.getD 0 0 = (digestHalves (digestOf (rd.out p))).1 := by
  have h3 := h.2.2.1
  rw [hsw] at h3
  rw [h3.1 hw0, digestHalves_digestOf]

/-- A full second output word is the digest's second cell. -/
theorem KeccakAt.second_full (h : KeccakAt rd p msgs tok outs imm flags) (hsw : flags.sw = none)
    (hw1 : flags.w1 = true) (htr : flags.trunc = false) :
    outs.getD 1 0 = (digestHalves (digestOf (rd.out p))).2 := by
  have h3 := h.2.2.1
  rw [hsw] at h3
  rw [h3.2 hw1, htr, digestHalves_digestOf]
  rfl

/-- A truncated second output word is lane `2`'s low `16` bits: with the first, the first `18`
bytes of the output in a slot. -/
theorem KeccakAt.second_trunc (h : KeccakAt rd p msgs tok outs imm flags) (hsw : flags.sw = none)
    (hw1 : flags.w1 = true) (htr : flags.trunc = true) :
    outs.getD 1 0 = ofK (K.ofLane (Keccak.lane (rd.out p) 2 &&& 0xFFFF)) := by
  have h3 := h.2.2.1
  rw [hsw] at h3
  rw [h3.2 hw1, htr]
  rfl

end

end LeanVM.Guest.Core

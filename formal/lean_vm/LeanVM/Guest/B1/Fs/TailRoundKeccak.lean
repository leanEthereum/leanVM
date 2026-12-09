/-
  LeanVM.Guest.B1.Fs.TailRoundKeccak

  `opening_tail_round`'s `KECCAK` is exact: the squeeze after its two stream words.
-/

module

public import LeanVM.Guest.B1.Fs.SqueezePointKeccak
public import LeanVM.Guest.B1.Fs.TailRound
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«opening_tail_round»

/-!
# `opening_tail_round`'s permutation

`opening_tail_round` is straight code (`otr_straight`): it reads `c0`, `c2` at the cursor (values `4`,
`7`), copies and tags them (`5`, `6`, `8`, `9`), sets the padding run (`10`, `11`, `12`) and permutes
from the token `0` into `13`, `14`, `15`; it returns the token `15` and the challenge `13` through
copies.

`opening_tail_round_keccakExact`: a node whose path holds on a reader `rdm` of the memory, reading
`c0`, `c2` at its cursor, returning the squeeze's challenge after absorbing them on the state `S` its
token names (what `MeaningOpeningTailRound.sound` gives), whose token `15` names the state after it
and whose second cell is the permutation's, has its `KECCAK` exact on `rd`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec

@[expose] public section

/-- `opening_tail_round`'s atoms, in order. -/
noncomputable def otrAtoms : List Atom := ((straightOf (fn% «opening_tail_round»).body).map Prod.fst).getD []

/-- **`opening_tail_round` is straight code** returning the values `16`, `19`, `25`, `26`. -/
theorem otr_straight :
    straightOf (fn% «opening_tail_round»).body = some (otrAtoms, [.n (val% «opening_tail_round» "s5#0"),
      .n (val% «opening_tail_round» "s5#0[1]"), .n (val% «opening_tail_round» "s5#0[2]"),
      .n (val% «opening_tail_round» "s5#0[3]")]) := by
  decide +kernel

/-- `opening_tail_round`'s permutation. -/
def otrPerm : Atom :=
  .keccak [.n 5, .n 6, .n 8, .n 9, .n 11, .n 11, .n 11, .n 12, .n 11] (.n 0) [.n 13, .n 14, .n 15] 0 fsFlags

theorem otr_keccaks : otrAtoms.filter Atom.isKeccak = [otrPerm] := by decide +kernel

/-- The atoms giving the words its permutation reads and its returned challenge. -/
def otrReads : List Atom :=
  [.load (.n 4) (.n 1) 0, .copy (.n 5) (.n 4), .const (.n 6) (word 0 1), .load (.n 7) (.n 1) 1, .copy (.n 8) (.n 7),
    .const (.n 9) (word 0 1), .const (.n 11) (word 0 0), .const (.n 12) (word 0 0), .copy (.n 26) (.n 13)]

theorem otr_reads : ∀ a ∈ otrReads, a ∈ otrAtoms := by decide +kernel

/-- **`opening_tail_round`'s `KECCAK` is exact**: on a node whose path holds on a reader `rdm` of the
memory, reading `c0`, `c2` at its cursor, returning the challenge of the squeeze after absorbing them
on the state `S` its token names, its token `15` naming the state after it, its second cell the
permutation's. -/
theorem opening_tail_round_keccakExact {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «opening_tail_round»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    {S : KeccakState} {c0 c2 : E} (hrd : ReadsAt rdm (σ (.n (val% «opening_tail_round» "cursor"))) [c0, c2])
    (hout : (vs.map σ).getD 3 0 = ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze.1)
    (hS : rd.TokenOf (σ (.n (val% «opening_tail_round» "fs0"))) S)
    (htok : rd.TokenOf (σ (.n (val% «opening_tail_round» "nxt[2]"))) ((⟨S, []⟩ : Fs).absorbAll [c0, c2]
      dsObserve).squeeze.2.state)
    (hpow : σ (.n (val% «opening_tail_round» "nxt[1]")) = powCell ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).perm) :
    KeccakExactAt coreProgram rd fn_idx% «opening_tail_round» σ := by
  have hw0 := hw
  rw [walk_straight otr_straight] at hw0
  obtain ⟨rfl, rfl⟩ := Out.ret.inj hw0
  have hat : ∀ a ∈ otrReads, a.Holds rdm σ := fun a ha ↦ hes (.atom a) (List.mem_map_of_mem (otr_reads a ha))
  have hcp : ∀ d s, Atom.copy d s ∈ otrReads → σ d = σ s := fun d s h ↦ hat _ h
  have hcs : ∀ d c, Atom.const d c ∈ otrReads → σ d = c := fun d c h ↦ hat _ h
  have h4 : σ (.n (val% «opening_tail_round» "x@1")) = c0 := loadHolds_unique (hat (.load
    (.n (val% «opening_tail_round» "x@1")) (.n (val% «opening_tail_round» "cursor")) 0) (by simp [otrReads])) (hrd 0
    (by simp))
  have h7 : σ (.n (val% «opening_tail_round» "x@2")) = c2 := loadHolds_unique (hat (.load
    (.n (val% «opening_tail_round» "x@2")) (.n (val% «opening_tail_round» "cursor")) 1) (by simp [otrReads])) (hrd 1
    (by simp))
  have hs : (⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve = ⟨S, [(c0, dsObserve), (c2, dsObserve)]⟩ := by
    rw [absorbAll_short _ _ _ (by simp)]; rfl
  have hm : [V.n (val% «opening_tail_round» "rate[0]"), .n (val% «opening_tail_round» "rate[1]"),
    .n (val% «opening_tail_round» "rate[2]"), .n (val% «opening_tail_round» "rate[3]"),
    .n (val% «opening_tail_round» "s4.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"),
    .n (val% «opening_tail_round» "s4.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"),
    .n (val% «opening_tail_round» "s4.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"),
    .n (val% «opening_tail_round» "s4.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"),
    .n (val% «opening_tail_round» "s4.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]")].map σ =
      permMsgs [(c0, dsObserve), (c2, dsObserve)] := by
    rw [← tagMsgs_eq _ (by simp)]
    simp only [List.map_cons, List.map_nil, tagMsgs, List.flatMap_cons, List.flatMap_nil, List.length_cons,
      List.length_nil, word_dsObserve, hcp _ _ (show Atom.copy (.n (val% «opening_tail_round» "rate[0]"))
        (.n (val% «opening_tail_round» "x@1")) ∈ otrReads by simp [otrReads]),
      hcp _ _ (show Atom.copy (.n (val% «opening_tail_round» "rate[2]")) (.n (val% «opening_tail_round» "x@2")) ∈
        otrReads by simp [otrReads]), h4, h7,
      hcs _ _ (show Atom.const (.n (val% «opening_tail_round» "rate[1]")) (word 0 1) ∈ otrReads by simp [otrReads]),
      hcs _ _ (show Atom.const (.n (val% «opening_tail_round» "rate[3]")) (word 0 1) ∈ otrReads by simp [otrReads]),
      hcs _ _ (show
        Atom.const (.n (val% «opening_tail_round» "s4.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]")) (word 0 0)
        ∈ otrReads by simp [otrReads]),
      hcs _ _ (show
        Atom.const (.n (val% «opening_tail_round» "s4.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]")) (word 0 0)
        ∈ otrReads by simp [otrReads]), word_zero]
    rfl
  have hc : σ (.n (val% «opening_tail_round» "nxt[0]")) =
      challengeOf (⟨S, [(c0, dsObserve), (c2, dsObserve)]⟩ : Fs).perm := by
    have h26 : σ (.n (val% «opening_tail_round» "s5#0[3]")) = σ (.n (val% «opening_tail_round» "nxt[0]")) := hcp _ _
      (by simp [otrReads])
    simp only [List.map_cons, List.map_nil, List.getD_cons_succ, List.getD_cons_zero, hs] at hout
    rw [← h26]
    exact hout
  rw [hs] at htok hpow
  refine keccakExactAt_of_find find_opening_tail_round hw fun a ha hk ↦ ?_
  obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
  obtain rfl := Ev.atom.inj he
  have hm' : b ∈ [otrPerm] := otr_keccaks ▸ List.mem_filter.mpr ⟨hb, hk⟩
  rw [List.mem_singleton] at hm'
  subst hm'
  exact keccakExact_perm (s := ⟨S, [(c0, dsObserve), (c2, dsObserve)]⟩) (by simp) hm hS hc hpow htok

end
end LeanVM.Guest.B1

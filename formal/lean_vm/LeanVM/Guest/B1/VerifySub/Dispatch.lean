/-
  LeanVM.Guest.B1.VerifySub.Dispatch

  `verify_sub`'s call of `open_stacked`: its returns, at the witness the frame map gives.
-/

module

public import LeanVM.Guest.B1.VerifySub.Proof
public import LeanVM.Guest.B1.Whir.InterfaceAt
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The call of `open_stacked`

* `vs_dispatch`: given `open_stacked`'s soundness with its witness (`open_stacked_sound_w_Spec`),
  a call of the specialization of the stack log `m` and the rate `lir` on `verify_sub`'s argument
  words (`vsOsArgs`) returns `OpenOutW` at the words and openings `vsOsW` reads off the frame map,
  the stack's root committed with the lanes the `placed` words of `g_total` fill.
* `cfg_cons`: every admissible stack log and rate has a WHIR ladder of at least one level.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {σ : Val}

/-- **The call of `open_stacked`**: the stack log's arm on the rate's selector; its
returns are `OpenOutW` at the witness of the frame map `V`. -/
theorem vs_dispatch (hos : Whir.open_stacked_sound_w_Spec Whir.open_stacked_osW) {κ : ℕ}
    (hκ : κ ≤ 32) (hκw : winTabBits ≤ κ) (L : MemoryImage κ) {V : FrameMap}
    (hU : UnfoldsV L.read C V) (hC : CallRel.Le C (coreProgram.Rel L.read)) {m lir : ℕ}
    (hm20 : Whir.minOpenLog ≤ m) (hm30 : m ≤ 30) (hl1 : 1 ≤ lir) (hl4 : lir ≤ 4) {root : Digest256}
    {placed : ℕ} (hplaced : placed ≤ 2 ^ m)
    (h66 : σ (.n (val% «verify_sub» "rate_sel")) = Whir.rateSel lir)
    (hroot : (σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10"))) = digestHalves root)
    (htotal : σ (.n (val% «verify_sub» "g_total")) = gen ^ placed)
    (hwin : WinTabs L.read (σ (.n (val% «verify_sub» "sumcheck_target~4"))))
    (hsp : SplitTabs L.read (σ (.n (val% «verify_sub» "sumcheck_target~4"))))
    (hexp : ExpTables L.read (σ (.n (val% «verify_sub» "g_squares"))))
    (hc : C (Whir.openName m) (vsOsArgs σ) (vsOsRets σ)) :
    Whir.OpenOutW L.read m lir (committedLanes placed m) root
      [σ (.n (val% «verify_sub» "nxt[8]@36")), σ (.n (val% «verify_sub» "nxt[9]@36")), σ (.n (val% «verify_sub» "nxt[10]@36")), σ (.n (val% «verify_sub» "nxt[11]@36")), σ (.n (val% «verify_sub» "nxt[12]@36"))] (σ (.n (val% «verify_sub» "target@136")))
      (σ (.n (val% «verify_sub» "sumcheck_target~2"))) (vsOsRets σ) (vsOsW L.read V (m - Whir.minOpenLog) lir (vsOsArgs σ) (vsOsRets σ)).1
      (vsOsW L.read V (m - Whir.minOpenLog) lir (vsOsArgs σ) (vsOsRets σ)).2 := by
  have hA : Whir.openArms = 11 := rfl
  have hM : Whir.minOpenLog = 20 := rfl
  have hn : Whir.openNames.getD (m - Whir.minOpenLog) 0 = Whir.openName m := by
    rw [Whir.openNames, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rfl
  rw [← hn] at hc
  obtain ⟨fn, hfind, hpar, hbody⟩ := hU _ _ _ hc
  refine hos hκ hκw L C V hU hC m lir placed hm20 hm30 hl1 hl4 hplaced root _ (σ (.n (val% «verify_sub» "target@136"))) (σ (.n (val% «verify_sub» "x@9")))
    (σ (.n (val% «verify_sub» "x@10"))) (σ (.n (val% «verify_sub» "sumcheck_target~2"))) (σ (.n (val% «verify_sub» "sumcheck_target~4")))
    (σ (.n (val% «verify_sub» "g_squares"))) _ fn _ rfl hroot hwin hsp hexp (hn ▸ hfind) ?_ hbody
  rw [hpar, vsOsArgs, h66, htotal]
  rfl

/-- Every admissible ladder has a level. -/
theorem ladder_cons_all : ∀ μ < 31, ∀ r < 5, 20 ≤ μ → 1 ≤ r →
    ((Whir.ladder μ r).map List.isEmpty) = some false := by
  decide +kernel

theorem cfg_cons {μ r : ℕ} (h1 : B1.Whir.minOpenLog ≤ μ) (h2 : μ ≤ 30) (h3 : 1 ≤ r) (h4 : r ≤ 4) :
    ∃ level rest, Whir.ladder μ r = some (level :: rest) := by
  have h := ladder_cons_all μ (by omega) r (by omega) h1 h3
  rcases e : Whir.ladder μ r with _ | _ | ⟨level, rest⟩
  · rw [e] at h; simp at h
  · rw [e] at h; simp at h
  · exact ⟨level, rest, rfl⟩

end
end LeanVM.Guest.B1.VerifySub

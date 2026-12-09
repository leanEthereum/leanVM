/-
  LeanVM.Guest.B1.Main.XmssFills

  `main_loop2`'s own filled entries on the honest run: its free `KECCAK`s follow their hints, and its entries
  filled with its signature's values match the signature's hints, entry by entry.
-/

module

public import LeanVM.Guest.B1.Common.FreeFills
public import LeanVM.Guest.B1.Main.XmssKNode
public import LeanVM.Guest.B1.Main.MainPushes
import LeanVM.Guest.B1.Sig.XmssKeccakF
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
-- Read by the decided facts; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop2.Core

/-!
# `main_loop2`'s filled entries

`l2Flat`, `main_loop2`'s body before its self-call, is atoms and `match`es of atom arms (`l2_flagsOk`, decided): a
digit group's arm `k` flags its four chains' hints by `xChainBits k` (a row takes the chain's value when its digit is
below `3`), a window's arm its eight siblings' hints. So at the arms the run takes its entries are flagged by the
randomizer, each chain whose digit is below `3` and every sibling (`l2_flags`, `chainBits_digits`).

`l2_fillsOwn`: on the honest valuation of `verify_lean_xmss_complete`, the prelude, the check and the epilogue's atoms
have their free atoms after their hints with nonempty entries of `xhFe` (`FreeAdjL`), set up no call, and fill their
entries into a list matching the raw index's entry and the signature's hints (`xmssHints`), entry by entry.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.B1.Sig (xMap)

@[expose] public section

/-- `main_loop2`'s body before its self-call: the prelude, the check, the epilogue's atoms. -/
noncomputable def l2Flat : List Stmt := l2PreT ++ Sig.xSeg ++ l2PostA

/-- **A digit group's arm `k`'s flags**: each of its four chains' value taken by a row when its digit is below `3`. -/
def xChainBits (k : ℕ) : List Bool := (List.range 4).map fun j => decide (Sig.byteDigit k j < 3)

/-- **The flags of `main_loop2`'s arms**: a digit group's its chains', a window's its eight siblings'. -/
def xF (x : V) (k : ℕ) : List Bool :=
  if Sig.xvGrp ≤ x.idx ∧ x.idx < Sig.xvGrp + 18 then xChainBits k
  else if Sig.xvWin ≤ x.idx ∧ x.idx < Sig.xvWin + 4 then List.replicate 8 true else []

/-- `l2Flat`'s flags in pieces: the hinted words' (the randomizer's flagged), the groups', the windows'. -/
def l2PiecesE : List (List Bool ⊕ V) :=
  ([false, false, false, false, false, true, false].map fun b => .inl [b]) ++
    (List.range 18).map (fun g => .inr (.n (Sig.xvGrp + g))) ++ (List.range 4).map fun w => .inr (.n (Sig.xvWin + w))

theorem l2_flagsOk : flagsOkP xF none l2Flat = true := by decide +kernel

theorem l2_pieces : piecesP l2Flat = l2PiecesE := by decide +kernel

theorem l2_matches : topMatchesF l2Flat = Sig.xMatchVals := by decide +kernel

theorem l2_nextTop : nextTop l2Flat = false := by decide +kernel

theorem xF_grp {g : ℕ} (hg : g < 18) (k : ℕ) : xF (.n (Sig.xvGrp + g)) k = xChainBits k := by
  unfold xF
  rw [show (V.n (Sig.xvGrp + g)).idx = Sig.xvGrp + g from rfl]
  split_ifs with h1
  · rfl
  all_goals exfalso; omega

theorem xF_win {w : ℕ} (hw : w < 4) (k : ℕ) : xF (.n (Sig.xvWin + w)) k = List.replicate 8 true := by
  have h : Sig.xvWin + 4 ≤ Sig.xvGrp := by decide
  unfold xF
  rw [show (V.n (Sig.xvWin + w)).idx = Sig.xvWin + w from rfl]
  split_ifs with h1 h2
  · exfalso; omega
  · rfl
  · exfalso; omega

/-- **`l2Flat`'s flags at the arms `c` takes**: the randomizer's, each group's chains', every sibling's. -/
theorem l2_flags {c : V → ℕ} (hc : ∀ q ∈ Sig.xMatchVals, c q.1 < q.2) :
    flagsA (chosenA c l2Flat) = [false, false, false, false, false, true, false] ++
      (List.range 18).flatMap (fun g => xChainBits (c (.n (Sig.xvGrp + g)))) ++ List.replicate 32 true := by
  have e2 : (List.range 18).flatMap (fun g => xF (.n (Sig.xvGrp + g)) (c (.n (Sig.xvGrp + g)))) =
      (List.range 18).flatMap (fun g => xChainBits (c (.n (Sig.xvGrp + g)))) :=
    Sig.flatMap_congr' fun g hg => xF_grp (List.mem_range.mp hg) _
  have e3 : (List.range 4).flatMap (fun w => xF (.n (Sig.xvWin + w)) (c (.n (Sig.xvWin + w)))) =
      List.replicate 32 true := by
    rw [Sig.flatMap_congr' fun w hw => xF_win (List.mem_range.mp hw) _]; rfl
  rw [flagsA_chosenA l2Flat l2_flagsOk (by rw [l2_matches]; exact hc), l2_pieces, ← e2, ← e3]
  rfl

/-- **The groups' flags are the chains' digits below `3`.** -/
theorem chainBits_digits (ρ : Sig.XName → E) :
    (List.range 18).flatMap (fun g => xChainBits (Sig.xArm ρ g)) =
      (List.range 72).map fun i => decide (Sig.xDigit ρ i < 3) := by
  rw [show (72 : ℕ) = 4 * 18 from rfl, Sig.map_eq_flatMap, ← Sig.flatMap_range_mul 4 _ 18]
  refine Sig.flatMap_congr' fun g _ => ?_
  rw [xChainBits, Sig.map_eq_flatMap]
  refine Sig.flatMap_congr' fun j hj => ?_
  have hj := List.mem_range.mp hj
  rw [Sig.xDigit, show (4 * g + j) / 4 = g by omega, show (4 * g + j) % 4 = j by omega]

/-! ## Filling -/

theorem assignL_map_true {α : Type} (S : String) (g : α → List E) :
    ∀ l : List α, assignL (l.map g) (l.map fun _ => ((S, []), true)) = l.map fun x => (S, g x)
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.map_cons, assignL, List.headD_cons, List.tail_cons, assignL_map_true S g l]; rfl

theorem count_flags {α : Type} (S : String) (q : α → Bool) (g : α → List E) :
    ∀ l : List α, ((l.map fun x => ((S, ([] : List E)), q x)).map Prod.snd).count true =
      (l.flatMap fun x => if q x then [g x] else []).length
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.map_cons, List.count_cons, List.flatMap_cons, List.length_append,
      count_flags S q g l]
    cases q x
    · show _ + 0 = 0 + _; omega
    · show _ + 1 = 1 + _; omega

theorem popsMatch_map {α : Type} {f g : α → Pop} :
    ∀ {l : List α}, (∀ x ∈ l, PopMatch (f x) (g x)) → PopsMatch (l.map f) (l.map g)
  | [], _ => trivial
  | x :: _, h => ⟨h x List.mem_cons_self, popsMatch_map fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem calls_atoms : ∀ as : List Atom, calls (as.map Ev.atom) = []
  | [] => rfl
  | _ :: as => calls_atoms as

/-- Every entry `xhFe` gives is a value's two cells. -/
theorem xhFe_ne {ρ : Sig.XName → E} {sig : LeanXmss.SignatureFields} : ∀ e ∈ xhFe ρ sig, e ≠ [] := by
  intro e he h
  subst h
  simp only [xhFe, Sig.xFe, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range, List.mem_map]
    at he
  rcases he with (h | ⟨i, -, hi⟩) | ⟨z, -, hz⟩
  · have := Sig.valueCells_length sig.randomizer; rw [← h] at this; cases this
  · split at hi
    · have := Sig.valueCells_length (xhValD sig i)
      rw [← List.mem_singleton.mp hi] at this; cases this
    · cases hi
  · have := Sig.valueCells_length (xhSibD sig z); rw [hz] at this; cases this

theorem xhFe_length (ρ : Sig.XName → E) (sig : LeanXmss.SignatureFields) :
    (xhFe ρ sig).length =
      1 + ((List.range 72).flatMap fun i => if Sig.xDigit ρ i < 3 then [Prover.valueCells (xhValD sig i)] else []).length
        + 32 := by
  simp only [xhFe, Sig.xFe, List.length_append, List.length_singleton, List.length_map, List.length_range]

/-- **The chains' hints, muted**, over `range`. -/
theorem freeMute_chains (sig : LeanXmss.SignatureFields) :
    Sig.freeMute Sig.xFreeStreams ((List.finRange LeanXmss.chainCount).map fun i ↦
      ("wots_chain", Prover.valueCells (sig.chainValues i))) = (List.range 72).map fun _ => ("wots_chain", []) := by
  simp (config := { decide := true }) only [Sig.freeMute, List.map_map, Function.comp_def, Sig.xFreeStreams,
    List.contains_cons, List.contains_nil, ↓reduceIte]

theorem freeMute_sibs (sig : LeanXmss.SignatureFields) :
    Sig.freeMute Sig.xFreeStreams ((List.finRange LeanXmss.logLifetime).map fun l ↦
      ("lx_sib", Prover.valueCells (sig.authenticationPath l))) = (List.range 32).map fun _ => ("lx_sib", []) := by
  simp (config := { decide := true }) only [Sig.freeMute, List.map_map, Function.comp_def, Sig.xFreeStreams,
    List.contains_cons, List.contains_nil, ↓reduceIte]

theorem chains_range (sig : LeanXmss.SignatureFields) :
    (List.finRange LeanXmss.chainCount).map (fun i ↦ ("wots_chain", Prover.valueCells (sig.chainValues i))) =
      (List.range 72).map fun i => ("wots_chain", Prover.valueCells (xhValD sig i)) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  change _ = ("wots_chain", Prover.valueCells (xhValD sig i.val))
  unfold xhValD
  split
  · rfl
  · next h => exact absurd i.isLt h

theorem sibs_range (sig : LeanXmss.SignatureFields) :
    (List.finRange LeanXmss.logLifetime).map (fun l ↦ ("lx_sib", Prover.valueCells (sig.authenticationPath l))) =
      (List.range 32).map fun z => ("lx_sib", Prover.valueCells (xhSibD sig z)) := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  change _ = ("lx_sib", Prover.valueCells (xhSibD sig i.val))
  unfold xhSibD
  split
  · rfl
  · next h => exact absurd i.isLt h

/-! ## The honest node -/

/-- **`main_loop2`'s own filled entries on the honest run**: on the valuation `verify_lean_xmss_complete` gives, the
block before the self-call has its free atoms after their hints with nonempty entries of `xhFe` (before any events
but atoms), sets up no call, and fills its entries, from `xhFe`'s first, into a list matching the raw index's entry
then the signature's hints. -/
theorem l2_fillsOwn {rd : Reader} {σ0 σ' : Val} {pk : LeanXmss.PublicKeyFields} {m : HashSig.Message}
    {sig : LeanXmss.SignatureFields} {p r : E} (hσ' : σ' = Sig.xPatch σ0 (Sig.xHonest rd.read pk m sig p))
    {es1 : List Ev} (hw1 : walk σ' l2Flat = .fall es1)
    (hp1 : evPops rd σ' es1 = [("raw_index", [r])] ++ Sig.xmssPops pk m sig ++ []) :
    (∀ T : List Ev, (∀ e ∈ T, ∀ a, e ≠ .atom a) → FreeAdjL (xhFe (xMap.rho σ') sig) 0 (es1 ++ T)) ∧
      calls es1 = [] ∧
      ∃ OF, PopsMatch OF (("raw_index", [r]) :: Prover.xmssHints pk m sig) ∧
        ∀ (Dk : ℕ → List MarkE) (n : ℕ),
          (evMEL rd σ' (xhFe (xMap.rho σ') sig) Dk n 0 es1).filterMap MarkE.fill = OF := by
  set ρH := Sig.xHonest rd.read pk m sig p with hρH
  set ρ := xMap.rho σ' with hρ
  -- the selectors' words
  have hv : ∀ k t, (k, t) ∈ Sig.xWitTerms → σ' (.n k) = t.eval ρH := by
    intro k t hk
    have hb : Sig.xLo ≤ k ∧ k < Sig.xHi := by simpa using List.all_eq_true.mp Sig.x_terms_range _ hk
    rw [hσ', Sig.xPatch, ite_eq_left ⟨rfl, rfl, hb.1, hb.2⟩]
    exact Sig.termsOk_sound Sig.x_terms ρH hk
  set c : V → ℕ := fun x => Sig.logG (σ' x) 256 with hcdef
  have hgrp : ∀ g < 18, σ' (.n (Sig.xvGrp + g)) = ofK (addressOfIndex (Sig.xhByte pk m sig g)) ∧
      ρ (.grp g) = σ' (.n (Sig.xvGrp + g)) := by
    intro g hg
    refine ⟨by rw [hv _ _ (Sig.mem_grp hg)]; exact LeanVM.Guest.Value.gen_pow_eq_ofK _, ?_⟩
    rw [hv _ _ (Sig.mem_grp hg), hρ, hσ', rho_xPatch (by simp [Sig.xKNames]; omega)]
    rfl
  have hwin : ∀ w < 4, σ' (.n (Sig.xvWin + w)) = ofK (addressOfIndex (Sig.xhWin sig w)) := fun w hw => by
    rw [hv _ _ (Sig.mem_win hw)]; exact LeanVM.Guest.Value.gen_pow_eq_ofK _
  have hm : ∀ q ∈ Sig.xMatchVals, c q.1 < q.2 ∧ σ' q.1 = ofK (addressOfIndex (c q.1)) := by
    intro q hq
    simp only [Sig.xMatchVals, List.mem_append, List.mem_map, List.mem_range] at hq
    rcases hq with ⟨g, hg, rfl⟩ | ⟨w, hw, rfl⟩
    · have e := (hgrp g hg).1
      have hc : c (.n (Sig.xvGrp + g)) = Sig.xhByte pk m sig g := Sig.logG_eq (Sig.xhByte_lt g) (by norm_num) e
      exact ⟨by rw [hc]; exact Sig.xhByte_lt g, by rw [hc]; exact e⟩
    · have e := hwin w hw
      have hc : c (.n (Sig.xvWin + w)) = Sig.xhWin sig w := Sig.logG_eq (Sig.xhWin_lt w) (by norm_num) e
      exact ⟨by rw [hc]; exact Sig.xhWin_lt w, by rw [hc]; exact e⟩
  have hm' : ∀ q ∈ topMatchesF l2Flat, c q.1 < q.2 ∧ σ' q.1 = ofK (addressOfIndex (c q.1)) := by
    rw [l2_matches]; exact hm
  have hes : es1 = (chosenA c l2Flat).map Ev.atom := by
    rw [walk_chosenA l2Flat l2_flagsOk hm'] at hw1
    exact (Out.fall.inj hw1).symm
  subst hes
  have hadj := adjA_chosenA (c := c) l2Flat l2_flagsOk fun q hq => (hm' q hq).1
  have hc_arm : ∀ g < 18, c (.n (Sig.xvGrp + g)) = Sig.xArm ρ g := fun g hg => by
    show Sig.logG _ 256 = Sig.logG _ 256
    rw [(hgrp g hg).2]
  -- the flags
  have hfl : flagsA (chosenA c l2Flat) = [false, false, false, false, false, true, false] ++
      ((List.range 72).map fun i => decide (Sig.xDigit ρ i < 3)) ++ List.replicate 32 true := by
    have e : (List.range 18).flatMap (fun g => xChainBits (c (.n (Sig.xvGrp + g)))) =
        (List.range 18).flatMap (fun g => xChainBits (Sig.xArm ρ g)) :=
      Sig.flatMap_congr' fun g hg => by rw [hc_arm g (List.mem_range.mp hg)]
    rw [l2_flags fun q hq => (hm q hq).1, e, chainBits_digits]
  -- the hints
  obtain ⟨e1, e2, e3, e4, e6, hH⟩ : ∃ e1 e2 e3 e4 e6, Prover.xmssHints pk m sig =
      [("lx_claim", e1), ("lx_index", e2), ("lx_windows", e3), ("lx_stream", e4),
        ("lx_rand", Prover.valueCells sig.randomizer), ("lx_digits", e6)] ++
      (List.finRange LeanXmss.chainCount).map (fun i ↦ ("wots_chain", Prover.valueCells (sig.chainValues i))) ++
      (List.finRange LeanXmss.logLifetime).map fun l ↦ ("lx_sib", Prover.valueCells (sig.authenticationPath l)) :=
    ⟨_, _, _, _, _, rfl⟩
  have hpops : evPops rd σ' ((chosenA c l2Flat).map Ev.atom) =
      [("raw_index", [r]), ("lx_claim", e1), ("lx_index", e2), ("lx_windows", e3), ("lx_stream", e4),
        ("lx_rand", []), ("lx_digits", e6)] ++ ((List.range 72).map fun _ => ("wots_chain", [])) ++
        (List.range 32).map fun _ => ("lx_sib", []) := by
    rw [hp1, Sig.xmssPops, hH, Sig.freeMute_append, Sig.freeMute_append, freeMute_chains, freeMute_sibs,
      List.append_nil]
    simp (config := { decide := true }) only [Sig.freeMute, Sig.xFreeStreams, List.map_cons, List.map_nil,
      List.contains_cons, List.contains_nil, ↓reduceIte]
    rfl
  have hfe : xhFe ρ sig = [Prover.valueCells sig.randomizer] ++
      ((List.range 72).flatMap fun i => if decide (Sig.xDigit ρ i < 3) then [Prover.valueCells (xhValD sig i)] else [])
      ++ (List.range 32).map (fun z => Prover.valueCells (xhSibD sig z)) := by
    simp only [xhFe, Sig.xFe, decide_eq_true_eq]
  set OF : List Pop := [("raw_index", [r]), ("lx_claim", e1), ("lx_index", e2), ("lx_windows", e3),
      ("lx_stream", e4), ("lx_rand", Prover.valueCells sig.randomizer), ("lx_digits", e6)] ++
      ((List.range 72).map fun i => ("wots_chain",
        if decide (Sig.xDigit ρ i < 3) then Prover.valueCells (xhValD sig i) else [])) ++
      (List.range 32).map (fun z => ("lx_sib", Prover.valueCells (xhSibD sig z))) with hOF
  have hrep : List.replicate 32 true = (List.range 32).map (fun _ => true) := by
    rw [List.map_const', List.length_range]
  have hcnt : (((List.range 72).map fun i => (("wots_chain", ([] : List E)), decide (Sig.xDigit ρ i < 3))).map
      Prod.snd).count true = ((List.range 72).flatMap fun i =>
        if decide (Sig.xDigit ρ i < 3) then [Prover.valueCells (xhValD sig i)] else []).length :=
    count_flags "wots_chain" _ _ _
  have hassign : assignL (xhFe ρ sig) (popsFA rd σ' (chosenA c l2Flat)) = OF := by
    rw [popsFA_zip, hpops, hfl, hfe, List.zip_append (by simp), List.zip_append (by simp), zip_map_map, hrep,
      zip_map_map]
    rw [assignL_append _ _ _ _ (by rw [List.map_append, List.count_append, hcnt, List.length_append]; rfl),
      assignL_append [Prover.valueCells sig.randomizer] _ _ _ (by rfl), assignL_flatMap, assignL_map_true]
    rfl
  -- the count of free atoms
  have hcount : ((chosenA c l2Flat).filter Atom.isFree).length = (xhFe ρ sig).length := by
    rw [free_count none _ hadj, headFree_chosen l2Flat l2_flagsOk (fun q hq => (hm' q hq).1), l2_nextTop, hfl, hfe]
    simp only [List.count_append, List.length_append, List.length_singleton, List.length_map, List.length_range,
      List.count_replicate_self]
    rw [show ((List.range 72).map fun i => decide (Sig.xDigit ρ i < 3)) =
      ((List.range 72).map fun i => (("wots_chain", ([] : List E)), decide (Sig.xDigit ρ i < 3))).map Prod.snd by
        rw [List.map_map]; rfl, hcnt]
    have h7 : List.count true [false, false, false, false, false, true, false] = 1 := rfl
    have h0 : (if false = true then 1 else 0) = 0 := rfl
    omega
  refine ⟨fun T hT => freeAdjL_atoms hT hadj fun j hj => ?_, calls_atoms _, OF, ?_, fun Dk n => ?_⟩
  · rw [hcount, Nat.zero_add] at *
    rw [List.getD_eq_getElem _ _ hj]
    exact xhFe_ne _ (List.getElem_mem hj)
  · rw [hH, chains_range, sibs_range, ← List.cons_append, ← List.cons_append, hOF]
    refine PopsMatch.append (PopsMatch.append (PopsMatch.refl _) (popsMatch_map fun i _ => ?_))
      (popsMatch_map fun z _ => .inl rfl)
    split
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl, Sig.valueCells_length _⟩
  · rw [fills_atoms _ n 0 hadj, List.drop_zero, hassign]

end
end LeanVM.Guest.B1.Main

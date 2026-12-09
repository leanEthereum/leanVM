/-
  LeanVM.Guest.B1.Main.SlFills

  `sp_layer`'s filled entries on a call's honest valuation: its free `KECCAK`s follow their hints, and its entries
  filled with its layer's values are its counter's cells, its stream and digits, its chains' values, its siblings.
-/

module

public import LeanVM.Guest.B1.Main.SphKO
public import LeanVM.Guest.B1.Main.XmssFills
import LeanVM.Guest.B1.Sig.PopsKit
import LeanVM.Guest.B1.Sig.SpLayerLinks4
import LeanVM.Guest.Value.Bits
import LeanVM.KernelRfl
import Mathlib.Data.List.GetD
-- Read by the decided facts; it also keeps `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.sp_layer.Core

/-!
# `sp_layer`'s filled entries

`sp_layer`'s body is `slFlat`, atoms and `match`es of atom arms (`sl_flagsOk`, decided), then its return. A digit
group's arm `k` flags its four chains' hints by `xChainBits k`, the window's arm its eight siblings' hints; the
counter's hint is flagged. So at the arms a call takes its entries are flagged by the counter, each chain whose digit
is below `3` and every sibling (`sl_flags`).

`sl_fillsOwn`: on iteration `j`'s call of layer `L`'s honest valuation, the path's free atoms follow their hints with
nonempty entries of `slFeD` (`FreeAdjL`), the path sets up no call, and its entries fill into `slFillPops`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value (gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

variable {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}

/-- `sp_layer`'s body before its return. -/
noncomputable def slFlat : List Stmt := (fn% «sp_layer»).body.dropLast

/-- `sp_layer`'s returned values. -/
noncomputable def slRs : List V :=
  match (fn% «sp_layer»).body.getLast? with
  | some (.ret rs) => rs
  | _ => []

theorem sl_body : (fn% «sp_layer»).body = slFlat ++ [.ret slRs] := by kernel_rfl

/-- **The flags of `sp_layer`'s arms**: a digit group's its chains', the window's its eight siblings'. -/
def slF (x : V) (k : ℕ) : List Bool :=
  if Sig.slvGrp ≤ x.idx ∧ x.idx < Sig.slvGrp + 18 then xChainBits k
  else if x.idx = Sig.slvWin then List.replicate 8 true else []

/-- `slFlat`'s flags in pieces: the counter's (flagged), the stream's and digits', the groups', the window's. -/
def slPiecesE : List (List Bool ⊕ V) :=
  [.inl [true], .inl [false], .inl [false]] ++ (List.range 18).map (fun g => .inr (.n (Sig.slvGrp + g))) ++
    [.inr (.n Sig.slvWin)]

/-- `slFlat`'s `match`es: the groups', the window's. -/
def slMatchVals : List (V × ℕ) :=
  (List.range 18).map (fun g => (.n (Sig.slvGrp + g), 256)) ++ [(.n Sig.slvWin, 256)]

theorem sl_flagsOk : flagsOkP slF none slFlat = true := by decide +kernel

theorem sl_pieces : piecesP slFlat = slPiecesE := by decide +kernel

theorem sl_matches : topMatchesF slFlat = slMatchVals := by decide +kernel

theorem sl_nextTop : nextTop slFlat = false := by decide +kernel

theorem slF_grp {g : ℕ} (hg : g < 18) (k : ℕ) : slF (.n (Sig.slvGrp + g)) k = xChainBits k := by
  unfold slF
  rw [show (V.n (Sig.slvGrp + g)).idx = Sig.slvGrp + g from rfl]
  split_ifs with h1
  · rfl
  all_goals exfalso; omega

theorem slF_win (k : ℕ) : slF (.n Sig.slvWin) k = List.replicate 8 true := by
  have h : Sig.slvWin < Sig.slvGrp := by decide
  unfold slF
  rw [show (V.n Sig.slvWin).idx = Sig.slvWin from rfl]
  split_ifs with h1 h2
  · exfalso; omega
  · rfl
  · exact absurd rfl h2

/-- **`slFlat`'s flags at the arms `c` takes**: the counter's, each group's chains', every sibling's. -/
theorem sl_flags {c : V → ℕ} (hc : ∀ q ∈ slMatchVals, c q.1 < q.2) :
    flagsA (chosenA c slFlat) = [true, false, false] ++
      (List.range 18).flatMap (fun g => xChainBits (c (.n (Sig.slvGrp + g)))) ++ List.replicate 8 true := by
  have e2 : (List.range 18).flatMap (fun g => slF (.n (Sig.slvGrp + g)) (c (.n (Sig.slvGrp + g)))) =
      (List.range 18).flatMap (fun g => xChainBits (c (.n (Sig.slvGrp + g)))) :=
    Sig.flatMap_congr' fun g hg => slF_grp (List.mem_range.mp hg) _
  rw [flagsA_chosenA slFlat sl_flagsOk (by rw [sl_matches]; exact hc), sl_pieces, ← e2]
  simp only [slPiecesE, evalP, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.flatMap_map, slF_win]
  rfl

/-! ## The honest call -/

/-- **Iteration `j`'s call of layer `L`'s filled entries**: its counter's cells, its stream and digits, each chain's
value whose digit is below `3` (none otherwise), its eight siblings. -/
noncomputable def slFillPops (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) (L : Sphincs.Layer) :
    List Pop :=
  ("sp_ctr", ctrCells (D.sig j) L) :: Sig.spLayerWit (D.pk j) (D.msg j) (D.sig j) L.val ++
    ((List.range 72).map fun i => ("wots_chain",
      if decide (Sig.xDigit (Sig.slMap.rho (slHon D rd j L.val)) i < 3) then
        Prover.valueCells (slChainD (D.sig j) L i) else [])) ++
    (List.range 8).map fun r => ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) L r))

theorem ctrCells_length (sig : Sphincs.SignatureFields) (L : Sphincs.Layer) : (ctrCells sig L).length = 2 := by
  simp [ctrCells, Prover.cellsOfBytes, HashSig.bigEndianBytes]

/-- Every entry `slFeD` gives is two cells. -/
theorem slFeD_ne {sig : Sphincs.SignatureFields} {L : Sphincs.Layer} {σ : Val} : ∀ e ∈ slFeD sig L σ, e ≠ [] := by
  intro e he h
  subst h
  simp only [slFeD, Sig.slFe, List.mem_append, List.mem_singleton, List.mem_flatMap, List.mem_range, List.mem_map]
    at he
  rcases he with (h | ⟨i, -, hi⟩) | ⟨z, -, hz⟩
  · have := ctrCells_length sig L; rw [← h] at this; cases this
  · split at hi
    · have := Sig.valueCells_length (slChainD sig L i)
      rw [← List.mem_singleton.mp hi] at this; cases this
    · cases hi
  · have := Sig.valueCells_length (Sphincs.Verification.layerPath sig L z); rw [hz] at this; cases this

/-- **`sp_layer`'s own filled entries at iteration `j`'s call of layer `L`**: its path is atoms whose free ones follow
their hints with nonempty entries of `slFeD`, it sets up no call, and its entries fill into `slFillPops`. -/
theorem sl_fillsOwn (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) (L : Sphincs.Layer)
    {es : List Ev} {vs : List V} (hw : walk (slHon D rd j L.val) (fn% «sp_layer»).body = .ret es vs)
    (hp : evPops rd (slHon D rd j L.val) es = Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) L.val) :
    FreeAdjL (slFeD (D.sig j) L (slHon D rd j L.val)) 0 es ∧ calls es = [] ∧
      ∀ (Dk : ℕ → List MarkE) (n : ℕ),
        (evMEL rd (slHon D rd j L.val) (slFeD (D.sig j) L (slHon D rd j L.val)) Dk n 0 es).filterMap MarkE.fill =
          slFillPops D rd j L := by
  set σ := slHon D rd j L.val with hσ
  set ρ := Sig.slMap.rho σ with hρ
  set c : V → ℕ := fun x => Sig.logG (σ x) 256 with hcdef
  have hρs := slHon_rho D rd j L
  -- the selectors' words
  have hown : ∀ {x : Sig.XName} {k : ℕ}, (x, k) ∈ slKOwners → σ (.n k) = ρ x := fun hk =>
    (LeanVM.Guest.Fast.owns_rho Sig.sl_distinct σ (slKOwners_of hk).1).symm
  have hgrpm : ∀ g < 18, (Sig.XName.grp g, Sig.slvGrp + g) ∈ slKOwners := fun g hg =>
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_range.mpr hg, rfl⟩))
  have hlb : ∀ g, (Sig.shData (D.pk j) (D.msg j) (D.sig j)).lbyte L.val g < 256 := fun g => by
    rw [Sig.sl_lbyte]; exact Sig.shLByte_lt _ _
  have hgrp : ∀ g < 18, σ (.n (Sig.slvGrp + g)) = gen ^ (Sig.shData (D.pk j) (D.msg j) (D.sig j)).lbyte L.val g := by
    intro g hg
    rw [hown (hgrpm g hg)]
    exact hρs (.grp g) (by simp [Sig.slKNames]; omega)
  have hwin : σ (.n Sig.slvWin) = gen ^ (Sig.shData (D.pk j) (D.msg j) (D.sig j)).byte (38 - L.val) := by
    rw [hown (show (Sig.XName.win 0, Sig.slvWin) ∈ slKOwners by simp [slKOwners])]
    exact hρs (.win 0) (by simp [Sig.slKNames])
  have hm : ∀ q ∈ slMatchVals, c q.1 < q.2 ∧ σ q.1 = ofK (addressOfIndex (c q.1)) := by
    intro q hq
    simp only [slMatchVals, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hq
    rcases hq with ⟨g, hg, rfl⟩ | rfl
    · have hc : c (.n (Sig.slvGrp + g)) = (Sig.shData (D.pk j) (D.msg j) (D.sig j)).lbyte L.val g := by
        show Sig.logG _ 256 = _
        rw [hgrp g hg]; exact Sig.logG_gen_pow_256 (hlb g)
      exact ⟨by rw [hc]; exact hlb g, by rw [hc, hgrp g hg]; exact gen_pow_eq_ofK _⟩
    · have hb : (Sig.shData (D.pk j) (D.msg j) (D.sig j)).byte (38 - L.val) < 256 := Sig.shByte_lt _
      have hc : c (.n Sig.slvWin) = (Sig.shData (D.pk j) (D.msg j) (D.sig j)).byte (38 - L.val) := by
        show Sig.logG _ 256 = _
        rw [hwin]; exact Sig.logG_gen_pow_256 hb
      exact ⟨by rw [hc]; exact hb, by rw [hc, hwin]; exact gen_pow_eq_ofK _⟩
  have hm' : ∀ q ∈ topMatchesF slFlat, c q.1 < q.2 ∧ σ q.1 = ofK (addressOfIndex (c q.1)) := by
    rw [sl_matches]; exact hm
  have hw1 := walk_chosenA (c := c) slFlat sl_flagsOk hm'
  have hwb : walk σ (fn% «sp_layer»).body = .ret ((chosenA c slFlat).map Ev.atom) slRs := by
    rw [sl_body, walk_append_fall' _ hw1]
    simp [walk, walk1, Out.seq, Out.pre]
  rw [hwb] at hw
  cases hw
  have hadj := adjA_chosenA (c := c) slFlat sl_flagsOk fun q hq => (hm' q hq).1
  have hc_arm : ∀ g < 18, c (.n (Sig.slvGrp + g)) = Sig.xArm ρ g := fun g hg => by
    show Sig.logG _ 256 = Sig.logG _ 256
    rw [← hown (hgrpm g hg)]
  -- the flags
  have hfl : flagsA (chosenA c slFlat) = [true, false, false] ++
      ((List.range 72).map fun i => decide (Sig.xDigit ρ i < 3)) ++ List.replicate 8 true := by
    have e : (List.range 18).flatMap (fun g => xChainBits (c (.n (Sig.slvGrp + g)))) =
        (List.range 18).flatMap (fun g => xChainBits (Sig.xArm ρ g)) :=
      Sig.flatMap_congr' fun g hg => by rw [hc_arm g (List.mem_range.mp hg)]
    rw [sl_flags fun q hq => (hm q hq).1, e, chainBits_digits]
  -- the entries
  have hpops : evPops rd σ ((chosenA c slFlat).map Ev.atom) = [("sp_ctr", [])] ++
      Sig.spLayerWit (D.pk j) (D.msg j) (D.sig j) L.val ++
      ((List.range 72).map fun _ => ("wots_chain", [])) ++ (List.range 8).map fun _ => ("sp_sib", []) := by
    rw [hp, Sig.spLayerPops, List.map_const', List.map_const', List.length_range, List.length_range]
    rfl
  have hfe : slFeD (D.sig j) L σ = [ctrCells (D.sig j) L] ++
      ((List.range 72).flatMap fun i => if decide (Sig.xDigit ρ i < 3) then
        [Prover.valueCells (slChainD (D.sig j) L i)] else []) ++
      (List.range 8).map (fun r => Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) L r)) := by
    simp only [slFeD, Sig.slFe, decide_eq_true_eq]
    rfl
  have hrep : List.replicate 8 true = (List.range 8).map (fun _ => true) := by
    rw [List.map_const', List.length_range]
  have hcnt : (((List.range 72).map fun i => (("wots_chain", ([] : List E)), decide (Sig.xDigit ρ i < 3))).map
      Prod.snd).count true = ((List.range 72).flatMap fun i =>
        if decide (Sig.xDigit ρ i < 3) then [Prover.valueCells (slChainD (D.sig j) L i)] else []).length :=
    count_flags "wots_chain" _ _ _
  have hassign : assignL (slFeD (D.sig j) L σ) (popsFA rd σ (chosenA c slFlat)) = slFillPops D rd j L := by
    rw [popsFA_zip, hpops, hfl, hfe, List.zip_append (by simp [Sig.spLayerWit]),
      List.zip_append (by simp [Sig.spLayerWit]),
      zip_map_map, hrep, zip_map_map]
    rw [assignL_append _ _ _ _ (by rw [List.map_append, List.count_append, hcnt, List.length_append]; rfl),
      assignL_append [ctrCells (D.sig j) L] _ _ _ (by rfl), assignL_flatMap, assignL_map_true]
    rfl
  -- the count of free atoms
  have hcount : ((chosenA c slFlat).filter Atom.isFree).length = (slFeD (D.sig j) L σ).length := by
    rw [free_count none _ hadj, headFree_chosen slFlat sl_flagsOk (fun q hq => (hm' q hq).1), sl_nextTop, hfl, hfe]
    simp only [List.count_append, List.length_append, List.length_singleton, List.length_map, List.length_range,
      List.count_replicate_self]
    rw [show ((List.range 72).map fun i => decide (Sig.xDigit ρ i < 3)) =
      ((List.range 72).map fun i => (("wots_chain", ([] : List E)), decide (Sig.xDigit ρ i < 3))).map Prod.snd by
        rw [List.map_map]; rfl, hcnt]
    have h3 : List.count true [true, false, false] = 1 := rfl
    have h0 : (if false = true then 1 else 0) = 0 := rfl
    omega
  refine ⟨?_, calls_atoms _, fun Dk n => ?_⟩
  · have h := freeAdjL_atoms (fe := slFeD (D.sig j) L σ) (i := 0) (T := []) (fun _ h => absurd h List.not_mem_nil)
      hadj fun i hi => by
        rw [hcount, Nat.zero_add] at *
        rw [List.getD_eq_getElem _ _ hi]
        exact slFeD_ne _ (List.getElem_mem hi)
    rwa [List.append_nil] at h
  · rw [fills_atoms _ n 0 hadj, List.drop_zero, hassign]

end
end LeanVM.Guest.B1.Main

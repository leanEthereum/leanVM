/-
  LeanVM.Guest.B1.Sig.SphincsKeccakF

  `main_loop3`'s free `KECCAK`s take, in order, each FORS tree's secret's and siblings' entries, then the top
  tree's two siblings' (`KeccakExactAtF`).
-/

module

public import LeanVM.Guest.B1.Sig.SphincsKeccak
public import LeanVM.Guest.B1.Sig.XmssKeccakF
import LeanVM.Guest.B1.Sig.SphincsLinks2
import LeanVM.Guest.B1.Common.Find

/-!
# `main_loop3`'s hinted values

`main_loop3`'s free `KECCAK`s are, for each FORS tree `ch`, its leaf's `start` row (the secret) and its nodes
(the siblings), in its two windows' arms, and the top tree's two nodes (`v0`, `v1`). Its key commands give them
their entries (`sphincs_cmds_okF`, `sphEss`), flattened `sphFe` (`sphEss_flatten`): the entries its free atoms
take in event order (`main_loop3_keccakExactF`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.Value.Keccak
open LeanVM.Prover.Exec (hintedValue)

@[expose] public section

variable {rd : Reader} {ρ : SphName → E} {P : Sphincs.PublicParameter} {idx : Sphincs.Index}
  {secs : ℕ → Vector UInt8 18} {fsib : ℕ → ℕ → Vector UInt8 18} {Sl : KeccakState} {v0 v1 : Vector UInt8 18}

theorem spNodeFlags_free (l : Bool) (s : ℕ) : (spNodeFlags l s).free = true := by
  cases l <;> simp [spNodeFlags, KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.free]

theorem spNodeFlags_enc (l : Bool) (s : ℕ) : (spNodeFlags l s).enc = false := by
  cases l <;> simp [spNodeFlags, KeccakFlags.ofBits, KeccakFlagBits.valid]

theorem spTopFlags_free (l : Bool) (s j : ℕ) : (spTopFlags l s j).free = true := by
  cases l <;> simp [spTopFlags, KeccakFlags.ofBits, KeccakFlagBits.valid, KeccakFlagBits.free]

theorem spTopFlags_enc (l : Bool) (s j : ℕ) : (spTopFlags l s j).enc = false := by
  cases l <;> simp [spTopFlags, KeccakFlags.ofBits, KeccakFlagBits.valid]

theorem spKeyFlagsB_free (b : ℕ) : (spKeyFlagsB b).free = false := by
  unfold spKeyFlagsB KeccakFlags.ofBits; cases (b % 2 == 0) <;> rfl

theorem filter_spAccCmds (s k : ℕ) : (spAccCmds s k).filter cmdKey = [] :=
  List.filter_eq_nil_iff.mpr fun c hc => by simp [spAccCmds_key s k c hc]

/-! ## A FORS tree -/

/-- The entries of FORS tree `ch`'s low window: its secret's, then its first `spHalf` siblings'. -/
def lowEnts (eSec : ℕ → List E) (eF : ℕ → ℕ → List E) (ch : ℕ) : List (List (List E)) :=
  [eSec ch] :: (List.range' 1 spHalf).map fun z => [eF ch (z - 1)]

/-- The entries of FORS tree `ch`'s high window: its last `spHalf` siblings'. -/
def highEnts (eF : ℕ → ℕ → List E) (ch : ℕ) : List (List (List E)) :=
  (List.range' (spHalf + 1) spHalf).map fun z => [eF ch (z - 1)]

/-- **FORS tree `ch`'s low window gives its secret's and siblings' entries.** -/
theorem spForsLow_okF (h : SphK rd ρ P idx secs fsib Sl v0 v1) {ch : ℕ} (hch : ch < spTrees)
    {eSec : ℕ → List E} {eF : ℕ → ℕ → List E}
    (hS : hintedValue ((eSec ch).getD 0 0) ((eSec ch).getD 1 0) 18 = some (secs ch))
    (hF : ∀ z < spHeight, hintedValue ((eF ch z).getD 0 0) ((eF ch z).getD 1 0) 18 = some (fsib ch z)) :
    COkF rd ρ (.match_ (.v (.fw (2 * ch))) ((List.range spArms).map (spForsLow ch)))
      (lowEnts eSec eF ch).flatten := by
  simp only [COkF]
  intro j hj hx
  have hj' : j < spArms := by simpa using hj
  have hk : spFw ρ (2 * ch) = j := logG_eq hj' spArms_le hx
  rw [getElem_map_range]
  refine ⟨lowEnts eSec eF ch, ?_, rfl⟩
  rw [spForsLow, List.cons_append, List.filter_cons, List.filter_append, filter_spAccCmds, List.append_nil,
    List.filter_eq_self.mpr (by intro c hc; obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc; rfl)]
  simp only [cmdKey, ↓reduceIte, lowEnts]
  refine .cons ?_ (forall₂_map fun z hz => ?_)
  · have t := spSecret_okV (rd := rd) hch h.qp0 h.base (h.fwLt _ (by omega)) (h.fwLt _ (by omega)) (h.fh ch hch)
      (secs ch) (fsib ch) (h.forsTok ch hch 0 (by simp only [spHeight]; omega))
    rw [spSecretCmd_eq, hk] at t
    exact kOkF_of_v18 (by decide) (by decide) hS t
  · obtain ⟨hz1, hz2⟩ : 1 ≤ z ∧ z < 1 + spHalf := List.mem_range'_1.mp hz
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    have hz' : z' < spHeight := by simp only [spHeight, spHalf] at hz2 ⊢; omega
    have t := spForsSib_okV hch h.qp0 h.c0 h.base (h.fwLt _ (by omega)) (h.fwLt _ (by omega)) (h.fh ch hch)
      (secs ch) (fsib ch) hz' (h.forsTok ch hch z' hz') (fun hz'' => h.forsTok ch hch (z' + 1) hz'')
      (fun he => by rw [he]; exact h.forsRoot ch hch)
    rw [spForsSibCmd_low ρ (by omega), hk] at t
    exact kOkF_of_v18 (spNodeFlags_free _ _) (spNodeFlags_enc _ _) (hF z' hz') t

/-- **FORS tree `ch`'s high window gives its last siblings' entries.** -/
theorem spForsHigh_okF (h : SphK rd ρ P idx secs fsib Sl v0 v1) {ch : ℕ} (hch : ch < spTrees)
    {eF : ℕ → ℕ → List E}
    (hF : ∀ z < spHeight, hintedValue ((eF ch z).getD 0 0) ((eF ch z).getD 1 0) 18 = some (fsib ch z)) :
    COkF rd ρ (.match_ (.v (.fw (2 * ch + 1))) ((List.range spArms).map (spForsHigh ch)))
      (highEnts eF ch).flatten := by
  simp only [COkF]
  intro j hj hx
  have hj' : j < spArms := by simpa using hj
  have hk : spFw ρ (2 * ch + 1) = j := logG_eq hj' spArms_le hx
  rw [getElem_map_range]
  refine ⟨highEnts eF ch, ?_, rfl⟩
  rw [spForsHigh, List.filter_append, List.filter_cons, filter_spAccCmds,
    List.filter_eq_self.mpr (by intro c hc; simp only [List.mem_map] at hc; obtain ⟨z, -, rfl⟩ := hc; split <;> rfl)]
  simp only [cmdKey, Bool.false_eq_true, ↓reduceIte, List.append_nil, highEnts]
  refine forall₂_map fun z hz => ?_
  obtain ⟨hz1, hz2⟩ : spHalf + 1 ≤ z ∧ z < spHalf + 1 + spHalf := List.mem_range'_1.mp hz
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  have hz' : z' < spHeight := by simp only [spHeight, spHalf] at hz2 ⊢; omega
  have t := spForsSib_okV hch h.qp0 h.c0 h.base (h.fwLt _ (by omega)) (h.fwLt _ (by omega)) (h.fh ch hch)
    (secs ch) (fsib ch) hz' (h.forsTok ch hch z' hz') (fun hz'' => h.forsTok ch hch (z' + 1) hz'')
    (fun he => by rw [he]; exact h.forsRoot ch hch)
  have hv := hF z' hz'
  by_cases htop : z' + 1 = spHeight
  · have e : z' = spHeight - 1 := by omega
    subst e
    rw [spForsSibCmd_top, hk] at t
    simp only [htop, ↓reduceIte]
    exact kOkF_of_v18 (spTopFlags_free _ _ _) (spTopFlags_enc _ _ _) hv t
  · rw [spForsSibCmd_mid ρ (by simp only [spHalf] at hz1 ⊢; omega) (by omega), hk] at t
    simp only [htop, ↓reduceIte]
    exact kOkF_of_v18 (spNodeFlags_free _ _) (spNodeFlags_enc _ _) hv t

/-! ## The top tree -/

/-- **The top window gives its two siblings' entries.** -/
theorem spTop_okF (h : SphK rd ρ P idx secs fsib Sl v0 v1) {e0 e1 : List E}
    (h0 : hintedValue (e0.getD 0 0) (e0.getD 1 0) 18 = some v0)
    (h1 : hintedValue (e1.getD 0 0) (e1.getD 1 0) 18 = some v1) :
    COkF rd ρ (.match_ (.v (.win 3)) ((List.range 256).map spTopArm)) [e0, e1] := by
  simp only [COkF]
  intro j hj hx
  have hj' : j < 256 := by simpa using hj
  have ht : spTopH ρ = j := logG_eq hj' (by norm_num) hx
  have h9 := h.top9
  have h10 := h.top10
  rw [ht] at h9 h10
  rw [getElem_map_range]
  refine ⟨[[e0], [e1]], ?_, rfl⟩
  simp only [spTopArm, List.filter_cons, cmdKey, ↓reduceIte, Bool.false_eq_true, List.filter_nil]
  exact .cons (kOkF_of_v18 (spNodeFlags_free _ _) (spNodeFlags_enc _ _) h0 (spTop9_okV h.qp2 h.tIn v0 h9))
    (.cons (kOkF_of_v18 (spTopFlags_free _ _ _) (spTopFlags_enc _ _ _) h1 (spTop10_okV h.qp2 h.c0 v0 v1 h9 h10))
      .nil)

/-! ## `verify_lean_sphincs` -/

/-- **The entries of `verify_lean_sphincs`'s key commands**: none for the prologue's rows, each FORS tree's
windows', none for the FORS key's rows and the layers' calls, the top window's. -/
def sphEss (eSec : ℕ → List E) (eF : ℕ → ℕ → List E) (e0 e1 : List E) : List (List (List E)) :=
  [[], [], []] ++ (List.range spTrees).flatMap (fun ch => [(lowEnts eSec eF ch).flatten, (highEnts eF ch).flatten]) ++
    spForsKey.map (fun _ => []) ++ [[], [], []] ++ [[e0, e1]]

/-- **The entries `main_loop3`'s free `KECCAK`s take**, in event order: each FORS tree's secret's and siblings',
the top tree's two siblings'. -/
def sphFe (eSec : ℕ → List E) (eF : ℕ → ℕ → List E) (e0 e1 : List E) : List (List E) :=
  (List.range spTrees).flatMap (fun ch => eSec ch :: (List.range spHeight).map (eF ch)) ++ [e0, e1]

theorem lowHigh_flatten (eSec : ℕ → List E) (eF : ℕ → ℕ → List E) (ch : ℕ) :
    (lowEnts eSec eF ch).flatten ++ (highEnts eF ch).flatten = eSec ch :: (List.range spHeight).map (eF ch) := by
  have hs : ∀ (s n : ℕ), ((List.range' s n).map fun z => [eF ch (z - 1)]).flatten =
      (List.range' s n).map fun z => eF ch (z - 1) := fun s n => flatten_map_single _ _
  rw [lowEnts, highEnts, List.flatten_cons, hs, hs, List.cons_append, List.nil_append, List.cons_append,
    ← List.map_append, show spHalf + 1 = 1 + spHalf from Nat.add_comm _ _, List.range'_append_1,
    List.range_eq_range', show spHeight = spHalf + spHalf from rfl]
  congr 1

theorem sphEss_flatten (eSec : ℕ → List E) (eF : ℕ → ℕ → List E) (e0 e1 : List E) :
    (sphEss eSec eF e0 e1).flatten = sphFe eSec eF e0 e1 := by
  rw [sphEss, sphFe, List.flatten_append, List.flatten_append, List.flatten_append, List.flatten_append,
    flatten_flatMap', flatten_map_nil]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append, lowHigh_flatten]

/-- **`verify_lean_sphincs`'s key commands give their entries**, at names satisfying `SphK`, the entries'
values its secrets, FORS siblings and top siblings. -/
theorem sphincs_cmds_okF (h : SphK rd ρ P idx secs fsib Sl v0 v1) {eSec : ℕ → List E} {eF : ℕ → ℕ → List E}
    {e0 e1 : List E}
    (hS : ∀ ch < spTrees, hintedValue ((eSec ch).getD 0 0) ((eSec ch).getD 1 0) 18 = some (secs ch))
    (hF : ∀ ch < spTrees, ∀ z < spHeight,
      hintedValue ((eF ch z).getD 0 0) ((eF ch z).getD 1 0) 18 = some (fsib ch z))
    (h0 : hintedValue (e0.getD 0 0) (e0.getD 1 0) 18 = some v0)
    (h1 : hintedValue (e1.getD 0 0) (e1.getD 1 0) 18 = some v1) :
    List.Forall₂ (COkF rd ρ) (sphincsRef.filter cmdKey) (sphEss eSec eF e0 e1) := by
  rw [sphincsRef_key, spPrologue_key, spLayers_key, sphEss]
  refine List.rel_append (List.rel_append (List.rel_append (List.rel_append ?_ ?_) ?_) ?_) ?_
  · exact .cons (kOkF_nonfree (by decide)) (.cons (kOkF_nonfree (by decide)) (.cons (kOkF_nonfree (by decide)) .nil))
  · refine forall₂_flatMap fun ch hch => ?_
    have hch := List.mem_range.mp hch
    exact .cons (spForsLow_okF h hch (hS ch hch) (hF ch hch)) (.cons (spForsHigh_okF h hch (hF ch hch)) .nil)
  · refine List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun c hc => ?_)
    rw [spForsKey_eq'] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact kOkF_nonfree (by decide)
    · obtain ⟨b, -, rfl⟩ := List.mem_map.mp hc
      exact kOkF_nonfree (spKeyFlagsB_free b)
  · exact .cons rfl (.cons rfl (.cons rfl .nil))
  · exact .cons (spTop_okF h h0 h1) .nil

/-! ## `main_loop3` -/

/-- `main_loop3`'s check: no `ret`, no `dispatch`, none before it. -/
theorem l3_shapeF : (Stmt.noRetList sphSeg && sphSeg.all notDispatch &&
    ((fn% «main_loop3»).body.take sphPP).all notDispatch) = true := by
  decide +kernel

/-- **`main_loop3`'s `KECCAK`s are exact, its free ones with the entries `sphFe`**: on a node whose path holds on
a reader `rdm` of the memory, whose names' words satisfy `SphK` on the table of `rd`, the entries' values its
secrets, FORS siblings and top siblings. -/
theorem main_loop3_keccakExactF {rdm : Reader} {σ : Val} {es : List Ev} {vs : List V}
    (hw : walk σ (fn% «main_loop3»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (h : SphK rd (sphMap.rho σ) P idx secs fsib Sl v0 v1) {eSec : ℕ → List E} {eF : ℕ → ℕ → List E}
    {e0 e1 : List E}
    (hS : ∀ ch < spTrees, hintedValue ((eSec ch).getD 0 0) ((eSec ch).getD 1 0) 18 = some (secs ch))
    (hF : ∀ ch < spTrees, ∀ z < spHeight,
      hintedValue ((eF ch z).getD 0 0) ((eF ch z).getD 1 0) 18 = some (fsib ch z))
    (h0 : hintedValue (e0.getD 0 0) (e0.getD 1 0) 18 = some v0)
    (h1 : hintedValue (e1.getD 0 0) (e1.getD 1 0) 18 = some v1) :
    KeccakExactAtF coreProgram rd fn_idx% «main_loop3» σ (sphFe eSec eF e0 e1) := by
  refine ⟨main_loop3_keccakExact hw hes h, ?_⟩
  have hev : (Memory.Tree.node fn_idx% «main_loop3» σ [] []).events coreProgram = es := by
    unfold Tree.events
    simp only [Tree.name, Tree.val, find_main_loop3_k, hw]
  rw [hev, ← sphEss_flatten]
  obtain ⟨hflat, h0', h2, hnr, -⟩ := l3_shape
  have hsh := l3_shapeF
  simp only [Bool.and_eq_true] at hsh
  obtain ⟨⟨hnrS, hdS⟩, hdP⟩ := hsh
  have hb := holdsList_of_ret hw hes False
  have hb2 : Stmt.HoldsList (fun _ _ _ => True) rdm σ (sphSeg ++ (fn% «main_loop3»).body.drop sphEndPos) False
      fun _ => True := by
    have := hb
    rw [l3_split, holdsList_append, holdsList_noRet _ hnr] at this
    exact this.2
  have hK0 : sphMap.Known σ 0 :=
    ⟨fun _ _ => Map.rho_owner (m := sphMap) sph_distinct σ, fun k hk => by simp at hk⟩
  obtain ⟨hK, -⟩ := Map.uses_fwd (m := sphMap) sph_pre.1 hK0
  have hb' : Stmt.HoldsList (fun _ _ _ => True) rdm σ
      ((cutAt sphCuts sphSeg).flatten ++ (fn% «main_loop3»).body.drop sphEndPos) False fun _ => True := by
    rw [flatten_cutAt]; exact hb2
  have f := segs_link sphK0 _ _ (segsLink_of sphN _ _ _ (by rw [length_cutAt]; rfl)
    (by rw [length_cutAt]; rfl) fun _ hi => sph_piece_seg hi) hK hb'
  rw [flatten_cutAt, flatten_cutAt] at f
  have hok := sphincs_cmds_okF h hS hF h0 h1
  have hsplit := l3_split
  rw [← List.append_assoc] at hsplit
  rw [hsplit] at hflat hw
  rw [List.all_append] at hflat
  simp only [Bool.and_eq_true] at hflat
  refine freeOk_of_walk hflat.1 (by rw [List.all_append, hdP, hdS]; rfl)
    (by rw [noRetList_append, hnr, hnrS]; rfl) hflat.2 h2 hw
    (by rw [List.filter_append, h0', List.nil_append]; exact f) hok

end
end LeanVM.Guest.B1.Sig

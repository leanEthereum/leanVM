/-
  LeanVM.Guest.B1.Main.SphFills

  `main_loop3`'s own filled entries on an iteration's honest valuation: its free `KECCAK`s follow their hints, and its
  entries, its calls' spliced in, fill into the raw index, the check's witness entries, the FORS secrets and siblings,
  the layers' and the top layer's last two siblings.
-/

module

public import LeanVM.Guest.B1.Main.SphFlat
import LeanVM.Guest.B1.Sig.PopsKit
import Mathlib.Data.List.GetD

/-!
# `main_loop3`'s filled entries

`l3_fillsOwn`: on iteration `j`'s honest valuation, the block before the self-call (`l3_path`: `l3FA`, the calls,
`l3M1`, `l3M2`, `l3FB`) has its free atoms after their hints with nonempty entries of `sphFeD`, and its entries fill
into `l3OF0`, the calls' fills, `l3OF1` (`l3_pops`: `l3FA` pops the raw index, the witness entries before the FORS
trees, the roots and the FORS trees' hinted values, `l3FB` the top layer's last two siblings and `sp_junk`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value (gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.Ref (Tm)

@[expose] public section

variable {nrs Y X nrx cv tb bb : ℕ} {Lin : Layout}

/-! ## The honest iteration -/

/-- **Iteration `j`'s own filled entries before its calls**: the raw index, the check's witness entries before the
FORS trees, the roots, each FORS tree's secret and siblings. -/
noncomputable def l3OF0 (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) : List Pop :=
  ("sp_raw_index", [gen ^ D.slot j]) :: Sig.spPrePops (D.pk j) (D.msg j) (D.sig j) ++
    (Sig.spRootsPop (D.pk j) (D.msg j) (D.sig j) :: (List.range Sig.spTrees).flatMap fun ch =>
      ("sp_fors", Prover.valueCells (shSecD (D.sig j) ch)) ::
        (List.range Sig.spHeight).map fun z => ("sp_fors", Prover.valueCells (shFsibD (D.sig j) ch z)))

/-- **Iteration `j`'s own filled entries after its calls**: the top layer's last two siblings, `sp_junk`. -/
noncomputable def l3OF1 (D : RawSData nrs Y X nrx cv tb bb Lin) (j : ℕ) : List Pop :=
  [("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) 2 8)),
    ("sp_sib", Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) 2 9)),
    Sig.spJunkPop (D.pk j) (D.msg j) (D.sig j)]

/-- Call `l`'s event. -/
noncomputable abbrev l3Ev (l : ℕ) : Ev := .call (l3CallOf l).f (l3CallOf l).args (l3CallOf l).rets

theorem walk_call {σ : Val} {f : FnId} {a r : List V} {ss : List Stmt} {es : List Ev} (h : walk σ ss = .fall es) :
    walk σ (.call f a r :: ss) = .fall (.call f a r :: es) := by
  rw [walk, h]
  rfl

/-- The FORS trees' entries. -/
noncomputable def forsFe (sig : Sphincs.SignatureFields) : List (List E) :=
  (List.range Sig.spTrees).flatMap fun ch =>
    Prover.valueCells (shSecD sig ch) :: (List.range Sig.spHeight).map fun z => Prover.valueCells (shFsibD sig ch z)

theorem forsFe_length (sig : Sphincs.SignatureFields) : (forsFe sig).length = 308 := by
  simp [forsFe, List.length_flatMap]
  rfl

theorem sphFeD_eq (sig : Sphincs.SignatureFields) : sphFeD sig = forsFe sig ++
    [Prover.valueCells (Sphincs.Verification.layerPath sig 2 8),
      Prover.valueCells (Sphincs.Verification.layerPath sig 2 9)] :=
  rfl

/-- **The filled entries of atoms then an entered call**: the atoms', the callee's, the rest's. -/
theorem evMEL_atoms_call {rd : Reader} {σ : Val} {fe : List (List E)} {Dk : ℕ → List MarkE} (as : List Atom)
    {f : FnId} {a r : List V} (R : List Ev) (n i : ℕ) :
    evMEL rd σ fe Dk n i (as.map Ev.atom ++ .call f a r :: R) = evMEL rd σ fe Dk n i (as.map Ev.atom) ++
      (Dk n ++ evMEL rd σ fe Dk (n + 1) (i + (freeAtoms (as.map Ev.atom)).length) R) := by
  rw [evMEL_append (B := .call f a r :: R) rfl, calls_atoms, List.length_nil, Nat.add_zero, evMEL_call]

/-- Every entry of `sphFeD` is two cells. -/
theorem sphFeD_len (sig : Sphincs.SignatureFields) : ∀ e ∈ sphFeD sig, e.length = 2 := by
  intro e he
  simp only [sphFeD_eq, forsFe, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false] at he
  rcases he with ⟨ch, -, rfl | ⟨z, -, rfl⟩⟩ | rfl | rfl <;> exact Sig.valueCells_length _

theorem sphFeD_ne (sig : Sphincs.SignatureFields) {k : ℕ} (hk : k < 310) : (sphFeD sig).getD k [] ≠ [] := by
  have hl : (sphFeD sig).length = 310 := by rw [sphFeD_eq, List.length_append, forsFe_length]; rfl
  rw [List.getD_eq_getElem _ _ (by omega)]
  intro h
  have := sphFeD_len sig _ (List.getElem_mem (by omega : k < (sphFeD sig).length))
  rw [h] at this
  cases this

theorem nextFree_noAtom {T : List Ev} (hT : ∀ e ∈ T, ∀ a, e ≠ .atom a) : nextFree T = false := by
  rcases T with _ | ⟨e, T⟩
  · rfl
  · cases e with
    | atom a => exact absurd rfl (hT _ List.mem_cons_self a)
    | _ => rfl

theorem freeAdjL_call {fe : List (List E)} {i : ℕ} {f : FnId} {a r : List V} {R : List Ev}
    (hR : FreeAdjL fe i R) (hn : nextFree R = false) : FreeAdjL fe i (.call f a r :: R) :=
  freeAdjL_append (A := [.call f a r]) (freeAdjL_noAtom fun e he x => by
    rw [List.mem_singleton] at he; rw [he]; exact fun h => by cases h)
    (by rw [show (freeAtoms [Ev.call f a r]).length = 0 from rfl, Nat.add_zero]; exact hR) hn

theorem freeAdjL_atoms_append {fe : List (List E)} {i : ℕ} {as : List Atom} {R : List Ev}
    (hX : FreeAdjL fe i (as.map Ev.atom)) (hc : (freeAtoms (as.map Ev.atom)).length = 0) (hR : FreeAdjL fe i R)
    (hn : nextFree R = false) : FreeAdjL fe i (as.map Ev.atom ++ R) :=
  freeAdjL_append hX (by rw [hc, Nat.add_zero]; exact hR) hn

theorem forsFe_map (sig : Sphincs.SignatureFields) : (forsFe sig).map (fun e => ("sp_fors", e)) =
    (List.range Sig.spTrees).flatMap fun ch => ("sp_fors", Prover.valueCells (shSecD sig ch)) ::
      (List.range Sig.spHeight).map fun z => ("sp_fors", Prover.valueCells (shFsibD sig ch z)) := by
  simp [forsFe, List.map_flatMap, Function.comp_def]

/-- Iteration `j`'s selectors' arms: each `match`'s selector's word's exponent. -/
noncomputable def l3c (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) (x : V) : ℕ :=
  Sig.logG (l3Hon D rd j x) 256

/-- **Iteration `j`'s FORS windows take arms within their counts.** -/
theorem l3_selsA (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) :
    ∀ q ∈ topMatchesF l3FA, l3c D rd j q.1 < q.2 ∧ l3Hon D rd j q.1 = ofK (addressOfIndex (l3c D rd j q.1)) := by
  have hD := Sig.shData_ok (verify_j D hj)
  intro q hq
  rw [l3_matchesA] at hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi := List.mem_range.mp hi
  have ha := hD.arm_lt i
  have hfw : l3Hon D rd j (.n (Sig.sphvFw + i)) = gen ^ (Sig.shData (D.pk j) (D.msg j) (D.sig j)).arm i :=
    l3_sel (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))
  have hc : l3c D rd j (.n (Sig.sphvFw + i)) = (Sig.shData (D.pk j) (D.msg j) (D.sig j)).arm i := by
    rw [l3c, hfw]
    exact Sig.logG_gen_pow_256 (by omega)
  exact ⟨by rw [hc]; exact ha, by rw [hc, hfw]; exact gen_pow_eq_ofK _⟩

/-- **Iteration `j`'s top window takes an arm within its count.** -/
theorem l3_selsB (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) :
    ∀ q ∈ topMatchesF l3FB, l3c D rd j q.1 < q.2 ∧ l3Hon D rd j q.1 = ofK (addressOfIndex (l3c D rd j q.1)) := by
  have hD := Sig.shData_ok (verify_j D hj)
  intro q hq
  rw [l3_matchesB, List.mem_singleton] at hq
  subst hq
  have hb := hD.byte_lt 35
  have hw3 : l3Hon D rd j (.n (Sig.sphvWin + 3)) = gen ^ (Sig.shData (D.pk j) (D.msg j) (D.sig j)).byte 35 :=
    l3_sel (List.mem_append_right _ (List.mem_singleton_self _))
  have hc : l3c D rd j (.n (Sig.sphvWin + 3)) = (Sig.shData (D.pk j) (D.msg j) (D.sig j)).byte 35 := by
    rw [l3c, hw3]
    exact Sig.logG_gen_pow_256 hb
  exact ⟨by rw [hc]; exact hb, by rw [hc, hw3]; exact gen_pow_eq_ofK _⟩

theorem l3_selsM1 (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) :
    ∀ q ∈ topMatchesF l3M1, l3c D rd j q.1 < q.2 ∧ l3Hon D rd j q.1 = ofK (addressOfIndex (l3c D rd j q.1)) := by
  rw [l3_matchesM.1]; intro q hq; cases hq

theorem l3_selsM2 (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) (j : ℕ) :
    ∀ q ∈ topMatchesF l3M2, l3c D rd j q.1 < q.2 ∧ l3Hon D rd j q.1 = ofK (addressOfIndex (l3c D rd j q.1)) := by
  rw [l3_matchesM.2]; intro q hq; cases hq

/-- **Iteration `j`'s path through the block before its self-call**: the blocks' chosen atoms around its calls. -/
theorem l3_path (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) :
    walk (l3Hon D rd j) (l3PreT ++ Sig.sphSeg ++ l3PostA) = .fall ((chosenA (l3c D rd j) l3FA).map Ev.atom ++
      l3Ev 0 :: ((chosenA (l3c D rd j) l3M1).map Ev.atom ++ l3Ev 1 :: ((chosenA (l3c D rd j) l3M2).map Ev.atom ++
        l3Ev 2 :: (chosenA (l3c D rd j) l3FB).map Ev.atom))) := by
  have wA := walk_chosenA (σ := l3Hon D rd j) l3FA l3_okA (l3_selsA D rd hj)
  have wM1 := walk_chosenA (σ := l3Hon D rd j) l3M1 l3_okM1 (l3_selsM1 D rd j)
  have wM2 := walk_chosenA (σ := l3Hon D rd j) l3M2 l3_okM2 (l3_selsM2 D rd j)
  have wB := walk_chosenA (σ := l3Hon D rd j) l3FB l3_okB (l3_selsB D rd hj)
  have h2 := walk_append_fall' (l3CallS 2 :: l3FB) wM2
  rw [walk_call wB] at h2
  have h1 := walk_append_fall' (l3CallS 1 :: (l3M2 ++ l3CallS 2 :: l3FB)) wM1
  rw [walk_call h2] at h1
  have h0 := walk_append_fall' (l3CallS 0 :: (l3M1 ++ l3CallS 1 :: (l3M2 ++ l3CallS 2 :: l3FB))) wA
  rw [walk_call h1, ← l3_split] at h0
  exact h0

/-- **Iteration `j`'s entries**: `l3FA` pops the raw index, the witness entries before the FORS trees, the roots, the
FORS trees' hinted values; `l3FB` the top layer's last two siblings and `sp_junk`. -/
theorem l3_pops (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs)
    (hsp : splice rd (l3Hon D rd j) ((chosenA (l3c D rd j) l3FA).map Ev.atom ++ l3Ev 0 ::
      ((chosenA (l3c D rd j) l3M1).map Ev.atom ++ l3Ev 1 :: ((chosenA (l3c D rd j) l3M2).map Ev.atom ++
        l3Ev 2 :: (chosenA (l3c D rd j) l3FB).map Ev.atom)))
      [Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1,
        Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] =
      ("sp_raw_index", [gen ^ D.slot j]) :: Sig.spSegPops (D.pk j) (D.msg j) (D.sig j)) :
    evPops rd (l3Hon D rd j) ((chosenA (l3c D rd j) l3FA).map Ev.atom) =
      (("sp_raw_index", [gen ^ D.slot j]) :: Sig.spPrePops (D.pk j) (D.msg j) (D.sig j) ++
        [Sig.spRootsPop (D.pk j) (D.msg j) (D.sig j)]) ++ List.replicate 308 ("sp_fors", []) ∧
    evPops rd (l3Hon D rd j) ((chosenA (l3c D rd j) l3FB).map Ev.atom) =
      List.replicate 2 ("sp_sib", []) ++ [Sig.spJunkPop (D.pk j) (D.msg j) (D.sig j)] := by
  have hfA := flagsA_chosenA (c := l3c D rd j) l3FA l3_okA fun q hq => (l3_selsA D rd hj q hq).1
  rw [l3_flagsA] at hfA
  have hfM1 : flagsA (chosenA (l3c D rd j) l3M1) = [] := by
    rw [flagsA_chosenA (c := l3c D rd j) l3M1 l3_okM1 fun q hq => (l3_selsM1 D rd j q hq).1, l3_piecesM.1]; rfl
  have hfM2 : flagsA (chosenA (l3c D rd j) l3M2) = [] := by
    rw [flagsA_chosenA (c := l3c D rd j) l3M2 l3_okM2 fun q hq => (l3_selsM2 D rd j q hq).1, l3_piecesM.2]; rfl
  have hlenA : (evPops rd (l3Hon D rd j) ((chosenA (l3c D rd j) l3FA).map Ev.atom)).length = 317 := by
    rw [← popsFA_fst, List.length_map, ← List.length_map (f := Prod.snd), popsFA_snd, hfA]
    simp only [List.length_append, List.length_replicate]
  rw [splice_atoms_call, splice_atoms_call, splice_atoms_call, splice_nil_of_calls _ (calls_atoms _),
    evPops_noFlags hfM1, evPops_noFlags hfM2] at hsp
  rw [List.nil_append, List.nil_append] at hsp
  have hseg : ("sp_raw_index", [gen ^ D.slot j]) :: Sig.spSegPops (D.pk j) (D.msg j) (D.sig j) =
      ((("sp_raw_index", [gen ^ D.slot j]) :: Sig.spPrePops (D.pk j) (D.msg j) (D.sig j) ++
        [Sig.spRootsPop (D.pk j) (D.msg j) (D.sig j)]) ++ List.replicate 308 ("sp_fors", [])) ++
      (Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0 ++ (Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1 ++
        (Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2 ++
          (List.replicate 2 ("sp_sib", []) ++ [Sig.spJunkPop (D.pk j) (D.msg j) (D.sig j)])))) := by
    rw [Sig.spSegPops, show Sig.spTrees * (Sphincs.forsTreeHeight + 1) = 308 from rfl]
    simp only [List.cons_append, List.append_assoc, List.nil_append]
  rw [hseg] at hsp
  obtain ⟨hpA, hrest⟩ := List.append_inj hsp (by
    rw [hlenA]
    simp only [Sig.spPrePops, List.length_cons, List.length_append, List.length_replicate, List.length_nil])
  exact ⟨hpA, by simpa only [List.append_cancel_left_eq] using hrest⟩

/-- **`main_loop3`'s own filled entries at iteration `j`'s honest valuation**: the block before the self-call has its
free atoms after their hints with nonempty entries of `sphFeD` (before any events but atoms), and its entries, its
calls' spliced in, fill into `l3OF0`, the calls' fills, `l3OF1`. -/
theorem l3_fillsOwn (D : RawSData nrs Y X nrx cv tb bb Lin) (rd : Reader) {j : ℕ} (hj : j < nrs) {es1 : List Ev}
    (hw1 : walk (l3Hon D rd j) (l3PreT ++ Sig.sphSeg ++ l3PostA) = .fall es1)
    (hsp : splice rd (l3Hon D rd j) es1 [Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 0,
      Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 1, Sig.spLayerPops (D.pk j) (D.msg j) (D.sig j) 2] =
      ("sp_raw_index", [gen ^ D.slot j]) :: Sig.spSegPops (D.pk j) (D.msg j) (D.sig j)) :
    (∀ T : List Ev, (∀ e ∈ T, ∀ a, e ≠ .atom a) → FreeAdjL (sphFeD (D.sig j)) 0 (es1 ++ T)) ∧
      ∀ Dk : ℕ → List MarkE, (evMEL rd (l3Hon D rd j) (sphFeD (D.sig j)) Dk 0 0 es1).filterMap MarkE.fill =
        l3OF0 D j ++ ((Dk 0).filterMap MarkE.fill ++ ((Dk 1).filterMap MarkE.fill ++
          ((Dk 2).filterMap MarkE.fill ++ l3OF1 D j))) := by
  rw [l3_path D rd hj] at hw1
  cases hw1
  obtain ⟨hpA, hpB⟩ := l3_pops D rd hj hsp
  have hfA := flagsA_chosenA (c := l3c D rd j) l3FA l3_okA fun q hq => (l3_selsA D rd hj q hq).1
  rw [l3_flagsA] at hfA
  have hfB := flagsA_chosenA (c := l3c D rd j) l3FB l3_okB fun q hq => (l3_selsB D rd hj q hq).1
  rw [l3_flagsB] at hfB
  have hfM1 : flagsA (chosenA (l3c D rd j) l3M1) = [] := by
    rw [flagsA_chosenA (c := l3c D rd j) l3M1 l3_okM1 fun q hq => (l3_selsM1 D rd j q hq).1, l3_piecesM.1]; rfl
  have hfM2 : flagsA (chosenA (l3c D rd j) l3M2) = [] := by
    rw [flagsA_chosenA (c := l3c D rd j) l3M2 l3_okM2 fun q hq => (l3_selsM2 D rd j q hq).1, l3_piecesM.2]; rfl
  have hadjA := adjA_chosenA (c := l3c D rd j) l3FA l3_okA fun q hq => (l3_selsA D rd hj q hq).1
  have hadjM1 := adjA_chosenA (c := l3c D rd j) l3M1 l3_okM1 fun q hq => (l3_selsM1 D rd j q hq).1
  have hadjM2 := adjA_chosenA (c := l3c D rd j) l3M2 l3_okM2 fun q hq => (l3_selsM2 D rd j q hq).1
  have hadjB := adjA_chosenA (c := l3c D rd j) l3FB l3_okB fun q hq => (l3_selsB D rd hj q hq).1
  have hhA := headFree_chosen (c := l3c D rd j) l3FA l3_okA fun q hq => (l3_selsA D rd hj q hq).1
  have hhM1 := headFree_chosen (c := l3c D rd j) l3M1 l3_okM1 fun q hq => (l3_selsM1 D rd j q hq).1
  have hhM2 := headFree_chosen (c := l3c D rd j) l3M2 l3_okM2 fun q hq => (l3_selsM2 D rd j q hq).1
  have hhB := headFree_chosen (c := l3c D rd j) l3FB l3_okB fun q hq => (l3_selsB D rd hj q hq).1
  rw [l3_nextTop.1] at hhA
  rw [l3_nextTop.2.1] at hhM1
  rw [l3_nextTop.2.2.1] at hhM2
  rw [l3_nextTop.2.2.2] at hhB
  have hcA' : ((chosenA (l3c D rd j) l3FA).filter Atom.isFree).length = 308 := by
    rw [free_count none _ hadjA, hhA, hfA, List.count_append, List.count_replicate_self, List.count_replicate]
    rfl
  have hcM1' : ((chosenA (l3c D rd j) l3M1).filter Atom.isFree).length = 0 := by
    rw [free_count none _ hadjM1, hhM1, hfM1]; rfl
  have hcM2' : ((chosenA (l3c D rd j) l3M2).filter Atom.isFree).length = 0 := by
    rw [free_count none _ hadjM2, hhM2, hfM2]; rfl
  have hcB : ((chosenA (l3c D rd j) l3FB).filter Atom.isFree).length = 2 := by
    rw [free_count none _ hadjB, hhB, hfB]; rfl
  have hcA : (freeAtoms ((chosenA (l3c D rd j) l3FA).map Ev.atom)).length = 308 := by rw [freeAtoms_atoms]; exact hcA'
  have hcM1 : (freeAtoms ((chosenA (l3c D rd j) l3M1).map Ev.atom)).length = 0 := by
    rw [freeAtoms_atoms]; exact hcM1'
  have hcM2 : (freeAtoms ((chosenA (l3c D rd j) l3M2).map Ev.atom)).length = 0 := by
    rw [freeAtoms_atoms]; exact hcM2'
  refine ⟨fun T hT => ?_, fun Dk => ?_⟩
  · -- the free atoms after their hints
    have hfB := freeAdjL_atoms (fe := sphFeD (D.sig j)) (i := 308) hT hadjB fun k hk =>
      sphFeD_ne (D.sig j) (by rw [hcB] at hk; omega)
    have hfM2 := freeAdjL_atoms (fe := sphFeD (D.sig j)) (i := 308) (T := []) (fun _ h => absurd h List.not_mem_nil)
      hadjM2 fun k hk => by rw [hcM2'] at hk; omega
    have hfM1 := freeAdjL_atoms (fe := sphFeD (D.sig j)) (i := 308) (T := []) (fun _ h => absurd h List.not_mem_nil)
      hadjM1 fun k hk => by rw [hcM1'] at hk; omega
    have hfA := freeAdjL_atoms (fe := sphFeD (D.sig j)) (i := 0) (T := []) (fun _ h => absurd h List.not_mem_nil)
      hadjA fun k hk => sphFeD_ne (D.sig j) (by rw [hcA'] at hk; omega)
    rw [List.append_nil] at hfM2 hfM1 hfA
    have nB := nextFree_atoms_append hhB (nextFree_noAtom hT)
    have h2 := freeAdjL_call (f := (l3CallOf 2).f) (a := (l3CallOf 2).args) (r := (l3CallOf 2).rets) hfB nB
    have hM2 := freeAdjL_atoms_append hfM2 hcM2 h2 rfl
    have h1 := freeAdjL_call (f := (l3CallOf 1).f) (a := (l3CallOf 1).args) (r := (l3CallOf 1).rets) hM2
      (nextFree_atoms_append hhM2 rfl)
    have hM1 := freeAdjL_atoms_append hfM1 hcM1 h1 rfl
    have h0 := freeAdjL_call (f := (l3CallOf 0).f) (a := (l3CallOf 0).args) (r := (l3CallOf 0).rets) hM1
      (nextFree_atoms_append hhM1 rfl)
    have hA := freeAdjL_append hfA (by rw [hcA, Nat.zero_add]; exact h0) rfl
    simpa only [List.append_assoc, List.cons_append] using hA
  · -- the fills
    rw [evMEL_atoms_call, evMEL_atoms_call, evMEL_atoms_call, hcA, hcM1, hcM2]
    simp only [List.filterMap_append, Nat.zero_add, Nat.add_zero]
    rw [fills_atoms _ 0 0 hadjA, fills_atoms _ _ _ hadjM1, fills_atoms _ _ _ hadjM2, fills_atoms _ _ _ hadjB]
    have hpfM : ∀ {as : List Atom}, flagsA as = [] → popsFA rd (l3Hon D rd j) as = [] := fun h => by
      rw [popsFA_zip, h, List.zip_nil_right]
    rw [hpfM hfM1, hpfM hfM2, popsFA_zip, popsFA_zip, hpA, hpB, hfA, hfB]
    have hlen9 : (("sp_raw_index", [gen ^ D.slot j]) :: Sig.spPrePops (D.pk j) (D.msg j) (D.sig j) ++
        [Sig.spRootsPop (D.pk j) (D.msg j) (D.sig j)]).length = 9 := by
      simp [Sig.spPrePops]
    have hz := zip_replicate_right false (("sp_raw_index", [gen ^ D.slot j]) ::
      Sig.spPrePops (D.pk j) (D.msg j) (D.sig j) ++ [Sig.spRootsPop (D.pk j) (D.msg j) (D.sig j)])
    rw [hlen9] at hz
    have hfe308 : (sphFeD (D.sig j)).drop 308 = [Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) 2 8),
        Prover.valueCells (Sphincs.Verification.layerPath (D.sig j) 2 9)] := by
      rw [sphFeD_eq, List.drop_left' (forsFe_length _)]
    rw [List.zip_append (by rw [hlen9, List.length_replicate]), hz, zip_replicate_both, List.drop_zero,
      assignL_false_append, assignL_replicate_true _ _ _ (by rw [sphFeD_eq, List.length_append, forsFe_length]; omega),
      sphFeD_eq, List.take_left' (forsFe_length _), forsFe_map, ← sphFeD_eq, hfe308]
    simp only [assignL, List.append_assoc, List.cons_append, List.nil_append]
    rfl

end
end LeanVM.Guest.B1.Main

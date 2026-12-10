/-
  LeanVM.Guest.B1.Sig.SphincsPops

  `sp_layer` and `verify_lean_sphincs` inline in `main_loop3`: what they pop, from the words of
  names satisfying their commands.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsComplete
public import LeanVM.Guest.B1.Sig.SpLayerLinks
public import LeanVM.Guest.B1.Sig.TopPops
import LeanVM.Guest.B1.Sig.SphincsLinksAll
import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.B1.Sig.SpLayerLinks5
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.sp_layer
-- Read by the decided facts; they also keep `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core
public import LeanVM.Guest.Pack.sp_layer.Core

/-!
# `sp_layer` and `verify_lean_sphincs`, their pops

A block of top-level atoms, `match`es whose arms pop alike and calls (`topOkC`) falls through,
under a valuation taking an arm at each dispatch, popping its items with each call's entries spliced
in (`topOkC_splicePops`, `TopPops`).

`sp_layer`'s body is such a block, then its `return` (`sl_topOk`, decided): it pops its counter's
hinted value, its stream, its stream's last lane and its digit groups, then its chains' hinted
values, one a chain (`slPops`), the names' words (`sl_terms`), on the valuation the link gives its
names' satisfying words (`sp_layer_complete`). `sphSeg` is such a block with three calls
(`sph_topOk`): it pops the claim's cells, the index's pieces and windows, `R`'s hinted value, the
FORS windows and high halves, the roots' stream, the FORS secrets' and nodes' hinted values, then
each layer's entries followed by its path's siblings' hinted values, and the digest's unused lane
(`sphincs_splicePops`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier LeanVM.Guest.Value

@[expose] public section

/-! ## `sp_layer`'s pops -/

/-- Where `sp_layer` hints its stream, its stream's last lane and its digit groups. -/
abbrev slvSt : ℕ := val% «sp_layer» "stream[0]"
abbrev slvLane : ℕ := val% «sp_layer» "lane"
abbrev slvGrp : ℕ := val% «sp_layer» "groups[0]"

/-- `sp_layer`'s items: its counter's hinted value, its stream, its stream's last lane, its digit
groups, then its chains' hinted values. -/
def slItems : List (String × Dest) :=
  [("sp_ctr", .stack []), ("sp_stream", .stack ((List.range 40).map fun k => .n (slvSt + k))),
    ("sp_stream_lane", .stack [.n slvLane]),
    ("sp_digits", .stack ((List.range 18).map fun g => .n (slvGrp + g)))] ++
    List.replicate 36 ("wots_chain", .stack [])

/-- Its dispatches: the groups'. -/
def slMatches : List (V × ℕ) := (List.range 18).map fun g => (.n (slvGrp + g), 256)

/-- The words those values take, as the names' terms. -/
def slTerms : List (ℕ × Tm LName) :=
  (List.range 40).map (fun k => (slvSt + k, .v (.st k))) ++ [(slvLane, .v .lane)] ++
    (List.range 18).map (fun g => (slvGrp + g, .v (.grp g)))

/-- The values a block returns, if it is a `return`. -/
def lastRet : Option Stmt → Option (List V)
  | some (.ret vs) => some vs
  | _ => none

theorem lastRet_eq {x : Option Stmt} {vs : List V} (h : lastRet x = some vs) : x = some (.ret vs) := by
  rcases x with _ | s
  · cases h
  · cases s <;> simp_all [lastRet]

theorem sl_lastRet : (lastRet Fn.«sp_layer».core.body.getLast?).isSome = true := by decide +kernel

theorem sl_topOk : topOkC Fn.«sp_layer».core.body.dropLast = true := by decide +kernel

theorem sl_topItems : topItems Fn.«sp_layer».core.body.dropLast = slItems.map some := by decide +kernel

theorem sl_topMatches : topMatchesC Fn.«sp_layer».core.body.dropLast = slMatches := by decide +kernel

theorem sl_terms : termsOk slMap slTerms = true := by decide +kernel

/-- **`sp_layer`'s entries**, from the names' words: its counter's hinted value, its stream, its
stream's last lane and its digit groups, its chains' hinted values. -/
def slPops (ρ : LName → E) : List Pop :=
  [("sp_ctr", []), ("sp_stream", (List.range 40).map fun k => ρ (.st k)), ("sp_stream_lane", [ρ .lane]),
    ("sp_digits", (List.range 18).map fun g => ρ (.grp g))] ++ List.replicate 36 ("wots_chain", [])

/-- **`sp_layer` pops its entries**: on the words its satisfying names give its values, its body
returns setting up no call and popping `slPops ρ`. -/
theorem sl_pops {rd : Reader} {ρ : LName → E} (hsat : Cmd.SatList rd ρ spLayerRef.body) :
    ∃ es vs, walk (slMap.sig ρ) Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
      evPops rd (slMap.sig ρ) es = slPops ρ := by
  have hv : ∀ k t, (k, t) ∈ slTerms → slMap.sig ρ (.n k) = t.eval ρ := fun _ _ hk => termsOk_sound sl_terms ρ hk
  have hg : ∀ g, 0 ≤ g → g < 18 → Cmd.SatList rd ρ [.match_ (.v (.grp g)) ((List.range 256).map (spGroup g))] := by
    have h := hsat
    simp only [spLayerRef] at h
    rw [Cmd.satList_append, Cmd.satList_append, spGroups, Cmd.satList_append, Cmd.satList_unroll] at h
    exact h.1.2.1
  have hm : ∀ p ∈ slMatches, ∃ k < p.2, k < 2 ^ 64 - 1 ∧ slMap.sig ρ p.1 = ofK (addressOfIndex k) := by
    intro p hp
    simp only [slMatches, List.mem_map, List.mem_range] at hp
    obtain ⟨g, hg18, rfl⟩ := hp
    obtain ⟨i, hi, he, -⟩ := (Cmd.satArms_iff 0 _).mp (hg g (Nat.zero_le _) hg18).1
    simp only [List.length_map, List.length_range] at hi
    refine ⟨i, hi, by omega, ?_⟩
    rw [hv _ (.v (.grp g)) (List.mem_append_right _ (List.mem_map.mpr ⟨g, List.mem_range.mpr hg18, rfl⟩))]
    simpa using he
  have hs := topOkC_splicePops (rd := rd) (σ := slMap.sig ρ) _ [] sl_topOk
    (by rw [sl_topItems, ← List.append_nil (slItems.map some), nCalls_some_append]; rfl)
    (by rw [sl_topMatches]; exact hm)
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp sl_lastRet
  obtain ⟨es, h1, h2, h3⟩ := retPops_of_getLast (lastRet_eq hvs) (fallPops_of_splicePops hs)
  refine ⟨es, vs, h1, h2, h3.trans ?_⟩
  have e1 : ((List.range 40).map fun k => V.n (slvSt + k)).map (slMap.sig ρ) =
      (List.range 40).map fun k => ρ (.st k) := by
    rw [List.map_map]
    exact List.map_congr_left fun k hk =>
      hv _ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, rfl⟩)))
  have e2 : ((List.range 18).map fun g => V.n (slvGrp + g)).map (slMap.sig ρ) =
      (List.range 18).map fun g => ρ (.grp g) := by
    rw [List.map_map]
    exact List.map_congr_left fun g hg =>
      hv _ _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩))
  have e3 : [V.n slvLane].map (slMap.sig ρ) = [ρ .lane] := by
    simp only [List.map_cons, List.map_nil]
    rw [hv _ (.v .lane) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))]
    rfl
  rw [sl_topItems, itemPops_some]
  simp only [slItems, slPops, List.map_append, List.map_cons, List.map_nil, List.map_replicate, itemPop,
    Dest.words, e1, e2]
  rw [← e3]
  rfl

/-- **`sp_layer` is complete, popping its entries**: names satisfying its reference function's
commands give a valuation of its body, the map's (`slMap.sig ρ`), taking the parameters to their
words, under which the body holds, returning the returned terms' words, and returns popping
`slPops ρ`. -/
theorem sp_layer_complete {C : CallRel} {rd : Reader} {ρ : LName → E} (hsat : Cmd.SatList rd ρ spLayerRef.body) :
    ∃ σ : Val, σ = slMap.sig ρ ∧ Fn.«sp_layer».core.params.map σ = spLayerRef.params.map ρ ∧
      Stmt.HoldsList C rd σ Fn.«sp_layer».core.body False (· = spLayerRef.rets.map (Tm.eval ρ)) ∧
      ∃ es vs, walk σ Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧ evPops rd σ es = slPops ρ := by
  obtain ⟨h1, -, h3⟩ := Map.pieces_bwd_at (C := C) (pos := []) (kret := (· = spLayerRef.rets.map (Tm.eval ρ)))
    (Tm.eqbs_sound sl_params.2) (flatten_cutAt _ _).symm (flatten_cutAt _ _).symm sl_pieces rfl hsat rfl sl_calls
  exact ⟨_, rfl, h1, h3, sl_pops hsat⟩

/-! ## `verify_lean_sphincs`'s pops -/

/-- Where `verify_lean_sphincs` hints the index's pieces and windows, the FORS windows, their high
halves, the roots and the digest's unused lane. -/
abbrev sphvIdx : ℕ := val% «main_loop3» "hx[0]"
abbrev sphvWin : ℕ := val% «main_loop3» "wins[0]"
abbrev sphvFw : ℕ := val% «main_loop3» "fw[0]"
abbrev sphvFh : ℕ := val% «main_loop3» "fh[0]"
abbrev sphvRoot : ℕ := val% «main_loop3» "roots[0]"
abbrev sphvJunk : ℕ := val% «main_loop3» "junk"

/-- A witness hint into the `n` frame cells from `base`. -/
def stackRun (s : String) (base n : ℕ) : String × Dest :=
  (s, .stack ((List.range n).map fun i => .n (base + i)))

/-- `verify_lean_sphincs`'s top-level items before its calls: the witness hints up to the roots',
`R`'s hinted value among them, then the FORS secrets' and nodes' hinted values. -/
def sphPreItems : List (String × Dest) :=
  [stackRun "sp_claim" sphLo 8, stackRun "sp_index" sphvIdx 5, stackRun "sp_index_windows" sphvWin 5,
    ("sp_rand", .stack []), stackRun "sp_fors_windows" sphvFw (2 * spTrees),
    stackRun "sp_fors_index" sphvFh spTrees, stackRun "sp_roots" sphvRoot 18] ++
    List.replicate (spTrees * (2 * spHalf + 1)) ("sp_fors", .stack [])

/-- A path window's siblings' hinted values. -/
def sibItems (n : ℕ) : List (Option (String × Dest)) := List.replicate n (some ("sp_sib", .stack []))

/-- `verify_lean_sphincs`'s top-level items and calls: each layer's call, then its path's siblings;
the digest's unused lane last. -/
def sphItems : List (Option (String × Dest)) :=
  sphPreItems.map some ++ [none] ++ sibItems 5 ++ [none] ++ sibItems 5 ++ [none] ++ sibItems 18 ++
    [some (stackRun "sp_junk" sphvJunk 1)]

/-- Its top-level dispatches: the FORS windows', then the index windows'. -/
def sphMatchVals : List (V × ℕ) :=
  (List.range (2 * spTrees)).map (fun i => (.n (sphvFw + i), spArms)) ++
    [(.n sphvWin, 256), (.n (sphvWin + 1), 32), (.n (sphvWin + 2), 8), (.n (sphvWin + 3), 256),
      (.n (sphvWin + 4), 256)]

/-- The words the hinted values take, as the names' terms, by hint. -/
def sphTermsL : List (List (ℕ × Tm SphName)) :=
  [(List.range 8).map (fun i => (sphLo + i, .v (.c i))), (List.range 5).map (fun j => (sphvIdx + j, .v (.hx j))),
    (List.range 5).map (fun v => (sphvWin + v, .v (.win v))),
    (List.range (2 * spTrees)).map (fun i => (sphvFw + i, .v (.fw i))),
    (List.range spTrees).map (fun c => (sphvFh + c, .v (.fh c))),
    (List.range 18).map (fun j => (sphvRoot + j, .v (.root j))),
    (List.range 1).map (fun _ => (sphvJunk, .v .junk))]

/-- The words the hinted values take. -/
def sphTerms : List (ℕ × Tm SphName) := sphTermsL.flatten

theorem sph_topOk : topOkC sphSeg = true := by decide +kernel

theorem sph_topItems : topItems sphSeg = sphItems := by decide +kernel

theorem sph_topMatches : topMatchesC sphSeg = sphMatchVals := by decide +kernel

theorem sph_terms : termsOk sphMap sphTerms = true := by decide +kernel

theorem sph_terms_range : (sphTerms.all fun p => sphLo ≤ p.1 && p.1 < sphHi) = true := by decide

/-- A path window's siblings' entries. -/
def sibPops (n : ℕ) : List Pop := List.replicate n ("sp_sib", [])

/-- **The entries `verify_lean_sphincs` pops** from the names' words, the layers' `k0`, `k1`, `k2`
spliced in. -/
def sphSegPopsOf (ρ : SphName → E) (k0 k1 k2 : List Pop) : List Pop :=
  [("sp_claim", (List.range 8).map fun i => ρ (.c i)), ("sp_index", (List.range 5).map fun j => ρ (.hx j)),
    ("sp_index_windows", (List.range 5).map fun v => ρ (.win v)), ("sp_rand", []),
    ("sp_fors_windows", (List.range (2 * spTrees)).map fun i => ρ (.fw i)),
    ("sp_fors_index", (List.range spTrees).map fun c => ρ (.fh c)),
    ("sp_roots", (List.range 18).map fun j => ρ (.root j))] ++
    (List.replicate (spTrees * (2 * spHalf + 1)) ("sp_fors", []) ++
      (k0 ++ (sibPops 5 ++ (k1 ++ (sibPops 5 ++ (k2 ++ (sibPops 18 ++
        [("sp_junk", (List.range 1).map fun _ => ρ .junk)])))))))

theorem sph_mem {j : ℕ} (hj : j < sphTermsL.length) {a : ℕ × Tm SphName} (ha : a ∈ sphTermsL[j]) : a ∈ sphTerms :=
  List.mem_flatten.mpr ⟨_, List.getElem_mem hj, ha⟩

/-- The index windows' arm counts. -/
def sphWinArms (j : ℕ) : ℕ := if j = 1 then 32 else if j = 2 then 8 else 256

/-- **`verify_lean_sphincs` pops its witness hints, its calls' entries spliced in**: under a
valuation agreeing below `sphHi` with `sphPatch σ ρ`, the dispatches each taking an arm, the
statements fall through popping `sphSegPopsOf ρ k0 k1 k2` for the calls' entries `k0`, `k1`, `k2`. -/
theorem sphincs_splicePops {rd : Reader} {σ σ'' : Val} {ρ : SphName → E}
    (hag : AgreeBelow sphHi (sphPatch σ ρ) σ'')
    (hfw : ∀ i < 2 * spTrees, ∃ k < spArms, ρ (.fw i) = ofK (addressOfIndex k))
    (hwin : ∀ j < 5, ∃ k < sphWinArms j, ρ (.win j) = ofK (addressOfIndex k)) (k0 k1 k2 : List Pop) :
    SplicePops rd σ'' sphSeg [k0, k1, k2] (sphSegPopsOf ρ k0 k1 k2) := by
  have hv : ∀ k t, (k, t) ∈ sphTerms → σ'' (.n k) = t.eval ρ := by
    intro k t hk
    have hb : sphLo ≤ k ∧ k < sphHi := by simpa using List.all_eq_true.mp sph_terms_range _ hk
    rw [← hag k hb.2, sphPatch, ite_eq_left ⟨rfl, rfl, hb.1, hb.2⟩]
    exact termsOk_sound sph_terms ρ hk
  have hrun : ∀ (j : ℕ) (hj : j < sphTermsL.length) (base n : ℕ) (f : ℕ → Tm SphName),
      sphTermsL[j] = (List.range n).map (fun i => (base + i, f i)) →
      ((List.range n).map fun i => V.n (base + i)).map σ'' = (List.range n).map fun i => (f i).eval ρ := by
    intro j hj base n f he
    rw [List.map_map]
    refine List.map_congr_left fun i hi => hv _ _ (sph_mem hj ?_)
    rw [he]
    exact List.mem_map.mpr ⟨i, hi, rfl⟩
  have hm : ∀ p ∈ sphMatchVals, ∃ k < p.2, k < 2 ^ 64 - 1 ∧ σ'' p.1 = ofK (addressOfIndex k) := by
    intro p hp
    have hw : ∀ j < 5, ∃ k < sphWinArms j, k < 2 ^ 64 - 1 ∧ σ'' (.n (sphvWin + j)) = ofK (addressOfIndex k) := by
      intro j hj
      obtain ⟨k, hk, e⟩ := hwin j hj
      refine ⟨k, hk, by unfold sphWinArms at hk; split_ifs at hk <;> omega, ?_⟩
      rw [hv _ (.v (.win j)) (sph_mem (j := 2) (by decide) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))]
      exact e
    simp only [sphMatchVals, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.mem_nil_iff,
      or_false] at hp
    rcases hp with ⟨i, hi, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨k, hk, e⟩ := hfw i hi
      refine ⟨k, hk, by simp only [spArms] at hk; omega, ?_⟩
      rw [hv _ (.v (.fw i)) (sph_mem (j := 3) (by decide) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))]
      exact e
    · obtain ⟨k, hk, h1, h2⟩ := hw 0 (by decide)
      exact ⟨k, hk, h1, by simpa using h2⟩
    · exact hw 1 (by decide)
    · exact hw 2 (by decide)
    · exact hw 3 (by decide)
    · exact hw 4 (by decide)
  have hs := topOkC_splicePops (rd := rd) (σ := σ'') sphSeg [k0, k1, k2] sph_topOk
    (by rw [sph_topItems]; rfl) (by rw [sph_topMatches]; exact hm)
  rw [sph_topItems] at hs
  refine hs.congr_pops ?_
  simp only [sphItems, sibItems, List.append_assoc, itemPops_some_append]
  simp only [List.cons_append, List.nil_append, itemPops, List.headD_cons, List.tail_cons,
    List.replicate_succ, List.replicate_zero]
  simp only [sphPreItems, stackRun, List.map_cons, List.map_nil, List.map_replicate, itemPop,
    Dest.words, sphSegPopsOf, sibPops, List.cons_append, List.nil_append, List.replicate_succ, List.replicate_zero]
  rw [hrun 0 (by decide) _ _ _ rfl, hrun 1 (by decide) _ _ _ rfl, hrun 2 (by decide) _ _ _ rfl,
    hrun 3 (by decide) _ _ _ rfl, hrun 4 (by decide) _ _ _ rfl, hrun 5 (by decide) _ _ _ rfl,
    hrun 6 (by decide) _ _ (fun _ => .v .junk) rfl]
  rfl

end
end LeanVM.Guest.B1.Sig

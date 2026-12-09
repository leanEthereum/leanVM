/-
  LeanVM.Guest.B1.Sig.SphincsPops

  `verify_lean_sphincs` inline in `main_loop3`, completely: its statements hold of the honest words
  and pop the signature's hints, each hinted value's with no words, each `sp_layer` call its layer's.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonest
public import LeanVM.Guest.B1.Sig.SphincsComplete
public import LeanVM.Guest.B1.Sig.SpLayerLinks
public import LeanVM.Guest.B1.Sig.TopPops
import LeanVM.Guest.B1.Sig.SphincsLinksAll
import LeanVM.Guest.B1.Sig.SpLayerLinksAll
import LeanVM.Guest.B1.Sig.SpLayerLinks4
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Data.ValNames.main_loop3
import LeanVM.Guest.Data.ValNames.sp_layer
import Mathlib.Data.List.GetD
-- Read by the decided facts; they also keep `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop3.Core
public import LeanVM.Guest.Pack.sp_layer.Core

/-!
# `verify_lean_sphincs`, its pops

A block of top-level atoms, `match`es whose arms pop alike and calls (`topOkC`) falls through,
under a valuation taking an arm at each dispatch, popping its items with each call's entries spliced
in (`topOkC_splicePops`, `TopPops`).

`sp_layer`'s body is such a block, then its `return` (`sl_topOk`, decided): it pops its counter's
hinted value, its stream and digit groups, then its chains' and its eight siblings' hinted values
(`slPops`), the names' words (`sl_terms`), on the valuation the link gives its names' satisfying
words (`sp_layer_complete`). `sphSeg` is such a block with three calls (`sph_topOk`): it pops the
claim's cells, the index's pieces and bytes, `R`, the FORS windows and high halves, the roots' stream,
the FORS secrets' and paths' hinted values, the layers' entries, the top layer's last two siblings'
hinted values and `H_msg`'s unused words (`sphincs_splicePops`). The honest words pop `spSegPops`,
which matches `sphincsHints` stream by stream (`sph_sameStreams`). With `sphincsRef_honest`,
`verify_lean_sphincs_complete` and, for each call, `sp_layer_honest`.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier LeanVM.Guest.Value

@[expose] public section

/-! ## `sp_layer`'s pops -/

/-- Where `sp_layer` hints its stream and its digit groups, and its window parameter. -/
abbrev slvSt : ℕ := val% «sp_layer» "s12#0"
abbrev slvGrp : ℕ := val% «sp_layer» "s16#0"
abbrev slvWin : ℕ := val% «sp_layer» "win"

/-- `sp_layer`'s items: its counter's hinted value, its stream, its digit groups, then its chains' and
its eight siblings' hinted values. -/
def slItems : List (String × Dest) :=
  [("sp_ctr", .stack []), ("sp_stream", .stack ((List.range 83).map fun k => .n (slvSt + k))),
    ("sp_digits", .stack ((List.range 18).map fun g => .n (slvGrp + g)))] ++
    List.replicate 72 ("wots_chain", .stack []) ++ List.replicate 8 ("sp_sib", .stack [])

/-- Its dispatches: the groups', then the window's. -/
def slMatches : List (V × ℕ) := (List.range 18).map (fun g => (.n (slvGrp + g), 256)) ++ [(.n slvWin, 256)]

/-- The words those values take, as the names' terms. -/
def slTerms : List (ℕ × Tm XName) :=
  (List.range 83).map (fun k => (slvSt + k, stCell k)) ++ (List.range 18).map (fun g => (slvGrp + g, .v (.grp g))) ++
    [(slvWin, .v (.win 0))]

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

/-- **`sp_layer`'s entries**, from the names' words: its counter's hinted value, its stream and digit
groups, its chains' and its eight siblings' hinted values. -/
def slPops (ρ : XName → E) : List Pop :=
  [("sp_ctr", []), ("sp_stream", (List.range 83).map fun k => (stCell k).eval ρ),
    ("sp_digits", (List.range 18).map fun g => ρ (.grp g))] ++
    List.replicate 72 ("wots_chain", []) ++ List.replicate 8 ("sp_sib", [])

/-- **`sp_layer` pops its entries**: on the words its satisfying names give its values, its body
returns setting up no call and popping `slPops ρ`. -/
theorem sl_pops {rd : Reader} {ρ : XName → E} (hsat : Cmd.SatList rd ρ spLayerRef.body) :
    ∃ es vs, walk (slMap.sig ρ) Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
      evPops rd (slMap.sig ρ) es = slPops ρ := by
  have hv : ∀ k t, (k, t) ∈ slTerms → slMap.sig ρ (.n k) = t.eval ρ := fun _ _ hk => termsOk_sound sl_terms ρ hk
  simp only [spLayerRef, Cmd.satList_cons, Cmd.satList_append, spGroups, Cmd.satList_unroll] at hsat
  obtain ⟨⟨⟨-, hg, -⟩, -⟩, hw, -⟩ := hsat
  have hm : ∀ p ∈ slMatches, ∃ k < p.2, k < 2 ^ 64 - 1 ∧ slMap.sig ρ p.1 = ofK (addressOfIndex k) := by
    intro p hp
    simp only [slMatches, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
    rcases hp with ⟨g, hg18, rfl⟩ | rfl
    · obtain ⟨i, hi, he, -⟩ := (Cmd.satArms_iff 0 _).mp (hg g (Nat.zero_le _) hg18).1
      simp only [List.length_map, List.length_range] at hi
      refine ⟨i, hi, by omega, ?_⟩
      rw [hv _ (.v (.grp g)) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨g, List.mem_range.mpr hg18, rfl⟩)))]
      simpa using he
    · obtain ⟨i, hi, he, -⟩ := (Cmd.satArms_iff 0 _).mp hw
      simp only [List.length_map, List.length_range] at hi
      refine ⟨i, hi, by omega, ?_⟩
      rw [hv _ (.v (.win 0)) (List.mem_append_right _ (List.mem_singleton_self _))]
      simpa using he
  have hs := topOkC_splicePops (rd := rd) (σ := slMap.sig ρ) _ [] sl_topOk
    (by rw [sl_topItems, ← List.append_nil (slItems.map some), nCalls_some_append]; rfl)
    (by rw [sl_topMatches]; exact hm)
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp sl_lastRet
  obtain ⟨es, h1, h2, h3⟩ := retPops_of_getLast (lastRet_eq hvs) (fallPops_of_splicePops hs)
  refine ⟨es, vs, h1, h2, h3.trans ?_⟩
  have e1 : ((List.range 83).map fun k => V.n (slvSt + k)).map (slMap.sig ρ) =
      (List.range 83).map fun k => (stCell k).eval ρ := by
    rw [List.map_map]
    exact List.map_congr_left fun k hk =>
      hv _ _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨k, hk, rfl⟩)))
  have e2 : ((List.range 18).map fun g => V.n (slvGrp + g)).map (slMap.sig ρ) =
      (List.range 18).map fun g => ρ (.grp g) := by
    rw [List.map_map]
    exact List.map_congr_left fun g hg =>
      hv _ _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨g, hg, rfl⟩)))
  rw [sl_topItems, itemPops_some]
  simp only [slItems, slPops, List.map_append, List.map_cons, List.map_nil, List.map_replicate, itemPop,
    Dest.words, e1, e2]

/-- **`sp_layer` is complete, popping its entries**: names satisfying its reference function's
commands give a valuation of its body, the map's (`slMap.sig ρ`), taking the parameters to their
words, under which the body holds, returning the returned terms' words, and returns popping
`slPops ρ`. -/
theorem sp_layer_complete {C : CallRel} {rd : Reader} {ρ : XName → E} (hsat : Cmd.SatList rd ρ spLayerRef.body) :
    ∃ σ : Val, σ = slMap.sig ρ ∧ Fn.«sp_layer».core.params.map σ = spLayerRef.params.map ρ ∧
      Stmt.HoldsList C rd σ Fn.«sp_layer».core.body False (· = spLayerRef.rets.map (Tm.eval ρ)) ∧
      ∃ es vs, walk σ Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧ evPops rd σ es = slPops ρ := by
  obtain ⟨h1, -, h3⟩ := Map.pieces_bwd_at (C := C) (pos := []) (kret := (· = spLayerRef.rets.map (Tm.eval ρ)))
    (Tm.eqbs_sound sl_params.2) (flatten_cutAt _ _).symm (flatten_cutAt _ _).symm sl_pieces rfl hsat rfl sl_calls
  exact ⟨_, rfl, h1, h3, sl_pops hsat⟩

/-! ## `verify_lean_sphincs`'s pops -/

/-- Where `verify_lean_sphincs` hints the index's pieces, its bytes, `R`, `R`'s last bytes, the
FORS windows, their high halves, the roots and `H_msg`'s unused words. -/
abbrev sphvIdx : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s12#0"
abbrev sphvWin : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s14#0"
abbrev sphvR : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s17#0"
abbrev sphvRt : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s18#0"
abbrev sphvFw : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s27#0"
abbrev sphvFh : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s30#0"
abbrev sphvRoot : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s32#0"
abbrev sphvJunk : ℕ := val% «main_loop3» "s3.i2:verify_lean_sphincs.s54#0"

/-- A witness hint into the `n` frame cells from `base`. -/
def stackRun (s : String) (base n : ℕ) : String × Dest :=
  (s, .stack ((List.range n).map fun i => .n (base + i)))

/-- `verify_lean_sphincs`'s top-level items before its calls: the witness hints up to the roots',
then the FORS secrets' and paths' hinted values. -/
def sphPreItems : List (String × Dest) :=
  [stackRun "sp_claim" sphLo 8, stackRun "sp_index" sphvIdx 5, stackRun "sp_index_windows" sphvWin 4,
    stackRun "sp_rand" sphvR 1, stackRun "sp_rand_tail" sphvRt 2, stackRun "sp_fors_windows" sphvFw (2 * spTrees),
    stackRun "sp_fors_index" sphvFh spTrees, stackRun "sp_roots" sphvRoot spRoots] ++
    List.replicate (spTrees * (Sphincs.forsTreeHeight + 1)) ("sp_fors", .stack [])

/-- Its items after its calls: the top layer's last two siblings' hinted values, `H_msg`'s unused words. -/
def sphPostItems : List (String × Dest) := List.replicate 2 ("sp_sib", .stack []) ++ [stackRun "sp_junk" sphvJunk 2]

/-- `verify_lean_sphincs`'s top-level items and calls. -/
def sphItems : List (Option (String × Dest)) := sphPreItems.map some ++ [none, none, none] ++ sphPostItems.map some

/-- Its top-level dispatches: the FORS windows', then the top window's. -/
def sphMatchVals : List (V × ℕ) :=
  (List.range (2 * spTrees)).map (fun i => (.n (sphvFw + i), spArms)) ++ [(.n (sphvWin + 3), 256)]

/-- The words the hinted values take, as the names' terms, by hint. -/
def sphTermsL : List (List (ℕ × Tm SphName)) :=
  [(List.range 8).map (fun i => (sphLo + i, .v (.c i))), (List.range 5).map (fun j => (sphvIdx + j, .v (.hx j))),
    (List.range 4).map (fun v => (sphvWin + v, .v (.win v))), (List.range 1).map (fun _ => (sphvR, .v .r0)),
    (List.range 2).map (fun j => (sphvRt + j, .v (.rt j))),
    (List.range (2 * spTrees)).map (fun i => (sphvFw + i, .v (.fw i))),
    (List.range spTrees).map (fun c => (sphvFh + c, .v (.fh c))),
    (List.range spRoots).map (fun j => (sphvRoot + j, .v (.root j))),
    (List.range 2).map (fun j => (sphvJunk + j, .v (.junk j)))]

/-- The words the hinted values take. -/
def sphTerms : List (ℕ × Tm SphName) := sphTermsL.flatten

theorem sph_topOk : topOkC sphSeg = true := by decide +kernel

theorem sph_topItems : topItems sphSeg = sphItems := by decide +kernel

theorem sph_topMatches : topMatchesC sphSeg = sphMatchVals := by decide +kernel

theorem sph_terms : termsOk sphMap sphTerms = true := by decide +kernel

theorem sph_terms_range : (sphTerms.all fun p => sphLo ≤ p.1 && p.1 < sphHi) = true := by decide

/-- **The entries `verify_lean_sphincs` pops** from the names' words, the layers' `k0`, `k1`, `k2`
spliced in. -/
def sphSegPopsOf (ρ : SphName → E) (k0 k1 k2 : List Pop) : List Pop :=
  [("sp_claim", (List.range 8).map fun i => ρ (.c i)), ("sp_index", (List.range 5).map fun j => ρ (.hx j)),
    ("sp_index_windows", (List.range 4).map fun v => ρ (.win v)), ("sp_rand", (List.range 1).map fun _ => ρ .r0),
    ("sp_rand_tail", (List.range 2).map fun j => ρ (.rt j)),
    ("sp_fors_windows", (List.range (2 * spTrees)).map fun i => ρ (.fw i)),
    ("sp_fors_index", (List.range spTrees).map fun c => ρ (.fh c)),
    ("sp_roots", (List.range spRoots).map fun j => ρ (.root j))] ++
    (List.replicate (spTrees * (Sphincs.forsTreeHeight + 1)) ("sp_fors", []) ++
      (k0 ++ (k1 ++ (k2 ++ (List.replicate 2 ("sp_sib", []) ++
        [("sp_junk", (List.range 2).map fun j => ρ (.junk j))])))))

theorem sph_mem {j : ℕ} (hj : j < sphTermsL.length) {a : ℕ × Tm SphName} (ha : a ∈ sphTermsL[j]) : a ∈ sphTerms :=
  List.mem_flatten.mpr ⟨_, List.getElem_mem hj, ha⟩

/-- **`verify_lean_sphincs` pops its witness hints, its calls' entries spliced in**: under a
valuation agreeing below `sphHi` with `sphPatch σ ρ`, the dispatches each taking an arm, the
statements fall through popping `sphSegPopsOf ρ k0 k1 k2` for the calls' entries `k0`, `k1`, `k2`. -/
theorem sphincs_splicePops {rd : Reader} {σ σ'' : Val} {ρ : SphName → E}
    (hag : AgreeBelow sphHi (sphPatch σ ρ) σ'')
    (hfw : ∀ i < 2 * spTrees, ∃ k < spArms, ρ (.fw i) = ofK (addressOfIndex k))
    (hwin : ∃ k < 256, ρ (.win 3) = ofK (addressOfIndex k)) (k0 k1 k2 : List Pop) :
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
    simp only [sphMatchVals, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
    rcases hp with ⟨i, hi, rfl⟩ | rfl
    · obtain ⟨k, hk, e⟩ := hfw i hi
      refine ⟨k, hk, by simp only [spArms] at hk; omega, ?_⟩
      rw [hv _ (.v (.fw i)) (sph_mem (j := 5) (by decide) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩))]
      exact e
    · obtain ⟨k, hk, e⟩ := hwin
      refine ⟨k, hk, by omega, ?_⟩
      rw [hv _ (.v (.win 3)) (sph_mem (j := 2) (by decide) (List.mem_map.mpr ⟨3, List.mem_range.mpr (by decide), rfl⟩))]
      exact e
  have hs := topOkC_splicePops (rd := rd) (σ := σ'') sphSeg [k0, k1, k2] sph_topOk
    (by rw [sph_topItems, sphItems, List.append_assoc, nCalls_some_append]; rfl) (by rw [sph_topMatches]; exact hm)
  rw [sph_topItems] at hs
  refine hs.congr_pops ?_
  rw [sphItems, List.append_assoc, itemPops_some_append]
  simp only [List.cons_append, List.nil_append, itemPops, List.headD_cons, List.tail_cons, itemPops_some]
  simp only [sphPreItems, sphPostItems, stackRun, List.map_append, List.map_cons, List.map_nil, List.map_replicate, itemPop,
    Dest.words, sphSegPopsOf, List.cons_append, List.nil_append]
  rw [hrun 0 (by decide) _ _ _ rfl, hrun 1 (by decide) _ _ _ rfl, hrun 2 (by decide) _ _ _ rfl,
    hrun 3 (by decide) _ _ (fun _ => .v .r0) rfl, hrun 4 (by decide) _ _ _ rfl, hrun 5 (by decide) _ _ _ rfl,
    hrun 6 (by decide) _ _ _ rfl, hrun 7 (by decide) _ _ _ rfl, hrun 8 (by decide) _ _ _ rfl]
  rfl

/-- **`sp_layer` at a layer of a verifying signature, complete and popping its entries**: for any
arguments with the layer's window byte, a valuation of its body (the map's, at the layer's honest
names `slHonest`) taking the parameters to them, under which the body holds returning `[0, byte]`,
and returns popping `spLayerPops pk m sig l`. -/
theorem sp_layer_honest {C : CallRel} {read : K → Option E} {pk : Sphincs.PublicKeyFields}
    {m : HashSig.Message} {sig : Sphincs.SignatureFields}
    (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true)
    (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true)
    {l : ℕ} (hl : l < Sphincs.layerCount) (a0 a1 kc cell tok : E) :
    ∃ σ : Val, σ = slMap.sig (slHonest read ((shData pk m sig).lbyte l)
        (fun k => ((shData pk m sig).lstream l).getD k 0) ((shData pk m sig).byte (38 - l)) a0 a1 kc cell tok) ∧
      Fn.«sp_layer».core.params.map σ = [a0, a1, kc, cell, tok, gen ^ (shData pk m sig).byte (38 - l)] ∧
      Stmt.HoldsList C (Reader.freeOf read) σ Fn.«sp_layer».core.body False
        (· = [0, word ((shData pk m sig).byte (38 - l)) 0]) ∧
      ∃ es vs, walk σ Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
        evPops (Reader.freeOf read) σ es = spLayerPops pk m sig l := by
  have hD := shData_ok (pk := pk) (m := m) (sig := sig) hv
  have hsat := sl_honest (read := read) (bt := (shData pk m sig).lbyte l)
    (st := fun k => ((shData pk m sig).lstream l).getD k 0) (b := (shData pk m sig).byte (38 - l))
    (a0 := a0) (a1 := a1) (kc := kc) (cell := cell) (tok := tok) hm (hD.byte_lt _) (hD.lbyte_lt l) (hD.sum l hl)
  obtain ⟨σ, h0, h1, h2, es, vs, e1, e2, e3⟩ := sp_layer_complete (C := C) hsat
  refine ⟨σ, h0, h1, h2, es, vs, e1, e2, e3.trans ?_⟩
  have hls : (shData pk m sig).lstream l = Prover.wotsStream (shEnds pk m sig ⟨l, hl⟩) := by
    show (if h : l < Sphincs.layerCount then _ else _) = _
    simp only [hl, ↓reduceDIte]
  have hlen : (shEnds pk m sig ⟨l, hl⟩).length = 72 := by
    unfold shEnds layerEnds
    exact (List.length_map _).trans List.length_finRange
  have hst := stream_cells hlen (slHonest read ((shData pk m sig).lbyte l)
    (fun k => ((shData pk m sig).lstream l).getD k 0) ((shData pk m sig).byte (38 - l)) a0 a1 kc cell tok)
    (fun k _ => by show ((shData pk m sig).lstream l).getD k 0 = _; rw [hls])
  rw [← hls] at hst
  simp only [slPops, spLayerPops, spLayerWit, hst]
  rfl

/-! ## The honest words' entries -/

section Entries

variable {read : K → Option E} {pk : Sphincs.PublicKeyFields} {m : HashSig.Message}
  {sig : Sphincs.SignatureFields} {p bb : E}

theorem shData_hx : (shData pk m sig).hx = [(shIdx pk m sig).val / 2 ^ 16 / 2 ^ 8, (shIdx pk m sig).val / 2 ^ 16,
    (shIdx pk m sig).val / 2 ^ 8, (shIdx pk m sig).val / 2 ^ 16 * 2 ^ 40 + (shIdx pk m sig).val / 2 ^ 8 % 2 ^ 8,
    (shIdx pk m sig).val / 2 ^ 8 * 2 ^ 40 + (shIdx pk m sig).val % 2 ^ 8] := rfl

theorem shData_byte : (shData pk m sig).byte = shByte pk m sig := rfl

theorem shData_junk1 : (shData pk m sig).junk1 = shJunk1 pk m sig := rfl

theorem count_eq (n : ℕ) : Prover.count n = gen ^ n := rfl

theorem lowWord_eq (n : ℕ) : Prover.lowWord n = eOfNat n := rfl

/-- **The honest words' entries are the check's** (`spSegPops`). -/
theorem spSegPops_eq :
    sphSegPopsOf (sphHonest read (shData pk m sig) p bb) (spLayerPops pk m sig 0) (spLayerPops pk m sig 1)
      (spLayerPops pk m sig 2) = spSegPops pk m sig := by
  have hc : (List.range 8).map (fun i => sphHonest read (shData pk m sig) p bb (.c i)) =
      Node.LeanSphincsClaim.cells (pk.toPublicKey, m) :=
    range_map_getD (Node.LeanSphincsClaim.cells (pk.toPublicKey, m)) 0
  have hx : (List.range 5).map (fun j => sphHonest read (shData pk m sig) p bb (.hx j)) =
      List.map Prover.lowWord [(shIdx pk m sig).val / 2 ^ 16 / 2 ^ 8, (shIdx pk m sig).val / 2 ^ 16,
        (shIdx pk m sig).val / 2 ^ 8, (shIdx pk m sig).val / 2 ^ 16 * 2 ^ 40 + (shIdx pk m sig).val / 2 ^ 8 % 2 ^ 8,
        (shIdx pk m sig).val / 2 ^ 8 * 2 ^ 40 + (shIdx pk m sig).val % 2 ^ 8] := by
    show [sphHonest read (shData pk m sig) p bb (.hx 0), sphHonest read (shData pk m sig) p bb (.hx 1),
      sphHonest read (shData pk m sig) p bb (.hx 2), sphHonest read (shData pk m sig) p bb (.hx 3),
      sphHonest read (shData pk m sig) p bb (.hx 4)] = _
    simp only [sph_hx, shData_hx, List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.map_nil, lowWord_eq]
  have hw : (List.range 4).map (fun v => sphHonest read (shData pk m sig) p bb (.win v)) =
      List.map (fun b => Prover.count (shByte pk m sig b)) [38, 37, 36, 35] := by
    show [sphHonest read (shData pk m sig) p bb (.win 0), sphHonest read (shData pk m sig) p bb (.win 1),
      sphHonest read (shData pk m sig) p bb (.win 2), sphHonest read (shData pk m sig) p bb (.win 3)] = _
    simp only [sphHonest, shData_byte, Nat.reduceSub, List.map_cons, List.map_nil, count_eq]
  have hj : (List.range 2).map (fun j => sphHonest read (shData pk m sig) p bb (.junk j)) =
      [Prover.count (shByte pk m sig 39), Prover.lowWord (shJunk1 pk m sig)] := by
    show [sphHonest read (shData pk m sig) p bb (.junk 0), sphHonest read (shData pk m sig) p bb (.junk 1)] = _
    simp only [sphHonest, ↓reduceIte, one_ne_zero, shData_byte, shData_junk1, count_eq, lowWord_eq]
  unfold sphSegPopsOf spSegPops spPrePops spRootsPop spJunkPop
  rw [hc, hx, hw, hj]
  rfl

end Entries

/-! ## `verify_lean_sphincs`, complete -/

/-- **`verify_lean_sphincs` is complete**: on the free reader of a memory holding its first `256`
words, the byte table at the table's pointer and, at the claim's pointer, the claim of `(pk, m)`,
when `sig` verifies `m` under `pk` and `C` reads `sp_layer` as `spLayerR`, its statements hold of
`sphPatch σ (sphHonest ..)`, which changes `σ` only on `sphLo ..< sphHi`, and under any valuation
agreeing with it below `sphHi` they pop `spSegPops pk m sig`, each call of `sp_layer` its layer's
entries spliced in (`sp_layer_honest` pops them; `sph_sameStreams`: those match the signature's
hints, stream by stream). -/
theorem verify_lean_sphincs_complete {C : CallRel} {read : K → Option E} {σ : Val}
    {pk : Sphincs.PublicKeyFields} {m : HashSig.Message} {sig : Sphincs.SignatureFields}
    (hC : ∀ args rets, C fn_idx% «sp_layer» args rets ↔ spLayerR (Reader.freeOf read) args rets)
    (hm : ∀ i < 256, (read (addressOfIndex i)).isSome = true)
    (hbb : ByteBits read (σ sphBb))
    (hc : ClaimAt read (σ sphSigner) (Node.LeanSphincsClaim.toClaim (pk.toPublicKey, m)))
    (hv : Id.run (Sphincs.Verification.verifyFields (m := Id) keccakF1600 pk m sig) = true) :
    Completes C (Reader.freeOf read) sphLo sphHi sphSeg σ fun σ' =>
      σ' = sphPatch σ (sphHonest read (shData pk m sig) (σ sphSigner) (σ sphBb)) ∧
        ∀ σ'', AgreeBelow sphHi σ' σ'' → SplicePops (Reader.freeOf read) σ'' sphSeg
          [spLayerPops pk m sig 0, spLayerPops pk m sig 1, spLayerPops pk m sig 2] (spSegPops pk m sig) := by
  have hD := shData_ok hv
  refine (sphincs_complete_of_sat hC (sphincsRef_honest hm hbb hc hv) rfl rfl).mono le_rfl le_rfl fun σ' h =>
    ⟨h, fun σ'' hag => ?_⟩
  subst h
  rw [← spSegPops_eq (read := read) (p := σ sphSigner) (bb := σ sphBb)]
  exact sphincs_splicePops hag (fun i _ => ⟨_, hD.arm_lt i, gen_pow_eq_ofK _⟩)
    ⟨_, hD.byte_lt 35, gen_pow_eq_ofK _⟩ _ _ _


end
end LeanVM.Guest.B1.Sig

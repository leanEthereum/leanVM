/-
  LeanVM.Guest.B1.Sig.SphincsPops

  `sp_layer` and `verify_lean_sphincs` inline in `main_loop4`: what they pop, read through their
  links' maps.
-/

module

public import LeanVM.Guest.B1.Sig.TopPops
public import LeanVM.Guest.B1.Sig.SpLayerLinks
public import LeanVM.Guest.B1.Sig.SphincsLinks
public import LeanVM.Core.Memory.Tree
import LeanVM.Guest.B1.Sig.SpLayerLinks3
import LeanVM.Core.Value.Bits
public import Spec.Verifier.Multilinear
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop4
import LeanVM.Guest.B1.Sig.SpLayerLinksAll
-- Read by the decided facts; they also keep `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import LeanVM.Guest.Pack.main_loop4.Core
public import LeanVM.Guest.Pack.sp_layer.Core
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# `sp_layer` and `verify_lean_sphincs`, their pops

Each block's pops are those expected (`PopExp`), decided through its link's map (`chkS`).

`sp_layer`'s body is a block of atoms and `match`es, then its `return` (`sl_chk`): it pops its key's stream, its
digits and every chain's start, then dispatches on each digit, which
pops nothing (`slEx`). Names satisfying its reference function give a valuation of its body that
returns popping them (`sp_layer_complete`). `sphSeg` is such a block with three calls (`sph_chk`):
the claim's hint, the randomizer, the digest's unused bits, the counters, the index's pieces and
windows, the FORS windows, each FORS tree's secret, siblings and `Q` cells
and its two windows' dispatches, then each layer's path siblings, its call and its window's
dispatch, the top layer's `Q` cells before its last two windows' (`sphEx`, `sphincs_splicePops`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `sp_layer`'s pops -/

/-- `sp_layer`'s expected pops: its key's stream, its digits, every chain's start, then each digit's
dispatch, which pops nothing. -/
def slEx : List (PopExp LName) :=
  [runI "sp_stream" (streamWords spV) .st, runI "sp_digits" spV .dig, runI "wots_chain" spV .start] ++
    (List.range spV).map fun i => matN (.dig i) 16

/-- Where `sp_layer`'s values end. -/
abbrev slHi : ℕ := 2 ^ 32

theorem sl_lastRet : (lastRet Fn.«sp_layer».core.body.getLast?).isSome = true := by decide +kernel

theorem sl_mats : matsOf slEx = (List.range spV).map fun i => (.v (.dig i), 16) := rfl

theorem sl_chk : chkS slMap 0 slHi Fn.«sp_layer».core.body.dropLast slEx = true := by decide +kernel

/-- **`sp_layer`'s entries**, from its names' words. -/
noncomputable def slPops (ρ : LName → E) : List Pop := expPops ρ slEx []

/-- **`sp_layer` pops its entries**: names satisfying its reference function whose digits are
`g^{d i}` (`d i < 16`) make its body return under the map's valuation, setting up no call and
popping `slPops ρ`. -/
theorem sl_pops {rd : Reader} {ρ : LName → E} {d : ℕ → ℕ}
    (hd : ∀ i < spV, d i < 16 ∧ ρ (.dig i) = gpow (d i)) :
    ∃ es vs, walk (slMap.sig ρ) Fn.«sp_layer».core.body.dropLast = .fall es ∧
      walk (slMap.sig ρ) Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
      evPops rd (slMap.sig ρ) es = slPops ρ := by
  have hs := chkS_splicePops (rd := rd) ρ (fun _ _ _ => rfl) _ slEx [] sl_chk rfl (by
    intro t n A hA
    have hm := mem_matsOf hA
    rw [sl_mats, List.mem_map] at hm
    obtain ⟨i, hi, he⟩ := hm
    cases he
    obtain ⟨h1, h2⟩ := hd i (List.mem_range.mp hi)
    exact ⟨d i, h1, by omega, by rw [Tm.eval, h2]; exact Value.gen_pow_eq_ofK _⟩)
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp sl_lastRet
  obtain ⟨es, hw, hc, hp⟩ := fallPops_of_splicePops hs
  refine ⟨es, vs, hw, ?_, hc, hp⟩
  rw [← List.dropLast_append_getLast? _ (lastRet_eq hvs), walk_append_fall _ hw]
  simp [walk, walk1, Out.seq, Out.pre]

/-- **`sp_layer` is complete, popping its entries**: names satisfying its reference function, its
digits `g^{d i}`, give a valuation of its body, the map's, taking the parameters to their words,
under which the body holds returning the returned terms' words, and returns popping `slPops ρ`. -/
theorem sp_layer_complete {C : CallRel} {rd : Reader} {ρ : LName → E} {d : ℕ → ℕ}
    (hsat : Cmd.SatList rd ρ spLayerRef.body) (hd : ∀ i < spV, d i < 16 ∧ ρ (.dig i) = gpow (d i)) :
    Fn.«sp_layer».core.params.map (slMap.sig ρ) = spLayerRef.params.map ρ ∧
      Stmt.HoldsList C rd (slMap.sig ρ) Fn.«sp_layer».core.body False (· = spLayerRef.rets.map (Tm.eval ρ)) ∧
      ∃ es vs, walk (slMap.sig ρ) Fn.«sp_layer».core.body.dropLast = .fall es ∧
        walk (slMap.sig ρ) Fn.«sp_layer».core.body = .ret es vs ∧ calls es = [] ∧
        evPops rd (slMap.sig ρ) es = slPops ρ := by
  obtain ⟨h1, -, h3⟩ := Map.pieces_bwd_at (C := C) (pos := []) (kret := (· = spLayerRef.rets.map (Tm.eval ρ)))
    (Tm.eqbs_sound sl_params.2) (flatten_cutAt _ _).symm (flatten_cutAt _ _).symm sl_pieces rfl hsat rfl sl_calls
  exact ⟨h1, h3, sl_pops hd⟩

/-! ## `verify_lean_sphincs`'s pops -/

/-- The first value `sphSeg` defines, the claim's first cell. -/
def sphLo : ℕ := val% «main_loop4» "h[0]"

/-- The first value after it, the counter's step. -/
def sphHi : ℕ := val% «main_loop4» "s5#0"

/-- FORS tree `ch`'s expected pops: its secret, its siblings, its `Q` cells, its two windows'
dispatches. -/
def sphForsEx (ch : ℕ) : List (PopExp SphName) :=
  [runI "sp_fors" 1 fun _ => .fsec ch, runI "sp_fors_sibs" spHeight (.fsib ch), runI "sp_fors_q" (spHalf + 1) (.fq ch),
    matN (.fw (2 * ch)) spArms, matN (.fw (2 * ch + 1)) spArms]

/-- **`verify_lean_sphincs`'s expected pops**: the claim's hint, the randomizer, the digest's unused
bits, the layers' counters, the index's pieces and windows, the FORS windows, the FORS trees, then
each layer's path siblings, its call and its window's dispatch; the top layer's `Q` cells before its
last two windows' dispatches. -/
def sphEx : List (PopExp SphName) :=
  [runI "sp_claim" 13 .h, runI "sp_rand" 2 .rnd, runI "sp_junk" 5 .junk, runI "sp_ctr" 3 .ctr,
    runI "sp_index" 14 .hx, runI "sp_index_windows" 5 .win, runI "sp_fors_windows" (2 * spTrees) .fw] ++
  (List.range spTrees).flatMap sphForsEx ++
  [runI "sp_sibs" 5 (.sib 0), .call, matN (.win 0) 32, runI "sp_sibs" 5 (.sib 1), .call, matN (.win 1) 32,
    runI "sp_sibs" 20 (.sib 2), .call, runI "sp_top_q" 21 .q, matN (.win 2) 128, matN (.win 3) 128,
    matN (.win 4) 64]

theorem sph_chk : chkS sphMap sphLo sphHi sphSeg sphEx = true := by decide +kernel

theorem sph_mats : matsOf sphEx =
    (List.range (2 * spTrees)).map (fun i => (.v (.fw i), spArms)) ++
      (List.range 5).map fun j => (.v (.win j), spWinArms j) := rfl

/-- **`verify_lean_sphincs` pops its expected entries, its calls' entries spliced in**: under a
valuation whose words on `sphLo ..< sphHi` are the map's, the FORS windows and the index windows
each `g^k` below their arm counts. -/
theorem sphincs_splicePops {rd : Reader} {σ : Val} {ρ : SphName → E}
    (hσ : ∀ k, sphLo ≤ k → k < sphHi → σ (.n k) = sphMap.sig ρ (.n k))
    (hfw : ∀ i < 2 * spTrees, ∃ k < spArms, ρ (.fw i) = gpow k)
    (hwin : ∀ j < 5, ∃ k < spWinArms j, ρ (.win j) = gpow k) (k0 k1 k2 : List Pop) :
    SplicePops rd σ sphSeg [k0, k1, k2] (expPops ρ sphEx [k0, k1, k2]) := by
  refine chkS_splicePops ρ hσ _ _ _ sph_chk rfl fun t n A hA => ?_
  have hm := mem_matsOf hA
  rw [sph_mats, List.mem_append, List.mem_map, List.mem_map] at hm
  rcases hm with ⟨i, hi, he⟩ | ⟨j, hj, he⟩ <;> cases he
  · obtain ⟨k, hk, e⟩ := hfw i (List.mem_range.mp hi)
    exact ⟨k, hk, by have : spArms ≤ 256 := by decide
                     omega, by rw [Tm.eval, e]; exact Value.gen_pow_eq_ofK _⟩
  · have hj := List.mem_range.mp hj
    obtain ⟨k, hk, e⟩ := hwin j hj
    exact ⟨k, hk, by have := spWinArms_le j; omega, by rw [Tm.eval, e]; exact Value.gen_pow_eq_ofK _⟩

/-- **`sp_layer`'s entries are its three runs**: the digits' dispatches pop nothing. -/
theorem slPops_eq (ρ : LName → E) :
    slPops ρ = [("sp_stream", (runE (streamWords spV) LName.st).map (Tm.eval ρ)),
      ("sp_digits", (runE spV LName.dig).map (Tm.eval ρ)),
      ("wots_chain", (runE spV LName.start).map (Tm.eval ρ))] := by
  rw [slPops, slEx, expPops_append_nc _ _ _ rfl, expPops_mats]
  rfl

end
end LeanVM.Guest.B1.Sig

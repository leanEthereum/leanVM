/-
  Guest.Functions.Sig.SphincsPops

  `sp_layer` and `verify_lean_sphincs` inline in `main_loop3`: what they pop, read through their
  links' maps.
-/

module

public import Guest.Functions.Sig.TopPops
public import Guest.Functions.Sig.SpLayerLinks
public import Guest.Functions.Sig.SphincsLinks
public import Guest.Memory.Tree
public import Guest.Functions.Sig.SphincsHints
public import Guest.Functions.Sig.SpLayerHonest
public import Guest.Functions.Sig.SpIndex
import Guest.Functions.Sig.SpLayerLinks3
import Guest.Value.Bits
import Guest.ValRef
import Guest.Data.ValNames.main_loop3
import Guest.Functions.Sig.SpLayerLinksAll
-- Read by the decided facts; they also keep `lake-build.py --dev`'s kernel on this module (`CORE_READ`).
public import Guest.Pack.main_loop3.Core
public import Guest.Pack.sp_layer.Core
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# `sp_layer` and `verify_lean_sphincs`, their pops

What a block of top-level atoms, `match`es of atom arms and calls pops, read through a link's map
(`PopExp`, `chkS`, decided): a witness hint pops its terms' words, a `match` on a term `t` pops the
items of the arm `logG t` its word names, a call its callee's entries (`chkS_splicePops`).

`sp_layer`'s body is such a block, then its `return` (`sl_chk`): it pops its counter's bytes in the
exponent, its grid, the grid's edge lane, its digits, then, digit by digit, the chain's start if
the digit is below `15` (`slEx`). Names satisfying its reference function give a valuation of its
body that returns popping them (`sp_layer_complete`). `sphSeg` is such a block with three calls
(`sph_chk`): the claim's cells, the index's pieces and windows, the randomizer, the top windows'
parts, the FORS windows, the FORS key's grid and edges, each FORS tree's secret, siblings and `Q`
cells, then each layer's path siblings before its call, the top layer's `Q` cells and the digest's
unused lane (`sphEx`, `sphincs_splicePops`).
-/

namespace LeanVM.Guest.Functions.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Memory LeanVM.Protocol.Verifier
open Iop (gpow)
open Common.Parameters

@[expose] public section

/-! ## Expected pops -/

/-- What a statement is expected to pop, read through a map: a witness hint's stream and its
cells' terms; a `match` on a term among `n` arms, arm `v` popping the items `A v`; a call. -/
inductive PopExp (X : Type) where
  | item (s : String) (ts : List (Tm X))
  | mat (t : Tm X) (n : ℕ) (A : ℕ → List (String × List (Tm X)))
  | call

variable {X : Type} [DecidableEq X]

/-- A block pops as expected: each hint its item's terms, each `match` on its term with its arm
count and each arm its items, each call in turn (atoms without a hint skipped). -/
noncomputable def chkS (m : Map X) (lo hi : ℕ) : List Stmt → List (PopExp X) → Bool
  | [], [] => true
  | .atom a :: ss, es =>
      match atomItem a, es with
      | none, es => chkS m lo hi ss es
      | some i, .item s ts :: es => itemsOk m lo hi [i] [(s, ts)] && chkS m lo hi ss es
      | some _, _ => false
  | .match_ x arms :: ss, .mat t n A :: es =>
      valOk m lo hi x t && arms.length == n &&
        (List.range n).all (fun v => armOk m lo hi (arms.getD v []) (A v)) && chkS m lo hi ss es
  | .call .. :: ss, .call :: es => chkS m lo hi ss es
  | _, _ => false

/-- An item's entry: its stream and its terms' words. -/
abbrev expItem (ρ : X → E) (e : String × List (Tm X)) : Pop := (e.1, e.2.map (Tm.eval ρ))

/-- The entries an expected block pops: a `match`'s arm the exponent of its term's word, each
call's entries from `ks` in turn. -/
noncomputable def expPops (ρ : X → E) : List (PopExp X) → List (List Pop) → List Pop
  | [], _ => []
  | .item s ts :: es, ks => expItem ρ (s, ts) :: expPops ρ es ks
  | .mat t _ A :: es, ks => (A (Memory.logG (t.eval ρ))).map (expItem ρ) ++ expPops ρ es ks
  | .call :: es, ks => ks.headD [] ++ expPops ρ es ks.tail

/-- The calls expected. -/
def expCalls : List (PopExp X) → ℕ
  | [] => 0
  | .call :: es => expCalls es + 1
  | _ :: es => expCalls es

/-- The `match`es expected: their terms and arm counts. -/
def matsOf : List (PopExp X) → List (Tm X × ℕ)
  | [] => []
  | .mat t n _ :: es => (t, n) :: matsOf es
  | _ :: es => matsOf es

omit [DecidableEq X] in
theorem mem_matsOf {t : Tm X} {n : ℕ} {A : ℕ → List (String × List (Tm X))} :
    ∀ {es : List (PopExp X)}, PopExp.mat t n A ∈ es → (t, n) ∈ matsOf es
  | [], h => by cases h
  | e :: es, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · have := mem_matsOf h
      cases e <;> simp [matsOf, this]

/-- **A block popping as expected pops the expected entries**: under a valuation whose words on
`lo ..< hi` are the map's, each `match` taking the arm its term's word names. -/
theorem chkS_splicePops {m : Map X} {lo hi : ℕ} {rd : Reader} {σ : Val} (ρ : X → E)
    (hσ : ∀ k, lo ≤ k → k < hi → σ (.n k) = m.sig ρ (.n k)) :
    ∀ (ss : List Stmt) (es : List (PopExp X)) (ks : List (List Pop)), chkS m lo hi ss es = true →
      expCalls es = ks.length →
      (∀ t n A, PopExp.mat t n A ∈ es → ∃ k < n, k < 2 ^ 64 - 1 ∧ t.eval ρ = ofK (addressOfIndex k)) →
      SplicePops rd σ ss ks (expPops ρ es ks)
  | [], [], ks, _, hn, _ => by
    obtain rfl : ks = [] := List.eq_nil_of_length_eq_zero hn.symm
    exact ⟨[], rfl, rfl, rfl⟩
  | .atom a :: ss, es, ks, h, hn, hm => by
    cases ha : atomItem a with
    | none =>
      simp only [chkS, ha] at h
      have e := (SplicePops.of_fallPops (rd := rd) (σ := σ) (FallPops.atom a)).append
        (chkS_splicePops ρ hσ ss es ks h hn hm)
      rwa [Atom.pops_item, ha, Option.toList_none, List.map_nil, List.nil_append, List.nil_append] at e
    | some i =>
      rcases es with _ | ⟨_ | _ | _, es⟩ <;> simp only [chkS, ha, Bool.false_eq_true] at h
      rename_i s ts
      rw [Bool.and_eq_true] at h
      have e := (SplicePops.of_fallPops (rd := rd) (σ := σ) (FallPops.atom a)).append
        (chkS_splicePops ρ hσ ss es ks h.2 (by simpa [expCalls] using hn)
          fun t n A hA => hm t n A (List.mem_cons_of_mem _ hA))
      rw [Atom.pops_item, ha, Option.toList_some, itemsOk_pops ρ hσ _ _ h.1, List.nil_append] at e
      exact e
  | .match_ x arms :: ss, .mat t n A :: es, ks, h, hn, hm => by
    simp only [chkS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨hx, hl⟩, ha⟩, hr⟩ := h
    obtain ⟨k, hk, hk64, ht⟩ := hm t n A List.mem_cons_self
    have hxk : σ x = ofK (addressOfIndex k) := (valOk_sound hx ρ hσ).trans ht
    have hok := ha k hk
    have hkl : k < arms.length := hl ▸ hk
    unfold armOk at hok
    split at hok
    · rename_i l hl'
      have hf : FallPops rd σ [.match_ x arms] (l.map (itemPop rd σ)) := by
        refine FallPops.match_ hkl hk64 hxk ?_
        rw [← List.getD_eq_getElem _ [] hkl]
        exact armItems_fallPops _ hl'
      have e := (SplicePops.of_fallPops hf).append (chkS_splicePops ρ hσ ss es ks hr (by simpa [expCalls] using hn)
        fun t n A hA => hm t n A (List.mem_cons_of_mem _ hA))
      rw [List.nil_append, itemsOk_pops ρ hσ _ _ hok] at e
      simpa only [expPops, ht, Memory.logG_spec hk64, List.singleton_append] using e
    · cases hok
  | .call f args rets :: ss, .call :: es, ks, h, hn, hm => by
    obtain ⟨k, ks, rfl⟩ : ∃ k t, ks = k :: t := List.exists_cons_of_ne_nil (by
      rintro rfl; simp [expCalls] at hn)
    exact (SplicePops.call (rd := rd) (σ := σ) f args rets k).append
      (chkS_splicePops ρ hσ ss es ks h (by simpa [expCalls] using hn)
        fun t n A hA => hm t n A (List.mem_cons_of_mem _ hA))
  | [], _ :: _, _, h, _, _ | .match_ .. :: _, [], _, h, _, _ | .match_ .. :: _, .item .. :: _, _, h, _, _
  | .match_ .. :: _, .call :: _, _, h, _, _ | .call .. :: _, [], _, h, _, _
  | .call .. :: _, .item .. :: _, _, h, _, _ | .call .. :: _, .mat .. :: _, _, h, _, _
  | .ite .. :: _, _, _, h, _, _ | .callIf .. :: _, _, _, h, _, _ | .dispatch .. :: _, _, _, h, _, _
  | .ret .. :: _, _, _, h, _, _ => by simp [chkS] at h

/-- The values a block returns, if it is a `return`. -/
def lastRet : Option Stmt → Option (List V)
  | some (.ret vs) => some vs
  | _ => none

theorem lastRet_eq {x : Option Stmt} {vs : List V} (h : lastRet x = some vs) : x = some (.ret vs) := by
  rcases x with _ | s
  · cases h
  · cases s <;> simp_all [lastRet]

/-! ## `sp_layer`'s pops -/

/-- A run of `n` names' terms. -/
def runE {Y : Type} (n : ℕ) (f : ℕ → Y) : List (Tm Y) := (List.range n).map fun j => .v (f j)

/-- Arm `v` of digit `i`: the chain's start, below the last digit. -/
def slArm (i v : ℕ) : List (String × List (Tm LName)) :=
  if v < 15 then [("wots_chain", runE 2 (.cv i v))] else []

/-- `sp_layer`'s expected pops: its counter's bytes in the exponent, its grid but the first cell,
the grid's edge lane, its digits, then each digit's dispatch. -/
def slEx : List (PopExp LName) :=
  [.item "sp_ctr" (runE 4 .ctr), .item "sp_stream" (runE 40 fun k => .st (k + 1)),
    .item "sp_stream_lane" [.v .lane], .item "sp_digits" (runE 36 .dig)] ++
    (List.range 36).map fun i => .mat (.v (.dig i)) 16 (slArm i)

/-- Where `sp_layer`'s values end. -/
abbrev slHi : ℕ := 2 ^ 32

theorem sl_lastRet : (lastRet Fn.«sp_layer».core.body.getLast?).isSome = true := by decide +kernel

theorem sl_mats : matsOf slEx = (List.range 36).map fun i => (.v (.dig i), 16) := rfl

theorem sl_chk : chkS slMap 0 slHi Fn.«sp_layer».core.body.dropLast slEx = true := by decide +kernel

/-- **`sp_layer`'s entries**, from its names' words. -/
noncomputable def slPops (ρ : LName → E) : List Pop := expPops ρ slEx []

/-- **`sp_layer` pops its entries**: names satisfying its reference function whose digits are
`g^{d i}` (`d i < 16`) make its body return under the map's valuation, setting up no call and
popping `slPops ρ`. -/
theorem sl_pops {rd : Reader} {ρ : LName → E} {d : ℕ → ℕ} (hd : ∀ i < 36, d i < 16 ∧ ρ (.dig i) = gpow (d i)) :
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
  rw [← List.dropLast_append_getLast? _ (lastRet_eq hvs), walk_append_fall' _ hw]
  simp [walk, walk1, Out.seq, Out.pre]

/-- **`sp_layer` is complete, popping its entries**: names satisfying its reference function, its
digits `g^{d i}`, give a valuation of its body, the map's, taking the parameters to their words,
under which the body holds returning the returned terms' words, and returns popping `slPops ρ`. -/
theorem sp_layer_complete {C : CallRel} {rd : Reader} {ρ : LName → E} {d : ℕ → ℕ}
    (hsat : Cmd.SatList rd ρ spLayerRef.body) (hd : ∀ i < 36, d i < 16 ∧ ρ (.dig i) = gpow (d i)) :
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
def sphLo : ℕ := val% «main_loop3» "s3.i4:verify_lean_sphincs.s0#0"

/-- The first value after it, the counter's step. -/
def sphHi : ℕ := val% «main_loop3» "s5#0"

/-- A hint's expected item: `n` names' terms. -/
def runI (s : String) (n : ℕ) (f : ℕ → SphName) : PopExp SphName := .item s (runE n f)

/-- A `match` whose arms pop nothing. -/
def matN (x : SphName) (n : ℕ) : PopExp SphName := .mat (.v x) n fun _ => []

/-- FORS tree `ch`'s expected pops: its secret, its siblings, its `Q` cells, its two windows'
dispatches. -/
def sphForsEx (ch : ℕ) : List (PopExp SphName) :=
  [runI "sp_fors" 2 (.fsec ch), runI "sp_fors_sibs" 20 (.fsib ch), runI "sp_fors_q" 6 (.fq ch),
    matN (.fw (2 * ch)) 32, matN (.fw (2 * ch + 1)) 32]

/-- **`verify_lean_sphincs`'s expected pops**: the claim's hint, the index's pieces and windows,
the randomizer, the top windows' parts, the FORS windows, the FORS key's grid and edges, the FORS
trees, then each layer's path siblings, its call and its window's dispatch; the top layer's `Q`
cells before its last two windows' dispatches; the digest's unused lane. -/
def sphEx : List (PopExp SphName) :=
  [runI "sp_claim" 18 .c, runI "sp_index" 5 .hx, runI "sp_index_windows" 5 .win, runI "sp_rand" 3 .rand,
    runI "sp_g" 3 .g, runI "sp_fors_windows" 32 .fw, runI "sp_roots" 17 (fun k => .roots (k + 1)),
    runI "sp_roots_edges" 2 .re] ++ (List.range 16).flatMap sphForsEx ++
  [runI "sp_sibs" 10 (.sib 0), .call, matN (.win 0) 256, runI "sp_sibs" 10 (.sib 1), .call, matN (.win 1) 32,
    runI "sp_sibs" 36 (.sib 2), .call, runI "sp_top_q" 14 .qt, matN (.win 2) 8, matN (.win 3) 256,
    matN (.win 4) 256, runI "sp_junk" 1 fun _ => .junk]

theorem sph_chk : chkS sphMap sphLo sphHi sphSeg sphEx = true := by decide +kernel

theorem sph_mats : matsOf sphEx =
    (List.range 32).map (fun i => (.v (.fw i), 32)) ++ (List.range 5).map fun j => (.v (.win j), spWinArms j) := rfl

/-- **`verify_lean_sphincs` pops its expected entries, its calls' entries spliced in**: under a
valuation whose words on `sphLo ..< sphHi` are the map's, the FORS windows and the index windows
each `g^k` below their arm counts. -/
theorem sphincs_splicePops {rd : Reader} {σ : Val} {ρ : SphName → E}
    (hσ : ∀ k, sphLo ≤ k → k < sphHi → σ (.n k) = sphMap.sig ρ (.n k))
    (hfw : ∀ i < 32, ∃ k < 32, ρ (.fw i) = gpow k) (hwin : ∀ j < 5, ∃ k < spWinArms j, ρ (.win j) = gpow k)
    (k0 k1 k2 : List Pop) :
    SplicePops rd σ sphSeg [k0, k1, k2] (expPops ρ sphEx [k0, k1, k2]) := by
  refine chkS_splicePops ρ hσ _ _ _ sph_chk rfl fun t n A hA => ?_
  have hm := mem_matsOf hA
  rw [sph_mats, List.mem_append, List.mem_map, List.mem_map] at hm
  rcases hm with ⟨i, hi, he⟩ | ⟨j, hj, he⟩ <;> cases he
  · obtain ⟨k, hk, e⟩ := hfw i (List.mem_range.mp hi)
    exact ⟨k, hk, by omega, by rw [Tm.eval, e]; exact Value.gen_pow_eq_ofK _⟩
  · have hj := List.mem_range.mp hj
    obtain ⟨k, hk, e⟩ := hwin j hj
    have : spWinArms j ≤ 256 := by unfold spWinArms; split_ifs <;> omega
    exact ⟨k, hk, by omega, by rw [Tm.eval, e]; exact Value.gen_pow_eq_ofK _⟩

/-! ## The calls of a checked block -/

section Calls

variable {X : Type} [DecidableEq X]

/-- The top-level calls: their callees, arguments and returns. -/
def callsOf : List Stmt → List (FnId × List V × List V)
  | [] => []
  | .call f args rets :: ss => (f, args, rets) :: callsOf ss
  | _ :: ss => callsOf ss

theorem walkArms_fall {σ : Val} {x : V} {es : List Ev} :
    ∀ (arms : List (List Stmt)) (j : ℕ), walkArms σ x j arms = .fall es → ∃ b ∈ arms, walk σ b = .fall es
  | [], _, h => by rw [walkArms] at h; cases h
  | a :: as, j, h => by
    rw [walkArms] at h
    split_ifs at h
    · exact ⟨a, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hw⟩ := walkArms_fall as (j + 1) h
      exact ⟨b, List.mem_cons_of_mem _ hb, hw⟩

theorem calls_armItems {σ : Val} : ∀ (ss : List Stmt) {l : List (String × Dest)} {es : List Ev},
    armItems ss = some l → walk σ ss = .fall es → calls es = []
  | [], _, _, _, hw => by rw [walk] at hw; cases hw; rfl
  | .atom a :: ss, l, es, h, hw => by
    simp only [armItems, Option.map_eq_some_iff] at h
    obtain ⟨l', h', -⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rw [calls_append', calls_armItems ss h' h2]
    rfl
  | .ite .. :: _, _, _, h, _ | .match_ .. :: _, _, _, h, _ | .call .. :: _, _, _, h, _
  | .callIf .. :: _, _, _, h, _ | .dispatch .. :: _, _, _, h, _ | .ret .. :: _, _, _, h, _ => by
    simp [armItems] at h

/-- **The calls a checked block sets up** are its top-level calls, each entered. -/
theorem calls_chkS {m : Map X} {lo hi : ℕ} {σ : Val} :
    ∀ (ss : List Stmt) (es : List (PopExp X)) {evs : List Ev}, chkS m lo hi ss es = true →
      walk σ ss = .fall evs → calls evs = (callsOf ss).map fun c => ⟨c.1, c.2.1, c.2.2, true⟩
  | [], _, _, _, hw => by rw [walk] at hw; cases hw; rfl
  | .atom a :: ss, es, evs, h, hw => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    have hr : ∃ es', chkS m lo hi ss es' = true := by
      cases ha : atomItem a with
      | none => simp only [chkS, ha] at h; exact ⟨_, h⟩
      | some i =>
        rcases es with _ | ⟨_ | _ | _, es⟩ <;> simp only [chkS, ha, Bool.false_eq_true, Bool.and_eq_true] at h
        exact ⟨_, h.2⟩
    obtain ⟨es', hr⟩ := hr
    rw [calls_append', calls_chkS ss es' hr h2]
    rfl
  | .match_ x arms :: ss, .mat t n A :: es, evs, h, hw => by
    simp only [chkS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨-, hl⟩, ha⟩, hr⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    obtain ⟨b, hb, hwb⟩ := walkArms_fall arms 0 h1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hok := ha k (hl ▸ hk)
    rw [List.getD_eq_getElem _ _ hk] at hok
    unfold armOk at hok
    split at hok
    · rename_i l hl'
      rw [calls_append', calls_armItems _ hl' hwb, calls_chkS ss es hr h2]
      rfl
    · cases hok
  | .call f args rets :: ss, .call :: es, evs, h, hw => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rw [calls_append', calls_chkS ss es h h2]
    rfl
  | .match_ .. :: _, [], _, h, _ | .match_ .. :: _, .item .. :: _, _, h, _
  | .match_ .. :: _, .call :: _, _, h, _ | .call .. :: _, [], _, h, _
  | .call .. :: _, .item .. :: _, _, h, _ | .call .. :: _, .mat .. :: _, _, h, _
  | .ite .. :: _, _, _, h, _ | .callIf .. :: _, _, _, h, _ | .dispatch .. :: _, _, _, h, _
  | .ret .. :: _, _, _, h, _ => by simp [chkS] at h

/-- A statement's atom. -/
def Stmt.atom? : Stmt → Option Atom
  | .atom a => some a
  | _ => none

/-- The top-level atoms and the atoms of the `match`es' arms. -/
def atomsOf : List Stmt → List Atom
  | [] => []
  | .atom a :: ss => a :: atomsOf ss
  | .match_ _ arms :: ss => arms.flatten.filterMap Stmt.atom? ++ atomsOf ss
  | _ :: ss => atomsOf ss

theorem atoms_armItems {σ : Val} : ∀ (ss : List Stmt) {l : List (String × Dest)} {es : List Ev},
    armItems ss = some l → walk σ ss = .fall es → ∀ a, Ev.atom a ∈ es → Stmt.atom a ∈ ss
  | [], _, _, _, hw, _, he => by rw [walk] at hw; cases hw; cases he
  | .atom b :: ss, l, es, h, hw, a, he => by
    simp only [armItems, Option.map_eq_some_iff] at h
    obtain ⟨l', h', -⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rcases List.mem_append.mp he with he | he
    · rw [List.mem_singleton, Ev.atom.injEq] at he
      subst he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (atoms_armItems ss h' h2 a he)
  | .ite .. :: _, _, _, h, _, _, _ | .match_ .. :: _, _, _, h, _, _, _ | .call .. :: _, _, _, h, _, _, _
  | .callIf .. :: _, _, _, h, _, _, _ | .dispatch .. :: _, _, _, h, _, _, _ | .ret .. :: _, _, _, h, _, _, _ => by
    simp [armItems] at h

/-- **The atoms a checked block runs** are among its atoms and its arms'. -/
theorem atoms_chkS {m : Map X} {lo hi : ℕ} {σ : Val} :
    ∀ (ss : List Stmt) (es : List (PopExp X)) {evs : List Ev}, chkS m lo hi ss es = true →
      walk σ ss = .fall evs → ∀ a, Ev.atom a ∈ evs → a ∈ atomsOf ss
  | [], _, _, _, hw, _, he => by rw [walk] at hw; cases hw; cases he
  | .atom b :: ss, es, evs, h, hw, a, he => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    have hr : ∃ es', chkS m lo hi ss es' = true := by
      cases ha : atomItem b with
      | none => simp only [chkS, ha] at h; exact ⟨_, h⟩
      | some i =>
        rcases es with _ | ⟨_ | _ | _, es⟩ <;> simp only [chkS, ha, Bool.false_eq_true, Bool.and_eq_true] at h
        exact ⟨_, h.2⟩
    obtain ⟨es', hr⟩ := hr
    rcases List.mem_append.mp he with he | he
    · rw [List.mem_singleton, Ev.atom.injEq] at he
      subst he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (atoms_chkS ss es' hr h2 a he)
  | .match_ x arms :: ss, .mat t n A :: es, evs, h, hw, a, he => by
    simp only [chkS, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨-, hl⟩, ha⟩, hr⟩ := h
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    obtain ⟨b, hb, hwb⟩ := walkArms_fall arms 0 h1
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    have hok := ha k (hl ▸ hk)
    rw [List.getD_eq_getElem _ _ hk] at hok
    unfold armOk at hok
    split at hok
    · rename_i l hl'
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ (List.mem_filterMap.mpr
          ⟨_, List.mem_flatten.mpr ⟨_, hb, atoms_armItems _ hl' hwb a he⟩, rfl⟩)
      · exact List.mem_append_right _ (atoms_chkS ss es hr h2 a he)
    · cases hok
  | .call f args rets :: ss, .call :: es, evs, h, hw, a, he => by
    rw [walk] at hw
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall hw
    rw [walk1] at h1
    cases h1
    rcases List.mem_append.mp he with he | he
    · simp at he
    · exact atoms_chkS ss es h h2 a he
  | .match_ .. :: _, [], _, h, _, _, _ | .match_ .. :: _, .item .. :: _, _, h, _, _, _
  | .match_ .. :: _, .call :: _, _, h, _, _, _ | .call .. :: _, [], _, h, _, _, _
  | .call .. :: _, .item .. :: _, _, h, _, _, _ | .call .. :: _, .mat .. :: _, _, h, _, _, _
  | .ite .. :: _, _, _, h, _, _, _ | .callIf .. :: _, _, _, h, _, _, _ | .dispatch .. :: _, _, _, h, _, _, _
  | .ret .. :: _, _, _, h, _, _, _ => by simp [chkS] at h

end Calls

/-! ## The honest entries -/

section Honest

variable {X : Type} [DecidableEq X]

omit [DecidableEq X] in
theorem expPops_append_nc {ρ : X → E} : ∀ (a b : List (PopExp X)) (ks : List (List Pop)), expCalls a = 0 →
    expPops ρ (a ++ b) ks = expPops ρ a [] ++ expPops ρ b ks
  | [], _, _, _ => rfl
  | .item s ts :: a, b, ks, h => by
    rw [List.cons_append, expPops, expPops, expPops_append_nc a b ks (by simpa [expCalls] using h)]
    rfl
  | .mat t n A :: a, b, ks, h => by
    rw [List.cons_append, expPops, expPops, expPops_append_nc a b ks (by simpa [expCalls] using h),
      List.append_assoc]
  | .call :: _, _, _, h => by simp [expCalls] at h

omit [DecidableEq X] in
theorem expPops_map_nc {α : Type} {ρ : X → E} (f : α → PopExp X) (hf : ∀ x, expCalls [f x] = 0) :
    ∀ l : List α, expPops ρ (l.map f) [] = l.flatMap fun x => expPops ρ [f x] []
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, show f x :: l.map f = [f x] ++ l.map f from rfl, expPops_append_nc _ _ _ (hf x),
      expPops_map_nc f hf l, List.flatMap_cons]

/-- A filter of a map, as a flat map. -/
theorem map_filter_map {α β γ : Type} (g : α → β) (p : β → Bool) (f : β → γ) :
    ∀ l : List α, ((l.map g).filter p).map f = l.flatMap fun x => if p (g x) then [f (g x)] else []
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.filter_cons, List.flatMap_cons, ← map_filter_map g p f l]
    split <;> simp

variable {D : SlData}

theorem SlData.ctr_eq (hsig : 652 ≤ D.sig.length) : D.ctr = (List.range 4).map fun j => D.ctr.getD j 0 :=
  (range_map_getD 0 (SlData.ctr_length hsig)).symm

theorem SlData.length_digits : D.digits.length = 36 := by
  rw [SlData.digits_eq]
  simp

theorem SlData.length_values (hsig : 652 ≤ D.sig.length) : D.values.length = 36 := by
  rw [SlData.values_eq hsig]
  simp

theorem SlData.length_ends (hP : D.P.length = 18) (hsig : 652 ≤ D.sig.length) : D.ends.length = 648 := by
  rw [SlData.ends_eq hsig, List.length_flatMap,
    List.map_congr_left (g := fun _ => 18) fun i hi => SlData.chainAt_length hP hsig (List.mem_range.mp hi) _]
  simp

theorem SlData.chainAt_zero (i : ℕ) : D.chainAt i 0 = D.values.getD i [] := by
  simp [SlData.chainAt, Sphincs.chain]

/-- **An honest call's entries are its layer's.** -/
theorem slPops_honest {rd : Reader} {args : List E} (hP : D.P.length = 18) (hsig : 652 ≤ D.sig.length) :
    slPops (slHonest rd D args) = slHints D := by
  have hl := SlData.length_ends hP hsig
  rw [slPops, slEx, expPops_append_nc _ _ _ rfl, expPops_map_nc _ (fun _ => rfl)]
  simp only [slHints, expPops, List.append_nil]
  congr 1
  · refine congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ (congrArg₂ List.cons ?_ rfl)))
    · show ("sp_ctr", (List.range 4).map fun j => Prover.count (D.ctr.getD j 0).toNat) = _
      rw [Prover.exponentBytes, SlData.ctr_eq hsig, List.map_map]
      rfl
    · refine Prod.ext rfl ?_
      show (List.range 40).map (fun k => honestGrid D.ends (k + 1)) = _
      rw [← range_map_getD 0 (show (Prover.keyGrid D.ends).1.length = 40 by simp [Prover.keyGrid, hl])]
      exact List.map_congr_left fun k hk =>
        (honestGrid_hint _ (by omega) (by rw [hl]; simp at hk; omega)).symm
    · refine Prod.ext rfl ?_
      show [D.lane] = _
      simp [SlData.lane, Prover.keyGrid, hl]
    · refine Prod.ext rfl ?_
      show (List.range 36).map (fun i => Prover.count (D.d i)) = _
      rw [← range_map_getD 0 SlData.length_digits, List.map_map]
      rfl
  · rw [zip_range [] 0 (SlData.length_values hsig) SlData.length_digits, map_filter_map]
    refine List.flatMap_congr fun i hi => ?_
    have h16 := SlData.d_lt (D := D) i
    have hlog : Memory.logG ((Tm.v (LName.dig i)).eval (slHonest rd D args)) = D.d i := by
      show Memory.logG (Prover.count (D.d i)) = _
      rw [show Prover.count (D.d i) = gen ^ D.d i from rfl, Value.gen_pow_eq_ofK, Memory.logG_spec (by omega)]
    rw [hlog, show D.digits.getD i 0 = D.d i from rfl]
    by_cases h : D.d i < 15
    · have h' : D.d i < Sphincs.chainLength - 1 := h
      simp only [slArm, h, h', decide_true, ↓reduceIte, List.map_cons, List.map_nil]
      refine congrArg (· :: []) (Prod.ext rfl ?_)
      show [slHonest rd D args (.cv i (D.d i) 0), slHonest rd D args (.cv i (D.d i) 1)] = _
      simp only [slHonest, ↓reduceIte, Nat.reduceDiv, Nat.reduceMod, SlData.chainAt_zero, bytesCells_pair]
      rfl
    · have h' : ¬ D.d i < Sphincs.chainLength - 1 := h
      simp only [slArm, h, h', decide_false, Bool.false_eq_true, ↓reduceIte, List.map_nil]

set_option maxRecDepth 20000 in
/-- **The check's honest entries** are `sphSegPops`, each layer's spliced in. -/
theorem sphSegPops_honest {rd : Reader} {bb p : E} {pk : Sphincs.PublicKey} {m : HashSig.Message}
    {σ : Sphincs.Signature} :
    expPops (sphHonest rd bb p pk m σ) sphEx [spLayerPops pk m σ 0, spLayerPops pk m σ 1, spLayerPops pk m σ 2] =
      sphSegPops pk m σ := rfl

end Honest

end
end LeanVM.Guest.Functions.Sig

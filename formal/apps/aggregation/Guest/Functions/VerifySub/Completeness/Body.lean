/-
  Guest.Functions.VerifySub.Completeness.Body

  `verify_sub`'s body holds on its honest valuation, from the memory's words and the oracle's
  values (`VsSecData`).
-/

module

public import Guest.Functions.VerifySub.Completeness.Vals
public import Guest.Functions.VerifySub.Completeness.Side
public import Guest.Functions.Tables.FlatAt
public import Guest.Functions.Common.Atoms
import Guest.Functions.Common.KeyTrie
import Guest.Functions.Bits.GrindRc
import Guest.Functions.VerifySub.Body
import Guest.CoreLemmas
import Guest.Value.KeccakLayout
import Mathlib.Data.List.GetD

/-!
# The body, honestly

`VsSecData rd w args`: what the honest valuation `ς = vsσ rd w args` needs of the memory `rd` and the
oracle `w` (the allocations, the `frameAddr`s, the callees' returns, the grinds' windows): the
stream's first eleven words, the words of the buffers the body reads (`dims_g`, the exponent tables'
squares at the push blocks, the two returned states' capacities, the claims, `zeta`, `bc_point`), the
words of those it stores into, as the body's own values (`table_rows`, `kappa_base`, `fp_w`, `idx_tab`,
the ring map's challenges, `c_table`, the deferred claim's cells), the three frame runs, the callees'
powers of `g` (the rate, the memory's log, the stack's log, the bus depth) and the two inlined grinds'
windows.

`vsSidePieces`: the atoms of the body whose side condition is not automatic, but the `KECCAK`s;
`vs_sideHolds` proves each, and each `KECCAK` from its zero value slots. `vs_dispOk`: the three
dispatches' selectors. `vs_bodyHolds`: the whole body holds under the trivial call relation.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval LeanVM.Guest.Functions.Tables
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common.Parameters

@[expose] public section

/-! ## The atoms needing a side condition -/

/-- Slot weight `i`'s value: `opening_message`'s first, then the fifteen squeezes'. -/
def vsFpwV (i : ℕ) : ℕ := if i = 0 then 375 else 394 + 13 * (i - 1)

/-- `c_table`'s word `j = 8 p + b`'s value. -/
def vsCtabV (j : ℕ) : ℕ := if j / 8 = 0 then 958 + 64 * (j % 8) else 958 + 64 * (j % 8) + 9 * (j / 8)

def vsSPw : List Atom := (List.range 11).map fun k ↦ .load (.n (vsWv k)) (.n 25) k
def vsSProws : List Atom := (List.range 6).map fun i ↦ .load (.n (vsWv (i + 1))) (.n 26) i
def vsSPquot : List Atom := [.mul (.n 64) (.n 66) (.n 65), .mul (.n 72) (.n 79) (.n 78)]
def vsSPrng : List Atom :=
  [.rangeCheck (.n 66) (.n 68) (.n 69) (.n 70) (.n 67), .rangeCheck (.n 72) (.n 74) (.n 75) (.n 76) (.n 73),
    .rangeCheck (.n 79) (.n 80) (.n 81) (.n 82) (.n 77), .rangeCheck (.n 290) (.n 292) (.n 293) (.n 294) (.n 291),
    .rangeCheck (.n 380) (.n 382) (.n 383) (.n 384) (.n 381)]
def vsSPdims0 : List Atom := [.load (.n 72) (.n 71) 0]
def vsSPdims : List Atom := .load (.n 653) (.n 71) 6 :: (List.range 6).map fun t ↦ .load (.n (86 + t)) (.n 71) (1 + t)
def vsSPkb : List Atom := (List.range 8).map fun i ↦ .load (.n (84 + i)) (.n 83) i
def vsSPpush : List Atom :=
  (List.range nPush).map fun b ↦ .load (.n (vsPushD b)) (.n (vsPushP b)) (Tables.blockKappaAdj b)
def vsSPfpw : List Atom := (List.range 16).map fun i ↦ .load (.n (vsFpwV i)) (.n 388) i
def vsSPst1 : List Atom := (List.range 5).map fun j ↦ .load (.n (389 + j)) (.n 377) (8 + j)
def vsSPst2 : List Atom := (List.range 5).map fun j ↦ .load (.n (673 + j)) (.n 668) (8 + j)
def vsSPidx : List Atom := (List.range 34).map fun t ↦ .load (.n (610 + t)) (.n 609) t
def vsSPnonce : List Atom := [.load (.n 670) (.n 669) 0]
def vsSPmaps : List Atom := (List.range 16).map fun i ↦ .load (.n (vsCh i)) (.n 956) i
def vsSPctab : List Atom := (List.range 64).map fun j ↦ .load (.n (vsCtabV j)) (.n 957) j
def vsSPood : List Atom := [.load (.n 2040) (.n 372) 0]
def vsSPlam : List Atom :=
  (List.range vsBatched).map fun i ↦ .load (.n (1484 + 4 * i)) (.n (vsClaimAt (vsKept i)).1) (vsClaimAt (vsKept i)).2
def vsSPz : List Atom := (List.range 19).map fun k ↦ .load (.n (2053 + k)) (.n 266) k
def vsSPal : List Atom := (List.range 4).map fun k ↦ .load (.n (2072 + k)) (.n 644) k
def vsSPout : List Atom :=
  (List.range 19).map (fun k ↦ .load (.n (2053 + k)) (.n 5) k) ++
    (List.range 4).map (fun k ↦ .load (.n (2072 + k)) (.n 5) (19 + k)) ++ [.load (.n 650) (.n 5) 23]
def vsSPfa : List Atom :=
  [.frameAddr (.n 370) (vRun 302 13), .frameAddr (.n 602) (vRun 589 13), .frameAddr (.n 2043) (vRun 1471 13)]

/-- The atoms of a list of statements. -/
def vsAtomsOf (l : List Stmt) : List Atom := l.filterMap fun s ↦ match s with
  | .atom a => some a
  | _ => none

theorem vs_mem_atomsOf {l : List Stmt} {a : Atom} (h : a ∈ vsAtomsOf l) : Stmt.atom a ∈ l := by
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.1 h
  cases s <;> simp_all

/-- The two inlined grinds: the out-of-domain sample's and the ring map's. -/
def vsSPg1 : List Atom := vsAtomsOf (gcInlineOT 15 315 winTabAt (.n 303) (.n 4))
def vsSPg2 : List Atom := vsAtomsOf (gcInlineOT 13 691 winTabAt (.n 679) (.n 4))

/-- The atoms of the body needing a side condition, piece by piece, but the `KECCAK`s. -/
def vsSidePieces : List Atom :=
  [vsSPw, vsSProws, vsSPquot, vsSPrng, vsSPdims0, vsSPdims, vsSPkb, vsSPpush, vsSPfpw, vsSPst1, vsSPst2,
    vsSPidx, vsSPnonce, vsSPmaps, vsSPctab, vsSPood, vsSPlam, vsSPz, vsSPal, vsSPout, vsSPfa, vsSPg1,
    vsSPg2].flatten

/-- A `KECCAK` atom. -/
def isKeccakA : Atom → Bool
  | .keccak .. => true
  | _ => false

/-- A statement is no atom needing a side condition, a `KECCAK`, or one of `vsSidePieces`. -/
def vsSideOk : Stmt → Bool
  | .atom a => !needsSide a || isKeccakA a || vsSidePieces.any (atomEqb a)
  | _ => true

theorem vs_sideCls : vsCPre.all vsSideOk = true := by
  have e : vsSideOk = fun s ↦ (match s with | .atom a => !needsSide a || isKeccakA a | _ => true) ||
      vsSidePieces.any (match s with | .atom a => atomEqb a | _ => fun _ ↦ false) := by
    funext s; cases s <;> simp [vsSideOk, Bool.or_assoc]
  rw [e]
  exact all_any_of_allMatch (kx := fun | .atom a => atomKey a | _ => 0) (ky := atomKey) (d := 12)
    (by decide +kernel)

theorem vs_side_mem {a : Atom} (hs : Stmt.atom a ∈ vsCPre) (hn : needsSide a = true)
    (hk : isKeccakA a = false) : a ∈ vsSidePieces := by
  have h := List.all_eq_true.mp vs_sideCls _ hs
  simp only [vsSideOk, hn, hk, Bool.not_true, Bool.false_or] at h
  obtain ⟨b, hb, he⟩ := List.any_eq_true.mp h
  exact atomEqb_sound he ▸ hb

/-- The loads into fresh values, no stores. -/
theorem vs_notS : ∀ a ∈ vsSPw ++ vsSPdims ++ vsSPpush ++ vsSPst1 ++ vsSPst2 ++ vsSPnonce ++ vsSPood ++
    vsSPlam ++ vsSPz ++ vsSPal, a ∉ vsSL := by decide +kernel

/-- The `KECCAK`s: `fs_perm`'s flags, seventeen reads, thirteen outputs, the value slots at the zero run. -/
def vsKShapeB : Stmt → Bool
  | .atom (.keccak ins outs f) => decide (f = fsFlags) && decide (outs.length = 13) &&
      decide (ins.drop 13 = [.n 8, .n 9, .n 8, .n 9])
  | _ => true

theorem vs_kshape : vsCPre.all vsKShapeB = true := by decide +kernel

/-! ## What the body takes -/

/-- **What the honest valuation needs** of the memory and the oracle. -/
structure VsSecData (rd : Reader) (w : ℕ → E) (args : List E) : Type where
  hl : args.length = 6
  /-- The memory is defined below `2^κ`. -/
  κ : ℕ
  hκ : 14 ≤ κ
  hlow : LowDef κ rd
  /-- The stream's first eleven words: the eight sizes, the root's two, the nonce; the row counts in
  `table_rows`. -/
  ws : List E
  hws : ∀ k < 11, LoadHolds rd (w 25) k (ws.getD k 0)
  hrows : ∀ i < 6, LoadHolds rd (w 26) i (ws.getD (i + 1) 0)
  /-- The rate and the memory's log, as `g_power_of_word` returns them. -/
  rate : ℕ
  logMem : ℕ
  hr1 : 1 ≤ rate
  hr4 : rate ≤ 4
  hlm1 : 1 ≤ logMem
  hlm30 : logMem ≤ 30
  h64 : w 64 = gen ^ rate
  h72 : w 72 = gen ^ logMem
  /-- `dims_g`, `kappa_base`, the push blocks' squares. -/
  hsW : List E
  hsWl : hsW.length = 6
  hdims : ReadsAt rd (w 71) (w 72 :: hsW)
  hkb : ReadsAt rd (w 83) (1 :: w 72 :: hsW)
  hpush : ∀ b < nPush, ∃ v, LoadHolds rd
    (args.getD 4 0 * (1 :: w 72 :: hsW).getD (Tables.blockKappaSrc.getD b 0) 0) (Tables.blockKappaAdj b) v
  /-- The `KECCAK` table's height's word is in `K` (the point-copy loop's condition). -/
  hτK : IsInK (hsW.getD 5 0)
  /-- The stack's log and the bus depth, as `log2_ceil_in_the_exponent` returns them. -/
  m : ℕ
  d : ℕ
  hm20 : 20 ≤ m
  hm30 : m ≤ 30
  hd20 : 20 ≤ d
  hd33 : d ≤ 33
  h288 : w 288 = gen ^ m
  h265 : w 265 = gen ^ d
  /-- The window tables at `g_squares·g^WIN_TAB_AT`; the inlined grinds' windows, which pass. -/
  hwt : WinTabs rd (args.getD 4 0 * gen ^ winTabAt)
  hgw1 : ∀ j ≤ gcW 15, w (315 + j) = gcWin 15 (vsσ rd w args (.n 303)) j
  hpow1 : ((vsσ rd w args (.n 303)).limb 0).lane.toNat % 2 ^ 15 = 0
  hgw2 : ∀ j ≤ gcW 13, w (691 + j) = gcWin 13 (vsσ rd w args (.n 679)) j
  hpow2 : ((vsσ rd w args (.n 679)).limb 0).lane.toNat % 2 ^ 13 = 0
  /-- The three frame runs: the out-of-domain grind's permutation, the bus challenges' state, the
  batching squeeze's permutation. -/
  hfr1 : ReadsAt rd (w 370) ((List.range 13).map fun k ↦ vsσ rd w args (.n (302 + k)))
  hfr2 : ReadsAt rd (w 602) ((List.range 13).map fun k ↦ vsσ rd w args (.n (589 + k)))
  hfr3 : ReadsAt rd (w 2043) ((List.range 13).map fun k ↦ vsσ rd w args (.n (1471 + k)))
  /-- `fp_w`; the capacities of the states `opening_message` and `verify_keccak` return. -/
  hfpw : ReadsAt rd (w 388) ((List.range 16).map fun i ↦ vsσ rd w args (.n (vsFpwV i)))
  hst1 : ∀ j < 5, ∃ v, LoadHolds rd (w 377) (8 + j) v
  hst2 : ∀ j < 5, ∃ v, LoadHolds rd (w 668) (8 + j) v
  /-- `idx_tab`, the ring map's nonce, challenges and `c_table`. -/
  hidx : ReadsAt rd (w 609) ((List.range 34).map fun t ↦ word (vsIdxWords.getD t 0) 0)
  hnonce : ∃ v, LoadHolds rd (w 669) 0 v
  hmaps : ReadsAt rd (w 956) ((List.range 16).map fun i ↦ vsσ rd w args (.n (vsCh i)))
  hct : ReadsAt rd (w 957) ((List.range 64).map fun j ↦ vsσ rd w args (.n (vsCtabV j)))
  /-- The batched claims' values and the out-of-domain value. -/
  hcl : ∀ i < vsBatched, ∃ v, LoadHolds rd (w (vsClaimAt (vsKept i)).1) (vsClaimAt (vsKept i)).2 v
  hood : ∃ v, LoadHolds rd (w 372) 0 v
  /-- `zeta`, `bc_point` and the deferred claim's cells. -/
  zs : List E
  hzl : 19 ≤ zs.length
  hz : ReadsAt rd (w 266) zs
  al : List E
  hall : al.length = 4
  hal : ReadsAt rd (w 644) al
  hout : ReadsAt rd (args.getD 5 0) (zs.take 19 ++ al ++ [w 650])

/-! ## Helpers -/

theorem vs_rdg {rd : Reader} {p : E} {xs : List E} {k : ℕ} (h : ReadsAt rd p xs) (hk : k < xs.length) :
    LoadHolds rd p k (xs.getD k 0) := by
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h k hk

theorem vs_ld_new {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d p : V} {off : ℕ} {v : E}
    (hg : GoodS rd S w σ (.atom (.load d p off))) (hS : Atom.load d p off ∉ S)
    (hv : LoadHolds rd (σ p) off v) : (Atom.load d p off).Holds rd σ := by
  show LoadHolds _ _ _ _
  rw [vsg_rdAt hg hS, rdAt_of_load hv]; exact hv

theorem vs_ld_store {rd : Reader} {σ : Val} {d p : V} {off : ℕ} {v : E} (hd : σ d = v)
    (hv : LoadHolds rd (σ p) off v) : (Atom.load d p off).Holds rd σ := by
  show LoadHolds _ _ _ _
  rw [hd]; exact hv

/-- A store of the values `f i` at `p`, its words `ReadsAt`. -/
theorem vs_storeF {rd : Reader} {σ : Val} {p n : ℕ} {f : ℕ → ℕ}
    (hr : ReadsAt rd (σ (.n p)) ((List.range n).map fun i ↦ σ (.n (f i)))) {i : ℕ} (hi : i < n) :
    (Atom.load (.n (f i)) (.n p) i).Holds rd σ := by
  have h := hr i (by simpa using hi)
  simp only [List.getElem_map, List.getElem_range] at h
  exact h

theorem vs_gen_defined {κ : ℕ} {rd : Reader} (hlow : LowDef κ rd) {a : ℕ} (ha : a < 2 ^ κ) :
    (rd ((gen ^ a).limb 0 * Common.Parameters.addressOfIndex 0)).isSome := by
  rw [gen_pow_eq_ofK, show Common.Parameters.addressOfIndex 0 = 1 from pow_zero _, mul_one]
  rw [show (ofK (Common.Parameters.addressOfIndex a)).limb 0 = Common.Parameters.addressOfIndex a by simp]
  exact hlow a ha

/-- A range check of `g^a` against `g^c`, `a ≤ c < 2^κ`, on an evaluated valuation. -/
theorem vs_rc_holds {κ : ℕ} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} (hlow : LowDef κ rd)
    {x y t1 t2 k : V} (hk : k.idx < y.idx) {a c : ℕ} (hac : a ≤ c) (hc : c < 2 ^ κ)
    (hx : σ x = gen ^ a) (hkv : σ k = gen ^ c) (hg : Good rd S w σ (.rangeCheck x y t1 t2 k)) :
    (Atom.rangeCheck x y t1 t2 k).Holds rd σ := by
  have hy : σ y = gen ^ (c - a) := by
    simp only [Good] at hg
    rw [ite_pos' hk] at hg
    rw [hg.2.2, hkv, hx, ← pow_sub₀ _ gen_ne_zero hac]
  refine holds_of_good hg ?_
  simp only [ForwardEval.Side]
  rw [ite_pos' hk, hx, hy]
  exact ⟨gen_pow_isInK a, vs_gen_defined hlow (by omega), gen_pow_isInK _,
    vs_gen_defined hlow (by omega), pow_ne_zero _ gen_ne_zero⟩

theorem vs_quot_holds {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d x y : V}
    (hd : ¬ (x.idx < d.idx ∧ y.idx < d.idx)) (hy : σ y ≠ 0) (hg : Good rd S w σ (.mul d x y)) :
    (Atom.mul d x y).Holds rd σ := by
  refine holds_of_good hg ?_
  simp only [ForwardEval.Side]
  rw [ite_neg' hd]
  exact hy

/-- **A `KECCAK` with `fs_perm`'s flags and zero value slots holds** on an evaluated valuation. -/
theorem vs_keccak_holds {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {ins outs : List V}
    {f : KeccakFlags} (hg : Good rd S w σ (.keccak ins outs f)) (hf : f = fsFlags) (ho : outs.length = 13)
    (hz : ∀ k < 4, (ins.map σ).getD (13 + k) 0 = 0) : (Atom.keccak ins outs f).Holds rd σ := by
  subst hf
  refine holds_of_good hg ?_
  obtain ⟨s, hin⟩ : ∃ s, keccakInput fsFlags (cellsOf (ins.map σ)) = some s :=
    ⟨_, (Keccak.keccakInput_noVal rfl _ _).2 ⟨fun k ↦ hz k.val k.isLt, rfl⟩⟩
  simp only [ForwardEval.Side, hin]
  rw [ho]; rfl

/-- A `frameAddr` holds when its pointer's words are its run's values. -/
theorem vs_fa_holds {rd : Reader} {σ : Val} {p b : ℕ}
    (hr : ReadsAt rd (σ (.n p)) ((List.range 13).map fun k ↦ σ (.n (b + k)))) :
    (Atom.frameAddr (.n p) (vRun b 13)).Holds rd σ := by
  refine ⟨(hr 0 (by simp)).1, fun k hk x hx ↦ ?_⟩
  have hk' : k < 13 := by simpa [vRun] using hk
  have h := (hr k (by simpa using hk')).2
  rw [hx, Option.some.injEq] at h
  rw [h, getElem_vRun]
  simp

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-! ## The pieces hold -/

/-- `kb` in the frame: `1`, `g^logMem`, `dims_g[1 .. 6]`. -/
theorem vs_kbV (D : VsSecData rd w args) :
    ∀ i < 8, ς (.n (84 + i)) = (1 :: w 72 :: D.hsW).getD i 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, h84, h85, h86⟩ :=
    vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h64 D.h72
  intro i hi
  rcases i with _ | _ | t
  · exact h84
  · rw [h85, D.h72]; rfl
  · rw [show 84 + (t + 2) = 86 + t by omega, h86 t (by omega)]
    rw [rdAt_of_load (vs_rdg D.hdims (k := 1 + t) (by simp [D.hsWl]; omega))]
    simp only [List.getD_cons_succ, show 1 + t = t + 1 by omega]

theorem vs_freshMem {a : Atom} (h : a ∈ vsSPw ∨ a ∈ vsSPdims ∨ a ∈ vsSPpush ∨ a ∈ vsSPst1 ∨ a ∈ vsSPst2 ∨
    a ∈ vsSPnonce ∨ a ∈ vsSPood ∨ a ∈ vsSPlam ∨ a ∈ vsSPz ∨ a ∈ vsSPal) : a ∉ vsSL :=
  vs_notS a (by simp only [List.mem_append]; rcases h with h | h | h | h | h | h | h | h | h | h <;> simp [h])

theorem vsSP_fresh_holds (D : VsSecData rd w args) :
    ∀ a, (a ∈ vsSPw ∨ a ∈ vsSPdims ∨ a ∈ vsSPpush ∨ a ∈ vsSPst1 ∨ a ∈ vsSPst2 ∨ a ∈ vsSPnonce ∨
      a ∈ vsSPood ∨ a ∈ vsSPlam ∨ a ∈ vsSPz ∨ a ∈ vsSPal) → Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  have hS := vs_freshMem ha
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  have pw : ∀ {p : ℕ}, p ∈ vsWVars → ς (.n p) = w p := fun h ↦ vs_w D.hl h
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hk
    exact vs_ld_new hg hS (by rw [pw (by decide)]; exact D.hws k hk)
  · simp only [vsSPdims, List.mem_cons, List.mem_map, List.mem_range] at ha
    rcases ha with rfl | ⟨t, ht, rfl⟩
    · exact vs_ld_new hg hS (by rw [pw (by decide)]; exact vs_rdg D.hdims (k := 6) (by simp [D.hsWl]))
    · exact vs_ld_new hg hS (by rw [pw (by decide)]; exact vs_rdg D.hdims (k := 1 + t) (by simp [D.hsWl]; omega))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hb
    obtain ⟨v, hv⟩ := D.hpush b hb
    have hsrc : ∀ b < nPush, Tables.blockKappaSrc.getD b 0 < 8 := by decide +kernel
    exact vs_ld_new hg hS (v := v) (by rw [vs_pushP D.hl hb, vs_kbV D _ (hsrc b hb), vs_p4 D.hl]; exact hv)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    obtain ⟨v, hv⟩ := D.hst1 j hj
    exact vs_ld_new hg hS (v := v) (by rw [pw (by decide)]; exact hv)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    obtain ⟨v, hv⟩ := D.hst2 j hj
    exact vs_ld_new hg hS (v := v) (by rw [pw (by decide)]; exact hv)
  · simp only [vsSPnonce, List.mem_singleton] at ha
    subst ha
    obtain ⟨v, hv⟩ := D.hnonce
    exact vs_ld_new hg hS (v := v) (by rw [pw (by decide)]; exact hv)
  · simp only [vsSPood, List.mem_singleton] at ha
    subst ha
    obtain ⟨v, hv⟩ := D.hood
    exact vs_ld_new hg hS (v := v) (by rw [pw (by decide)]; exact hv)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    obtain ⟨v, hv⟩ := D.hcl i hi
    have hp : (vsClaimAt (vsKept i)).1 ∈ vsWVars := by
      have e : (vsClaimAt (vsKept i)).1 = 652 ∨ (vsClaimAt (vsKept i)).1 = 6 := by
        unfold vsClaimAt; split_ifs <;> simp
      rcases e with e | e <;> rw [e] <;> decide
    exact vs_ld_new hg hS (v := v) (by rw [pw hp]; exact hv)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hk
    exact vs_ld_new hg hS (by rw [pw (by decide)]; exact vs_rdg D.hz (by have := D.hzl; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hk
    exact vs_ld_new hg hS (by rw [pw (by decide)]; exact vs_rdg D.hal (by have := D.hall; omega))

theorem vsSP_store_holds (D : VsSecData rd w args) :
    ∀ a, (a ∈ vsSProws ∨ a ∈ vsSPdims0 ∨ a ∈ vsSPkb ∨ a ∈ vsSPfpw ∨ a ∈ vsSPidx ∨ a ∈ vsSPmaps ∨
      a ∈ vsSPctab) → a.Holds rd ς := by
  intro a ha
  have pw : ∀ {p : ℕ}, p ∈ vsWVars → ς (.n p) = w p := fun h ↦ vs_w D.hl h
  rcases ha with ha | ha | ha | ha | ha | ha | ha
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    refine vs_ld_store (v := D.ws.getD (i + 1) 0) ?_ (by rw [pw (by decide)]; exact D.hrows i hi)
    rw [vs_ws D.hl (by omega), rdAt_of_load (D.hws (i + 1) (by omega))]
  · simp only [vsSPdims0, List.mem_singleton] at ha
    subst ha
    exact vs_ld_store (pw (by decide)) (by rw [pw (by decide)]; exact vs_rdg D.hdims (k := 0) (by simp))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    exact vs_ld_store (vs_kbV D i hi) (by rw [pw (by decide)]; exact vs_rdg D.hkb (by simp [D.hsWl]; omega))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    exact vs_storeF (by rw [pw (by decide)]; exact D.hfpw) hi
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at ht
    have hc : ∀ t < 34, stmtsEqb [vsConst (610 + t) (word (vsIdxWords.getD t 0) 0)]
        ((vsCPre.drop (369 + 2 * t)).take 1) = true := by decide +kernel
    have e := vsg_const (vs_goodL (rd := rd) (w := w) D.hl (hc t ht) _ List.mem_cons_self)
    have hr := vs_rdg D.hidx (k := t) (by simp; omega)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some,
      Option.getD_some] at hr
    exact vs_ld_store e (by rw [pw (by decide)]; exact hr)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    exact vs_storeF (f := vsCh) (by rw [pw (by decide)]; exact D.hmaps) hi
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    exact vs_storeF (by rw [pw (by decide)]; exact D.hct) hj

theorem vs_outLen (D : VsSecData rd w args) : (D.zs.take 19 ++ D.al ++ [w 650]).length = 24 := by
  have := D.hzl; have := D.hall
  simp; omega

theorem vsSPout_holds (D : VsSecData rd w args) : ∀ a ∈ vsSPout, a.Holds rd ς := by
  have hzl := D.hzl
  have hall := D.hall
  have h5 := vs_p5 (rd := rd) (w := w) D.hl
  obtain ⟨hzv, halv⟩ := vs_zetaV (rd := rd) (w := w) D.hl
  intro a ha
  simp only [vsSPout, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false] at ha
  rcases ha with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl
  · refine vs_ld_store (hzv k hk) ?_
    have hr := vs_rdg D.hout (k := k) (by rw [vs_outLen]; omega)
    rw [h5, rdAt_of_load (vs_rdg D.hz (k := k) (by omega))]
    have e : (D.zs.take 19).getD k 0 = D.zs.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, hk]
    rwa [List.append_assoc, List.getD_append _ _ _ _ (by rw [List.length_take]; omega), e] at hr
  · refine vs_ld_store (halv k hk) ?_
    have hr := vs_rdg D.hout (k := 19 + k) (by rw [vs_outLen]; omega)
    rw [h5, rdAt_of_load (vs_rdg D.hal (k := k) (by omega))]
    rwa [List.getD_append _ _ _ _ (by rw [List.length_append, List.length_take]; omega),
      List.getD_append_right _ _ _ _ (by rw [List.length_take]; omega),
      show 19 + k - (D.zs.take 19).length = k by rw [List.length_take]; omega] at hr
  · refine vs_ld_store (vs_w D.hl (a := 650) (by decide)) ?_
    have hr := vs_rdg D.hout (k := 23) (by rw [vs_outLen]; omega)
    rw [h5]
    rwa [List.getD_append_right _ _ _ _ (by rw [List.length_append, List.length_take]; omega),
      show 23 - (D.zs.take 19 ++ D.al).length = 0 by
        rw [List.length_append, List.length_take]; omega] at hr

theorem vsSPquot_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPquot, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  obtain ⟨h65, -, -, -, -, -, h78, -⟩ := vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h64 D.h72
  intro a ha hs
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  simp only [vsSPquot, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact vs_quot_holds (S := vsSL) (w := w) (by simp) (by rw [h65]; exact gen_ne_zero) hg
  · exact vs_quot_holds (S := vsSL) (w := w) (by simp) (by rw [h78]; exact gen_ne_zero) hg

theorem vsSPrng_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPrng, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  obtain ⟨-, h66, h67, h72, h73, h77, -, h79, -⟩ :=
    vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h64 D.h72
  obtain ⟨h290, h291⟩ := vs_sel (rd := rd) (w := w) D.hl D.hm20 D.h288
  obtain ⟨h380, h381⟩ := vs_busSel (rd := rd) (w := w) D.hl D.hd20 D.h265
  have hκ : (40 : ℕ) < 2 ^ D.κ :=
    lt_of_lt_of_le (show (40 : ℕ) < 2 ^ 14 by decide) (Nat.pow_le_pow_right (by decide) D.hκ)
  have := D.hr4; have := D.hlm30; have := D.hm30; have := D.hd33
  intro a ha hs
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  simp only [vsSPrng, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h66 h67 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) D.hlm30 (by omega) h72 h73 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h79 h77 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h290 h291 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h380 h381 hg

theorem vsSPfa_holds (D : VsSecData rd w args) : ∀ a ∈ vsSPfa, a.Holds rd ς := by
  intro a ha
  simp only [vsSPfa, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact vs_fa_holds (by rw [vs_w D.hl (by decide)]; exact D.hfr1)
  · exact vs_fa_holds (by rw [vs_w D.hl (by decide)]; exact D.hfr2)
  · exact vs_fa_holds (by rw [vs_w D.hl (by decide)]; exact D.hfr3)

theorem vsSPg1_holds (D : VsSecData rd w args) : ∀ a ∈ vsSPg1, a.Holds rd ς := by
  intro a ha
  have H := gcInlineO_holds_of_good (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True) (b := 15) (o := 315)
    (off := winTabAt) (w := .n 303) (tabs := .n 4) (by decide)
    (by decide) (by decide) (vs_goodL (rd := rd) (w := w) D.hl (n := 269) (by decide +kernel)) (by decide +kernel)
    (gcRc_of_lowDef (by have := D.hκ; omega) D.hlow) (by rw [vs_p4 (rd := rd) (w := w) D.hl]; exact D.hwt)
    D.hgw1 D.hpow1 (next := True) trivial
  exact ((holdsList_atoms (C := fun _ _ _ ↦ True) (rd := rd) (σ := ς)
    (gcInlineOT_atoms 15 315 winTabAt _ _) True (fun _ ↦ True)).1 H).1 a (vs_mem_atomsOf ha)

theorem vsSPg2_holds (D : VsSecData rd w args) : ∀ a ∈ vsSPg2, a.Holds rd ς := by
  intro a ha
  have H := gcInlineO_holds_of_good (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True) (b := 13) (o := 691)
    (off := winTabAt) (w := .n 679) (tabs := .n 4) (by decide)
    (by decide) (by decide) (vs_goodL (rd := rd) (w := w) D.hl (n := 465) (by decide +kernel)) (by decide +kernel)
    (gcRc_of_lowDef (by have := D.hκ; omega) D.hlow) (by rw [vs_p4 (rd := rd) (w := w) D.hl]; exact D.hwt)
    D.hgw2 D.hpow2 (next := True) trivial
  exact ((holdsList_atoms (C := fun _ _ _ ↦ True) (rd := rd) (σ := ς)
    (gcInlineOT_atoms 13 691 winTabAt _ _) True (fun _ ↦ True)).1 H).1 a (vs_mem_atomsOf ha)

/-- **Every `KECCAK` of the body holds**: its outputs are computed, its value slots read zero. -/
theorem vs_keccakHolds (hl : args.length = 6) {ins outs : List V} {f : KeccakFlags}
    (hs : Stmt.atom (.keccak ins outs f) ∈ vsCPre) : (Atom.keccak ins outs f).Holds rd ς := by
  have h := List.all_eq_true.mp vs_kshape _ hs
  simp only [vsKShapeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hf, ho⟩, hd⟩ := h
  obtain ⟨h8, h9⟩ := vs_zero (rd := rd) (w := w) hl
  refine vs_keccak_holds (S := vsSL) (w := w) (vs_goodS hl hs) hf ho fun k hk ↦ ?_
  have e : (ins.map ς).getD (13 + k) 0 = ((ins.drop 13).map ς).getD k 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [e, hd]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simp [h8, h9]

/-- **A permutation of the body holds its output run**: the cells of `permOf` of the thirteen words it
reads, on the honest valuation of any memory and oracle. -/
theorem vs_permRun (hl : args.length = 6) {ins outs : List V} (hi : ins.length = 13) (ho : outs.length = 13)
    {n : ℕ} (hs : stmtsEqb [permA ins outs 8] ((vsCPre.drop n).take 1) = true) :
    RunOf ς outs (permOf (ins.map ς)) := by
  have hm : permA ins outs 8 ∈ vsCPre := vs_mem_slice hs List.mem_cons_self
  have h := vs_keccakHolds (rd := rd) (w := w) hl hm
  exact runOf_of_holds ho ((holds_keccak_permA hi ho (vs_zero hl)).1 h)

set_option maxRecDepth 8000 in
/-- **Every atom needing a side condition holds.** -/
theorem vs_sideHolds (D : VsSecData rd w args) :
    ∀ a, Stmt.atom a ∈ vsCPre → needsSide a = true → a.Holds rd ς := by
  intro a hs hn
  cases hk : isKeccakA a
  · obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 (vs_side_mem hs hn hk)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vsSP_fresh_holds D a (Or.inl ha) hs
    · exact vsSP_store_holds D a (Or.inl ha)
    · exact vsSPquot_holds D a ha hs
    · exact vsSPrng_holds D a ha hs
    · exact vsSP_store_holds D a (Or.inr (Or.inl ha))
    · exact vsSP_fresh_holds D a (Or.inr (Or.inl ha)) hs
    · exact vsSP_store_holds D a (Or.inr (Or.inr (Or.inl ha)))
    · exact vsSP_fresh_holds D a (Or.inr (Or.inr (Or.inl ha))) hs
    · exact vsSP_store_holds D a (Or.inr (Or.inr (Or.inr (Or.inl ha))))
    · exact vsSP_fresh_holds D a (Or.inr (Or.inr (Or.inr (Or.inl ha)))) hs
    · exact vsSP_fresh_holds D a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))) hs
    · exact vsSP_store_holds D a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))
    · exact vsSP_fresh_holds D a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))) hs
    · exact vsSP_store_holds D a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))
    · exact vsSP_store_holds D a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha))))))
    · exact vsSP_fresh_holds D a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))) hs
    · exact vsSP_fresh_holds D a (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))) hs
    · exact vsSP_fresh_holds D a
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha))))))))) hs
    · exact vsSP_fresh_holds D a
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ha))))))))) hs
    · exact vsSPout_holds D a ha
    · exact vsSPfa_holds D a ha
    · exact vsSPg1_holds D a ha
    · exact vsSPg2_holds D a ha
  · cases a with
    | keccak ins outs f => exact vs_keccakHolds D.hl hs
    | _ => simp [isKeccakA] at hk

/-! ## The dispatches and the conditional call -/

/-- A dispatch's selector and its number of callees. -/
def vsDispOf : Stmt → Option (V × ℕ)
  | .dispatch x fs _ _ => some (x, fs.length)
  | _ => none

theorem vs_disps : vsCPre.filterMap vsDispOf = [(.n 290, 11), (.n 380, 14), (.n 290, 11)] := by
  decide +kernel

/-- A conditional call's condition. -/
def vsCondOf : Stmt → Option V
  | .callIf c _ _ => some c
  | _ => none

theorem vs_conds : vsCPre.filterMap vsCondOf = [.n 658] := by decide +kernel

/-- **The dispatches' indices**: `g^(m - 20)` (twice) and `g^(d - 20)`. -/
theorem vs_dispIdx (D : VsSecData rd w args) : ∀ x fs as rs, Stmt.dispatch x fs as rs ∈ vsCPre →
    ∃ j < fs.length, j < 2 ^ 64 - 1 ∧ ς x = ofK (addressOfIndex j) := by
  obtain ⟨h290, -⟩ := vs_sel (rd := rd) (w := w) D.hl D.hm20 D.h288
  obtain ⟨h380, -⟩ := vs_busSel (rd := rd) (w := w) D.hl D.hd20 D.h265
  have := D.hm30; have := D.hd33
  intro x fs as rs h
  have hm : (x, fs.length) ∈ vsCPre.filterMap vsDispOf := List.mem_filterMap.2 ⟨_, h, rfl⟩
  rw [vs_disps] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · exact ⟨D.m - 20, by omega, by omega, by rw [h290, gen_pow_eq_ofK]⟩
  · exact ⟨D.d - 20, by omega, by omega, by rw [h380, gen_pow_eq_ofK]⟩
  · exact ⟨D.m - 20, by omega, by omega, by rw [h290, gen_pow_eq_ofK]⟩

/-- **The dispatches' selectors** name one of their callees (`completeAt_flatDepRBPRA`'s `DispOk`). -/
theorem vs_dispOk (D : VsSecData rd w args) : ∀ s ∈ vsCPre, DispOk ς s := by
  intro s hs
  cases s with
  | dispatch x fs as rs => exact vs_dispIdx D x fs as rs hs
  | _ => trivial

/-- The point-copy loop's condition `1 + τ'` is in `K`. -/
theorem vs_condK (D : VsSecData rd w args) : ∀ c f as, Stmt.callIf c f as ∈ vsCPre → IsInK (ς c) := by
  intro c f as h
  have hm : c ∈ vsCPre.filterMap vsCondOf := List.mem_filterMap.2 ⟨_, h, rfl⟩
  rw [vs_conds, List.mem_singleton] at hm
  subst hm
  rw [(vs_callsV (rd := rd) (w := w) D.hl).2.2.1, rdAt_of_load (vs_rdg D.hdims (k := 6) (by simp [D.hsWl]))]
  refine isInK_add (by rw [← pow_zero gen]; exact gen_pow_isInK 0) ?_
  simpa using D.hτK

/-- **`verify_sub`'s body holds on its honest valuation**, under the trivial call relation, its `ret`
handing back no word. -/
theorem vs_bodyHolds (D : VsSecData rd w args) :
    Stmt.HoldsList (fun _ _ _ ↦ True) rd ς (fn% «verify_sub»).body False (fun r ↦ r = []) := by
  rw [vs_body, vsT_splitPre]
  show Stmt.HoldsList _ rd ς (vsCPre ++ [.ret []]) False _
  rw [holdsList_append]
  exact vsCPre_holds_of D.hl (vs_sideHolds D) (fun x fs as rs h ↦
    let ⟨j, hj, _, hx⟩ := vs_dispIdx D x fs as rs h; ⟨j, hj, hx⟩) (vs_condK D) (by
      simp [Stmt.HoldsList, Stmt.Holds])

end

end
end LeanVM.Guest.Functions.VerifySub

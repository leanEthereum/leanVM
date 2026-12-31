/-
  LeanVM.Guest.B1.VerifySub.C.Body

  `verify_sub`'s body holds on its honest valuation, from the memory's words and the oracle's
  values (`VsSecData`).
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Vals
public import LeanVM.Guest.B1.VerifySub.C.Side
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.B1.Common.KeyTrie
import LeanVM.Guest.B1.VerifySub.Body
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import LeanVM.Guest.B1.KeccakGkr.EqTreeC
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
import LeanVM.Core.Lemmas
import LeanVM.Core.Value.KeccakLayout
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»

/-!
# The body, honestly

`VsSecData rd w args`: what the honest valuation `ς = vsσ rd w args` needs of the memory `rd` and the
oracle `w` (the allocations, the `frameAddr`s, the callees' returns): the
stream's first eleven words, the words of the buffers the body reads (`dims_g`, the exponent tables'
squares at the push blocks, the two returned states' capacities, the claims, `zeta`, `bc_point`), the
words of those it stores into, as the body's own values (`table_rows`, `kappa_base`, `bc_point`,
`idx_tab`, the ring map's challenges, `c_table`, the deferred claim's cells), the slot weights' tree
`fp_tree` (`eqtree`'s levels, the equality kernels of the slot point's prefixes), the three frame runs,
the callees'
powers of `g` (the rate, the memory's log, the stack's log, the bus depth) and what makes the words the
permutations read that no earlier atom computes `KECCAK` cells (`VsKecOk`).

`vsSidePieces`: the atoms of the body whose side condition is not automatic, but the `KECCAK`s;
`vs_sideHolds` proves each (the `eqtree`'s by `eqtree_complete`), and each `KECCAK` from the cells it
reads. `vs_dispOk`: the two
dispatches' selectors. `vs_bodyHolds`: the whole body holds under the trivial call relation.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Tables
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The atoms needing a side condition -/

/-- Slot challenge `i`'s value: the out-of-domain value's permutation's challenge, then the three
squeezes'. -/
def vsBcpV (i : ℕ) : ℕ := if i = 0 then 385 else 408 + 16 * (i - 1)

/-- The slot point's challenges' values. -/
def vsBcpL (σ : Val) : List E := (List.range busBits).map fun i ↦ σ (.n (vsBcpV i))

/-- `c_table`'s word `j = 8 p + b`'s value. -/
def vsCtabV (j : ℕ) : ℕ := if j / 8 = 0 then 840 + 64 * (j % 8) else 840 + 64 * (j % 8) + 9 * (j / 8)

/-- The packed words' hinted limbs: the eight announced words', the out-of-domain value's. -/
def vsPkV (k : ℕ) : ℕ := if k < 8 then vsRB k + 3 else 359

/-- The products whose limb each hint reads. -/
def vsPkX (k : ℕ) : ℕ := if k < 8 then vsRB k + 2 else 358

/-- The position of hint `k`. -/
def vsPkPos (k : ℕ) : ℕ := [13, 23, 34, 45, 57, 68, 79, 90, 321].getD k 0

def vsSPw : List Atom := (List.range 11).map fun k ↦ .load (.n (vsWv k)) (.n (val% «verify_sub» "stream")) k
def vsSProws : List Atom := (List.range 6).map fun i ↦ .load (.n (vsWv (i + 1))) (.n (val% «verify_sub» "table_rows")) i
def vsSPquot : List Atom := [.mul (.n (val% «verify_sub» "rate_sel~0")) (.n (val% «verify_sub» "rate_sel")) (.n (val% «verify_sub» "rate_sel~1")), .mul (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "s17#2")) (.n (val% «verify_sub» "s17#1"))]
def vsSPrng : List Atom :=
  [.rangeCheck (.n (val% «verify_sub» "rate_sel")) (.n (val% «verify_sub» "s13#1")) (.n (val% «verify_sub» "s13#2")) (.n (val% «verify_sub» "s13#3")) (.n (val% «verify_sub» "s13#0")), .rangeCheck (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "s16#1")) (.n (val% «verify_sub» "s16#2")) (.n (val% «verify_sub» "s16#3")) (.n (val% «verify_sub» "s16#0")),
    .rangeCheck (.n (val% «verify_sub» "s17#2")) (.n (val% «verify_sub» "s17#3")) (.n (val% «verify_sub» "s17#4")) (.n (val% «verify_sub» "s17#5")) (.n (val% «verify_sub» "s17#0")), .rangeCheck (.n (val% «verify_sub» "size_sel")) (.n (val% «verify_sub» "s37#1")) (.n (val% «verify_sub» "s37#2")) (.n (val% «verify_sub» "s37#3")) (.n (val% «verify_sub» "s37#0")),
    .rangeCheck (.n (val% «verify_sub» "s45#2")) (.n (val% «verify_sub» "s45#3")) (.n (val% «verify_sub» "s45#4")) (.n (val% «verify_sub» "s45#5")) (.n (val% «verify_sub» "s45#0"))]
def vsSPdims0 : List Atom := [.load (.n (val% «verify_sub» "g_log_mem")) (.n (val% «verify_sub» "dims_g")) 0]
def vsSPdims : List Atom := .load (.n (val% «verify_sub» "tau_keccak_g")) (.n (val% «verify_sub» "dims_g")) 6 :: (List.range 6).map fun t ↦ .load (.n ((val% «verify_sub» "kb[2]") + t)) (.n (val% «verify_sub» "dims_g")) (1 + t)
def vsSPkb : List Atom := (List.range 8).map fun i ↦ .load (.n ((val% «verify_sub» "kb[0]") + i)) (.n (val% «verify_sub» "kappa_base")) i
def vsSPpush : List Atom :=
  (List.range nPush).map fun b ↦ .load (.n (vsPushD b)) (.n (vsPushP b)) (Tables.blockKappaAdj b)
def vsSPbcp : List Atom := (List.range busBits).map fun i ↦ .load (.n (vsBcpV i)) (.n (val% «verify_sub» "bc_point")) i
/-- The slot weights' `eqtree` (`vsFpwT`): `bc_point` read, `fp_tree` written and read. -/
def vsSPtree : List Atom :=
  (eqtreeT (.n (val% «verify_sub» "bc_point")) (.n (val% «verify_sub» "fp_tree")) 0 442 busBits).filterMap
    fun | .atom a => some a | _ => none
def vsSPst1 : List Atom := (List.range 5).map fun j ↦ .load (.n ((val% «verify_sub» "s44.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + j)) (.n (val% «verify_sub» "fs0@1")) (8 + j)
def vsSPst2 : List Atom := (List.range 5).map fun j ↦ .load (.n ((val% «verify_sub» "s70.u1.s0.i0:squeeze.s0.i0:fs_perm.s1.t.s0#0") + j)) (.n (val% «verify_sub» "sp")) (8 + j)
def vsSPidx : List Atom := (List.range 34).map fun t ↦ .load (.n ((val% «verify_sub» "s57.u0.s0#0") + t)) (.n (val% «verify_sub» "idx_tab")) t
def vsSPmaps : List Atom := (List.range 16).map fun i ↦ .load (.n (vsCh i)) (.n (val% «verify_sub» "map_challenges")) i
def vsSPctab : List Atom := (List.range 64).map fun j ↦ .load (.n (vsCtabV j)) (.n (val% «verify_sub» "c_table")) j
def vsSPlam : List Atom :=
  (List.range vsBatched).map fun i ↦ .load (.n (1369 + 4 * i)) (.n (vsClaimAt (vsKept i)).1) (vsClaimAt (vsKept i)).2
def vsSPz : List Atom := (List.range 19).map fun k ↦ .load (.n ((val% «verify_sub» "s83.u0.s0#0") + k)) (.n (val% «verify_sub» "zeta")) k
def vsSPal : List Atom := (List.range 4).map fun k ↦ .load (.n ((val% «verify_sub» "s84.u0.s0#0") + k)) (.n (val% «verify_sub» "bc_point")) k
def vsSPout : List Atom :=
  (List.range 19).map (fun k ↦ .load (.n ((val% «verify_sub» "s83.u0.s0#0") + k)) (.n (val% «verify_sub» "defer_out")) k) ++
    (List.range 4).map (fun k ↦ .load (.n ((val% «verify_sub» "s84.u0.s0#0") + k)) (.n (val% «verify_sub» "defer_out")) (19 + k)) ++ [.load (.n (val% «verify_sub» "bc_value")) (.n (val% «verify_sub» "defer_out")) 23]
def vsSPfa : List Atom :=
  [.frameAddr (.n (val% «verify_sub» "fs0@1~1")) (vRun 337 13), .frameAddr (.n (val% «verify_sub» "fs0@2~4")) (vRun 496 13), .frameAddr (.n (val% «verify_sub» "sumcheck_target~1")) (vRun 1353 13)]
def vsSPpk : List Atom := (List.range 9).map fun k ↦ .assertInK (.n (vsPkV k)) (.n (vsPkV k))

/-- The atoms of the body needing a side condition, piece by piece, but the `KECCAK`s. -/
def vsSidePieces : List Atom :=
  [vsSPw, vsSProws, vsSPquot, vsSPrng, vsSPdims0, vsSPdims, vsSPkb, vsSPpush, vsSPbcp, vsSPtree, vsSPst1, vsSPst2,
    vsSPidx, vsSPmaps, vsSPctab, vsSPlam, vsSPz, vsSPal, vsSPout, vsSPfa, vsSPpk].flatten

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
theorem vs_notS : ∀ a ∈ vsSPw ++ vsSPdims ++ vsSPpush ++ vsSPst1 ++ vsSPst2 ++ vsSPlam ++ vsSPz ++
    vsSPal, a ∉ vsSL := by decide +kernel

/-! ## What the body takes -/

/-- **What the honest valuation needs** of the memory and the oracle. -/
structure VsSecData (rd : Reader) (w : ℕ → E) (args : List E) : Type where
  hl : args.length = 6
  /-- The memory is defined below `2^κ`. -/
  κ : ℕ
  hκ : 14 ≤ κ
  hlow : LowDef κ rd
  /-- The stream's first eleven words: the eight sizes, the root's two halves, the out-of-domain
  value; the row counts in `table_rows`. -/
  ws : List E
  hws : ∀ k < 11, LoadHolds rd (w 25) k (ws.getD k 0)
  hrows : ∀ i < 6, LoadHolds rd (w 26) i (ws.getD (i + 1) 0)
  /-- The digests' halves and the root's halves are `KECCAK` cells. -/
  hargs : ∀ i < 4, (args.getD i 0).limb 2 = 0
  hroot : (ws.getD 8 0).limb 2 = 0 ∧ (ws.getD 9 0).limb 2 = 0
  /-- The rate and the memory's log, as `g_power_of_word` returns them. -/
  rate : ℕ
  logMem : ℕ
  hr1 : 1 ≤ rate
  hr4 : rate ≤ 4
  hlm1 : 1 ≤ logMem
  hlm30 : logMem ≤ 30
  h112 : w 112 = gen ^ rate
  h120 : w 120 = gen ^ logMem
  /-- `dims_g`, `kappa_base`, the push blocks' squares. -/
  hsW : List E
  hsWl : hsW.length = 6
  hdims : ReadsAt rd (w 119) (w 120 :: hsW)
  hkb : ReadsAt rd (w 131) (1 :: w 120 :: hsW)
  hpush : ∀ b < nPush, ∃ v, LoadHolds rd
    (args.getD 4 0 * (1 :: w 120 :: hsW).getD (Tables.blockKappaSrc.getD b 0) 0) (Tables.blockKappaAdj b) v
  /-- The `KECCAK` table's height's word is in `K` (the point-copy loop's condition). -/
  hτK : IsInK (hsW.getD 5 0)
  /-- The stack's log and the bus depth, as `log2_ceil_in_the_exponent` returns them. -/
  m : ℕ
  d : ℕ
  hm20 : 20 ≤ m
  hm32 : m ≤ 32
  hd20 : 20 ≤ d
  hd33 : d ≤ 33
  h339 : w 330 = gen ^ m
  h316 : w 307 = gen ^ d
  /-- The three frame runs: the out-of-domain permutation, the bus challenges' state, the batching
  squeeze's permutation. -/
  hfr1 : ReadsAt rd (w 354) ((List.range 13).map fun k ↦ vsσ rd w args (.n ((val% «verify_sub» "nxt[0]@3") + k)))
  hfr2 : ReadsAt rd (w 512) ((List.range 13).map fun k ↦ vsσ rd w args (.n ((val% «verify_sub» "nxt[0]@8") + k)))
  hfr3 : ReadsAt rd (w (val% «verify_sub» "sumcheck_target~1")) ((List.range 13).map fun k ↦ vsσ rd w args (.n ((val% «verify_sub» "nxt[0]@24") + k)))
  /-- `bc_point`, the slot weights' tree `fp_tree` (level `t` the equality kernel of the slot point's
  first `t` coordinates); the capacities of the states `squeeze_point_from` and `verify_keccak`
  return. -/
  hbcp : ReadsAt rd (w 392) (vsBcpL (vsσ rd w args))
  htree : ∀ t, 1 ≤ t → t ≤ busBits → ∀ i < 2 ^ t,
    LoadHolds rd (w 441) (2 ^ t - 2 + i) ((eqKernel ((vsBcpL (vsσ rd w args)).take t)).getD i 0)
  hst1 : ∃ T, PtrAt rd (w 355) T
  hst2 : ∃ T, PtrAt rd (w 574) T
  /-- `idx_tab`, the ring map's challenges and `c_table`. -/
  hidx : ReadsAt rd (w 519) ((List.range 34).map fun t ↦ word (vsIdxWords.getD t 0) 0)
  hmaps : ReadsAt rd (w 838) ((List.range 16).map fun i ↦ vsσ rd w args (.n (vsCh i)))
  hct : ReadsAt rd (w 839) ((List.range 64).map fun j ↦ vsσ rd w args (.n (vsCtabV j)))
  /-- The batched claims' values. -/
  hcl : ∀ i < vsBatched, ∃ v, LoadHolds rd (w (vsClaimAt (vsKept i)).1) (vsClaimAt (vsKept i)).2 v
  /-- `zeta`, `bc_point` and the deferred claim's cells. -/
  zs : List E
  hzl : 19 ≤ zs.length
  hz : ReadsAt rd (w 308) zs
  al : List E
  hall : al.length = 4
  hal : ReadsAt rd (w 392) al
  hout : ReadsAt rd (args.getD 5 0) (zs.take 19 ++ al ++ [w 559])

/-! ## Helpers -/

theorem vs_rdg {rd : Reader} {p : E} {xs : List E} {k : ℕ} (h : ReadsAt rd p xs) (hk : k < xs.length) :
    LoadHolds rd p k (xs.getD k 0) := by
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using h k hk

theorem vs_ld_new {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d p : V} {off : ℕ} {v : E}
    (hg : GoodS rd S w σ (.atom (.load d p off))) (hS : Atom.load d p off ∉ S)
    (hv : LoadHolds rd (σ p) off v) : (Atom.load d p off).Holds rd σ := by
  show LoadHolds _ _ _ _
  rw [vsg_rdAt hg hS, Digest.rdAt_of_load hv]; exact hv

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
    (rd ((gen ^ a).limb 0 * Parameters.addressOfIndex 0)).isSome := by
  rw [gen_pow_eq_ofK, show Parameters.addressOfIndex 0 = 1 from pow_zero _, mul_one]
  rw [show (ofK (Parameters.addressOfIndex a)).limb 0 = Parameters.addressOfIndex a by simp]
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
  simp only [Fwd.Side]
  rw [ite_pos' hk, hx, hy]
  exact ⟨gen_pow_isInK a, vs_gen_defined hlow (by omega), gen_pow_isInK _,
    vs_gen_defined hlow (by omega), pow_ne_zero _ gen_ne_zero⟩

theorem vs_quot_holds {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d x y : V}
    (hd : ¬ (x.idx < d.idx ∧ y.idx < d.idx)) (hy : σ y ≠ 0) (hg : Good rd S w σ (.mul d x y)) :
    (Atom.mul d x y).Holds rd σ := by
  refine holds_of_good hg ?_
  simp only [Fwd.Side]
  rw [ite_neg' hd]
  exact hy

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
    ∀ i < 8, ς (.n ((val% «verify_sub» "kb[0]") + i)) = (1 :: w 120 :: D.hsW).getD i 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, h132, h133, h134⟩ :=
    vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h112 D.h120
  intro i hi
  rcases i with _ | _ | t
  · exact h132
  · rw [h133, D.h120]; rfl
  · rw [show 132 + (t + 2) = 134 + t by omega, h134 t (by omega)]
    rw [Digest.rdAt_of_load (vs_rdg D.hdims (k := 1 + t) (by simp [D.hsWl]; omega))]
    simp only [List.getD_cons_succ, show 1 + t = t + 1 by omega]

theorem vs_freshMem {a : Atom} (h : a ∈ vsSPw ∨ a ∈ vsSPdims ∨ a ∈ vsSPpush ∨ a ∈ vsSPst1 ∨ a ∈ vsSPst2 ∨
    a ∈ vsSPlam ∨ a ∈ vsSPz ∨ a ∈ vsSPal) : a ∉ vsSL :=
  vs_notS a (by simp only [List.mem_append]; rcases h with h | h | h | h | h | h | h | h <;> simp [h])

theorem vsSP_fresh_holds (D : VsSecData rd w args) :
    ∀ a, (a ∈ vsSPw ∨ a ∈ vsSPdims ∨ a ∈ vsSPpush ∨ a ∈ vsSPst1 ∨ a ∈ vsSPst2 ∨ a ∈ vsSPlam ∨
      a ∈ vsSPz ∨ a ∈ vsSPal) → Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  have hS := vs_freshMem ha
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  have pw : ∀ {p : ℕ}, p ∈ vsWVars → ς (.n p) = w p := fun h ↦ vs_w D.hl h
  rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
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
    obtain ⟨T, hT⟩ := D.hst1
    exact vs_ld_new hg hS (by rw [pw (by decide)]; exact hT j hj)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hj
    obtain ⟨T, hT⟩ := D.hst2
    exact vs_ld_new hg hS (by rw [pw (by decide)]; exact hT j hj)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    obtain ⟨v, hv⟩ := D.hcl i hi
    have hp : (vsClaimAt (vsKept i)).1 ∈ vsWVars := by
      have e : (vsClaimAt (vsKept i)).1 = 561 ∨ (vsClaimAt (vsKept i)).1 = 6 := by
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
    ∀ a, (a ∈ vsSProws ∨ a ∈ vsSPdims0 ∨ a ∈ vsSPkb ∨ a ∈ vsSPbcp ∨ a ∈ vsSPidx ∨ a ∈ vsSPmaps ∨
      a ∈ vsSPctab) → a.Holds rd ς := by
  intro a ha
  have pw : ∀ {p : ℕ}, p ∈ vsWVars → ς (.n p) = w p := fun h ↦ vs_w D.hl h
  rcases ha with ha | ha | ha | ha | ha | ha | ha
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    refine vs_ld_store (v := D.ws.getD (i + 1) 0) ?_ (by rw [pw (by decide)]; exact D.hrows i hi)
    rw [vs_ws D.hl (by omega), Digest.rdAt_of_load (D.hws (i + 1) (by omega))]
  · simp only [vsSPdims0, List.mem_singleton] at ha
    subst ha
    exact vs_ld_store (pw (by decide)) (by rw [pw (by decide)]; exact vs_rdg D.hdims (k := 0) (by simp))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    exact vs_ld_store (vs_kbV D i hi) (by rw [pw (by decide)]; exact vs_rdg D.hkb (by simp [D.hsWl]; omega))
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at hi
    exact vs_storeF (f := vsBcpV) (by rw [pw (by decide)]; exact D.hbcp) hi
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_range] at ht
    have hc : ∀ t < 34, stmtsEqb [vsConst (520 + t) (word (vsIdxWords.getD t 0) 0)]
        ((vsCPre.drop (453 + 2 * t)).take 1) = true := by decide +kernel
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

theorem vs_outLen (D : VsSecData rd w args) : (D.zs.take 19 ++ D.al ++ [w 559]).length = 24 := by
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
    rw [h5, Digest.rdAt_of_load (vs_rdg D.hz (k := k) (by omega))]
    have e : (D.zs.take 19).getD k 0 = D.zs.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, hk]
    rwa [List.append_assoc, List.getD_append _ _ _ _ (by rw [List.length_take]; omega), e] at hr
  · refine vs_ld_store (halv k hk) ?_
    have hr := vs_rdg D.hout (k := 19 + k) (by rw [vs_outLen]; omega)
    rw [h5, Digest.rdAt_of_load (vs_rdg D.hal (k := k) (by omega))]
    rwa [List.getD_append _ _ _ _ (by rw [List.length_append, List.length_take]; omega),
      List.getD_append_right _ _ _ _ (by rw [List.length_take]; omega),
      show 19 + k - (D.zs.take 19).length = k by rw [List.length_take]; omega] at hr
  · refine vs_ld_store (vs_w D.hl (a := 559) (by decide)) ?_
    have hr := vs_rdg D.hout (k := 23) (by rw [vs_outLen]; omega)
    rw [h5]
    rwa [List.getD_append_right _ _ _ _ (by rw [List.length_append, List.length_take]; omega),
      show 23 - (D.zs.take 19 ++ D.al).length = 0 by
        rw [List.length_append, List.length_take]; omega] at hr

theorem vsSPquot_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPquot, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  obtain ⟨h113, -, -, -, -, -, h126, -⟩ := vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h112 D.h120
  intro a ha hs
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  simp only [vsSPquot, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact vs_quot_holds (S := vsSL) (w := w) (by simp) (by rw [h113]; exact gen_ne_zero) hg
  · exact vs_quot_holds (S := vsSL) (w := w) (by simp) (by rw [h126]; exact gen_ne_zero) hg

theorem vsSPrng_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPrng, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  obtain ⟨-, h114, h115, h120, h121, h125, -, h127, -⟩ :=
    vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h112 D.h120
  obtain ⟨h341, h342⟩ := vs_sel (rd := rd) (w := w) D.hl D.hm20 D.h339
  obtain ⟨h397, h395⟩ := vs_depthSel (rd := rd) (w := w) D.hl D.hd20 D.h316
  have hκ : (40 : ℕ) < 2 ^ D.κ :=
    lt_of_lt_of_le (show (40 : ℕ) < 2 ^ 14 by decide) (Nat.pow_le_pow_right (by decide) D.hκ)
  have := D.hr4; have := D.hlm30; have := D.hm32; have := D.hd33
  intro a ha hs
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  simp only [vsSPrng, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h114 h115 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) D.hlm30 (by omega) h120 h121 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h127 h125 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h341 h342 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h397 h395 hg

theorem vsSPfa_holds (D : VsSecData rd w args) : ∀ a ∈ vsSPfa, a.Holds rd ς := by
  intro a ha
  simp only [vsSPfa, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact vs_fa_holds (by rw [vs_w D.hl (by decide)]; exact D.hfr1)
  · exact vs_fa_holds (by rw [vs_w D.hl (by decide)]; exact D.hfr2)
  · exact vs_fa_holds (by rw [vs_w D.hl (by decide)]; exact D.hfr3)

theorem vsSPpk_holds (hl : args.length = 6) : ∀ a ∈ vsSPpk, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hk
  have hh : ∀ k < 9, stmtsEqb [.atom (.hint (.limbs (.n (vsPkX k)) [.n (vsPkV k)]))]
      ((vsCPre.drop (vsPkPos k)).take 1) = true := by decide +kernel
  have hg := vs_goodL (rd := rd) (w := w) hl (hh k hk) _ List.mem_cons_self
  simp only [GoodS, Good] at hg
  have e := hg 0 (by simp)
  simp only [List.getElem_cons_zero, limbAt, show 0 < 3 by decide, ↓reduceDIte] at e
  refine holds_of_good (S := vsSL) (w := w) (vs_goodS (rd := rd) (w := w) hl hs) ?_
  simp only [Fwd.Side]
  rw [e]
  exact ⟨ofK_isInK _, ofK_isInK _⟩

/-- The words the permutations read that no earlier atom computes: the digests' halves, the announced
words' and the out-of-domain value's packed cells, the root's halves, the two loaded states' cells. -/
def vsKecBase : List ℕ :=
  [0, 1, 2, 3, 33, 42, 51, 60, 82, 91, 100, 109, 322, 325, 362, 365, 366, 367, 368, 369, 578, 579, 580,
    581, 582]

/-- The ninth words the permutations read that no earlier permutation writes: the padding run's zero, the
first cells of the two loaded states. -/
def vsKecBase8 : List ℕ :=
  [val% «verify_sub» "s3#0[1]", val% «verify_sub» "s44.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0",
    val% «verify_sub» "s70.u1.s0.i0:squeeze.s0.i0:fs_perm.s1.t.s0#0"]

/-- `vsKecBase`'s words are `KECCAK` cells and `vsKecBase8`'s hold eight bytes. -/
def VsKecOk (σ : Val) : Prop :=
  (∀ v ∈ vsKecBase, (σ (.n v)).limb 2 = 0) ∧ ∀ v ∈ vsKecBase8, (σ (.n v)).limb 1 = 0

/-- **Every permutation of the body reads `vsKecBase` or what earlier atoms compute from it**, and as its
ninth word one of `vsKecBase8` or an earlier permutation's. -/
theorem vs_kecChain : kecChainB vsKecBase vsKecBase8 (atomsL vsCPre) = true := by decide +kernel

/-- **Every `KECCAK` of the body holds** once the words read first are cells (`VsKecOk`): the evaluator
computes each permutation's outputs, which are a state's cells in turn. -/
theorem vs_keccakHolds (hl : args.length = 6) (hb : VsKecOk ς)
    {ins outs : List V} {f : KeccakFlags} (hs : Stmt.atom (.keccak ins outs f) ∈ vsCPre) :
    (Atom.keccak ins outs f).Holds rd ς :=
  kecChain_holds (S := vsSL) (w := w) (fun _ ↦ rfl) _ _ _ vs_kecChain hb.1 hb.2
    (fun _ ha ↦ vs_goodS hl (mem_atomsL.1 ha)) ins outs f (mem_atomsL.2 hs)

/-- The positions of the packed words' `fs_pack` blocks. -/
def vsPackPos (k : ℕ) : ℕ := [11, 21, 32, 43, 55, 66, 77, 88, 319].getD k 0

theorem vs_packAt : ∀ k < 9, stmtsEqb (fsPackT (.n (vsPkX k - 2)) (vsPkX k - 1) dsObserve)
    ((vsCPre.drop (vsPackPos k)).take (fsPackT (.n (vsPkX k - 2)) (vsPkX k - 1) dsObserve).length) = true ∧
    vsPkX k - 2 < vsPkX k - 1 := by decide +kernel

theorem vs_st1At : ∀ j < 5, stmtsEqb [vsLd (365 + j) 355 (8 + j)] ((vsCPre.drop (328 + j)).take 1) = true ∧
    Atom.load (.n ((val% «verify_sub» "s44.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + j)) (.n (val% «verify_sub» "fs0@1")) (8 + j) ∉ vsSL := by decide +kernel

theorem vs_st2At : ∀ j < 5, stmtsEqb [vsLd (578 + j) 574 (8 + j)] ((vsCPre.drop (538 + j)).take 1) = true ∧
    Atom.load (.n ((val% «verify_sub» "s70.u1.s0.i0:squeeze.s0.i0:fs_perm.s1.t.s0#0") + j)) (.n (val% «verify_sub» "sp")) (8 + j) ∉ vsSL := by decide +kernel

/-- **The words the permutations read first are cells** on the honest valuation, from the digests' halves, the
root's halves and the loaded states' cells. -/
theorem vs_baseOf (hl : args.length = 6) (hargs : ∀ i < 4, (args.getD i 0).limb 2 = 0)
    (h8 : ∃ v, LoadHolds rd (w 25) 8 v ∧ v.limb 2 = 0) (h9 : ∃ v, LoadHolds rd (w 25) 9 v ∧ v.limb 2 = 0)
    (hst1 : ∃ T, PtrAt rd (w 355) T) (hst2 : ∃ T, PtrAt rd (w 574) T) : VsKecOk ς := by
  obtain ⟨T1, hT1⟩ := hst1
  obtain ⟨T2, hT2⟩ := hst2
  have hpk : ∀ k < 9, (ς (.n (vsPkX k + 4))).limb 2 = 0 := fun k hk ↦ by
    obtain ⟨h1, h2⟩ := vs_packAt k hk
    have hk2 : 2 ≤ vsPkX k := by unfold vsPkX vsRB; split_ifs <;> omega
    have := (fsPack_cells_limb2 h2 (vs_goodL (rd := rd) (w := w) hl h1)).1
    rwa [show vsPkX k - 1 + 5 = vsPkX k + 4 by omega] at this
  have hcap : ∀ (T : KeccakState), ∀ j < 5, ((capOf T).getD j 0).limb 2 = 0 := fun T j hj ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa [capOf] using hj)]
    exact capOf_limb2 T _ (List.getElem_mem _)
  have hst : ∀ {p b n j : ℕ} {T : KeccakState}, j < 5 → PtrAt rd (w p) T →
      p ∈ vsWVars → stmtsEqb [vsLd (b + j) p (8 + j)] ((vsCPre.drop n).take 1) = true →
      Atom.load (.n (b + j)) (.n p) (8 + j) ∉ vsSL → ς (.n (b + j)) = (capOf T).getD j 0 := by
    intro p b n j T hj hT hw hpos hS
    rw [vsg_rdAt (vs_goodL hl hpos _ List.mem_cons_self) hS, vs_w hl hw, Digest.rdAt_of_load (hT j hj)]
  have h1 : ∀ j < 5, ς (.n ((val% «verify_sub» "s44.i0:squeeze.s0.i0:fs_perm.s2.t.s0#0") + j)) = (capOf T1).getD j 0 := fun j hj ↦
    hst hj hT1 (by decide) (vs_st1At j hj).1 (vs_st1At j hj).2
  have h2 : ∀ j < 5, ς (.n ((val% «verify_sub» "s70.u1.s0.i0:squeeze.s0.i0:fs_perm.s1.t.s0#0") + j)) = (capOf T2).getD j 0 := fun j hj ↦
    hst hj hT2 (by decide) (vs_st2At j hj).1 (vs_st2At j hj).2
  have hr : ∀ k, k = 8 ∨ k = 9 → (ς (.n (vsWv k))).limb 2 = 0 := by
    rintro k (rfl | rfl)
    · obtain ⟨v, hv, hz⟩ := h8; rw [vs_ws hl (by omega), Digest.rdAt_of_load hv]; exact hz
    · obtain ⟨v, hv, hz⟩ := h9; rw [vs_ws hl (by omega), Digest.rdAt_of_load hv]; exact hz
  have ha : ∀ i < 4, (ς (.n i)).limb 2 = 0 := fun i hi ↦ by
    rw [vsC_param hl (by omega)]; exact hargs i hi
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  swap
  · simp only [vsKecBase8, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · rw [vs_zero hl]; exact limb_zero 1
    · exact congrArg (E.limb · 1) (h1 0 (by omega))
    · exact congrArg (E.limb · 1) (h2 0 (by omega))
  simp only [vsKecBase, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha 0 (by omega)
  · exact ha 1 (by omega)
  · exact ha 2 (by omega)
  · exact ha 3 (by omega)
  · exact hpk 0 (by omega)
  · exact hpk 1 (by omega)
  · exact hpk 2 (by omega)
  · exact hpk 3 (by omega)
  · exact hpk 4 (by omega)
  · exact hpk 5 (by omega)
  · exact hpk 6 (by omega)
  · exact hpk 7 (by omega)
  · exact hr 8 (Or.inl rfl)
  · exact hr 9 (Or.inr rfl)
  · exact hpk 8 (by omega)
  · exact (congrArg (E.limb · 2) (h1 0 (by omega))).trans (hcap _ 0 (by omega))
  · exact (congrArg (E.limb · 2) (h1 1 (by omega))).trans (hcap _ 1 (by omega))
  · exact (congrArg (E.limb · 2) (h1 2 (by omega))).trans (hcap _ 2 (by omega))
  · exact (congrArg (E.limb · 2) (h1 3 (by omega))).trans (hcap _ 3 (by omega))
  · exact (congrArg (E.limb · 2) (h1 4 (by omega))).trans (hcap _ 4 (by omega))
  · exact (congrArg (E.limb · 2) (h2 0 (by omega))).trans (hcap _ 0 (by omega))
  · exact (congrArg (E.limb · 2) (h2 1 (by omega))).trans (hcap _ 1 (by omega))
  · exact (congrArg (E.limb · 2) (h2 2 (by omega))).trans (hcap _ 2 (by omega))
  · exact (congrArg (E.limb · 2) (h2 3 (by omega))).trans (hcap _ 3 (by omega))
  · exact (congrArg (E.limb · 2) (h2 4 (by omega))).trans (hcap _ 4 (by omega))

/-- **The words the permutations read first are cells** on the honest valuation of `VsSecData`. -/
theorem vs_base (D : VsSecData rd w args) : VsKecOk ς :=
  vs_baseOf D.hl D.hargs ⟨_, D.hws 8 (by omega), D.hroot.1⟩ ⟨_, D.hws 9 (by omega), D.hroot.2⟩ D.hst1 D.hst2

/-- `vsFpwT`'s `eqtree` in the body. -/
private theorem vs_treeAt : stmtsEqb (eqtreeT (.n (val% «verify_sub» "bc_point")) (.n (val% «verify_sub» "fp_tree")) 0 442 busBits)
    ((vsCPre.drop (pos% «verify_sub» "fp_tree" + 1)).take
      (eqtreeT (.n (val% «verify_sub» "bc_point")) (.n (val% «verify_sub» "fp_tree")) 0 442 busBits).length) = true := by
  decide +kernel

private theorem vs_treeReads : ∀ a ∈ eqtreeReads (.n (val% «verify_sub» "bc_point")) (.n (val% «verify_sub» "fp_tree")) 0 442
    busBits, a ∉ vsSL := by decide +kernel

/-- **The slot weights' `eqtree` holds**, from `bc_point`'s words and `fp_tree`'s levels. -/
theorem vsSPtree_holds (D : VsSecData rd w args) : ∀ a ∈ vsSPtree, a.Holds rd ς := by
  have pw : ∀ {p : ℕ}, p ∈ vsWVars → ς (.n p) = w p := fun h ↦ vs_w D.hl h
  have hT : Stmt.HoldsList (fun _ _ _ ↦ True) rd ς
      (eqtreeT (.n (val% «verify_sub» "bc_point")) (.n (val% «verify_sub» "fp_tree")) 0 442 busBits) True
        (fun _ ↦ True) :=
    eqtree_complete (by decide) (fun s hs ↦ vs_goodS D.hl (vs_mem_slice vs_treeAt hs)) vs_treeReads
      (rs := vsBcpL ς) (by simp [vsBcpL]) (fun t ht ↦ by
        rw [pw (by decide), Nat.zero_add, List.getD_eq_getElem _ _ (by simpa [vsBcpL] using ht)]
        exact D.hbcp t (by simpa [vsBcpL] using ht))
      (fun t h1 h2 i hi ↦ by rw [pw (by decide)]; exact D.htree t h1 h2 i hi) trivial
  obtain ⟨hA, -⟩ := (holdsList_atoms (eqtreeT_atoms _ _ _ _ _) _ _).1 hT
  intro a ha
  obtain ⟨s, hs, hsa⟩ := List.mem_filterMap.1 ha
  cases s with
  | atom b => cases hsa; exact hA _ hs
  | _ => cases hsa

set_option maxRecDepth 8000 in
/-- **Every atom needing a side condition holds.** -/
theorem vs_sideHolds (D : VsSecData rd w args) :
    ∀ a, Stmt.atom a ∈ vsCPre → needsSide a = true → a.Holds rd ς := by
  intro a hs hn
  cases hk : isKeccakA a
  · obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 (vs_side_mem hs hn hk)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact vsSP_fresh_holds D a (by simp [ha]) hs
    · exact vsSP_store_holds D a (by simp [ha])
    · exact vsSPquot_holds D a ha hs
    · exact vsSPrng_holds D a ha hs
    · exact vsSP_store_holds D a (by simp [ha])
    · exact vsSP_fresh_holds D a (by simp [ha]) hs
    · exact vsSP_store_holds D a (by simp [ha])
    · exact vsSP_fresh_holds D a (by simp [ha]) hs
    · exact vsSP_store_holds D a (by simp [ha])
    · exact vsSPtree_holds D a ha
    · exact vsSP_fresh_holds D a (by simp [ha]) hs
    · exact vsSP_fresh_holds D a (by simp [ha]) hs
    · exact vsSP_store_holds D a (by simp [ha])
    · exact vsSP_store_holds D a (by simp [ha])
    · exact vsSP_store_holds D a (by simp [ha])
    · exact vsSP_fresh_holds D a (by simp [ha]) hs
    · exact vsSP_fresh_holds D a (by simp [ha]) hs
    · exact vsSP_fresh_holds D a (by simp [ha]) hs
    · exact vsSPout_holds D a ha
    · exact vsSPfa_holds D a ha
    · exact vsSPpk_holds D.hl a ha hs
  · cases a with
    | keccak ins outs f => exact vs_keccakHolds D.hl (vs_base D) hs
    | _ => simp [isKeccakA] at hk

/-! ## The dispatches and the conditional call -/

/-- A dispatch's selector and its number of callees. -/
def vsDispOf : Stmt → Option (V × ℕ)
  | .dispatch x fs _ _ => some (x, fs.length)
  | _ => none

theorem vs_disps : vsCPre.filterMap vsDispOf = [(.n (val% «verify_sub» "size_sel"), 13), (.n (val% «verify_sub» "size_sel"), 13)] := by
  decide +kernel

/-- A conditional call's condition. -/
def vsCondOf : Stmt → Option V
  | .callIf c _ _ => some c
  | _ => none

theorem vs_conds : vsCPre.filterMap vsCondOf = [.n (val% «verify_sub» "s63#1")] := by decide +kernel

/-- **The dispatches' indices**: `g^(m - 20)`, twice. -/
theorem vs_dispIdx (D : VsSecData rd w args) : ∀ x fs as rs, Stmt.dispatch x fs as rs ∈ vsCPre →
    ∃ j < fs.length, j < 2 ^ 64 - 1 ∧ ς x = ofK (addressOfIndex j) := by
  obtain ⟨h341, -⟩ := vs_sel (rd := rd) (w := w) D.hl D.hm20 D.h339
  have := D.hm32
  intro x fs as rs h
  have hm : (x, fs.length) ∈ vsCPre.filterMap vsDispOf := List.mem_filterMap.2 ⟨_, h, rfl⟩
  rw [vs_disps] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · exact ⟨D.m - 20, by omega, by omega, by rw [h341, gen_pow_eq_ofK]⟩
  · exact ⟨D.m - 20, by omega, by omega, by rw [h341, gen_pow_eq_ofK]⟩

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
  rw [(vs_callsV (rd := rd) (w := w) D.hl).2.2.1, Digest.rdAt_of_load (vs_rdg D.hdims (k := 6) (by simp [D.hsWl]))]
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
end LeanVM.Guest.B1.VerifySub

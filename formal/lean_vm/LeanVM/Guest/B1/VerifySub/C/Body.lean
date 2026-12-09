/-
  LeanVM.Guest.B1.VerifySub.C.Body

  `verify_sub`'s statements hold on its honest valuation, from the memory's words and the
  oracle's values (`VsSecData`).
-/

module

public import LeanVM.Guest.B1.VerifySub.C.ValsB
import LeanVM.Guest.B1.Common.KeyTrie
public import Clean.Utils.Field
import LeanVM.Guest.B1.VerifySub.C.Side
import LeanVM.Guest.B1.Bits.GrindRc
import LeanVM.Guest.B1.VerifySub.Mid
import LeanVM.Guest.B1.VerifySub.Ctab
import Clean.Circuit.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Data.List.GetD
import Std.Tactic.BVDecide.Normalize.Prop
import Std.Tactic.BVDecide.Normalize.Bool

/-!
# The body, honestly

`VsSecData rd w args`: what the honest valuation `vsσ rd w args` needs of the free reader `rd`
and the oracle `w` (the allocations and the callees' returns): the stream's first eleven words,
the buffers the body reads or stores into holding their words (`table_rows`, `dims_g`,
`kappa_base`, the exponent table's squares at the push blocks, `fp_w`, `idx_tab`, the ring map's
challenges, `c_table`, the batched claims, the deferred claim's cells), and the callees' powers of
`g` (the rate, the memory's log, the bus depth, the stack's log), and the two inlined grinds'
windows.

`vsSidePieces`: the atoms of the body whose side condition is not automatic but for the KECCAK
atoms (whose side condition a free reader gives): reads, stores, range checks, two quotients;
`vs_sideHolds` proves each from the data, `vs_dispIdx` the three dispatches' indices, and
`vsCPre_complete`: every statement of `verify_sub` but its `ret` holds under the trivial call
relation.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Tables
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The atoms needing a side condition -/

/-- The value stream word `k < 11` is read into: `vsWv k`, then the nonce's `212`. -/
def vsWv11 (k : ℕ) : ℕ := if k < 10 then vsWv k else 212

def vsSPw : List Atom := (List.range 11).map fun k ↦ .load (.n (vsWv11 k)) (.n 13) k
def vsSProws : List Atom := (List.range 6).map fun i ↦ .load (.n (vsRB (i + 1))) (.n 14) i
def vsSPquot : List Atom := [.mul (.n 42) (.n 44) (.n 43), .mul (.n 50) (.n 57) (.n 56)]
def vsSPrng : List Atom :=
  [.rangeCheck (.n 44) (.n 46) (.n 47) (.n 48) (.n 45), .rangeCheck (.n 50) (.n 52) (.n 53) (.n 54) (.n 51),
    .rangeCheck (.n 57) (.n 58) (.n 59) (.n 60) (.n 55), .rangeCheck (.n 207) (.n 209) (.n 210) (.n 211) (.n 208),
    .rangeCheck (.n 282) (.n 284) (.n 285) (.n 286) (.n 283)]
def vsSPdims : List Atom :=
  .load (.n 50) (.n 49) 0 :: .load (.n 389) (.n 49) 6 ::
    (List.range 6).map fun t ↦ .load (.n (64 + t)) (.n 49) (1 + t)
def vsSPkb : List Atom := (List.range 8).map fun i ↦ .load (.n (62 + i)) (.n 61) i
def vsSPpush : List Atom :=
  (List.range 41).map fun b ↦ .load (.n (vsPushD b)) (.n (vsPushP b)) (Tables.blockKappaAdj b)
def vsSPfpw : List Atom := (List.range 16).map fun i ↦ .load (.n (vsFpwV i)) (.n 290) i
def vsSPidx : List Atom := (List.range 34).map fun t ↦ .load (.n (346 + t)) (.n 345) t
def vsSPmaps : List Atom :=
  .load (.n 406) (.n 405) 0 :: (List.range 16).map fun i ↦ .load (.n (vsCh i)) (.n 527) i
def vsSPctab : List Atom :=
  (List.range 8).flatMap fun b ↦ (List.range 8).map fun p ↦ .load (.n (vsCtabD b p)) (.n 528) (8 * p + b)
def vsSPlam : List Atom :=
  .load (.n 1533) (.n 274) 0 :: (List.range vsBatched).map fun i ↦
    .load (.n (1045 + 4 * i)) (.n (vsClaimAt (vsKept i)).1) (vsClaimAt (vsKept i)).2
def vsSPz : List Atom := (List.range 19).map fun k ↦ .load (.n (1545 + k)) (.n 193) k
def vsSPzo : List Atom := (List.range 19).map fun k ↦ .load (.n (1545 + k)) (.n 5) k
def vsSPal : List Atom := (List.range 4).map fun k ↦ .load (.n (1564 + k)) (.n 380) k
def vsSPalo : List Atom := (List.range 4).map fun k ↦ .load (.n (1564 + k)) (.n 5) (19 + k)
def vsSPlast : List Atom := [.load (.n 386) (.n 5) 23]

/-- The atoms of a list of statements. -/
def vsAtomsOf (l : List Stmt) : List Atom := l.filterMap fun s ↦ match s with
  | .atom a => some a
  | _ => none

theorem vs_mem_atomsOf {l : List Stmt} {a : Atom} (h : a ∈ vsAtomsOf l) : Stmt.atom a ∈ l := by
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.1 h
  cases s <;> simp_all

/-- The two inlined grinds: the out-of-domain sample's and the ring map's. -/
def vsSPg1 : List Atom := vsAtomsOf (gcInlineOT 15 218 winTabAt (.n 216) (.n 4))
def vsSPg2 : List Atom := vsAtomsOf (gcInlineOT 13 412 winTabAt (.n 410) (.n 4))

/-- The atoms of the body needing a side condition, piece by piece, but the KECCAK atoms. -/
def vsSidePieces : List Atom :=
  [vsSPw, vsSProws, vsSPquot, vsSPrng, vsSPdims, vsSPkb, vsSPpush, vsSPfpw, vsSPidx, vsSPmaps,
    vsSPctab, vsSPlam, vsSPz, vsSPzo, vsSPal, vsSPalo, vsSPlast, vsSPg1, vsSPg2].flatten

/-- A KECCAK atom. -/
def isKeccakA : Atom → Bool
  | .keccak .. => true
  | _ => false

/-- A statement is no atom needing a side condition, a KECCAK atom, or one of `vsSidePieces`. -/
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

/-! ## What the sections take -/

/-- The ring map's sixteen challenges, the oracle's. -/
def vsChs (w : ℕ → E) : List E := (List.range 16).map fun i ↦ w (vsChW i)

/-- **What the honest valuation needs** of the free reader and the oracle. -/
structure VsSecData (rd : Reader) (w : ℕ → E) (args : List E) : Type where
  hl : args.length = 6
  hfree : rd.free = true
  /-- The memory is defined below `2^κ`. -/
  κ : ℕ
  hκ : 14 ≤ κ
  hlow : LowDef κ rd
  /-- The stream's first eleven words: the eight sizes, the root's two, the nonce. -/
  ws : List E
  hwl : 11 ≤ ws.length
  hws : ∀ k < 11, LoadHolds rd (w 13) k (ws.getD k 0)
  hrows : ∀ i < 6, LoadHolds rd (w 14) i (ws.getD (i + 1) 0)
  /-- The rate and the memory's log, as `g_power_of_word` returns them. -/
  rate : ℕ
  logMem : ℕ
  hr1 : 1 ≤ rate
  hr4 : rate ≤ 4
  hlm1 : 1 ≤ logMem
  hlm30 : logMem ≤ 30
  h42 : w 42 = gen ^ rate
  h50 : w 50 = gen ^ logMem
  /-- `dims_g` and `kappa_base`. -/
  hsW : List E
  hsWl : hsW.length = 6
  hdims : ReadsAt rd (w 49) (w 50 :: hsW)
  hkb : ReadsAt rd (w 61) (1 :: w 50 :: hsW)
  /-- The push blocks' squares. -/
  hpush : ∀ b < 41, ∃ v, LoadHolds rd
    (args.getD 4 0 * (1 :: w 50 :: hsW).getD (Tables.blockKappaSrc.getD b 0) 0)
    (Tables.blockKappaAdj b) v
  /-- The bus depth and the stack's log, as `log2_ceil_in_the_exponent` returns them. -/
  d : ℕ
  m : ℕ
  hd20 : 20 ≤ d
  hd33 : d ≤ 33
  hm20 : 20 ≤ m
  hm30 : m ≤ 30
  h192 : w 192 = gen ^ d
  h205 : w 205 = gen ^ m
  /-- `fp_w` and `idx_tab`. -/
  hfpw : ReadsAt rd (w 290) ((List.range 16).map fun i ↦ w (vsFpwV i))
  hidx : ReadsAt rd (w 345) ((List.range 34).map fun t ↦ word (vsIdxWords.getD t 0) 0)
  /-- The ring map's nonce, challenges and `c_table`. -/
  nonce : E
  hnonce : LoadHolds rd (w 405) 0 nonce
  hmaps : ReadsAt rd (w 527) (vsChs w)
  hct : ReadsAt rd (w 528) (ringCoefficients ((vsChs w).take 8) ((vsChs w).drop 8))
  /-- The batched claims' values and the out-of-domain value. -/
  hcl : ∀ i < vsBatched, ∃ v, LoadHolds rd (w (vsClaimAt (vsKept i)).1) (vsClaimAt (vsKept i)).2 v
  hood : ∃ v, LoadHolds rd (w 274) 0 v
  /-- `zeta`, `bc_point` and the deferred claim's cells. -/
  zs : List E
  hzl : 19 ≤ zs.length
  hz : ReadsAt rd (w 193) zs
  al : List E
  hall : al.length = 4
  hal : ReadsAt rd (w 380) al
  hout : ReadsAt rd (args.getD 5 0) (zs.take 19 ++ al ++ [w 386])
  /-- The window tables at `g_squares·g^WIN_TAB_AT`; the inlined grinds' windows, the honest ones
  of their words, which pass. -/
  hwt : WinTabs rd (args.getD 4 0 * gen ^ winTabAt)
  hgw1 : ∀ j ≤ gcW 15, w (218 + j) = gcWin 15 (w 216) j
  hpow1 : ((w 216).limb 0).lane.toNat % 2 ^ 15 = 0
  hgw2 : ∀ j ≤ gcW 13, w (412 + j) = gcWin 13 (w 410) j
  hpow2 : ((w 410).limb 0).lane.toNat % 2 ^ 13 = 0

/-! ## Helpers -/

theorem vs_rdg {rd : Reader} {p : E} {xs : List E} {k : ℕ} (h : ReadsAt rd p xs) (hk : k < xs.length) :
    LoadHolds rd p k (xs.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

theorem vs_rdAt_of_load {rd : Reader} {p : E} {k : ℕ} {v : E} (h : LoadHolds rd p k v) :
    rdAt rd p k = v := by
  unfold rdAt; rw [h.2]; rfl

/-- **The loads into fresh values that are no stores**, in one kernel evaluation of the stores. -/
theorem vs_notS :
    (∀ k < 11, Atom.load (.n (vsWv11 k)) (.n 13) k ∉ vsSL) ∧
    (∀ t < 6, Atom.load (.n (64 + t)) (.n 49) (1 + t) ∉ vsSL) ∧
    (∀ b < 41, Atom.load (.n (vsPushD b)) (.n (vsPushP b)) (Tables.blockKappaAdj b) ∉ vsSL) ∧
    Atom.load (.n 389) (.n 49) 6 ∉ vsSL ∧ Atom.load (.n 406) (.n 405) 0 ∉ vsSL ∧
    Atom.load (.n 1533) (.n 274) 0 ∉ vsSL ∧
    (∀ i < vsBatched, Atom.load (.n (1045 + 4 * i)) (.n (vsClaimAt (vsKept i)).1) (vsClaimAt (vsKept i)).2 ∉ vsSL) ∧
    (∀ k < 19, Atom.load (.n (1545 + k)) (.n 193) k ∉ vsSL) ∧
    (∀ k < 4, Atom.load (.n (1564 + k)) (.n 380) k ∉ vsSL) := by
  decide +kernel

theorem vs_ld_new {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val} {d p : V} {off : ℕ} {v : E}
    (hg : GoodS rd S w σ (.atom (.load d p off))) (hS : Atom.load d p off ∉ S)
    (hv : LoadHolds rd (σ p) off v) : (Atom.load d p off).Holds rd σ := by
  show LoadHolds _ _ _ _
  rw [vsg_read hg hS hv]; exact hv

theorem vs_ld_store {rd : Reader} {σ : Val} {d p : V} {off : ℕ} {v : E} (hd : σ d = v)
    (hv : LoadHolds rd (σ p) off v) : (Atom.load d p off).Holds rd σ := by
  show LoadHolds _ _ _ _
  rw [hd]; exact hv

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

/-! ## The pieces hold -/

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

theorem vs_param4 (hl : args.length = 6) : ς (.n 4) = args.getD 4 0 := vsC_param hl (by omega)
theorem vs_param5 (hl : args.length = 6) : ς (.n 5) = args.getD 5 0 := vsC_param hl (by omega)

/-- `kb` in the frame: `1`, `g^logMem`, `dims_g[1 .. 6]`. -/
theorem vs_kbV (D : VsSecData rd w args) :
    ∀ i < 8, ς (.n (62 + i)) = (1 :: w 50 :: D.hsW).getD i 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, h62, h63, h64⟩ :=
    vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h42 D.h50
  intro i hi
  rcases i with _ | _ | t
  · exact h62
  · rw [h63, D.h50]; rfl
  · rw [show 62 + (t + 2) = 64 + t by omega, h64 t (by omega)]
    have := vs_rdg D.hdims (k := 1 + t) (by simp [D.hsWl]; omega)
    rw [vs_rdAt_of_load this]
    simp only [List.getD_cons_succ, show 1 + t = t + 1 by omega]

theorem vsSPw_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPw, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hk
  exact vs_ld_new (vs_goodS D.hl hs) (vs_notS.1 k hk)
    (by rw [vs_w D.hl (by decide)]; exact D.hws k hk)

theorem vsSProws_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSProws, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha _
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hi
  have W := vs_word (rd := rd) (w := w) D.hl (k := i + 1) (by omega) (D.hws (i + 1) (by omega))
  have e : vsWv (i + 1) = vsRB (i + 1) := by simp [vsWv]; omega
  rw [e] at W
  exact vs_ld_store W.1 (by rw [vs_w D.hl (by decide)]; exact D.hrows i hi)

theorem vsSPquot_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPquot, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  obtain ⟨h43, -, -, -, -, -, h56, -⟩ := vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h42 D.h50
  intro a ha hs
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  simp only [vsSPquot, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact vs_quot_holds (S := vsSL) (w := w) (by simp) (by rw [h43]; exact gen_ne_zero) hg
  · exact vs_quot_holds (S := vsSL) (w := w) (by simp) (by rw [h56]; exact gen_ne_zero) hg

theorem vsSPrng_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPrng, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  obtain ⟨-, h44, h45, h50, h51, h55, -, h57, -⟩ :=
    vs_sizesV (rd := rd) (w := w) D.hl D.hr1 D.hlm1 D.h42 D.h50
  obtain ⟨h207, h208⟩ := vs_placeV (rd := rd) (w := w) D.hl D.hm20 D.h205
  obtain ⟨h282, h283, -⟩ := vs_busGrind (rd := rd) (w := w) D.hl D.hd20 D.h192
  have hκ : (40 : ℕ) < 2 ^ D.κ :=
    lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) D.hκ)
  have hr := D.hr4
  have hm := D.hlm30
  have hm30 := D.hm30
  have hd := D.hd33
  intro a ha hs
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  simp only [vsSPrng, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h44 h45 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) D.hlm30 (by omega) h50 h51 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h57 h55 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h207 h208 hg
  · exact vs_rc_holds (S := vsSL) (w := w) D.hlow (by simp) (by omega) (by omega) h282 h283 hg

theorem vsSPdims_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPdims, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  have hg := vs_goodS (rd := rd) (w := w) D.hl hs
  have e49 : ς (.n 49) = w 49 := vs_w D.hl (by decide)
  simp only [vsSPdims, List.mem_cons, List.mem_map, List.mem_range] at ha
  rcases ha with rfl | rfl | ⟨t, ht, rfl⟩
  · refine vs_ld_store (vs_w D.hl (by decide)) ?_
    rw [e49]; exact vs_rdg D.hdims (k := 0) (by simp)
  · refine vs_ld_new hg vs_notS.2.2.2.1 (v := (w 50 :: D.hsW).getD 6 0) ?_
    rw [e49]; exact vs_rdg D.hdims (k := 6) (by simp [D.hsWl])
  · refine vs_ld_new hg (vs_notS.2.1 t ht) (v := (w 50 :: D.hsW).getD (1 + t) 0) ?_
    rw [e49]; exact vs_rdg D.hdims (k := 1 + t) (by simp [D.hsWl]; omega)

theorem vsSPkb_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPkb, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha _
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hi
  refine vs_ld_store (vs_kbV D i hi) ?_
  rw [vs_w D.hl (by decide)]
  exact vs_rdg D.hkb (by simp [D.hsWl]; omega)

theorem vsSPpush_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPpush, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hb
  obtain ⟨v, hv⟩ := D.hpush b hb
  have hsrc := blockKappaSrc_lt b hb
  refine vs_ld_new (vs_goodS D.hl hs) (vs_notS.2.2.1 b hb) (v := v) ?_
  rw [vs_pushP D.hl (by rw [nPush_eq]; exact hb), vs_kbV D _ hsrc, vs_param4 D.hl]; exact hv

theorem vsSPfpw_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPfpw, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha _
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hi
  have hr := vs_rdg D.hfpw (k := i) (by simp; omega)
  rw [← vs_w (rd := rd) (w := w) (args := args) D.hl (a := 290) (by decide)] at hr
  refine vs_ld_store ?_ hr
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some]
  exact (vs_fpw (rd := rd) (w := w) D.hl).1 i hi

theorem vsSPidx_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPidx, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha _
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at ht
  have hr := vs_rdg D.hidx (k := t) (by simp; omega)
  rw [← vs_w (rd := rd) (w := w) (args := args) D.hl (a := 345) (by decide)] at hr
  refine vs_ld_store ?_ hr
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ht, Option.map_some,
    Option.getD_some]
  exact vs_idxTab (rd := rd) (w := w) D.hl t ht

theorem vsChs_length (w : ℕ → E) : (vsChs w).length = 16 := by simp [vsChs]

theorem vsChs_getD (w : ℕ → E) {i : ℕ} (hi : i < 16) : (vsChs w).getD i 0 = w (vsChW i) := by
  simp [vsChs, List.getD_eq_getElem?_getD, List.getElem?_range hi]

theorem vsSPmaps_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPmaps, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  obtain ⟨-, -, hch⟩ := vs_maps (rd := rd) (w := w) (args := args) D.hl D.hnonce
  intro a ha hs
  simp only [vsSPmaps, List.mem_cons, List.mem_map, List.mem_range] at ha
  rcases ha with rfl | ⟨i, hi, rfl⟩
  · exact vs_ld_new (vs_goodS D.hl hs) vs_notS.2.2.2.2.1
      (by rw [vs_w D.hl (by decide)]; exact D.hnonce)
  · refine vs_ld_store (hch i hi) ?_
    rw [vs_w D.hl (by decide), ← vsChs_getD w hi]
    exact vs_rdg D.hmaps (by rw [vsChs_length]; exact hi)

/-- `(range n).flatMap F` at `8 p + b`, blocks of eight. -/
theorem vs_getD_flatMap8 {F : ℕ → List E} (hF : ∀ q, (F q).length = 8) :
    ∀ n p b, p < n → b < 8 → ((List.range n).flatMap F).getD (8 * p + b) 0 = (F p).getD b 0
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, p, b, hp, hb => by
    have hl : ((List.range n).flatMap F).length = 8 * n := by
      simp [List.length_flatMap, hF, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | rfl
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact vs_getD_flatMap8 hF n p b hp hb
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl,
        show 8 * p + b - 8 * p = b by omega, ← List.getD_eq_getElem?_getD]

theorem vsSPctab_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPctab, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  obtain ⟨-, -, hch⟩ := vs_maps (rd := rd) (w := w) (args := args) D.hl D.hnonce
  intro a ha _
  obtain ⟨b, hb, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hb hp
  have hR := vsChs_length w
  have hct := D.hct
  have hch' : ∀ i < 16, ς (.n (vsCh i)) = (vsChs w).getD i 0 := fun i hi ↦ by
    rw [hch i hi, vsChs_getD w hi]
  generalize vsChs w = R at hch' hct hR
  have ht8 : (R.take 8).length = 8 := by simp [hR]
  refine vs_ld_store (vs_ctabV D.hl hb p hp) ?_
  rw [hch' p (by omega), hch' (8 + b) (by omega), vs_w D.hl (a := 528) (by decide)]
  have hr := vs_rdg hct (k := 8 * p + b)
    (by rw [ringCoefficients_eq ht8]; simp [List.length_flatMap, hR]; omega)
  rw [ringCoefficients_eq ht8, vs_getD_flatMap8 (fun q ↦ by simp [hR]) 8 p b hp hb] at hr
  have e1 : (R.take 8).getD p 0 = R.getD p 0 := by
    simp [List.getD_eq_getElem?_getD, hp]
  have e3 : (R.drop 8).getD b 0 = R.getD (8 + b) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hb8 : b < (R.drop 8).length := by simp [hR]; omega
  rw [List.getD_eq_getElem _ _ (by simpa using hb8), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hb8, e1, e3, zero_add] at hr
  exact hr

theorem vsSPlam_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPlam, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  simp only [vsSPlam, List.mem_cons, List.mem_map, List.mem_range] at ha
  rcases ha with rfl | ⟨i, hi, rfl⟩
  · obtain ⟨v, hv⟩ := D.hood
    exact vs_ld_new (vs_goodS D.hl hs) vs_notS.2.2.2.2.2.1 (v := v)
      (by rw [vs_w D.hl (by decide)]; exact hv)
  · obtain ⟨v, hv⟩ := D.hcl i hi
    have hp : (vsClaimAt (vsKept i)).1 ∈ vsWVars := by
      have e : (vsClaimAt (vsKept i)).1 = 388 ∨ (vsClaimAt (vsKept i)).1 = 6 := by
        unfold vsClaimAt; split_ifs <;> simp
      rcases e with e | e <;> rw [e] <;> decide
    exact vs_ld_new (vs_goodS D.hl hs) (vs_notS.2.2.2.2.2.2.1 i hi) (v := v)
      (by rw [vs_w D.hl hp]; exact hv)

theorem vsSPz_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPz, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hk
  exact vs_ld_new (vs_goodS D.hl hs) (vs_notS.2.2.2.2.2.2.2.1 k hk)
    (by rw [vs_w D.hl (by decide)]; exact vs_rdg D.hz (by have := D.hzl; omega))

theorem vsSPal_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPal, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha hs
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range] at hk
  exact vs_ld_new (vs_goodS D.hl hs) (vs_notS.2.2.2.2.2.2.2.2 k hk)
    (by rw [vs_w D.hl (by decide)]; exact vs_rdg D.hal (by have := D.hall; omega))

theorem vs_zv (D : VsSecData rd w args) {k : ℕ} (hk : k < 19) :
    ς (.n (1545 + k)) = D.zs.getD k 0 := by
  have hG : ∀ s ∈ (List.range 19).flatMap (fun k ↦ [vsLd (1545 + k) 193 k, vsLd (1545 + k) 5 k]),
      GoodS rd vsSL w ς s := vs_goodL D.hl (n := 1560) (by decide +kernel)
  exact vsg_read (hG _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_cons_self⟩)) (vs_notS.2.2.2.2.2.2.2.1 k hk)
    (by rw [vs_w D.hl (by decide)]; exact vs_rdg D.hz (by have := D.hzl; omega))

theorem vs_alv (D : VsSecData rd w args) {k : ℕ} (hk : k < 4) :
    ς (.n (1564 + k)) = D.al.getD k 0 := by
  have hG : ∀ s ∈ (List.range 4).flatMap (fun k ↦ [vsLd (1564 + k) 380 k, vsLd (1564 + k) 5 (19 + k)]),
      GoodS rd vsSL w ς s := vs_goodL D.hl (n := 1598) (by decide +kernel)
  exact vsg_read (hG _ (List.mem_flatMap.2 ⟨k, List.mem_range.2 hk, List.mem_cons_self⟩)) (vs_notS.2.2.2.2.2.2.2.2 k hk)
    (by rw [vs_w D.hl (by decide)]; exact vs_rdg D.hal (by have := D.hall; omega))

theorem vs_outLen (D : VsSecData rd w args) : (D.zs.take 19 ++ D.al ++ [w 386]).length = 24 := by
  have := D.hzl; have := D.hall
  simp; omega

theorem vsSPout_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPzo ++ vsSPalo ++ vsSPlast, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  have hzl := D.hzl
  have hall := D.hall
  have h5 := vs_param5 (rd := rd) (w := w) D.hl
  intro a ha _
  simp only [vsSPzo, vsSPalo, vsSPlast, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) | rfl
  · refine vs_ld_store (vs_zv D hk) ?_
    have hr := vs_rdg D.hout (k := k) (by rw [vs_outLen]; omega)
    rw [h5]
    have e : (D.zs.take 19).getD k 0 = D.zs.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, hk]
    rwa [List.append_assoc, List.getD_append _ _ _ _ (by rw [List.length_take]; omega), e] at hr
  · refine vs_ld_store (vs_alv D hk) ?_
    have hr := vs_rdg D.hout (k := 19 + k) (by rw [vs_outLen]; omega)
    rw [h5]
    rwa [List.getD_append _ _ _ _ (by rw [List.length_append, List.length_take]; omega),
      List.getD_append_right _ _ _ _ (by rw [List.length_take]; omega),
      show 19 + k - (D.zs.take 19).length = k by rw [List.length_take]; omega] at hr
  · refine vs_ld_store (vs_w D.hl (a := 386) (by decide)) ?_
    have hr := vs_rdg D.hout (k := 23) (by rw [vs_outLen]; omega)
    rw [h5]
    rwa [List.getD_append_right _ _ _ _ (by rw [List.length_append, List.length_take]; omega),
      show 23 - (D.zs.take 19 ++ D.al).length = 0 by
        rw [List.length_append, List.length_take]; omega] at hr

theorem vsSPg1_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPg1, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha _
  have c1 := (vs_ood (rd := rd) (w := w) D.hl (D.hws 10 (by omega))).2.1 1 (by omega)
  have H := gcInlineO_holds_of_good (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True) (by decide)
    (by decide) (by decide) (vsOodGrind_good D.hl) (by decide +kernel)
    (gcRc_of_lowDef (by have := D.hκ; omega) D.hlow) (by rw [vs_param4 (rd := rd) (w := w) D.hl]; exact D.hwt)
    (fun j hj ↦ by rw [c1]; exact D.hgw1 j hj) (by rw [c1]; exact D.hpow1) (next := True) trivial
  exact ((holdsList_atoms (C := fun _ _ _ ↦ True) (rd := rd) (σ := ς)
    (gcInlineOT_atoms 15 218 winTabAt _ _) True (fun _ ↦ True)).1 H).1 a (vs_mem_atomsOf ha)

theorem vsSPg2_holds (D : VsSecData rd w args) :
    ∀ a ∈ vsSPg2, Stmt.atom a ∈ vsCPre → a.Holds rd ς := by
  intro a ha _
  have c1 := (vs_maps (rd := rd) (w := w) (args := args) D.hl D.hnonce).2.1 1 (by omega)
  have H := gcInlineO_holds_of_good (C := fun _ _ _ ↦ True) (kret := fun _ ↦ True) (by decide)
    (by decide) (by decide) (vsMapGrind_good D.hl) (by decide +kernel)
    (gcRc_of_lowDef (by have := D.hκ; omega) D.hlow) (by rw [vs_param4 (rd := rd) (w := w) D.hl]; exact D.hwt)
    (fun j hj ↦ by rw [c1]; exact D.hgw2 j hj) (by rw [c1]; exact D.hpow2) (next := True) trivial
  exact ((holdsList_atoms (C := fun _ _ _ ↦ True) (rd := rd) (σ := ς)
    (gcInlineOT_atoms 13 412 winTabAt _ _) True (fun _ ↦ True)).1 H).1 a (vs_mem_atomsOf ha)

/-- **Every atom needing a side condition holds.** -/
theorem vs_sideHolds (D : VsSecData rd w args) :
    ∀ a, Stmt.atom a ∈ vsCPre → needsSide a = true → a.Holds rd ς := by
  intro a hs hn
  cases hk : isKeccakA a
  · obtain ⟨l, hl, ha⟩ := List.mem_flatten.1 (vs_side_mem hs hn hk)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact vsSPw_holds D a ha hs
    · exact vsSProws_holds D a ha hs
    · exact vsSPquot_holds D a ha hs
    · exact vsSPrng_holds D a ha hs
    · exact vsSPdims_holds D a ha hs
    · exact vsSPkb_holds D a ha hs
    · exact vsSPpush_holds D a ha hs
    · exact vsSPfpw_holds D a ha hs
    · exact vsSPidx_holds D a ha hs
    · exact vsSPmaps_holds D a ha hs
    · exact vsSPctab_holds D a ha hs
    · exact vsSPlam_holds D a ha hs
    · exact vsSPz_holds D a ha hs
    · exact vsSPout_holds D a (List.mem_append_left _ (List.mem_append_left _ ha)) hs
    · exact vsSPal_holds D a ha hs
    · exact vsSPout_holds D a (List.mem_append_left _ (List.mem_append_right _ ha)) hs
    · exact vsSPout_holds D a (List.mem_append_right _ ha) hs
    · exact vsSPg1_holds D a ha hs
    · exact vsSPg2_holds D a ha hs
  · cases a with
    | keccak msgs tok outs imm flags =>
      exact holds_of_good (S := vsSL) (vs_goodS (rd := rd) (w := w) D.hl hs) (Or.inl D.hfree)
    | _ => simp [isKeccakA] at hk

/-! ## The dispatches -/

/-- A dispatch's selector and its number of callees. -/
def vsDispOf : Stmt → Option (V × ℕ)
  | .dispatch x fs _ _ => some (x, fs.length)
  | _ => none

theorem vs_disps : vsCPre.filterMap vsDispOf = [(.n 207, 11), (.n 282, 14), (.n 207, 11)] := by
  decide +kernel

/-- **The dispatches' indices**: `g^(m - 20)` (twice) and `g^(d - 20)`. -/
theorem vs_dispIdx (D : VsSecData rd w args) : ∀ x fs as rs, Stmt.dispatch x fs as rs ∈ vsCPre →
    ∃ j < fs.length, j < 2 ^ 64 - 1 ∧ ς x = ofK (addressOfIndex j) := by
  obtain ⟨h207, -⟩ := vs_placeV (rd := rd) (w := w) D.hl D.hm20 D.h205
  obtain ⟨h282, -⟩ := vs_busGrind (rd := rd) (w := w) D.hl D.hd20 D.h192
  have := D.hm30; have := D.hd33; have := D.hr4
  intro x fs as rs h
  have hm : (x, fs.length) ∈ vsCPre.filterMap vsDispOf := List.mem_filterMap.2 ⟨_, h, rfl⟩
  rw [vs_disps] at hm
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ | ⟨rfl, hl⟩
  · exact ⟨D.m - 20, by omega, by omega, by rw [h207, gen_pow_eq_ofK]⟩
  · exact ⟨D.d - 20, by omega, by omega, by rw [h282, gen_pow_eq_ofK]⟩
  · exact ⟨D.m - 20, by omega, by omega, by rw [h207, gen_pow_eq_ofK]⟩

/-- **The dispatches' selectors** name one of their callees (`completeAt_flatDepRBPR`'s `DispOk`). -/
theorem vs_dispOk (D : VsSecData rd w args) : ∀ s ∈ vsCPre, DispOk ς s := by
  intro s hs
  cases s with
  | dispatch x fs as rs => exact vs_dispIdx D x fs as rs hs
  | _ => trivial

/-- **`verify_sub`'s statements but its `ret` hold on its honest valuation**, under the trivial
call relation. -/
theorem vsCPre_complete (D : VsSecData rd w args) {next : Prop} {kret : List E → Prop}
    (hn : next) : Stmt.HoldsList (fun _ _ _ ↦ True) rd ς vsCPre next kret :=
  vsCPre_holds_of D.hl (vs_sideHolds D) (fun x fs as rs h ↦
    let ⟨j, hj, _, hx⟩ := vs_dispIdx D x fs as rs h; ⟨j, hj, hx⟩) hn

end

end
end LeanVM.Guest.B1.VerifySub

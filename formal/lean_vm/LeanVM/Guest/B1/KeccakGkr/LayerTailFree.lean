/-
  LeanVM.Guest.B1.KeccakGkr.LayerTailFree

  A layer's tail, completely, on a free reader.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerLFree
public import LeanVM.Guest.B1.KeccakGkr.LayerProof
import LeanVM.Guest.B1.KeccakGkr.LayerBFree
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.ValRef
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The tail on a free reader

`block_free_x`: `block_free` with some residual atoms given as holding.

`tail_free`: with the final check's two sides equal, the local point at `o + 680` and its lane
weights, and the next claim's record, lanes and flips in memory as the tail stores them, the tail
holds and returns `β`'s token and the cursor past `t`. Its values come from their equations
(`lanesOut_vals`) or from blocks that hold first (the slice tree, each flip, `lflipT_holds`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- **A block on a free reader**, its residual atoms free (`freeB`) or among `X`, which hold. -/
theorem block_free_x (hf : rd.free = true) {B : List Stmt} (hall : B.all isAtom = true)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ B, GoodS rd S w σ s) {ps : List (V × ℕ)}
    {X : List Atom}
    (hcls : (resid (atomsL B)).all (fun a ↦ freeB S ps a || X.contains a) = true)
    (hW : ∀ q ∈ ps, ∃ W : List E, ReadsAt rd (σ q.1) W ∧ q.2 ≤ W.length)
    (hst : ∀ a ∈ resid (atomsL B), a ∈ S → a.Holds rd σ) (hX : ∀ a ∈ X, a.Holds rd σ) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ B next kret := by
  refine block_holds hall hσ hg fun a ha ↦ ?_
  have hc := List.all_eq_true.mp hcls a ha
  by_cases hXa : a ∈ X
  · exact Or.inl (hX a hXa)
  by_cases hS : a ∈ S
  · exact Or.inl (hst a ha hS)
  simp only [freeB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_iff_mem, hS, hXa, or_false] at hc
  rcases hc with hk | ⟨hl, -⟩
  · cases a with
    | keccak => exact Or.inr (Or.inl hf)
    | _ => simp [keccakB] at hk
  · cases a with
    | load d p off =>
      simp only [ldInB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at hl
      obtain ⟨q, hq, rfl, hoff⟩ := hl
      obtain ⟨W, hr, hlen⟩ := hW q hq
      exact Or.inr (side_loadVia hS hr (by omega))
    | _ => simp [ldInB] at hl

/-- A block with no stores among its residual atoms, on a free reader. -/
theorem block_free_ns (hf : rd.free = true) {B : List Stmt} (hall : B.all isAtom = true)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ B, GoodS rd S w σ s) {ps : List (V × ℕ)}
    (hcls : (resid (atomsL B)).all (fun a ↦ freeB S ps a && !S.contains a) = true)
    (hW : ∀ q ∈ ps, ∃ W : List E, ReadsAt rd (σ q.1) W ∧ q.2 ≤ W.length) :
    ∀ {next : Prop} {kret : List E → Prop}, next → Stmt.HoldsList C rd σ B next kret := by
  refine block_free hf hall hσ hg (List.all_eq_true.mpr fun a ha ↦ ?_) hW fun a ha hS ↦ ?_
  · have := List.all_eq_true.mp hcls a ha
    simp only [Bool.and_eq_true] at this
    exact this.1
  · have := List.all_eq_true.mp hcls a ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact absurd (List.contains_iff_mem.mpr hS) (by rw [this.2]; decide)

/-- A product's equation, its factors before it. -/
theorem good_mul_of {d x y : ℕ} (h : GoodS rd S w σ (.atom (.mul (.n d) (.n x) (.n y))))
    (hx : x < d) (hy : y < d) : σ (.n d) = σ (.n x) * σ (.n y) :=
  goodS_mul_lt h (idx_lt hx) (idx_lt hy)

/-! ## The next claim's lanes -/

/-- **The lanes' values**, from their equations. -/
theorem lanesOut_vals {beta B lp : ℕ} {f : ℕ → ℕ} (hb : beta < B) (hfB : ∀ j < 25, f j < B)
    (hg : ∀ s ∈ lanesOutT beta f lp B, GoodS rd S w σ s) {i : ℕ} (hi : i < 25) :
    σ (.n (B + 4 * i + 3)) = σ (.n (f i)) + σ (.n beta) *
      (σ (.n (f ((i % 5 + 4) % 5 + 5 * (i / 5)))) + σ (.n beta) *
        σ (.n (f ((i % 5 + 3) % 5 + 5 * (i / 5))))) := by
  have hm : ∀ s ∈ [Stmt.atom (.mul (.n (B + 4 * i)) (.n beta) (.n (f ((i % 5 + 3) % 5 + 5 * (i / 5))))),
      .atom (.add (.n (B + 4 * i + 1)) (.n (f ((i % 5 + 4) % 5 + 5 * (i / 5)))) (.n (B + 4 * i))),
      .atom (.mul (.n (B + 4 * i + 2)) (.n beta) (.n (B + 4 * i + 1))),
      .atom (.add (.n (B + 4 * i + 3)) (.n (f i)) (.n (B + 4 * i + 2))),
      .atom (.load (.n (B + 4 * i + 3)) (.n lp) i)], GoodS rd S w σ s :=
    fun s hs ↦ hg s (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hs⟩)
  obtain ⟨g0, hm⟩ := List.forall_mem_cons.mp hm
  obtain ⟨g1, hm⟩ := List.forall_mem_cons.mp hm
  obtain ⟨g2, hm⟩ := List.forall_mem_cons.mp hm
  obtain ⟨g3, -⟩ := List.forall_mem_cons.mp hm
  have h3 := hfB _ (show (i % 5 + 3) % 5 + 5 * (i / 5) < 25 by omega)
  have e0 := goodS_mul_lt g0 (idx_lt (by omega)) (idx_lt (by omega))
  have e2 := goodS_mul_lt g2 (idx_lt (by omega)) (idx_lt (by omega))
  simp only [GoodS, Good] at g1 g3
  rw [g3, e2, g1, e0]

/-! ## The tail -/

/-- The tail's stores. -/
def tailSt (o W : ℕ) : List Atom :=
  [.load (.n (W + 11)) (.n (valf% «keccak_layer» "out")) 0,
    .load (.n (o + 657)) (.n (valf% «keccak_layer» "out")) 2,
    .load (.n (o + 680)) (.n (valf% «keccak_layer» "out")) 4] ++
  (List.range 25).map (fun i ↦ Atom.load (.n (W + 13 + 4 * i + 3)) (.n (W + 12)) i) ++
  [Atom.load (.n (W + 12)) (.n (valf% «keccak_layer» "out")) 3] ++
  (List.range 7).map (fun i ↦ Atom.load (.n (topV W + 4 + 43 * i + 42)) (.n (topV W + 3)) i) ++
  [Atom.load (.n (topV W + 3)) (.n (valf% «keccak_layer» "out")) 5]

/-- The tail's slice tree. -/
def tailEqf (o W : ℕ) : List Stmt := eqfT (.n (o + 680)) 0 5 32 (sliceB W)

/-- Flip `i`'s block. -/
def tailFlip (W i : ℕ) : List Stmt :=
  lflipT (.n (W + 12)) (eqfVal (sliceB W) 5 32 4) (topV W) (topV W + 2) i (topV W + 4 + 43 * i)

/-- **What the kernel checks of a tail.** -/
structure TailK (S : List Atom) (o W wv z : ℕ) : Prop where
  lt : o + 910 < W
  wv_lt : wv < W
  lane_lt : ∀ j < 25, laneW o j < W + 13
  atoms : (tailT o W wv z).dropLast.all isAtom = true
  cls : (resid (atomsL (tailT o W wv z).dropLast)).all (fun a ↦
    freeB S [(.n (o + 680), 11), (.n (W + 12), 25)] a ||
      [Atom.assertEq (.n (W + 4)) (.n (o + 900))].contains a) = true
  st : ∀ a ∈ resid (atomsL (tailT o W wv z).dropLast), a ∈ S → a ∈ tailSt o W
  eqfA : (tailEqf o W).all isAtom = true
  eqfR : (resid (atomsL (tailEqf o W))).all (fun a ↦
    freeB S [(.n (o + 680), 11)] a && !S.contains a) = true
  flipA : ∀ i < 7, (tailFlip W i).all isAtom = true
  top_lt : W < topV W
  top_ns : Atom.load (.n (topV W)) (.n (o + 680)) 5 ∉ S
  flipR : ∀ i < 7, (resid (atomsL (tailFlip W i))).all (fun a ↦
    freeB S [(.n (W + 12), 25)] a && !S.contains a) = true

theorem tail_kernel {first : ℕ} (hf : first < 2) :
    TailK (layerSt first) (layOff first) (weightEnd first (layOff first))
      (weightVal first (layOff first)) (zeroV first) := by
  interval_cases first
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The tail's oracle words: `β` and the token after it, the lanes' and the flips' buffers. -/
theorem tail_orc {o W wv z : ℕ} (hg : ∀ s ∈ tailT o W wv z, GoodS rd S w σ s) :
    σ (.n (W + 5)) = w (W + 5) ∧ σ (.n (W + 7)) = w (W + 7) ∧ σ (.n (W + 12)) = w (W + 12) ∧
      σ (.n (topV W + 3)) = w (topV W + 3) := by
  unfold tailT at hg
  obtain ⟨hg, -⟩ := List.forall_mem_append.mp hg
  obtain ⟨hg, -⟩ := List.forall_mem_append.mp hg
  obtain ⟨hg, hT⟩ := List.forall_mem_append.mp hg
  obtain ⟨hg, -⟩ := List.forall_mem_append.mp hg
  obtain ⟨hg, -⟩ := List.forall_mem_append.mp hg
  obtain ⟨hA, -⟩ := List.forall_mem_append.mp hg
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨gk, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hA⟩ := List.forall_mem_cons.mp hA
  obtain ⟨ga, -⟩ := List.forall_mem_cons.mp hA
  obtain ⟨-, hT⟩ := List.forall_mem_cons.mp hT
  obtain ⟨-, hT⟩ := List.forall_mem_cons.mp hT
  obtain ⟨-, hT⟩ := List.forall_mem_cons.mp hT
  obtain ⟨gt, -⟩ := List.forall_mem_cons.mp hT
  simp only [permA, GoodS, Good] at gk ga gt
  exact ⟨gk.2.2 _ List.mem_cons_self, gk.2.2 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)), ga, gt⟩

theorem tailT_split (o W wv z : ℕ) :
    tailT o W wv z = (tailT o W wv z).dropLast ++ [.ret [.n (topV W + 305), .n (topV W + 308)]] := by
  unfold tailT
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
  simp only [List.dropLast_cons_cons, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- **The tail on a free reader**: with the final check's sides equal, the local point at
`o + 680` and its lane weights, and the next claim's record, lanes and flips in memory, the tail
holds and returns the token at `W + 7` and the cursor past `t`. -/
theorem tail_free (hf : rd.free = true) {o W wv z : ℕ} (K : TailK S o W wv z)
    (hσ : ∀ v, σ v = σ (.n v.idx)) (hg : ∀ s ∈ tailT o W wv z, GoodS rd S w σ s)
    {locPt : List E} (hlocL : locPt.length = 11) (hloc : ReadsAt rd (σ (.n (o + 680))) locPt)
    (hlw : ∀ i < 25, σ (.n (laneW o i)) = eqAt (locPt.drop 6) i)
    (hfin : σ (.n wv) * (σ (.n (o + 563)) * σ (.n (o + 901)) +
      (σ (.n (o + 563)) + σ (.n (o + 904))) * σ (.n (o + 907))) = σ (.n (o + 900)))
    (hout0 : LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 0 (σ (.n (o + 901)) +
      σ (.n (W + 5)) * (σ (.n (o + 904)) + σ (.n (W + 5)) * σ (.n (o + 907)))))
    (hout2 : LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 2 (σ (.n (o + 657))))
    (hout4 : LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 4 (σ (.n (o + 680))))
    (hout3 : LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 3 (σ (.n (W + 12))))
    (hlan : ReadsAt rd (σ (.n (W + 12))) (lanesOut locPt (σ (.n (W + 5)))))
    (hout5 : LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 5 (σ (.n (topV W + 3))))
    (hfl : ReadsAt rd (σ (.n (topV W + 3)))
      (flipsOf (laterWeights (lanesOut locPt (σ (.n (W + 5)))) (eqKernel (locPt.take 6))))) :
    ∀ {next : Prop} {kret : List E → Prop}, kret [σ (.n (W + 7)), σ (.n (o + 678)) * gen ^ 36] →
      Stmt.HoldsList C rd σ (tailT o W wv z) next kret := by
  intro next kret hk
  have hgA : ∀ s ∈ (tailT o W wv z).dropLast, GoodS rd S w σ s :=
    fun s hs ↦ hg s (List.dropLast_subset _ hs)
  have hW1 := K.lt
  have hwv := K.wv_lt
  -- the sections' equations
  have hg' := hg
  unfold tailT at hg'
  obtain ⟨hg', hZ⟩ := List.forall_mem_append.mp hg'
  obtain ⟨hg', hF⟩ := List.forall_mem_append.mp hg'
  obtain ⟨hg', hT⟩ := List.forall_mem_append.mp hg'
  obtain ⟨hg', hE⟩ := List.forall_mem_append.mp hg'
  obtain ⟨hg', -⟩ := List.forall_mem_append.mp hg'
  obtain ⟨hA1, hL⟩ := List.forall_mem_append.mp hg'
  obtain ⟨g0, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨g1, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨g2, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨g3, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨g4, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨-, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨-, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨g8, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨g9, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨g10, hA1⟩ := List.forall_mem_cons.mp hA1
  obtain ⟨g11, -⟩ := List.forall_mem_cons.mp hA1
  have e0 := goodS_mul_lt g0 (idx_lt (by omega)) (idx_lt (by omega))
  have e2 := goodS_mul_lt g2 (idx_lt (by omega)) (idx_lt (by omega))
  have e4 := goodS_mul_lt g4 (idx_lt (by omega)) (idx_lt (by omega))
  have e8 := goodS_mul_lt g8 (idx_lt (by omega)) (idx_lt (by omega))
  have e10 := goodS_mul_lt g10 (idx_lt (by omega)) (idx_lt (by omega))
  simp only [GoodS, Good] at g1 g3 g9 g11
  obtain ⟨gT0, hT⟩ := List.forall_mem_cons.mp hT
  obtain ⟨gT1, hT⟩ := List.forall_mem_cons.mp hT
  obtain ⟨gT2, -⟩ := List.forall_mem_cons.mp hT
  simp only [GoodS, Good] at gT1 gT2
  obtain ⟨-, hZ⟩ := List.forall_mem_cons.mp hZ
  obtain ⟨gZ1, hZ⟩ := List.forall_mem_cons.mp hZ
  obtain ⟨gZ2, hZ⟩ := List.forall_mem_cons.mp hZ
  obtain ⟨gZ3, hZ⟩ := List.forall_mem_cons.mp hZ
  obtain ⟨gZ4, -⟩ := List.forall_mem_cons.mp hZ
  have htl := K.top_lt
  have eZ3 : σ (.n (topV W + 307)) = σ (.n (o + 678)) * σ (.n (topV W + 306)) := by
    generalize topV W = T at gZ3 htl ⊢
    exact goodS_mul_lt gZ3 (idx_lt (by omega)) (idx_lt (by omega))
  simp only [GoodS, Good] at gZ1 gZ2 gZ4
  -- the slice tree and the top coordinate
  have hWs : ∀ q ∈ [((.n (o + 680) : V), 11)], ∃ W : List E, ReadsAt rd (σ q.1) W ∧ q.2 ≤ W.length :=
    fun q hq ↦ by
      rw [List.mem_singleton] at hq
      subst hq
      exact ⟨locPt, hloc, by omega⟩
  have HE := block_free_ns (C := C) hf K.eqfA hσ hE K.eqfR hWs (next := True)
    (kret := fun _ ↦ True) trivial
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, -⟩ := eqfT_holds (by omega) (by omega) (by decide) (by decide) HE
  have hrs5 : rs = locPt.take 5 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    have := hloc k (by omega)
    simp only [Nat.zero_add] at hrs
    rw [List.getElem_take]
    exact loadHolds_unique (hrs k h1) this
  have htop : σ (.n (topV W)) = locPt.getD 5 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact load_val (w := w) gT0 K.top_ns (hloc 5 (by omega))
  have htop1 : σ (.n (topV W + 2)) = 1 + σ (.n (topV W)) := by rw [gT2, gT1, word_one]
  -- the lanes
  have hLv : ∀ i < 25, σ (.n (W + 13 + 4 * i + 3)) = (lanesOut locPt (σ (.n (W + 5)))).getD i 0 := by
    intro i hi
    rw [lanesOut_vals (by omega) K.lane_lt hL hi, hlw i hi, hlw _ (by omega), hlw _ (by omega)]
    simp only [lanesOut, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  have hlanL := lanesOut_length locPt (σ (.n (W + 5)))
  -- the flips
  have hWl : ∀ q ∈ [((.n (W + 12) : V), 25)], ∃ W : List E, ReadsAt rd (σ q.1) W ∧
      q.2 ≤ W.length := fun q hq ↦ by
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨_, hlan, by omega⟩
  have hFv : ∀ i < 7, σ (.n (topV W + 4 + 43 * i + 42)) =
      (flipsOf (laterWeights (lanesOut locPt (σ (.n (W + 5)))) (eqKernel (locPt.take 6)))).getD i 0 := by
    intro i hi
    have hFg : ∀ s ∈ tailFlip W i, GoodS rd S w σ s := fun s hs ↦ hF s (by
      unfold lflipsT
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
        List.mem_append_left _ hs⟩)
    have hb := block_free_ns (C := C) hf (K.flipA i hi) hσ hFg (K.flipR i hi) hWl (next := True)
      (kret := fun _ ↦ True) trivial
    obtain ⟨hv, -⟩ := lflipT_holds hlanL hlan hb
    rw [hv, List.getD_eq_getElem _ _ (by simp [flipsOf]; omega)]
    simp only [flipsOf, List.getElem_map, List.getElem_range]
    rw [laterWeights_flip _ _ (by simp [hlocL]) hi]
    refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
    rw [hent _ (Nat.mod_lt _ (by norm_num)), hrs5, List.take_take, show min 5 6 = 5 from rfl]
    refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
    simp only [topOf]
    rw [List.getD_eq_getElem _ _ (by simp [hlocL]), List.getElem_take,
      ← List.getD_eq_getElem _ 0 (by omega), ← htop]
    split
    · rfl
    · rw [htop1]
  -- the block
  have hWB : ∀ q ∈ [((.n (o + 680) : V), 11), ((.n (W + 12) : V), 25)], ∃ W : List E,
      ReadsAt rd (σ q.1) W ∧ q.2 ≤ W.length := fun q hq ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨locPt, hloc, by omega⟩
    · exact ⟨_, hlan, by omega⟩
  have HB := block_free_x (C := C) hf K.atoms hσ hgA K.cls hWB (fun a ha hS ↦ ?_) (fun a ha ↦ ?_)
    (next := Stmt.HoldsList C rd σ [.ret [.n (topV W + 305), .n (topV W + 308)]] next kret)
    (kret := kret) (by
      simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
      rw [gZ1, gZ4, eZ3, gZ2, word_2p36]
      exact hk)
  · rw [tailT_split, holdsList_append]
    exact HB
  · have hm := K.st a ha hS
    simp only [tailSt, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.not_mem_nil, or_false] at hm
    rcases hm with ((((rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) | rfl
    · show LoadHolds rd _ _ _
      rw [g11, e10, g9, e8]
      exact hout0
    · exact hout2
    · exact hout4
    · show LoadHolds rd _ _ _
      rw [hLv i hi]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hlan i (by omega)
    · exact hout3
    · show LoadHolds rd _ _ _
      rw [hFv i hi]
      rw [List.getD_eq_getElem _ _ (by simp [flipsOf]; omega)]
      exact hfl i (by simp [flipsOf]; omega)
    · exact hout5
  · simp only [List.mem_singleton] at ha
    subst ha
    show σ (.n (W + 4)) + σ (.n (o + 900)) = 0
    rw [← hfin, e4, g3, e2, g1, e0]
    exact e_add_self _

end
end LeanVM.Guest.B1.VerifySub

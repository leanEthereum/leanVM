/-
  LeanVM.Guest.B1.VsC.KLTail

  `keccak_layer`'s tail, completely (the archive's `LayerCF`).
-/

module

public import LeanVM.Guest.B1.VsC.KLWeight
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«keccak_layer__L»

/-!
# The tail, completely

`layer_tail_complete`: on an evaluated valuation, with `t`'s packed cells and the capacity
canonical, the lane weights of the local point (at `loc`, in memory), the honest final check, the
nonce at the cursor's word `47` passing `β`'s grind of `grindBits2 = 1` bit, the inlined
`grind_check`'s range checks passing, its tables at `tabs`, no store into its values and the oracle
at its windows the honest ones, `β` and the capacity are the grind's squeeze; and with the next
claim's record (its value, its pointers, its lanes and its flips) in memory, the tail holds and
returns the capacity and the cursor past `t` and the nonce. The flips are computed from the stored
lanes, the slice weights and the top coordinate (`lflipT_holds`), and are the next claim's weights
at the positions `ι` can flip (`laterWeights_flip`).
-/

namespace LeanVM.Guest.B1.VerifySub.KL

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section


variable {C : CallRel} {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The final check. -/
def tailP1 (o W wv : ℕ) : List Stmt :=
  [.atom (.copy (.n W) (.n wv)),
    .atom (.mul (.n (W + 1)) (.n (o + 687)) (.n (o + 1877))),
    .atom (.add (.n (W + 2)) (.n (o + 687)) (.n (o + 1880))),
    .atom (.mul (.n (W + 3)) (.n (W + 2)) (.n (o + 1883))),
    .atom (.add (.n (W + 4)) (.n (W + 1)) (.n (W + 3))),
    .atom (.mul (.n (W + 5)) (.n W) (.n (W + 4))),
    .atom (.assertEq (.n (W + 5)) (.n (o + 1876)))]

/-- `β`'s grind: the nonce read at the cursor's word `47` and its permutation, on `t`'s cells and
the capacity of the last position round. -/
def tailN (o W : ℕ) : List Stmt :=
  fsNonceT (.n (o + 802)) 47 (W + 6) ++
    [keccakA ([.n (o + 1878), .n (o + 1879), .n (o + 1881), .n (o + 1882), .n (o + 1884),
      .n (o + 1885), .n (W + 7), .n (W + 8)] ++ cap5 (o + 1800))
      ((List.range 13).map fun k ↦ .n (W + 9 + k))]

/-- `β`'s `grind_check` of one bit, on the permutation's output `1`. -/
def tailG (W : ℕ) : List Stmt :=
  gcInlineT 1 (W + 22) (.n (W + 10)) (.n (valf% «keccak_layer» "tabs"))

/-- The next claim's value and pointers. -/
def tailP2 (o W : ℕ) : List Stmt :=
  [.atom (.mul (.n (W + 86)) (.n (W + 9)) (.n (o + 1883))),
    .atom (.add (.n (W + 87)) (.n (o + 1880)) (.n (W + 86))),
    .atom (.mul (.n (W + 88)) (.n (W + 9)) (.n (W + 87))),
    .atom (.add (.n (W + 89)) (.n (o + 1877)) (.n (W + 88))),
    .atom (.load (.n (W + 89)) (.n (valf% «keccak_layer» "out")) 0), .atom (.load (.n (o + 781)) (.n (valf% «keccak_layer» "out")) 2),
    .atom (.load (.n (o + 809)) (.n (valf% «keccak_layer» "out")) 4), .atom (.hint (.alloc (.n (W + 90)) 25))]

/-- The local point's slice weights (its first five coordinates). -/
def tailEqf (o W : ℕ) : List Stmt := eqfT (.n (o + 809)) 0 5 32 (sliceB W)

/-- The top coordinate, `1 + top`, the flips' buffer. -/
def tailTop (o W : ℕ) : List Stmt :=
  [.atom (.load (.n (topV W)) (.n (o + 809)) 5), .atom (.const (.n (topV W + 1)) (word 1 0)),
    .atom (.add (.n (topV W + 2)) (.n (topV W + 1)) (.n (topV W))),
    .atom (.hint (.alloc (.n (topV W + 3)) 7))]

/-- The return's copies. -/
def tailP3 (o W : ℕ) : List Stmt :=
  (List.range 5).map (fun j ↦ .atom (.copy (.n (topV W + 305 + j)) (.n (W + 17 + j)))) ++
  [.atom (.const (.n (topV W + 310)) (word 281474976710656 0)),
    .atom (.mul (.n (topV W + 311)) (.n (o + 802)) (.n (topV W + 310))),
    .atom (.copy (.n (topV W + 312)) (.n (topV W + 311)))]

/-- The tail before `β`'s `grind_check`. -/
def tailA1 (o W wv : ℕ) : List Stmt := tailP1 o W wv ++ tailN o W

/-- The tail after `β`'s `grind_check`, before its flips. -/
def tailA2 (o W : ℕ) : List Stmt :=
  tailP2 o W ++ lanesOutT (W + 9) (laneW o) (W + 90) (W + 91) ++
    [.atom (.load (.n (W + 90)) (.n (valf% «keccak_layer» "out")) 3)] ++ tailEqf o W ++ tailTop o W

/-- The tail after its flips, but its return. -/
def tailA3 (o W : ℕ) : List Stmt := .atom (.load (.n (topV W + 3)) (.n (valf% «keccak_layer» "out")) 5) :: tailP3 o W

/-- The tail but its return. -/
def tailPre (o W wv : ℕ) : List Stmt := tailA1 o W wv ++ tailG W ++ tailA2 o W ++ lflipsT W ++ tailA3 o W

theorem tailT_split (o W wv : ℕ) : tailT o W wv = tailPre o W wv ++
    [.ret [.n (topV W + 305), .n (topV W + 306), .n (topV W + 307), .n (topV W + 308),
      .n (topV W + 309), .n (topV W + 312)]] := by
  simp [tailT, tailPre, tailA1, tailA2, tailA3, tailP1, tailN, tailG, tailP2, tailP3, tailEqf,
    tailTop, keccakA, List.append_assoc]

/-- The residual atoms of the tail before `β`'s `grind_check`: the final check, the nonce's load. -/
def tailR1 (o W : ℕ) : List Atom :=
  [.assertEq (.n (W + 5)) (.n (o + 1876)), .load (.n (W + 6)) (.n (o + 802)) 47]

/-- The residual atoms of the tail after `β`'s `grind_check`, before the slices' weights. -/
def tailR2 (o W : ℕ) : List Atom :=
  [.load (.n (W + 89)) (.n (valf% «keccak_layer» "out")) 0, .load (.n (o + 781)) (.n (valf% «keccak_layer» "out")) 2, .load (.n (o + 809)) (.n (valf% «keccak_layer» "out")) 4] ++
  (List.range 25).map (fun i ↦ .load (.n (W + 94 + 4 * i)) (.n (W + 90)) i) ++
  [.load (.n (W + 90)) (.n (valf% «keccak_layer» "out")) 3]

/-- Flip `i`'s first value. -/
def flipB (W i : ℕ) : ℕ := topV W + 4 + 43 * i

/-- Flip `i`'s block. -/
def layerFlipT (W i : ℕ) : List Stmt :=
  lflipT (.n (W + 90)) (eqfVal (sliceB W) 5 32 4) (topV W) (topV W + 2) i (flipB W i)

theorem lflipsT_eq (W : ℕ) : lflipsT W = ((List.range 7).map fun i ↦
    layerFlipT W i ++ [.atom (.load (.n (flipB W i + 42)) (.n (topV W + 3)) i)]).flatten := rfl

/-- The tail's first value. -/
abbrev tW (first : ℕ) : ℕ := weightEnd first (layOff first)

/-- The weight's value. -/
abbrev tV (first : ℕ) : ℕ := weightVal first (layOff first)

theorem tail_kernel {first : ℕ} (hf : first < 2) :
    (tailA1 (layOff first) (tW first) (tV first)).all isAtom = true ∧
    resid (atomsL (tailA1 (layOff first) (tW first) (tV first))) =
      tailR1 (layOff first) (tW first) ∧
    (tailA2 (layOff first) (tW first)).all isAtom = true ∧
    resid (atomsL (tailA2 (layOff first) (tW first))) =
      tailR2 (layOff first) (tW first) ++ resid (atomsL (tailEqf (layOff first) (tW first))) ++
        [.load (.n (topV (tW first))) (.n (layOff first + 809)) 5] ∧
    (tailEqf (layOff first) (tW first)).all isAtom = true ∧
    (resid (atomsL (tailEqf (layOff first) (tW first)))).all
      (ldIn [(.n (layOff first + 809), 5)]) = true ∧
    (∀ i < 7, (layerFlipT (tW first) i).all isAtom = true ∧
      (resid (atomsL (layerFlipT (tW first) i))).all (ldIn [(.n (tW first + 90), 25)]) = true) ∧
    (tailA3 (layOff first) (tW first)).all isAtom = true ∧
    resid (atomsL (tailA3 (layOff first) (tW first))) =
      [.load (.n (topV (tW first) + 3)) (.n (valf% «keccak_layer» "out")) 5] ∧
    tV first < tW first ∧ layOff first + 1885 < tW first ∧ tW first < topV (tW first) ∧
    valf% «keccak_layer» "tabs" < tW first ∧
    (List.range 25).all (fun j ↦ decide (laneW (layOff first) j < tW first)) = true := by
  interval_cases first
  all_goals exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The sponge before `β`'s grind: after the capacity of the last position round, `t`'s three
words. -/
def tailTs (o : ℕ) (σ : Val) : Fs :=
  (⟨(cap5 (o + 1800)).map σ, []⟩ : Fs).absorbAll [σ (.n (o + 1877)), σ (.n (o + 1880)),
    σ (.n (o + 1883))] dsObserve

/-- `β`'s grind on the nonce `nb` and its squeeze. -/
def tailSq (o : ℕ) (σ : Val) (nb : E) : E × Fs := (tailTs o σ).grindSqueeze grindBits2 nb

set_option maxRecDepth 20000 in
/-- **The tail, completely.** -/
theorem layer_tail_complete {first : ℕ} (hf : first < 2)
    (hσ : ∀ v, σ v = σ (.n v.idx))
    (hg : ∀ s ∈ tailPre (layOff first) (tW first) (tV first), GoodS rd S w σ s)
    (hS802 : ∀ d off, Atom.load d (.n (layOff first + 802)) off ∉ S)
    (hSe : ∀ a ∈ resid (atomsL (tailEqf (layOff first) (tW first))), a ∉ S)
    (hSt : Atom.load (.n (topV (tW first))) (.n (layOff first + 809)) 5 ∉ S)
    (hSf : ∀ i < 7, ∀ a ∈ resid (atomsL (layerFlipT (tW first) i)), a ∉ S)
    (hSfl : ∀ i < 7, Atom.load (.n (flipB (tW first) i + 42))
      (.n (topV (tW first) + 3)) i ∈ S)
    (p1 : FsPackOk σ (.n (layOff first + 1877)) (layOff first + 1877 + 1) dsObserve)
    (p2 : FsPackOk σ (.n (layOff first + 1880)) (layOff first + 1880 + 1) dsObserve)
    (p3 : FsPackOk σ (.n (layOff first + 1883)) (layOff first + 1883 + 1) dsObserve)
    {locPt : List E} (hlocL : locPt.length = 11) (hloc : ReadsAt rd (σ (.n (layOff first + 809))) locPt)
    (hfw : ∀ i < 25, σ (.n (laneW (layOff first) i)) = eqAt (locPt.drop 6) i)
    (hfin : σ (.n (tV first)) * (σ (.n (layOff first + 687)) * σ (.n (layOff first + 1877)) +
      (σ (.n (layOff first + 687)) + σ (.n (layOff first + 1880))) * σ (.n (layOff first + 1883))) = σ (.n (layOff first + 1876)))
    {nb : E} (hnb : LoadHolds rd (σ (.n (layOff first + 802))) 47 nb)
    (hok : (tailTs (layOff first) σ).GrindOk grindBits2 nb)
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (ht : WinTabs rd (σ (.n (valf% «keccak_layer» "tabs"))))
    (hSg : ∀ x ∈ S, loadInto (tW first + 22) (tW first + 22 + (gcLen 1 - 2)) x = false)
    (hwin : ∀ j ≤ gcW 1, w (tW first + 22 + j) = gcWin 1 (nonceW (tailTs (layOff first) σ) nb) j) :
    σ (.n (tW first + 6)) = nb ∧ σ (.n (tW first + 10)) = nonceW (tailTs (layOff first) σ) nb ∧
    σ (.n (tW first + 9)) = (tailSq (layOff first) σ nb).1 ∧
      (cap5 (tW first + 17)).map σ = (tailSq (layOff first) σ nb).2.cap ∧
      ∀ {next : Prop} {kret : List E → Prop},
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 0 (σ (.n (layOff first + 1877)) + (tailSq (layOff first) σ nb).1 *
          (σ (.n (layOff first + 1880)) + (tailSq (layOff first) σ nb).1 * σ (.n (layOff first + 1883)))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 2 (σ (.n (layOff first + 781))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 4 (σ (.n (layOff first + 809))) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 3 (σ (.n (tW first + 90))) →
        ReadsAt rd (σ (.n (tW first + 90))) (lanesOut locPt (tailSq (layOff first) σ nb).1) →
        LoadHolds rd (σ (.n (valf% «keccak_layer» "out"))) 5 (σ (.n (topV (tW first) + 3))) →
        ReadsAt rd (σ (.n (topV (tW first) + 3)))
          (flipsOf (laterWeights (lanesOut locPt (tailSq (layOff first) σ nb).1) (eqKernel (locPt.take 6)))) →
        kret ((cap5 (tW first + 17)).map σ ++ [σ (.n (layOff first + 802)) * gen ^ 48]) →
        Stmt.HoldsList C rd σ (tailT (layOff first) (tW first) (tV first)) next kret := by
  obtain ⟨hall, hr, hall2, hr2, halle, hre, hflk, hall3, hr3, hwv, h1885, hWt, htabs, hlw0⟩ :=
    tail_kernel hf
  generalize tW first = W at *
  generalize tV first = wv at *
  generalize layOff first = o at *
  have mem : ∀ s, s ∈ tailPre o W wv → GoodS rd S w σ s := hg
  have mA1 : ∀ s ∈ tailA1 o W wv, GoodS rd S w σ s := fun s hs ↦
    mem s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hs))))
  have mG : ∀ s ∈ tailG W, GoodS rd S w σ s := fun s hs ↦
    mem s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hs))))
  have mA2 : ∀ s ∈ tailA2 o W, GoodS rd S w σ s := fun s hs ↦
    mem s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
  have mF : ∀ s ∈ lflipsT W, GoodS rd S w σ s := fun s hs ↦
    mem s (List.mem_append_left _ (List.mem_append_right _ hs))
  have mA3 : ∀ s ∈ tailA3 o W, GoodS rd S w σ s := fun s hs ↦ mem s (List.mem_append_right _ hs)
  have g1 : ∀ s ∈ tailP1 o W wv, GoodS rd S w σ s := fun s hs ↦ mA1 s (List.mem_append_left _ hs)
  have gN : ∀ s ∈ fsNonceT (.n (o + 802)) 47 (W + 6), GoodS rd S w σ s := fun s hs ↦
    mA1 s (List.mem_append_right _ (List.mem_append_left _ hs))
  have gk : GoodS rd S w σ (keccakA ([.n (o + 1878), .n (o + 1879), .n (o + 1881), .n (o + 1882),
      .n (o + 1884), .n (o + 1885), .n (W + 7), .n (W + 8)] ++ cap5 (o + 1800))
      ((List.range 13).map fun k ↦ .n (W + 9 + k))) :=
    mA1 _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have mA2u := mA2
  unfold tailA2 at mA2u
  have g2 : ∀ s ∈ tailP2 o W, GoodS rd S w σ s := fun s hs ↦ mA2u s (by simp [hs])
  have gl : ∀ s ∈ lanesOutT (W + 9) (laneW o) (W + 90) (W + 91), GoodS rd S w σ s :=
    fun s hs ↦ mA2u s (by simp [hs])
  have ge : ∀ s ∈ tailEqf o W, GoodS rd S w σ s := fun s hs ↦ mA2u s (by simp [hs])
  have gt : ∀ s ∈ tailTop o W, GoodS rd S w σ s := fun s hs ↦ mA2u s (by simp [hs])
  have g3 : ∀ s ∈ tailP3 o W, GoodS rd S w σ s := fun s hs ↦ mA3 s (List.mem_cons_of_mem _ hs)
  -- the final check's values
  have g1' := g1
  simp only [tailP1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at g1'
  obtain ⟨e0, e2, e3, e4, e5, e6, -⟩ := g1'
  simp only [GoodS, Good] at e0 e3 e5
  have e2' := mul_good (by omega) (by omega) e2
  have e4' := mul_good (by omega) (by omega) e4
  have e6' := mul_good (by omega) (by omega) e6
  -- `β`'s grind
  have en : σ (.n (W + 6)) = nb := load_val (w := w) (gN _ List.mem_cons_self) (hS802 _ _) hnb
  have pkn := fsPack_vals_of_good (fun s hs ↦ gN s (List.mem_cons_of_mem _ hs))
  have kc := keccakA_complete (show Good rd S w σ (.keccak _ ((List.range 13).map fun k ↦
    .n (W + 9 + k)) false false) from gk)
  have hin : ([V.n (o + 1878), .n (o + 1879), .n (o + 1881), .n (o + 1882), .n (o + 1884),
      .n (o + 1885), .n (W + 7), .n (W + 8)] ++ cap5 (o + 1800)).map σ =
      rateOf ((tailTs o σ).pend ++ [(σ (.n (W + 6)), dsPowNonce)]) ++ (tailTs o σ).cap := by
    show _ = rateOf [(σ (.n (o + 1877)), dsObserve), (σ (.n (o + 1880)), dsObserve),
      (σ (.n (o + 1883)), dsObserve), (σ (.n (W + 6)), dsPowNonce)] ++ (cap5 (o + 1800)).map σ
    rw [rateOf_four, ← fsNext_scalar p1, ← fsNext_scalar p2, ← fsNext_scalar p3,
      ← fsNonce_scalar pkn]
    rfl
  have hcell := nonce_out1 (o := W + 9) (by simp [tailTs, Fs.absorbAll, Fs.absorb, rateScalars])
    kc hin
  rw [en] at hcell
  have hpow : ((σ (.n (W + 9 + 1))).limb 0).lane.toNat % 2 ^ grindBits2 = 0 := by
    rw [hcell]
    exact nonceW_pow (by rw [grindBits2_eq]; decide) hok
  obtain ⟨-, hsq⟩ := grind_atom (by rw [grindBits2_eq]; decide)
    (by simp [tailTs, Fs.absorbAll, Fs.absorb, rateScalars]) kc hin hpow
  rw [en] at hsq
  have eβ : σ (.n (W + 9)) = (tailSq o σ nb).1 := by rw [tailSq, hsq]
  have ecap : (cap5 (W + 17)).map σ = (tailSq o σ nb).2.cap := by
    rw [tailSq, hsq]
    simp [cap5, Nat.add_assoc]
  have h10 : σ (.n (W + 10)) = nonceW (tailTs o σ) nb := hcell
  refine ⟨en, h10, eβ, ecap, fun {next kret} ho0 ho2 ho4 ho3 hlan ho5 hfl hret ↦ ?_⟩
  -- the next claim's value
  have g2' := g2
  simp only [tailP2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at g2'
  obtain ⟨f29, f30, f31, f32, -, -, -, -⟩ := g2'
  simp only [GoodS, Good] at f30 f32
  have f29' := mul_good (by omega) (by omega) f29
  have f31' := mul_good (by omega) (by omega) f31
  have ev : σ (.n (W + 89)) = σ (.n (o + 1877)) + (tailSq o σ nb).1 *
      (σ (.n (o + 1880)) + (tailSq o σ nb).1 * σ (.n (o + 1883))) := by
    rw [f32, f31', f30, f29', eβ]
  -- the lanes' values
  have hlv : ∀ i < 25, σ (.n (W + 94 + 4 * i)) = (lanesOut locPt (tailSq o σ nb).1).getD i 0 := by
    intro i hi
    have gi := fun s hs ↦ gl s (List.mem_flatten.mpr ⟨_, List.mem_map.mpr
      ⟨i, List.mem_range.mpr hi, rfl⟩, hs⟩)
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at gi
    obtain ⟨a0, a1, a2, a3, -⟩ := gi
    simp only [GoodS, Good] at a1 a3
    have hlw : ∀ j < 25, laneW o j < W := fun j hj ↦ by
      have := List.all_eq_true.mp hlw0 j (List.mem_range.mpr hj)
      simpa using this
    have hl3 := hlw ((i % 5 + 3) % 5 + 5 * (i / 5)) (by omega)
    have a0' := mul_good (h := a0) (by omega) (by omega)
    have a2' := mul_good (h := a2) (by omega) (by omega)
    rw [show W + 91 + 4 * i + 3 = W + 94 + 4 * i by omega] at a3
    rw [a3, a2', a1, a0', eβ, hfw i hi, hfw _ (by omega), hfw _ (by omega)]
    simp only [lanesOut, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  -- the slices' values
  have hEq : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList C rd σ (tailEqf o W) next kret :=
    block_holds halle hσ ge
      (resid_ldIn hre hSe fun q hq ↦ by
        simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨locPt, hloc, by omega⟩)
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, -⟩ := eqfT_holds (pt := .n (o + 809)) (off := 0) (n := 5)
    (count := 32) (b := sliceB W) (by norm_num) (by norm_num) (by decide) (by decide)
    (hEq (kret := fun _ ↦ True) trivial)
  have hrs5 : rs = locPt.take 5 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    have := hloc k (by omega)
    have h' := hrs k h1
    rw [Nat.zero_add] at h'
    rw [List.getElem_take]
    exact loadHolds_unique h' this
  -- the top coordinate
  have gt' := gt
  simp only [tailTop, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at gt'
  obtain ⟨t0, t1, t2, -⟩ := gt'
  simp only [GoodS, Good] at t1 t2
  have htop : σ (.n (topV W)) = locPt.getD 5 0 := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact load_val (w := w) t0 hSt (hloc 5 (by omega))
  -- the flips
  have hflips : ∀ {nx : Prop}, nx → Stmt.HoldsList C rd σ (lflipsT W) nx kret := by
    intro nx hnx
    rw [lflipsT_eq, holdsList_range_flatten _ _ (fun i ↦ by
      show Stmt.noRetList (lflipT _ _ _ _ i _ ++ _) = true
      rw [lflipBlk_noRet]; rfl)]
    refine ⟨fun i hi ↦ ?_, hnx⟩
    obtain ⟨hai, hri⟩ := hflk i hi
    have mi : ∀ s ∈ layerFlipT W i ++ [.atom (.load (.n (flipB W i + 42)) (.n (topV W + 3)) i)],
        GoodS rd S w σ s := fun s hs ↦ mF s (by
      rw [lflipsT_eq]
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, hs⟩)
    have hFi : ∀ {nx' : Prop} {kr : List E → Prop}, nx' →
        Stmt.HoldsList C rd σ (layerFlipT W i) nx' kr :=
      block_holds hai hσ (fun s hs ↦ mi s (List.mem_append_left _ hs))
        (resid_ldIn hri (hSf i hi) fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨_, hlan, by simp [lanesOut]⟩)
    obtain ⟨hv, -⟩ := lflipT_holds (lanesOut_length _ _) hlan (hFi (kr := fun _ ↦ True) trivial)
    rw [holdsList_append]
    refine hFi ?_
    simp only [Stmt.HoldsList, Stmt.Holds]
    refine ⟨?_, trivial⟩
    have gs := mi (.atom (.load (.n (flipB W i + 42)) (.n (topV W + 3)) i)) (by simp)
    refine holds_of_good (w := w) gs ?_
    simp only [Side]
    split
    · show LoadHolds rd _ _ _
      have hfi := hfl i (by simp [flipsOf]; omega)
      simp only [flipsOf, List.getElem_map, List.getElem_range] at hfi
      rw [laterWeights_flip _ _ (by simp [hlocL]) hi] at hfi
      convert hfi using 1
      rw [hv]
      refine congrArg List.sum (List.map_congr_left fun o ho ↦ ?_)
      rw [hent _ (Nat.mod_lt _ (by norm_num)), hrs5, List.take_take, show min 5 6 = 5 from rfl]
      congr 2
      simp only [topOf]
      rw [List.getD_eq_getElem _ _ (by simp [hlocL]), List.getElem_take,
        ← List.getD_eq_getElem _ 0 (by omega), ← htop]
      split
      · rfl
      · rw [t2, t1, word_one]
    · rename_i hnS
      exact absurd (hSfl i hi) hnS
  -- the return
  have g3' := g3
  simp only [tailP3, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, and_true, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at g3'
  obtain ⟨hcp, c10', c11', c12'⟩ := g3'
  simp only [GoodS, Good] at c10' c12'
  have c11'' := mul_good (by omega) (by omega) c11'
  have hcp' : ∀ j < 5, σ (.n (topV W + 305 + j)) = σ (.n (W + 17 + j)) := fun j hj ↦ by
    have := hcp j hj
    simpa [GoodS, Good] using this
  -- the blocks
  rw [tailT_split, tailPre, holdsList_append, holdsList_append, holdsList_append, holdsList_append]
  refine block_holds hall hσ mA1 ?_ ?_
  · rw [hr]
    intro a ha
    simp only [tailR1, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · left
      show σ (.n (W + 5)) + σ (.n (o + 1876)) = 0
      rw [e6', e0, e5, e2', e4', e3, ← hfin]
      exact e_add_self _
    · exact Or.inr (side_load (hS802 _ _) hnb)
  refine gcInline_holds_of_good (by decide) (show W + 10 < W + 22 by omega)
    (show valf% «keccak_layer» "tabs" < W + 22 by omega) mG hSg hrc ht
    (fun j hj ↦ by rw [h10]; exact hwin j hj)
    (by rw [h10]; rw [grindBits2_eq] at hok; exact nonceW_pow (by decide) hok) ?_
  refine block_holds hall2 hσ mA2 ?_ (hflips ?_)
  · rw [hr2]
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · rcases List.mem_append.mp ha with ha | ha
      · simp only [tailR2, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map, List.mem_range] at ha
        rcases ha with ((rfl | rfl | rfl) | ⟨i, hi, rfl⟩) | rfl
        · left
          show LoadHolds rd _ _ _
          rw [ev]; exact ho0
        · exact Or.inl ho2
        · exact Or.inl ho4
        · left
          show LoadHolds rd _ _ _
          rw [hlv i hi]
          have := hlan i (by simp [lanesOut]; omega)
          rwa [List.getD_eq_getElem _ _ (by simp [lanesOut]; omega)]
        · exact Or.inl ho3
      · exact resid_ldIn hre hSe (fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq
          exact ⟨locPt, hloc, by omega⟩) a ha
    · simp only [List.mem_singleton] at ha
      subst ha
      exact Or.inr (side_load hSt (hloc 5 (by omega)))
  · refine block_holds hall3 hσ mA3 ?_ ?_
    · rw [hr3]
      intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      exact Or.inl ho5
    · simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil]
      convert hret using 1
      have h0 := hcp' 0 (by omega)
      have h1 := hcp' 1 (by omega)
      have h2 := hcp' 2 (by omega)
      have h3 := hcp' 3 (by omega)
      have h4 := hcp' 4 (by omega)
      simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at h0 h1 h2 h3 h4
      simp only [cap5, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
        Nat.add_assoc, Nat.reduceAdd, h0, h1, h2, h3, h4, c12', c11'', c10', word_2p48]

end
end LeanVM.Guest.B1.VerifySub.KL

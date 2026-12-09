/-
  LeanVM.Guest.B1.KeccakGkr.LayerComplete

  `keccak_layer`'s two specializations are complete on a free reader: on a layer's honest data
  and a memory holding its words, the function relates its arguments to any returned token and the
  cursor past the words it reads.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerHon
public import LeanVM.Guest.B1.KeccakGkr.LayerAFree
public import LeanVM.Guest.B1.KeccakGkr.LayerTailFree
public import LeanVM.Guest.B1.KeccakGkr.LayerBFree
import LeanVM.Guest.B1.KeccakGkr.LayerHolds
import LeanVM.Guest.B1.KeccakGkr.LayerWeight0
import LeanVM.Guest.B1.KeccakGkr.LayerBody264
import LeanVM.Guest.B1.KeccakGkr.LayerBody265
import LeanVM.Guest.B1.KeccakGkr.LayerSecB
import LeanVM.Guest.B1.KeccakGkr.LocalRounds
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.Value.Bits
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# A layer, completely

`LayerData.orc`: the honest oracle of a layer's run. Its words are `s` (`sv`), the grind's word `0`
(which passes `s`'s grind on a free reader), the record-`0` token `tr 0`, the inlined
`grind_check`'s windows of `0`, the buffers `pt`, `rec`, `lc`, `lan`, `fl` the function allocates,
the local point's coordinates, `β` and the returned token `t'`; every other word `0`.
`LayerOrcOk`: the words of an oracle the body reads, the grind's word any `g` passing the grind;
`layer_holdsW`: the body holds on any such oracle, and absorbs the data's words (`LayerVals`).

`layer_complete`: for a layer's honest data `D` (`D.Ok`: the sizes, the projection check, the final
check), on a free reader whose memory holds the claim's record, the stream words `D.xs` at the
cursor, the pack challenges at `pt`, the round records at `rec` (tokens `tr`), the local point at
`lc`, the next claim's lanes at `lan` and flips at `fl`, its record at `out`, the window tables and
the range-check words, `keccak_layer__L{first}` relates its twelve arguments to `[t', cur·g^|xs|]`
for every returned token `t'`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr LeanVM.Guest.B1.Fwd

@[expose] public section

/-! ## The honest oracle -/

namespace LayerData

/-- The oracle's words at offsets `o`, `W` (the weight's end) and `T` (the tail's top). -/
noncomputable def orcG (o W T : ℕ) (sv t0 pt rec lc : E) (loc : List E) (beta t' lan fl : E) (i : ℕ) : E :=
  if i = o + 416 then sv
  else if i = o + 418 then t0
  else if o + 419 ≤ i ∧ i ≤ o + 424 then gcWin 3 0 (i - (o + 419))
  else if i = o + 657 then pt
  else if i = o + 658 then rec
  else if i = o + 680 then lc
  else if o + 690 ≤ i ∧ i < o + 900 ∧ (i - (o + 690)) % 20 = 0 then loc.getD ((i - (o + 690)) / 20) 0
  else if i = W + 5 then beta
  else if i = W + 7 then t'
  else if i = W + 12 then lan
  else if i = T + 3 then fl
  else 0

section
variable {o W T : ℕ} {sv t0 pt rec lc beta t' lan fl : E} {loc : List E}

/-- The oracle's words. -/
theorem orcG_vals (h1 : o + 910 < W) (h2 : W + 12 < T) {w : ℕ → E}
    (hw : w = orcG o W T sv t0 pt rec lc loc beta t' lan fl) :
    w (o + 416) = sv ∧ w (o + 417) = 0 ∧ w (o + 418) = t0 ∧
      (∀ j ≤ 5, w (o + 419 + j) = gcWin 3 0 j) ∧ w (o + 657) = pt ∧ w (o + 658) = rec ∧
      w (o + 680) = lc ∧ (∀ i < 11, w (o + 690 + 20 * i) = loc.getD i 0) ∧ w (W + 5) = beta ∧
      w (W + 7) = t' ∧ w (W + 12) = lan ∧ w (T + 3) = fl := by
  subst hw
  refine ⟨?_, ?_, ?_, fun j hj ↦ ?_, ?_, ?_, ?_, fun i hi ↦ ?_, ?_, ?_, ?_, ?_⟩ <;> unfold orcG <;>
    simp (disch := omega) only [ite_eq_left, ite_eq_right, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel_left _ (show 0 < 20 by norm_num)]

end

/-- **The honest oracle** of a layer's run. -/
noncomputable def orc (D : LayerData) (first : ℕ) (tr : ℕ → E) (t' pt rec lc lan fl : E) : ℕ → E :=
  orcG (layOff first) (weightEnd first (layOff first)) (topV (weightEnd first (layOff first)))
    (D.sv first) (tr 0) pt rec lc (D.locPt first) (D.beta first) t' lan fl

end LayerData

/-- **The oracle words a layer's body reads**: `s`, the grind's word `g` and its windows, the record-`0` token
`t0`, the buffers, the local point, `β`, the returned token. -/
structure LayerOrcOk (D : LayerData) (first : ℕ) (w : ℕ → E) (g t0 pt rec lc t' lan fl : E) : Prop where
  hsv : w (layOff first + 416) = D.sv first
  hg : w (layOff first + 417) = g
  ht0 : w (layOff first + 418) = t0
  hwin : ∀ j ≤ 5, w (layOff first + 419 + j) = gcWin 3 g j
  hpt : w (layOff first + 657) = pt
  hrec : w (layOff first + 658) = rec
  hlc : w (layOff first + 680) = lc
  hloc : ∀ i < 11, w (layOff first + 690 + 20 * i) = (D.locPt first).getD i 0
  hbeta : w (weightEnd first (layOff first) + 5) = D.beta first
  ht' : w (weightEnd first (layOff first) + 7) = t'
  hlan : w (weightEnd first (layOff first) + 12) = lan
  hfl : w (topV (weightEnd first (layOff first)) + 3) = fl

/-- **The words a layer's body absorbs**: the product, the nonce, the position rounds' messages, `t`. -/
structure LayerVals (D : LayerData) (first : ℕ) (σ : Val) : Prop where
  prod : (prodTab first).map (fun p ↦ σ (.n p.a)) = D.product
  nonce : σ (.n (nonceV first)) = D.nonce
  loc : ((List.range 11).map fun i ↦ (σ (.n (layOff first + 681 + 20 * i)),
    σ (.n (layOff first + 681 + 20 * i + 3)), σ (.n (layOff first + 681 + 20 * i + 6)))) = D.localMsgs
  t : (σ (.n (layOff first + 901)), σ (.n (layOff first + 904)), σ (.n (layOff first + 907))) = D.t

theorem layer_nums {first : ℕ} (hf : first < 2) :
    layOff first ≤ 5 ∧ layOff first + 910 < weightEnd first (layOff first) ∧
      weightEnd first (layOff first) + 12 < topV (weightEnd first (layOff first)) := by
  interval_cases first <;> decide +kernel

/-- The honest oracle gives the words the body reads, the grind's word `0`. -/
theorem LayerData.orc_ok {D : LayerData} {first : ℕ} (hf : first < 2) (tr : ℕ → E) (t' pt rec lc lan fl : E) :
    LayerOrcOk D first (D.orc first tr t' pt rec lc lan fl) 0 (tr 0) pt rec lc t' lan fl := by
  obtain ⟨-, hoW, hWt⟩ := layer_nums hf
  obtain ⟨h416, h417, h418, hwin, h657, h658, h680, hloc, h5, h7, h12, hfl⟩ :=
    LayerData.orcG_vals (w := D.orc first tr t' pt rec lc lan fl) hoW hWt rfl
  exact ⟨h416, h417, h418, hwin, h657, h658, h680, hloc, h5, h7, h12, hfl⟩

theorem gcW_three : gcW 3 = 5 := by decide

theorem layOff_ok' {first : ℕ} (hf : first < 2) : LayOff (layOff first) := by
  interval_cases first
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem isInK_one_add_gen_pow (k : ℕ) : IsInK (1 + gen ^ k) :=
  isInK_add ((isInK_iff _).mpr ⟨1, ofK_one.symm⟩) ((isInK_iff _).mpr ⟨_, gen_pow_eq_ofK k⟩)

theorem pos_of_one_add_ne {m : ℕ} (h : 1 + gen ^ m ≠ 0) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact absurd (by rw [pow_zero]; exact e_add_self 1) h
  · exact hm

/-! ## Stores and section facts -/

/-- A load through one of `ps`. -/
def viaB (ps : List V) : Atom → Bool
  | .load _ p _ => ps.contains p
  | _ => false

theorem layerSt_notVia {first : ℕ} (hf : first < 2) :
    (layerSt first).all (fun a ↦ !viaB [.n (valf% «keccak_layer» "cursor@1"),
      .n (valf% «keccak_layer» "claim"), .n (layOff first + 676)] a) = true := by
  interval_cases first <;> decide +kernel

theorem notVia {first : ℕ} (hf : first < 2) {p : V}
    (hp : p ∈ [.n (valf% «keccak_layer» "cursor@1"), .n (valf% «keccak_layer» "claim"),
      .n (layOff first + 676)]) (d : V) (off : ℕ) : Atom.load d p off ∉ layerSt first := by
  intro h
  have := List.all_eq_true.mp (layerSt_notVia hf) _ h
  simp only [viaB, Bool.not_eq_true', List.contains_eq_any_beq, List.any_eq_false,
    beq_iff_eq] at this
  exact this p hp rfl

/-- `layerT first` by sections. -/
theorem layerT_split (first : ℕ) : layerT first =
    (secA1 first ++ secA2 first) ++ (rmfeBlockT (layOff first) ++ (hornerS first ++
      (packSetupT (layOff first) first ++ (lastT (layOff first) ++ (locS first ++
        (weightT first (layOff first) ++ tailT (layOff first) (weightEnd first (layOff first))
          (weightVal first (layOff first)) (zeroV first))))))) := by
  simp only [layerT, secA1, secA2, hornerS, locS, localS, eqfS, List.append_assoc]

section
variable {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-- The squeeze of `s`: its outputs are the oracle's. -/
theorem sq_orc {first : ℕ} (hf : first < 2) (hg : ∀ s ∈ sqT first, GoodS rd S w σ s) :
    σ (.n (layOff first + 416)) = w (layOff first + 416) ∧
      σ (.n (layOff first + 417)) = w (layOff first + 417) ∧
      σ (.n (layOff first + 418)) = w (layOff first + 418) := by
  interval_cases first
  · have gk := hg (.atom (.keccak (sqIns 0) (.n 394) [.n 416, .n 417, .n 418] 0 fsFlags))
      (by simp [sqT, permA])
    exact ⟨gk.2.2 _ (by simp [layOff]), gk.2.2 _ (by simp [layOff]), gk.2.2 _ (by simp [layOff])⟩
  · have gk := hg (.atom (.keccak (permIns 1 [.n 419, .n 420] 157) (.n 417)
      [.n 421, .n 422, .n 423] 0 fsFlags)) (by simp [sqT, permA])
    exact ⟨gk.2.2 _ (by simp [layOff]), gk.2.2 _ (by simp [layOff]), gk.2.2 _ (by simp [layOff])⟩

/-- A position round's challenge is the oracle's. -/
theorem localRounds_orc {cur loc vIn tok : V} {z a0 n : ℕ}
    (hg : ∀ s ∈ localRoundsT cur loc vIn tok z a0 n, GoodS rd S w σ s) {i : ℕ} (hi : i < n) :
    σ (.n (a0 + 20 * i + 9)) = w (a0 + 20 * i + 9) := by
  have g := hg _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩, by
    unfold localRoundT
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))⟩)
  simp only [permA, GoodS, Good] at g
  exact g.2.2 _ List.mem_cons_self

theorem flatTriples_getD : ∀ (ms : List (E × E × E)) (k : ℕ),
    (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2]).getD (3 * k) 0 = (ms.getD k (0, 0, 0)).1 ∧
      (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2]).getD (3 * k + 1) 0 = (ms.getD k (0, 0, 0)).2.1 ∧
      (ms.flatMap fun m ↦ [m.1, m.2.1, m.2.2]).getD (3 * k + 2) 0 = (ms.getD k (0, 0, 0)).2.2
  | [], _ => by simp
  | m :: ms, 0 => by simp
  | m :: ms, k + 1 => by
    have := flatTriples_getD ms k
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ,
      show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring]
    exact this

theorem outW_mu {D : LayerData} {first : ℕ} {pt lan lc fl : E} {i : ℕ} :
    (D.outW first pt lan lc fl).getD (6 + i) 0 = (keccakInstanceWeights (D.sv first)).getD i 0 := by
  simp only [LayerData.outW, LayerData.next, layerClaim, LayerData.sv]
  rw [List.getD_append_right _ _ _ _ (by simp)]
  simp

end

/-! ## A layer -/

/-- **A layer's body holds on its honest valuation**: on a free reader, for a layer's honest data
and a memory holding its words, `layerσ` of an oracle giving the words the body reads (the grind's
word `g` passing its grind) takes the arguments as its parameters and makes `layerT first` hold,
returning the token and the cursor past the words it reads; the words it absorbs are the data's. -/
theorem layer_holdsW {rd : Reader} (hf : rd.free = true) {first : ℕ} (hfirst : first < 2)
    (D : LayerData) {iota : E} (hD : D.Ok first iota) (tr : ℕ → E)
    {p0 p1 cur claim out tabs pt rec lc lan fl : E} {cw : List E}
    (hcr : ClaimRec rd (first = 1) claim D.c D.y) (hcw : ReadsAt rd claim cw)
    (hcwl : 22 ≤ cw.length) (hxs : ReadsAt rd cur D.xs) (hpt : ReadsAt rd pt (D.chs first))
    (hrec : ReadsAt rd rec (D.recWords first cur tr)) (hlc : ReadsAt rd lc (D.locPt first))
    (hlan : ReadsAt rd lan (D.lanes first)) (hfl : ReadsAt rd fl (D.flips first))
    (hout : ReadsAt rd out (D.outW first pt lan lc fl))
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (htabs : WinTabs rd tabs) (fs0 stream t' : E) (w : ℕ → E) {g : E}
    (hw : LayerOrcOk D first w g (tr 0) pt rec lc t' lan fl) (hgl : (g.limb 0).lane.toNat % 2 ^ 3 = 0) :
    (List.range 12).map (layerσ rd w
        [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, tabs, stream]
        first ∘ V.n) =
      [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, tabs, stream] ∧
    Stmt.HoldsList (coreProgram.Rel rd) rd (layerσ rd w
        [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, tabs, stream]
        first) (layerT first) False (fun r ↦ r = [t', cur * gen ^ D.xs.length]) ∧
    LayerVals D first (layerσ rd w
        [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, tabs, stream]
        first) := by
  obtain ⟨hy1, hy32, hpl, hpm, hlm, hproj, hfin⟩ := hD
  obtain ⟨ho5, hoW, hWt⟩ := layer_nums hfirst
  have ho := layOff_ok' hfirst
  set args : List E := [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out,
    iota, tabs, stream] with hargs
  have hl : args.length = 12 := rfl
  set σ := layerσ rd w args first with hσdef
  have hG := layer_good (rd := rd) (w := w) hfirst hl
  have hpar := fun i (hi : i < 12) ↦ layer_param (rd := rd) (w := w) hfirst hl hi
  have hσ : ∀ v, σ v = σ (.n v.idx) := fun v ↦ layerσ_idx v
  rw [← hσdef] at hG hpar
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem (by simp [hl])
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rw [hpar i (by simpa using h1), List.getD_eq_getElem _ _ h2]
  rw [layerT_split] at *
  obtain ⟨gA, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gR, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gH, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gP, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gL, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gLoc, hG⟩ := List.forall_mem_append.mp hG
  obtain ⟨gW, gT⟩ := List.forall_mem_append.mp hG
  -- the arguments
  have a3 : σ (.n (valf% «keccak_layer» "cursor@1")) = cur := hpar 3 (by norm_num)
  have a5 : σ (.n (valf% «keccak_layer» "step_g")) = gen ^ (D.y / 8) := hpar 5 (by norm_num)
  have a6 : σ (.n (valf% «keccak_layer» "rem_g")) = gen ^ (D.y % 8) := hpar 6 (by norm_num)
  have a7 : σ (.n (valf% «keccak_layer» "claim")) = claim := hpar 7 (by norm_num)
  have a8 : σ (.n (valf% «keccak_layer» "out")) = out := hpar 8 (by norm_num)
  have a9 : σ (.n (valf% «keccak_layer» "iota")) = iota := hpar 9 (by norm_num)
  have a10 : σ (.n (valf% «keccak_layer» "tabs")) = tabs := hpar 10 (by norm_num)
  -- the oracle
  obtain ⟨w416, w417, w418, wwin, w657, w658, w680, wloc, w5, w7, w12, wfl⟩ := hw
  rw [← gcW_three] at wwin
  -- the claim, the stream, the stores
  obtain ⟨hmuL, hptL, hval, hkap, hmus, ⟨pp, hpp, hppR⟩, lp, lanes, hlp, hlanesR, hwts⟩ := id hcr
  obtain ⟨hxP, hxN, hxPk, hxL⟩ := LayerData.xs_split hpl hpm hxs
  have hS3 := notVia hfirst (p := .n (valf% «keccak_layer» "cursor@1")) (by simp)
  have hS7 := notVia hfirst (p := .n (valf% «keccak_layer» "claim")) (by simp)
  have hS676 := notVia hfirst (p := .n (layOff first + 676)) (by simp)
  -- the head, the product, the check, the grind and `s`
  have gA2 : ∀ s ∈ secA2 first, GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ gA s (List.mem_append_right _ hs)
  rw [secA2] at gA2
  obtain ⟨e416, e417, e418⟩ := sq_orc hfirst (List.forall_mem_append.mp gA2).2
  rw [w416] at e416
  rw [w417] at e417
  rw [w418] at e418
  obtain ⟨hnonceE, hprodE, HA⟩ := layerA_free (C := coreProgram.Rel rd) hf hfirst hσ gA hS3 hS7
    (c := D.c) hmuL (by rw [a7]; exact hval) (by rw [a7]; exact hkap)
    (fun i hi ↦ by rw [a7]; exact hmus i hi) hpl (by rw [a3]; exact hxP) (by rw [a9]; exact hproj)
    (by rw [a3]; exact hxN) hrc (by rw [a10]; exact htabs) (layerSt_noGrind hfirst)
    (by rw [e417]; exact hgl) (fun j hj ↦ by rw [e417]; exact wwin j hj)
  -- the instance weights
  have HR : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (rmfeBlockT (layOff first)) next kret :=
    rmfe_complete (C := coreProgram.Rel rd) ho hσ gR (fun i hi ↦ by
      rw [a8, e416, ← outW_mu (pt := pt) (lan := lan) (lc := lc) (fl := fl)]
      exact LayerData.readsAt_getD hout (by
        simp [LayerData.outW, LayerData.next, layerClaim, keccakInstanceWeights_length]; omega))
    (by
      rw [a8, e416]
      have := LayerData.readsAt_getD hout (k := 1) (by simp [LayerData.outW])
      simpa [LayerData.outW, LayerData.next, layerClaim, LayerData.sv] using this)
  obtain ⟨-, e563⟩ := rmfe_vals ho hσ gR
  rw [e416] at e563
  -- the product at `s`
  have HH : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (hornerS first) next kret :=
    horner_complete (C := coreProgram.Rel rd) hfirst hσ gH
  have e655 : σ (.n (layOff first + 655)) = D.v0 first := by
    obtain ⟨hl47, -⟩ := prodTab_facts first hfirst
    have := (hornerT_holds (cs := D.product) hpl (fun k hk ↦ by
      rw [← hprodE]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem (show k < (prodTab first).length by omega), Option.map_some,
        Option.getD_some]) (HH (next := True) (kret := fun _ ↦ True) trivial)).1
    rwa [e416, show layOff first + 564 + 91 = layOff first + 655 by omega] at this
  -- the pack rounds
  have g657 : σ (.n (layOff first + 657)) = pt := by
    rw [← w657]
    exact gP (.atom (.hint (.allocDyn (.n (layOff first + 657)) (.n (valf% «keccak_layer» "y_g")))))
      (List.mem_cons_of_mem _ List.mem_cons_self)
  have g658 : σ (.n (layOff first + 658)) = rec := by
    rw [← w658]
    exact gP (.atom (.hint (.alloc (.n (layOff first + 658)) 33)))
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hrec0 : RoundRec rd (σ (.n (layOff first + 658))) 0 (σ (.n (layOff first + 418)))
      (σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ 48) (σ (.n (layOff first + 655))) := by
    have r0 := LayerData.recWords_rec hrec (j := 0) (by norm_num)
    rw [show D.recK 0 = 0 by simp [LayerData.recK], pow_zero, mul_one] at r0
    rw [g658, e418, a3, e655]
    exact r0
  obtain ⟨-, e664, HP⟩ := packSetup_free (C := coreProgram.Rel rd) ho gP (hS7 _ _) (pp := pp)
    (by rw [a7]; exact hpp) hrec0 (by rw [a5]; exact isInK_one_add_gen_pow _)
    (fun hne ↦ by
      rw [a5] at hne ⊢
      rw [g658, g657, a10]
      exact pack8Loop_rel hf hfirst (pos_of_one_add_ne hne)
        fun j hj ↦ LayerData.pack8_free hpm hy32 hrec hppR hxPk hpt hj)
    (by rw [a6]; exact isInK_one_add_gen_pow _)
    (fun hne ↦ by
      rw [a6] at hne ⊢
      rw [g658, g657, a10, a5]
      exact packRemLoop_rel hf hfirst (pos_of_one_add_ne hne)
        fun i hi ↦ LayerData.packRem_free hpm hy32 hrec hppR hxPk hpt hi)
  -- the last record
  have hkL : D.recK (D.y / 8 + D.y % 8) = D.y := by unfold LayerData.recK; split <;> omega
  have rL := LayerData.recWords_rec hrec (j := D.y / 8 + D.y % 8) (by omega)
  rw [hkL] at rL
  obtain ⟨-, e677, e678, e679, HL⟩ := last_free ho hσ gL (C := coreProgram.Rel rd) hS676 (by
    rw [e664, g658, a5, a6, mul_assoc, ← pow_add]
    exact rL)
  rw [← LayerData.pack_val hpm] at e679
  -- the position rounds, `t` and the lane weights
  have hlocL : (D.locPt first).length = 11 := by
    rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, hlm]
  have g680 : σ (.n (layOff first + 680)) = lc := by
    rw [← w680]
    exact gL (.atom (.hint (.alloc (.n (layOff first + 680)) 11)))
      (List.mem_append_right _ List.mem_cons_self)
  have hloc' : ReadsAt rd (σ (.n (layOff first + 680))) (D.locPt first) := by rw [g680]; exact hlc
  have hxs' : ReadsAt rd (σ (.n (layOff first + 678)))
      (D.localMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2]) ++ [D.t.1, D.t.2.1, D.t.2.2]) := by
    rw [e678]; exact hxL
  have hfl3 : (D.localMsgs.flatMap (fun m ↦ [m.1, m.2.1, m.2.2])).length = 33 := by
    rw [flatMap_triples_length, hlm]
  have gLR : ∀ s ∈ localS first, GoodS rd (layerSt first) w σ s :=
    fun s hs ↦ gLoc s (List.mem_append_left _ hs)
  have ech : ∀ i < 11, σ (.n (layOff first + 690 + 20 * i)) = (D.locPt first).getD i 0 := by
    intro i hi
    have := localRounds_orc gLR hi
    rw [show layOff first + 681 + 20 * i + 9 = layOff first + 690 + 20 * i by omega] at this
    rw [this, wloc i hi]
  have HLoc : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (locS first) next kret :=
    locS_free (C := coreProgram.Rel rd) hf hfirst hσ gLoc
    (by simp [hfl3]) hxs' hlocL hloc' ech
  have hLv := HLoc (next := True) (kret := fun _ ↦ True) trivial
  rw [locS, holdsList_append, holdsList_append] at hLv
  unfold localS at hLv
  obtain ⟨hok, hLv⟩ := localRounds_ok 11 hLv
  have hvR := localRounds_val 11 (by norm_num) hok
  have hmsgs : ((List.range 11).map fun i ↦ (σ (.n (layOff first + 681 + 20 * i)),
      σ (.n (layOff first + 681 + 20 * i + 3)), σ (.n (layOff first + 681 + 20 * i + 6)))) =
      D.localMsgs := by
    apply List.ext_getElem (by simp [hlm])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    have ok := hok i h1
    obtain ⟨m0, m1, m2⟩ := flatTriples_getD D.localMsgs i
    rw [List.getD_eq_getElem _ _ h2] at m0 m1 m2
    have l0 := LayerData.readsAt_getD hxs' (k := 3 * i) (by simp [hfl3]; omega)
    have l1 := LayerData.readsAt_getD hxs' (k := 3 * i + 1) (by simp [hfl3]; omega)
    have l2 := LayerData.readsAt_getD hxs' (k := 3 * i + 2) (by simp [hfl3]; omega)
    rw [List.getD_append _ _ _ _ (by omega), m0] at l0
    rw [List.getD_append _ _ _ _ (by omega), m1] at l1
    rw [List.getD_append _ _ _ _ (by omega), m2] at l2
    rw [loadHolds_unique ok.ld0 l0, loadHolds_unique ok.ld2 l1, loadHolds_unique ok.ld3 l2]
  have hchs : ((List.range 11).map fun i ↦ σ (.n (layOff first + 681 + 20 * i + 9))) =
      D.locPt first := by
    apply List.ext_getElem (by simp [hlocL])
    intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp only [List.getElem_map, List.getElem_range]
    rw [show layOff first + 681 + 20 * i + 9 = layOff first + 690 + 20 * i by omega, ech i h1,
      List.getD_eq_getElem _ _ h2]
  have e900 : σ (.n (layOff first + 900)) = (D.loc first).1.2 := by
    rw [show layOff first + 900 = layOff first + 681 + 20 * (11 - 1) + 19 by omega, hvR, hmsgs,
      hchs, e679]
    exact (localRunF_eq_locVal D.localMsgs (D.pack first).1.1 (D.pack first).2).symm
  rw [tReadsT, holdsList_append, holdsList_append] at hLv
  obtain ⟨⟨lt0, -⟩, hLv⟩ := fsNext_load hLv
  obtain ⟨⟨lt1, -⟩, hLv⟩ := fsNext_load hLv
  obtain ⟨⟨lt2, -⟩, hLv⟩ := fsNext_load hLv
  have tt : ∀ k < 3, LoadHolds rd (σ (.n (layOff first + 678))) (33 + k)
      ([D.t.1, D.t.2.1, D.t.2.2].getD k 0) := fun k hk ↦ by
    have := LayerData.readsAt_getD hxs' (k := 33 + k) (by simp [hfl3]; omega)
    rwa [List.getD_append_right _ _ _ _ (by omega), hfl3, Nat.add_sub_cancel_left] at this
  have et0 : σ (.n (layOff first + 901)) = D.t.1 := loadHolds_unique lt0 (tt 0 (by norm_num))
  have et1 : σ (.n (layOff first + 904)) = D.t.2.1 := loadHolds_unique lt1 (tt 1 (by norm_num))
  have et2 : σ (.n (layOff first + 907)) = D.t.2.2 := loadHolds_unique lt2 (tt 2 (by norm_num))
  unfold eqfS at hLv
  obtain ⟨⟨rs, hrsL, hrs, hent⟩, -⟩ := eqfT_holds (by omega) (by omega) (by decide) (by decide) hLv
  have hrs6 : rs = (D.locPt first).drop 6 := by
    apply List.ext_getElem (by simp [hrsL, hlocL])
    intro k h1 h2
    rw [List.getElem_drop]
    exact loadHolds_unique (hrs k h1) (hloc' (6 + k) (by omega))
  have hlw : ∀ i < 25, σ (.n (laneW (layOff first) i)) = eqAt ((D.locPt first).drop 6) i := by
    intro i hi
    rw [← hrs6]
    exact hent i hi
  -- the weight
  have g979 : σ (.n (layOff first + 979)) = lp := by
    have g : GoodS rd (layerSt first) w σ
        (.atom (.load (.n (layOff first + 979)) (.n (valf% «keccak_layer» "claim")) 3)) :=
      gW _ (by unfold weightT; split <;> simp)
    exact load_val (w := w) g (hS7 _ _) (by rw [a7]; exact hlp)
  have HW : ∀ {next : Prop} {kret : List E → Prop}, next →
      Stmt.HoldsList (coreProgram.Rel rd) rd σ (weightT first (layOff first)) next kret :=
    weight_free (C := coreProgram.Rel rd) hf hfirst hσ gW (fun q hq ↦ by
    simp only [weightPs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with ((rfl | rfl | rfl) | hq)
    · exact ⟨cw, by rw [a7]; exact hcw, hcwl⟩
    · refine ⟨lanes, by rw [g979]; exact hlanesR, ?_⟩
      by_cases h1 : first = 1
      · simp only [h1, decide_true, ↓reduceIte] at hwts ⊢
        rw [hwts.1]
      · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hwts ⊢
        rw [hwts.1]
    · exact ⟨_, hloc', by omega⟩
    · by_cases h1 : first = 1
      · simp [h1] at hq
      · simp only [h1, ↓reduceIte, List.mem_singleton] at hq
        subst hq
        simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte] at hwts
        obtain ⟨-, lc', -, loc', h4, hl', hr', -⟩ := hwts
        have g : GoodS rd (layerSt first) w σ
            (.atom (.load (.n (layOff first + 980)) (.n (valf% «keccak_layer» "claim")) 4)) :=
          gW _ (by unfold weightT; simp [h1])
        refine ⟨loc', ?_, by simp [hl', keccakLocalBits]⟩
        rw [load_val (w := w) g (hS7 _ _) (by rw [a7]; exact h4)]
        exact hr')
  have hWk : WeightOk first (layOff first) := by
    interval_cases first
    · exact weightOk_zero _
    · exact weightOk_one _
  obtain ⟨hwv, -⟩ := hWk (coreProgram.Rel rd) rd σ D.c D.y (D.locPt first) True (fun _ ↦ True)
    (by rw [a7]; exact hcr) hlocL hloc' hlw (HW trivial)
  -- the tail
  obtain ⟨t5, t7, t12, tfl⟩ := tail_orc gT
  rw [w5] at t5
  rw [w7] at t7
  rw [w12] at t12
  rw [wfl] at tfl
  have HT := tail_free (C := coreProgram.Rel rd) hf (tail_kernel hfirst) hσ gT hlocL hloc' hlw
    (by rw [hwv, e563, et0, et1, et2, e900]; exact hfin)
    (by
      rw [a8, et0, et1, et2, t5]
      have := LayerData.readsAt_getD hout (k := 0) (by simp [LayerData.outW])
      simpa [LayerData.outW, LayerData.next, layerClaim, LayerData.beta] using this)
    (by rw [a8, g657]; simpa [LayerData.outW] using LayerData.readsAt_getD hout (k := 2) (by simp [LayerData.outW]))
    (by rw [a8, g680]; simpa [LayerData.outW] using LayerData.readsAt_getD hout (k := 4) (by simp [LayerData.outW]))
    (by rw [a8, t12]; simpa [LayerData.outW] using LayerData.readsAt_getD hout (k := 3) (by simp [LayerData.outW]))
    (by rw [t12, t5]; exact hlan)
    (by rw [a8, tfl]; simpa [LayerData.outW] using LayerData.readsAt_getD hout (k := 5) (by simp [LayerData.outW]))
    (by rw [tfl, t5]; exact hfl)
    (next := False) (kret := fun rs ↦ rs = [t', cur * gen ^ D.xs.length]) (by
      rw [t7, e678, LayerData.xs_length hpl hpm hlm, mul_assoc, ← pow_add])
  refine ⟨?_, hprodE, hnonceE, hmsgs, by rw [et0, et1, et2]⟩
  rw [holdsList_append (secA1 first ++ secA2 first), holdsList_append (rmfeBlockT _),
    holdsList_append (hornerS first), holdsList_append (packSetupT _ _), holdsList_append (lastT _),
    holdsList_append (locS first), holdsList_append (weightT _ _)]
  exact HA (HR (HH (HP (HL (HLoc (HW HT))))))

/-- **A layer's body holds on its honest valuation**: `layer_holdsW` at the oracle `D.orc`. -/
theorem layer_holds {rd : Reader} (hf : rd.free = true) {first : ℕ} (hfirst : first < 2)
    (D : LayerData) {iota : E} (hD : D.Ok first iota) (tr : ℕ → E)
    {p0 p1 cur claim out tabs pt rec lc lan fl : E} {cw : List E}
    (hcr : ClaimRec rd (first = 1) claim D.c D.y) (hcw : ReadsAt rd claim cw)
    (hcwl : 22 ≤ cw.length) (hxs : ReadsAt rd cur D.xs) (hpt : ReadsAt rd pt (D.chs first))
    (hrec : ReadsAt rd rec (D.recWords first cur tr)) (hlc : ReadsAt rd lc (D.locPt first))
    (hlan : ReadsAt rd lan (D.lanes first)) (hfl : ReadsAt rd fl (D.flips first))
    (hout : ReadsAt rd out (D.outW first pt lan lc fl))
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (htabs : WinTabs rd tabs) (fs0 stream t' : E) :
    (List.range 12).map (layerσ rd (D.orc first tr t' pt rec lc lan fl)
        [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, tabs, stream]
        first ∘ V.n) =
      [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, tabs, stream] ∧
    Stmt.HoldsList (coreProgram.Rel rd) rd (layerσ rd (D.orc first tr t' pt rec lc lan fl)
        [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, tabs, stream]
        first) (layerT first) False (fun r ↦ r = [t', cur * gen ^ D.xs.length]) :=
  let h := layer_holdsW hf hfirst D hD tr hcr hcw hcwl hxs hpt hrec hlc hlan hfl hout hrc htabs fs0 stream t' _
    (LayerData.orc_ok hfirst tr t' pt rec lc lan fl) rfl (p0 := p0) (p1 := p1)
  ⟨h.1, h.2.1⟩


/-- **A layer, completely**: on a free reader, for a layer's honest data and a memory holding its
words, `keccak_layer__L{first}` relates its arguments to every returned token and the cursor past
the words it reads. -/
theorem layer_complete {rd : Reader} (hf : rd.free = true) {first : ℕ} (hfirst : first < 2)
    (D : LayerData) {iota : E} (hD : D.Ok first iota) (tr : ℕ → E)
    {p0 p1 cur claim out tabs pt rec lc lan fl : E} {cw : List E}
    (hcr : ClaimRec rd (first = 1) claim D.c D.y) (hcw : ReadsAt rd claim cw)
    (hcwl : 22 ≤ cw.length) (hxs : ReadsAt rd cur D.xs) (hpt : ReadsAt rd pt (D.chs first))
    (hrec : ReadsAt rd rec (D.recWords first cur tr)) (hlc : ReadsAt rd lc (D.locPt first))
    (hlan : ReadsAt rd lan (D.lanes first)) (hfl : ReadsAt rd fl (D.flips first))
    (hout : ReadsAt rd out (D.outW first pt lan lc fl))
    (hrc : ∀ v ≤ 11, ∀ e < 2 ^ v, ∃ y t1 t2 : E, LoadHolds rd (gen ^ e) 0 t1 ∧
      wBound v = gen ^ e * y ∧ LoadHolds rd y 0 t2)
    (htabs : WinTabs rd tabs) (fs0 stream t' : E) :
    coreProgram.Rel rd (layerName first)
      [fs0, p0, p1, cur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), claim, out, iota, tabs,
        stream] [t', cur * gen ^ D.xs.length] := by
  obtain ⟨fn, hfind, hbody, hparams⟩ : ∃ fn, coreProgram.find? (layerName first) = some fn ∧
      fn.body = layerT first ∧ fn.params = (List.range 12).map V.n := by
    interval_cases first
    · exact ⟨_, find_layer265, layer_body265, rfl⟩
    · exact ⟨_, find_layer264, layer_body264, rfl⟩
  obtain ⟨hp, hb⟩ := layer_holds hf hfirst D hD tr hcr hcw hcwl hxs hpt hrec hlc hlan hfl hout hrc htabs
    fs0 stream t' (p0 := p0) (p1 := p1)
  rw [rel_iff_sem hfind]
  exact ⟨_, by rw [hparams, List.map_map]; exact hp, by rw [hbody]; exact hb⟩

end
end LeanVM.Guest.B1.VerifySub

/-
  LeanVM.Guest.B1.KeccakGkr.LayerPlacedK

  `keccak_layer` placed, its permutations writing the Spec's words.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerPlaced
public import LeanVM.Guest.B1.KeccakGkr.LayerChainK
public import LeanVM.Guest.B1.KeccakGkr.VkKD
public import LeanVM.Guest.B1.KeccakGkr.FlatGBEK
public import LeanVM.Guest.B1.KeccakGkr.LayerLoopsK
import LeanVM.Guest.B1.Common.Find
import Mathlib.Tactic.IntervalCases

/-!
# `keccak_layer`, its permutations writing the Spec's words

A layer's node has two chains (`layer0Chains`, `layer1Chains`): the product's permutations, from the state `D.S`
its token parameter names (the waiting word with `first = 1`, the product, the nonce: `LayerData.ps0`), and the
position rounds' and `β`'s, from the state `D.S1` the pack loops leave (`LayerData.ps1`).

* `layerOrcK`: the honest oracle `layerOrc` with every permutation's challenge cell and second cell the Spec's
  (`LayerData.outs0`, `LayerData.outs1`), the grind's word the nonce's permutation's second cell and its windows
  that word's; `layerOrcK_ok`: it gives the words the body reads (`LayerOrcOk`).
* `layer_kd`: on the honest valuation the chains write their sponges' words (`KD`).
* `layer_completeAtFBK`: `layer_completeAtFBE` by trees `exKT`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.B1.Fwd LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## A body's atoms -/

/-- The atom `a` is a statement of `ss`. -/
def atomIn (ss : List Stmt) (a : Atom) : Bool :=
  ss.any fun s => match s with
    | .atom b => atomEqb b a
    | _ => false

theorem atomIn_sound {ss : List Stmt} {a : Atom} (h : atomIn ss a = true) : Stmt.atom a ∈ ss := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
  cases s with
  | atom b => rw [← atomEqb_sound he]; exact hs
  | _ => simp at he

/-- The value a copy into `v` reads. -/
def copyOf (v : V) : Stmt → Option V
  | .atom (.copy d x) => if d == v then some x else none
  | _ => none

/-- The value `v` copies, `v` itself if no statement of `ss` copies into it. -/
def copySrc (ss : List Stmt) (v : V) : V := (ss.findSome? (copyOf v)).getD v

variable {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem copySrc_eq {ss : List Stmt} (hG : ∀ s ∈ ss, GoodS rd S w σ s) (v : V) : σ (copySrc ss v) = σ v := by
  unfold copySrc
  cases h : ss.findSome? (copyOf v) with
  | none => rfl
  | some x =>
    obtain ⟨s, hs, hx⟩ := List.exists_of_findSome?_eq_some h
    have hg := hG s hs
    cases s with
    | atom a =>
      cases a with
      | copy d x' =>
        simp only [copyOf, beq_iff_eq] at hx
        split at hx
        · rename_i hd
          obtain rfl := Option.some.inj hx
          subst hd
          exact hg.symm
        · exact absurd hx (by simp)
      | _ => simp [copyOf] at hx
    | _ => simp [copyOf] at hx

/-- A permutation's atom writes the oracle's challenge cell and second cell. -/
theorem good_perm {p : PermSpec} (h : GoodS rd S w σ (.atom p.atom)) : σ p.c = w p.c.idx ∧ σ p.d = w p.d.idx := by
  simp only [GoodS, Good, PermSpec.atom] at h
  exact ⟨h.2.2 _ (by simp), h.2.2 _ (by simp)⟩

/-! ## The layer's chains -/

/-- The layer's chains. -/
noncomputable def layerChains (first : ℕ) : List (List PermSpec) := if first = 1 then layer1Chains else layer0Chains

/-- The product's chain. -/
noncomputable def chain0 (first : ℕ) : List PermSpec := (layerChains first).getD 0 []

/-- The position rounds' and `β`'s chain. -/
noncomputable def chain1 (first : ℕ) : List PermSpec := (layerChains first).getD 1 []

/-- Both chains' permutations. -/
noncomputable def allP (first : ℕ) : List PermSpec := chain0 first ++ chain1 first

/-- The values the product's permutations absorb, with their tags. -/
def srcs0 (first : ℕ) : List (V × ℕ) :=
  (if first = 1 then [(.n 1, dsObserve)] else []) ++ (prodTab first).map (fun p ↦ (.n p.a, dsObserve)) ++
    [(.n (nonceV first), dsPowNonce)]

/-- The values the position rounds' and `β`'s permutations absorb, with their tags. -/
def srcs1 (first : ℕ) : List (List (V × ℕ)) :=
  (List.range 11).map (fun i ↦ [(.n (layOff first + 681 + 20 * i), dsObserve),
    (.n (layOff first + 681 + 20 * i + 3), dsObserve), (.n (layOff first + 681 + 20 * i + 6), dsObserve)]) ++
  [[(.n (layOff first + 901), dsObserve), (.n (layOff first + 904), dsObserve),
    (.n (layOff first + 907), dsObserve)]]

/-- The positions the oracle words: the chains' challenge cells, their second cells, the grind's windows. -/
noncomputable def keysAll (first : ℕ) : List ℕ :=
  (allP first).map (·.c.idx) ++ (allP first).map (·.d.idx) ++ (List.range 6).map (layOff first + 419 + ·)

theorem kChains_layer {first : ℕ} (hf : first < 2) :
    kChains (layerName first) = [chain0 first, chain1 first] ∧
      kExt (layerName first) = if first = 1 then [.const (.n 2) (word 0 dsObserve)] else [] := by
  interval_cases first <;> decide +kernel

/-- The sections of the body the product's chain lives in: the head, the product, the check and the grind. -/
def secLA (first : ℕ) : List Stmt := secA1 first ++ secA2 first

/-- The sections of the body the position rounds' and `β`'s chain lives in: the rounds, `t`, the tail. -/
def secLB (first : ℕ) : List Stmt :=
  locS first ++ tailT (layOff first) (weightEnd first (layOff first)) (weightVal first (layOff first)) (zeroV first)

theorem secLA_sub (first : ℕ) {s : Stmt} (h : s ∈ secLA first) : s ∈ layerT first := by
  rw [layerT_split]; exact List.mem_append_left _ h

theorem secLB_sub (first : ℕ) {s : Stmt} (h : s ∈ secLB first) : s ∈ layerT first := by
  rw [layerT_split]
  simp only [secLB, List.mem_append] at h ⊢
  rcases h with h | h <;> simp [h]

/-- **The chains against the body**, checked by the kernel: their atoms are statements of the body, the values
they absorb copies of `srcs0`, `srcs1`, the oracle's positions distinct, where the body's read words sit. -/
theorem layerChains_facts {first : ℕ} (hf : first < 2) :
    (chain0 first).all (fun p ↦ atomIn (secLA first) p.atom) = true ∧
    (chain1 first).all (fun p ↦ atomIn (secLB first) p.atom) = true ∧
    (chain0 first).map (fun p ↦ p.cells.map fun q ↦ (copySrc (secLA first) q.1, q.2.2)) =
      msgChunks (srcs0 first) ∧
    (chain1 first).map (fun p ↦ p.cells.map fun q ↦ (copySrc (secLB first) q.1, q.2.2)) = srcs1 first ∧
    (keysAll first).Nodup ∧ (chain0 first).length = 12 + first ∧ (chain1 first).length = 12 ∧
    (keysAll first)[11 + first]? = some (layOff first + 416) ∧
    (keysAll first)[35 + 2 * first]? = some (layOff first + 417) ∧
    (∀ i < 11, (keysAll first)[12 + first + i]? = some (layOff first + 690 + 20 * i)) ∧
    (keysAll first)[23 + first]? = some (weightEnd first (layOff first) + 5) ∧
    (∀ j < 6, (keysAll first)[48 + 2 * first + j]? = some (layOff first + 419 + j)) ∧
    [layOff first + 418, layOff first + 657, layOff first + 658, layOff first + 680,
      weightEnd first (layOff first) + 7, weightEnd first (layOff first) + 12,
      topV (weightEnd first (layOff first)) + 3].all (fun i ↦ !(keysAll first).contains i) = true := by
  interval_cases first <;> decide +kernel

/-! ## The oracle -/

/-- The Spec's states of both chains. -/
noncomputable def outsAll (D : LayerData) (first : ℕ) : List KeccakState := D.outs0 first ++ D.outs1 first

/-- The words at `keysAll`: the chains' challenges, their second cells, the grind's windows of the nonce's
permutation's second cell. -/
noncomputable def valsAll (D : LayerData) (first : ℕ) : List E :=
  (outsAll D first).map challengeOf ++ (outsAll D first).map powCell ++
    (List.range 6).map (gcWin 3 (powCell (D.nonceSt first)))

/-- **The layer's honest oracle writing the Spec's words**, its buffers from `b`. -/
noncomputable def layerOrcK (D : LayerData) (first : ℕ) (t' : E) (b : ℕ) : ℕ → E :=
  overlay ((keysAll first).zip (valsAll D first)) (layerOrc D first t' b)

theorem msgChunks_length_ps0 {D : LayerData} {first : ℕ} (hf : first < 2) (hpl : D.product.length = 47) :
    (msgChunks (D.ps0 first)).length = 12 + first := by
  have h := congrArg List.length (msgChunks_map (fun _ ↦ ()) (D.ps0 first))
  rw [List.length_map] at h
  rw [← h, List.map_const', LayerData.ps0]
  simp only [List.length_append, List.length_map, hpl, List.length_singleton]
  interval_cases first <;> rfl

theorem outs_lengths {D : LayerData} {first : ℕ} (hf : first < 2) (hpl : D.product.length = 47)
    (hlm : D.localMsgs.length = 11) : (D.outs0 first).length = 12 + first ∧ (D.outs1 first).length = 12 := by
  refine ⟨by rw [LayerData.outs0, chainOuts_length, msgChunks_length_ps0 hf hpl], ?_⟩
  rw [LayerData.outs1, chainOuts_length, LayerData.ps1]
  simp [hlm]

theorem getElem?_last {α : Type} {l : List α} {n : ℕ} (h : l.length = n + 1) (d : α) : l[n]? = some (l.getLastD d) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, h, Nat.add_sub_cancel]
  rw [List.getElem?_eq_getElem (by omega)]
  rfl

theorem overlay_key {ks : List ℕ} {vs : List E} (hn : ks.Nodup) (hl : ks.length = vs.length) (w : ℕ → E) {k i : ℕ}
    (hk : ks[k]? = some i) {x : E} (hx : vs[k]? = some x) : overlay (ks.zip vs) w i = x := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  rw [overlay, lkp_zip hn hl k hlt, hx]
  rfl

theorem overlay_nokey {ks : List ℕ} {vs : List E} (w : ℕ → E) {i : ℕ} (h : i ∉ ks) :
    overlay (ks.zip vs) w i = w i := by
  rw [overlay, lkp_none]
  · rfl
  intro hm
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.mp hm
  exact h (List.of_mem_zip hab).1

/-! ## The oracle's words -/

theorem keysAll_length (first : ℕ) : (keysAll first).length = 2 * (allP first).length + 6 := by
  simp [keysAll]; omega

theorem valsAll_length (D : LayerData) (first : ℕ) : (valsAll D first).length = 2 * (outsAll D first).length + 6 := by
  simp [valsAll]; omega

theorem allP_length {first : ℕ} (hf : first < 2) : (allP first).length = 24 + first := by
  obtain ⟨-, -, -, -, -, h0, h1, -⟩ := layerChains_facts hf
  rw [allP, List.length_append, h0, h1]; omega

theorem outsAll_length {D : LayerData} {first : ℕ} (hf : first < 2) (hpl : D.product.length = 47)
    (hlm : D.localMsgs.length = 11) : (outsAll D first).length = 24 + first := by
  obtain ⟨h0, h1⟩ := outs_lengths hf hpl hlm
  rw [outsAll, List.length_append, h0, h1]; omega

/-- Word `k < 24 + first` of `valsAll` is state `k`'s challenge, word `24 + first + k` its second cell, word
`2 (24 + first) + j` window `j`. -/
theorem valsAll_get {D : LayerData} {first : ℕ} (hf : first < 2) (hpl : D.product.length = 47)
    (hlm : D.localMsgs.length = 11) :
    (∀ k < 24 + first, (valsAll D first)[k]? = (outsAll D first)[k]?.map challengeOf ∧
      (valsAll D first)[24 + first + k]? = (outsAll D first)[k]?.map powCell) ∧
    ∀ j < 6, (valsAll D first)[48 + 2 * first + j]? = some (gcWin 3 (powCell (D.nonceSt first)) j) := by
  have hl := outsAll_length hf hpl hlm
  refine ⟨fun k hk ↦ ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
  · rw [valsAll, List.append_assoc, List.getElem?_append_left (by simpa [hl] using hk), List.getElem?_map]
  · rw [valsAll, List.append_assoc, List.getElem?_append_right (by simp [hl]),
      List.getElem?_append_left (by simp [hl]; omega), List.getElem?_map]
    simp [hl]
  · rw [valsAll, List.append_assoc, List.getElem?_append_right (by simp [hl]; omega),
      List.getElem?_append_right (by simp [hl]; omega)]
    simp [hl, show 48 + 2 * first + j - (24 + first) - (24 + first) = j by omega, hj]

theorem outsAll_get0 {D : LayerData} {first : ℕ} (hf : first < 2) (hpl : D.product.length = 47)
    (hlm : D.localMsgs.length = 11) : (outsAll D first)[11 + first]? = some (D.nonceSt first) := by
  obtain ⟨h0, -⟩ := outs_lengths hf hpl hlm
  rw [outsAll, List.getElem?_append_left (by omega), getElem?_last (by omega) D.S, ← LayerData.chainLast_ps0]
  rfl

theorem outsAll_get1 {D : LayerData} {first : ℕ} (hf : first < 2) (hpl : D.product.length = 47)
    (hlm : D.localMsgs.length = 11) {i : ℕ} (hi : i < 12) :
    (outsAll D first)[12 + first + i]? = some ((D.outs1 first).getD i default) := by
  obtain ⟨h0, h1⟩ := outs_lengths hf hpl hlm
  rw [outsAll, List.getElem?_append_right (by omega), h0, show 12 + first + i - (12 + first) = i by omega,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-- **The oracle gives the words the body reads**, the grind's word the nonce's permutation's second cell. -/
theorem layerOrcK_ok {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) (t' : E)
    (b : ℕ) : LayerOrcOk D first (layerOrcK D first t' b) (powCell (D.nonceSt first)) 0 (ptr b) (ptr (b + D.y))
      (ptr (b + D.y + 33)) t' (ptr (b + D.y + 44)) (ptr (b + D.y + 69)) := by
  obtain ⟨-, -, -, -, hnd, -, -, k416, k417, kloc, kbeta, kwin, knot⟩ := layerChains_facts hf
  have base : LayerOrcOk D first (layerOrc D first t' b) 0 0 (ptr b) (ptr (b + D.y)) (ptr (b + D.y + 33)) t'
      (ptr (b + D.y + 44)) (ptr (b + D.y + 69)) := LayerData.orc_ok hf (fun _ ↦ 0) t' _ _ _ _ _
  have hpl := hD.product_len
  have hlm := hD.local_len
  have hlen : (keysAll first).length = (valsAll D first).length := by
    rw [keysAll_length, valsAll_length, allP_length hf, outsAll_length hf hpl hlm]
  obtain ⟨hv, hvw⟩ := valsAll_get hf hpl hlm
  have nk : ∀ i ∈ [layOff first + 418, layOff first + 657, layOff first + 658, layOff first + 680,
      weightEnd first (layOff first) + 7, weightEnd first (layOff first) + 12,
      topV (weightEnd first (layOff first)) + 3], layerOrcK D first t' b i = layerOrc D first t' b i := by
    intro i hi
    have := List.all_eq_true.mp knot i hi
    simp only [Bool.not_eq_true'] at this
    exact overlay_nokey _ fun hm ↦ by rw [List.contains_iff_mem.mpr hm] at this; exact absurd this (by decide)
  have g0 := outsAll_get0 hf hpl hlm
  refine ⟨?_, ?_, ?_, fun j hj ↦ ?_, ?_, ?_, ?_, fun i hi ↦ ?_, ?_, ?_, ?_, ?_⟩
  · refine overlay_key hnd hlen _ k416 ?_
    rw [(hv _ (by omega)).1, g0, LayerData.sv_eq]; rfl
  · refine overlay_key hnd hlen _ k417 ?_
    rw [show 35 + 2 * first = 24 + first + (11 + first) by omega, (hv _ (by omega)).2, g0]; rfl
  · rw [nk _ (by simp)]; exact base.ht0
  · exact overlay_key hnd hlen _ (kwin j (by omega)) (hvw j (by omega))
  · rw [nk _ (by simp)]; exact base.hpt
  · rw [nk _ (by simp)]; exact base.hrec
  · rw [nk _ (by simp)]; exact base.hlc
  · refine overlay_key hnd hlen _ (kloc i hi) ?_
    rw [(hv _ (by omega)).1, outsAll_get1 hf hpl hlm (by omega), Option.map_some,
      LayerData.outs1_loc hD.pack_len hlm hi]
  · refine overlay_key hnd hlen _ kbeta ?_
    rw [show 23 + first = 12 + first + 11 by omega, (hv _ (by omega)).1, outsAll_get1 hf hpl hlm (by omega),
      Option.map_some, LayerData.outs1_beta hD.pack_len hlm]
  · rw [nk _ (by simp)]; exact base.ht'
  · rw [nk _ (by simp)]; exact base.hlan
  · rw [nk _ (by simp)]; exact base.hfl

/-- **Every permutation's words are the Spec's**: the oracle's challenge cell and second cell of each chain's
permutation are those of its state. -/
theorem layerOrcK_words {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) (t' : E)
    (b : ℕ) : (allP first).map (fun p ↦ (layerOrcK D first t' b p.c.idx, layerOrcK D first t' b p.d.idx)) =
      (outsAll D first).map (fun T ↦ (challengeOf T, powCell T)) := by
  obtain ⟨-, -, -, -, hnd, -⟩ := layerChains_facts hf
  have hpl := hD.product_len
  have hlm := hD.local_len
  have hP := allP_length hf
  have hO := outsAll_length hf hpl hlm
  have hlen : (keysAll first).length = (valsAll D first).length := by
    rw [keysAll_length, valsAll_length, hP, hO]
  obtain ⟨hv, -⟩ := valsAll_get hf hpl hlm
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map, List.getElem?_map]
  rcases Nat.lt_or_ge k (24 + first) with hk | hk
  · have hT : (outsAll D first)[k]? = some (outsAll D first)[k] := List.getElem?_eq_getElem (by omega)
    rw [List.getElem?_eq_getElem (l := allP first) (by omega), hT, Option.map_some, Option.map_some]
    obtain ⟨e1, e2⟩ := hv k hk
    rw [hT, Option.map_some] at e1 e2
    have kc : (keysAll first)[k]? = some (allP first)[k].c.idx := by
      rw [keysAll, List.append_assoc, List.getElem?_append_left (by simp [hP, hk]), List.getElem?_map,
        List.getElem?_eq_getElem (by omega), Option.map_some]
    have kd : (keysAll first)[24 + first + k]? = some (allP first)[k].d.idx := by
      rw [keysAll, List.append_assoc, List.getElem?_append_right (by simp [hP]),
        List.getElem?_append_left (by simp [hP]; omega)]
      simp [hP, List.getElem?_eq_getElem (show k < (allP first).length by omega)]
    unfold layerOrcK
    rw [overlay_key hnd hlen _ kc e1, overlay_key hnd hlen _ kd e2]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

/-! ## The chains write their sponges' words -/

theorem srcs0_map {D : LayerData} {first : ℕ} {σ : Val} {p0 : E} (hV : LayerVals D first σ)
    (h1 : σ (.n 1) = p0) (hw0 : first = 1 → p0 = D.w0) :
    (srcs0 first).map (fun q ↦ (σ q.1, q.2)) = D.ps0 first := by
  rw [srcs0, LayerData.ps0, ← hV.prod, ← hV.nonce]
  simp only [List.map_append, List.map_map]
  congr 2
  split
  · rename_i h; simp [h1, hw0 h]
  · rfl

theorem srcs1_map {D : LayerData} {first : ℕ} {σ : Val} (hV : LayerVals D first σ) :
    (srcs1 first).map (·.map fun q ↦ (σ q.1, q.2)) = D.ps1 := by
  rw [srcs1, LayerData.ps1, ← hV.loc, ← hV.t]
  simp only [List.map_append, List.map_map]
  rfl

/-- **On the honest valuation the layer's chains write their sponges' words**, the product's from `D.S`, the
position rounds' and `β`'s from `D.S1`, absorbing the Spec's scalars; with `first = 1`, `p1` is its tag. -/
theorem layer_cd {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {t' : E} {b : ℕ}
    {p0 p1 : E} (hw0 : first = 1 → p0 = D.w0 ∧ p1 = word 0 dsObserve) {rd : Reader} {σ : Val}
    (hG : ∀ s ∈ layerT first, GoodS rd (layerSt first) (layerOrcK D first t' b) σ s) (hV : LayerVals D first σ)
    (h1 : σ (.n 1) = p0) (h2 : σ (.n 2) = p1) :
    ChainsData σ (fun k ↦ if k = 0 then D.S else D.S1 first) [chain0 first, chain1 first] ∧
      (chain0 first).map (PermSpec.pend σ) = msgChunks (D.ps0 first) ∧
      (chain1 first).map (PermSpec.pend σ) = D.ps1 ∧ (first = 1 → σ (.n 2) = word 0 dsObserve) := by
  obtain ⟨hin0, hin1, hc0, hc1, -, hl0, -⟩ := layerChains_facts hf
  obtain ⟨ho0, -⟩ := outs_lengths hf hD.product_len hD.local_len
  have hσw : (allP first).map (fun p ↦ (σ p.c, σ p.d)) =
      (allP first).map (fun p ↦ (layerOrcK D first t' b p.c.idx, layerOrcK D first t' b p.d.idx)) :=
    List.map_congr_left fun p hp ↦ by
      have hm : Stmt.atom p.atom ∈ layerT first := by
        rcases List.mem_append.mp hp with hp | hp
        · exact secLA_sub first (atomIn_sound (List.all_eq_true.mp hin0 p hp))
        · exact secLB_sub first (atomIn_sound (List.all_eq_true.mp hin1 p hp))
      obtain ⟨e1, e2⟩ := good_perm (hG _ hm)
      rw [e1, e2]
  rw [layerOrcK_words hf hD, allP, outsAll, List.map_append, List.map_append] at hσw
  obtain ⟨hw0', hw1'⟩ := List.append_inj hσw (by simp [hl0, ho0])
  have hpend : ∀ (ss : List Stmt), (∀ s ∈ ss, s ∈ layerT first) → ∀ ps : List PermSpec,
      ps.map (PermSpec.pend σ) = (ps.map fun p ↦ p.cells.map fun q ↦ (copySrc ss q.1, q.2.2)).map
        (·.map fun q ↦ (σ q.1, q.2)) := fun ss hss ps ↦ by
    rw [List.map_map]
    refine List.map_congr_left fun p _ ↦ ?_
    simp only [PermSpec.pend, Function.comp, List.map_map]
    exact List.map_congr_left fun q _ ↦ by simp [copySrc_eq fun s hs ↦ hG s (hss s hs)]
  have hp0 : (chain0 first).map (PermSpec.pend σ) = msgChunks (D.ps0 first) := by
    rw [hpend _ (fun _ ↦ secLA_sub first), hc0, ← msgChunks_map, srcs0_map hV h1 fun h ↦ (hw0 h).1]
  have hp1 : (chain1 first).map (PermSpec.pend σ) = D.ps1 := by
    rw [hpend _ (fun _ ↦ secLB_sub first), hc1, srcs1_map hV]
  refine ⟨fun k hk2 ↦ ?_, hp0, hp1, fun h ↦ by rw [h2, (hw0 h).2]⟩
  match k, hk2 with
  | 0, _ => exact chainData_outs hp0 hw0'
  | 1, _ => exact chainData_outs hp1 hw1'

/-- **On the honest valuation the layer's chains write their sponges' words** (`layer_cd`), as `KD`. -/
theorem layer_kd {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {t' : E} {b : ℕ}
    {p0 p1 : E} (hw0 : first = 1 → p0 = D.w0 ∧ p1 = word 0 dsObserve) {rd : Reader} {σ : Val}
    (hG : ∀ s ∈ layerT first, GoodS rd (layerSt first) (layerOrcK D first t' b) σ s) (hV : LayerVals D first σ)
    (h1 : σ (.n 1) = p0) (h2 : σ (.n 2) = p1) : KD (layerName first) σ := by
  obtain ⟨hk, he⟩ := kChains_layer hf
  obtain ⟨hcd, -, -, hx⟩ := layer_cd hf hD hw0 hG hV h1 h2
  refine ⟨⟨_, by rw [hk]; exact hcd⟩, ?_⟩
  rw [he]
  intro rd a ha
  split at ha
  · rename_i h
    simp only [List.mem_singleton] at ha
    subst ha
    exact hx h
  · simp at ha

/-! ## The layer, placed within a bound -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem CompleteAtFBT.monoTB {k : ℕ} {f : FnId} {Lin : ℕ → Main.Layout} {args : List E}
    {Out : ℕ → List E → Main.Layout → Prop} {T T' : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtFBT fs cert k f Lin args Out T B) (hB : B ≤ B') (hT : ∀ rd t, T rd t → T' rd t) :
    CompleteAtFBT fs cert k f Lin args Out T' B' :=
  fun fp ↦ let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
    ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, fun rd hl hm ↦
      let ⟨t, ht, hTt⟩ := hr rd hl hm
      ⟨t, ht, hT rd t hTt⟩⟩

/-- **The layer complete and placed within `layerWords`, by a tree whose permutations write the Spec's words**
(`exKT`): `layer_completeAtFBE`'s statement, the grind before `s` passing and, with `first = 1`, the waiting word
`p0` the data's with its tag `p1`. -/
theorem layer_completeAtFBK {first : ℕ} (hf : first < 2) {κ : ℕ} (hκ : 11 ≤ κ) (D : LayerData)
    (CL : ClaimLay) (bcur bout tbE : ℕ) {fs0 p0 p1 iota st t' : E} {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hD : D.Ok first iota) (hCL : CL.Ok first D.c D.y) (htk : ∀ f, fs (tailKey f) ≤ fs f)
    (hg : ((D.s0 first).absorbAll D.product dsObserve).GrindOk sGrindBits D.nonce)
    (hw0 : first = 1 → p0 = D.w0 ∧ p1 = word 0 dsObserve) :
    CompleteAtFBT fs cert κ (layerName first)
      (fun fp ↦ layerLin D first CL bcur bout tbE (fp + fs (layerName first)))
      [fs0, p0, p1, ptr bcur, gen ^ D.y, gen ^ (D.y / 8), gen ^ (D.y % 8), ptr CL.bclaim,
        ptr bout, iota, ptr tbE, st]
      (fun fp rets Lout ↦ rets = [t', ptr bcur * gen ^ D.xs.length] ∧
        Lout = layerBufs D first (ptr bcur) (fp + fs (layerName first)))
      exKT (layerWords fs first D.y KP KR) := by
  obtain ⟨fn, hfind, hbody, hparams⟩ := layer_fn hf
  obtain ⟨hflat, haddrs, -, -, -, -⟩ := layerPre_kernel hf
  have hgl : ((powCell (D.nonceSt first)).limb 0).lane.toNat % 2 ^ 3 = 0 := by
    have := (grindOk_iff (by rw [sGrindBits_eq]; decide) _).mp hg
    rwa [sGrindBits_eq] at this
  refine CompleteAtFBT.monoTB (completeAt_flatOutFBEQ (fs := fs) (cert := cert) hfind (layer_loop hf) κ _ _
    (fun _ ↦ [t', ptr bcur * gen ^ D.xs.length]) _ (hbody.trans (layerT_pre first)) hflat haddrs
    (layerPre_noLoadIte hf) (layerSizes D) (fun _ ↦ layerOwn D first (ptr bcur))
    (fun _ ↦ layerOwn_fit hD.pack_len hD.local_len _) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun fp ↦ layerKids D first CL bcur bout tbE (fp + fs (layerName first)))
    (layerKidBd fs first D.y KP KR)
    (fs (packLoopName first) + D.y / 8 * KP + (fs (remLoopName first) + D.y % 8 * KR))
    (Tk := exKT) (fun _ _ h ↦ h.1) (Qe := KD) (fun _ _ h ↦ h.2) (fun _ σ ↦ KD (layerName first) σ)
    (fun fp ↦ layerKids_completeK hf D hD CL hCL bcur bout tbE _ hP hR)
    (fun fp ↦ layerKids_bound fs D first CL bcur bout tbE _ KP KR htk) ?_ ?_ ?_) ?_ ?_
  · intro fp k hk _ i hi
    rw [layerKids_lin k hk] at hi
    obtain ⟨q, hq, h1, h2⟩ := hi
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inl ⟨q, hq, h1, h2⟩
    · exact Or.inr ⟨q, hq, h1, h2⟩
  · intro fp rd hB hLin k hk
    rw [layerKids_lin k hk]
    exact Main.memL_append.mpr ⟨hLin, hB⟩
  · -- the honest valuation, its oracle the Spec's words
    intro fp outs hout rd hlow hB hLin
    rw [hparams, hbody]
    obtain ⟨σ, h1, h2, h3, h4, h5, h6, h7, h8, hG, hV, -⟩ := layer_oblW hf hκ D CL bcur bout tbE (fs0 := fs0)
      (p0 := p0) (p1 := p1) (st := st) hD hCL _ outs hout rd hlow hB hLin
      (layerOrcK D first t' (fp + fs (layerName first))) (layerOrcK_ok hf hD t' _) hgl
    have e1 : σ (.n 1) = p0 := by
      have := congrArg (fun l ↦ l.getD 1 0) h1
      simpa using this
    have e2 : σ (.n 2) = p1 := by
      have := congrArg (fun l ↦ l.getD 2 0) h1
      simpa using this
    exact ⟨σ, by rw [List.map_map] at h1 ⊢; exact h1, h2, h3, h4, h5, h6, h7, h8,
      layer_kd hf hD hw0 hG hV e1 e2⟩
  · simp only [layerSizes, layerWords, List.sum_cons, List.sum_nil]; omega
  · intro rd t ht
    obtain ⟨hex, σ, bufs, ks, rfl, hq, hks⟩ := ht
    exact ⟨hex, Tree.every_node.mpr ⟨hq, hks⟩⟩

end

end LeanVM.Guest.B1.VerifySub

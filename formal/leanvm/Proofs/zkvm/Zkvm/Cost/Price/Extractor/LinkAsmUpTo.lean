module

public import Zkvm.Cost.Price.Extractor.LinkAsmSponge
public import Zkvm.Cost.Price.Extractor.LinkAsmDecode
public import Zkvm.Cost.Extractor.CompiledUpTo
public import Zkvm.Cost.Price.Extractor.LinkAsmBytes

/-!
# Compiled prices within the models: the replay up to the stuck point

The compiled prices of `AgreementSet/Fast/UpTo.lean` (`Cost/Extractor/CompiledUpTo.lean`):

* **`skelReplayUpToD_price_le`**: the partial replay within the model's `skelOpM` an operation,
  `commitOpM 64` a commitment and `queryOpM` an opening besides; its part performed is a replay
  (`skelReplayUpToD_done`), so its roots and its sponge are a replay's (`skelReplayUpToD_roots`,
  `skelReplayUpToD_spOK`);
* **`skelBlindD_price_le`**: the parse without the sponge, `blindOpM` an operation; its roots,
  events and bytes (`skelBlindD_roots`);
* **`bodyKnownS_price_le`**: the rounds known from the skeleton's length, on an admissible shape
  (`levelsKnown_price_le`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext
open LeanVM.Ram.Price Cost.Ram.Auto LeanVM.Ram.Extractor
open Cost.Ram.Lang (PrimitiveOperation)
open Cost.Machine (limbs)
open Common Common.Parameters Common.Transcript Snark.Rom Pcs.Parameters
open LeanVM.Extraction.AgreementSet.Direct LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

@[expose] public section

/-! ## What the partial replay performs -/

/-- **The partial replay's part performed is a replay**: of the skeleton's first operations, as
many as its events, the operations left the rest. -/
theorem skelReplayUpToD_done {d : Dict} : ∀ (sk : List Op) (cs : List E) (s : ReplayState),
    sk = sk.take (skelReplayUpToD d sk cs s).1.length ++ (skelReplayUpToD d sk cs s).2.1 ∧
      skelReplayD d (sk.take (skelReplayUpToD d sk cs s).1.length) cs s =
        some ((skelReplayUpToD d sk cs s).1, (skelReplayUpToD d sk cs s).2.2)
  | [], _, _ => ⟨rfl, rfl⟩
  | op :: sk, cs, ⟨sp, proof, roots⟩ => by
    cases op with
    | read =>
      rcases ht : takeScalar proof with _ | ⟨x, rest⟩ <;>
        rcases hg : sp.ground with _ | g <;>
        simp only [skelReplayUpToD, ht, hg, List.length_nil, List.take_zero, List.nil_append,
          skelReplayD, and_self]
      rcases hv : absorbD d sp x dsObserve with _ | v
      · simp [skelReplayD]
      · obtain ⟨h1, h2⟩ := skelReplayUpToD_done (d := d) sk cs ⟨v, rest, roots⟩
        simp only [List.length_cons, List.take_succ_cons, List.cons_append, ← h1, skelReplayD, ht,
          hg, hv, h2, Option.map_some, and_self]
    | sample =>
      simp only [skelReplayUpToD]
      rcases hv : squeezeD d sp with _ | c
      · simp [skelReplayD]
      · obtain ⟨h1, h2⟩ := skelReplayUpToD_done (d := d) sk (c.1 :: cs) ⟨c.2, proof, roots⟩
        simp only [List.length_cons, List.take_succ_cons, List.cons_append, ← h1, skelReplayD, hv,
          h2, Option.map_some, and_self]
    | grind b =>
      rcases ht : takeScalar proof with _ | ⟨x, rest⟩ <;>
        rcases hg : sp.ground with _ | g <;>
        simp only [skelReplayUpToD, ht, hg, List.length_nil, List.take_zero, List.nil_append,
          skelReplayD, and_self]
      rcases hv : absorbNonceD d sp x with _ | c
      · simp [skelReplayD]
      · obtain ⟨h1, h2⟩ := skelReplayUpToD_done (d := d) sk [] ⟨c.2, rest, roots⟩
        simp only [List.length_cons, List.take_succ_cons, List.cons_append, ← h1, skelReplayD, ht,
          hg, hv, h2, Option.map_some, and_self]
    | commit h w row =>
      rcases ht : takeScalar proof with _ | ⟨x0, rest0⟩ <;>
        rcases hg : sp.ground with _ | g <;>
        simp only [skelReplayUpToD, ht, hg, List.length_nil, List.take_zero, List.nil_append,
          skelReplayD, and_self]
      rcases ht1 : takeScalar rest0 with _ | ⟨x1, rest⟩
      · simp [skelReplayD]
      dsimp only
      rcases hv : absorbD d sp x0 dsObserve with _ | v
      · simp [skelReplayD]
      dsimp only
      rcases hu : absorbD d v x1 dsObserve with _ | u
      · simp [skelReplayD]
      dsimp only
      obtain ⟨h1, h2⟩ := skelReplayUpToD_done (d := d) sk []
        ⟨u, rest, roots ++ [(Common.KeccakHash.digestFromHalves (x0, x1), h, w, row)]⟩
      simp only [List.length_cons, List.take_succ_cons, List.cons_append, ← h1, skelReplayD, ht,
        hg, ht1, hv, hu, h2, Option.map_some, and_self]
    | query i depth count =>
      simp only [skelReplayUpToD]
      rcases hri : roots[i]? with _ | ⟨root, height, width, row⟩
      · simp [skelReplayD]
      rcases hsk : skipOpeningBytes height row (positionsOf depth count count cs.reverse) proof
        with _ | rest
      · simp [skelReplayD, hsk]
      obtain ⟨h1, h2⟩ := skelReplayUpToD_done (d := d) sk [] ⟨sp, rest, roots⟩
      simp only [List.length_cons, List.take_succ_cons, List.cons_append, ← h1, skelReplayD, hri,
        hsk, h2, Option.map_some, and_self]

/-- **The partial replay's roots**: it appends the commitments' shapes of the operations it
performed. -/
theorem skelReplayUpToD_roots {d : Dict} (sk : List Op) (cs : List E) (s : ReplayState) :
    (skelReplayUpToD d sk cs s).2.2.roots.map rootShape =
      s.roots.map rootShape ++ commitShapes (sk.take (skelReplayUpToD d sk cs s).1.length) :=
  skelReplayD_roots (skelReplayUpToD_done sk cs s).2

/-- **The partial replay keeps the sponge reachable.** -/
theorem skelReplayUpToD_spOK {d : Dict} (sk : List Op) (cs : List E) (s : ReplayState)
    (h : SpOK s.sponge) : SpOK (skelReplayUpToD d sk cs s).2.2.sponge :=
  skelReplayD_spOK _ _ _ _ (skelReplayUpToD_done sk cs s).2 h

/-- The partial replay performs at most its skeleton's operations. -/
theorem skelReplayUpToD_length_le {d : Dict} (sk : List Op) (cs : List E) (s : ReplayState) :
    (skelReplayUpToD d sk cs s).1.length ≤ sk.length := by
  have h := (skelReplayD_spec _ _ _ (skelReplayUpToD_done (d := d) sk cs s).2).1
  simp only [List.length_take] at h
  omega

/-! ## The price of the partial replay -/

/-- **The partial replay**: the model's operation (`skelOpM`), a commitment (`commitOpM 64`) and an
opening (`queryOpM`) besides, a step a challenge kept and `dropByteM` a byte of the proof left; its
sponge reachable, its operations small, at most `64` roots in all. -/
theorem skelReplayUpToD_price_le {d : Dict} (hd : FwdOK d) : ∀ (sk : List Op) (cs : List E)
    (s : ReplayState), SpOK s.sponge → s.proof.length < 2 ^ 64 →
      s.roots.length + (commitShapes sk).length ≤ 64 → RootsSmall s.roots →
      (∀ op ∈ sk, OpSmall op) →
      skelReplayUpToDC.price d sk cs s ≤ sk.length * skelOpM +
        (commitShapes sk).length * commitOpM 64 + (queryShapes sk).length * queryOpM +
        (queryShapes sk).length * s.proof.length * backByteM + cs.length * Ext.step +
        s.proof.length * dropByteM + 150
  | [], cs, s, _, _, _, _, _ => by
    rw [skelReplayUpToDC.price_eq]; dsimp only; kit_omega [sponge_atoms]
  | op :: sk, cs, ⟨sp, proof, roots⟩, hs, hplen, hr, hro, hsk => by
    have ih := skelReplayUpToD_price_le hd sk
    have hsk' : ∀ op ∈ sk, OpSmall op := fun o ho ↦ hsk o (List.mem_cons_of_mem _ ho)
    have hop := hsk op List.mem_cons_self
    have hm : skelOpM = 154969 := sponge_eq.2.2.2.2.2.2.1
    have hc : commitOpM 64 = 207142 := sponge_eq.2.2.2.2.2.2.2
    have hq : queryOpM = 70000000 := rfl
    have hb : dropByteM = 210 := rfl
    have hst : Ext.step = 439 := rfl
    have hbb : backByteM = 1400 := rfl
    rw [skelReplayUpToDC.price_eq]
    rw [hm, hc, hq, hb, hst, hbb] at ih ⊢
    cases op with
    | read =>
      dsimp only at hs hplen hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes, queryShapes_read]
      have hT := takeScalar_le proof
      rcases ht : takeScalar proof with _ | ⟨x, rest⟩
      · dsimp only; kit_omega [sponge_atoms]
      have hrest : rest.length ≤ proof.length := by
        obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht
        simp
      rcases hg : sp.ground with _ | g
      · have hA := absorbD_price_le hd hs x dsObserve
        dsimp only
        rcases hv : absorbD d sp x dsObserve with _ | v
        · dsimp only; kit_omega [sponge_atoms]
        · have := ih cs ⟨v, rest, roots⟩ (spOK_of_absorbD hs (by decide) hv) (hrest.trans_lt hplen)
            (by simpa [commitShapes] using hr) hro hsk'
          have := Nat.mul_le_mul_left (queryShapes sk).length hrest
          dsimp only at *
          kit_omega [sponge_atoms]
      · dsimp only; kit_omega [sponge_atoms]
    | sample =>
      dsimp only at hs hplen hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes, queryShapes_sample]
      have hS := squeezeD_price_le hd hs
      rcases hv : squeezeD d sp with _ | c
      · dsimp only; kit_omega [sponge_atoms]
      · have := ih (c.1 :: cs) ⟨c.2, proof, roots⟩ (spOK_of_squeezeD hs hv) hplen
          (by simpa [commitShapes] using hr) hro hsk'
        dsimp only at *
        simp only [List.length_cons] at *
        kit_omega [sponge_atoms]
    | grind b =>
      dsimp only at hs hplen hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes, queryShapes_grind]
      have hT := takeScalar_le proof
      rcases ht : takeScalar proof with _ | ⟨x, rest⟩
      · dsimp only; kit_omega [sponge_atoms]
      have hrest : rest.length ≤ proof.length := by
        obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht
        simp
      rcases hg : sp.ground with _ | g
      · have hA := absorbNonceD_price_le hd hs x
        dsimp only
        rcases hv : absorbNonceD d sp x with _ | c
        · dsimp only; kit_omega [sponge_atoms]
        · have := ih [] ⟨c.2, rest, roots⟩ (spOK_of_absorbNonceD hv) (hrest.trans_lt hplen)
            (by simpa [commitShapes] using hr) hro hsk'
          have := Nat.mul_le_mul_left (queryShapes sk).length hrest
          dsimp only at *
          simp only [List.length_nil] at *
          kit_omega [sponge_atoms]
      · dsimp only; kit_omega [sponge_atoms]
    | commit h w row =>
      dsimp only at hs hplen hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, queryShapes_commit]
      simp only [commitShapes, List.length_cons] at hr ⊢
      have hT := takeScalar_le proof
      rcases ht : takeScalar proof with _ | ⟨x, rest0⟩
      · dsimp only; kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
      have hrest0 : rest0.length ≤ proof.length := by
        obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht
        simp
      rcases hg : sp.ground with _ | g
      · have hT' := takeScalar_le rest0
        dsimp only
        rcases ht' : takeScalar rest0 with _ | ⟨y, rest⟩
        · dsimp only; kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
        have hrest : rest.length ≤ rest0.length := by
          obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht'
          simp
        have hA := absorbD_price_le hd hs x dsObserve
        dsimp only
        rcases hv : absorbD d sp x dsObserve with _ | v
        · dsimp only; kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
        have hv' := spOK_of_absorbD hs (by decide) hv
        have hB := absorbD_price_le hd hv' y dsObserve
        dsimp only
        rcases hw : absorbD d v y dsObserve with _ | u
        · dsimp only; kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
        have hl : (roots ++ [(Common.KeccakHash.digestFromHalves (x, y), h, w, row)]).length +
            (commitShapes sk).length ≤ 64 := by
          rw [List.length_append, List.length_singleton]
          omega
        have hro' : RootsSmall (roots ++ [(Common.KeccakHash.digestFromHalves (x, y), h, w, row)]) := by
          intro z hz
          rcases List.mem_append.mp hz with hz | hz
          · exact hro z hz
          · rw [List.mem_singleton] at hz
            subst hz
            exact hop
        have hR := ih [] ⟨u, rest, roots ++ [(Common.KeccakHash.digestFromHalves (x, y), h, w, row)]⟩
          (spOK_of_absorbD hv' (by decide) hw) ((hrest.trans hrest0).trans_lt hplen) hl hro' hsk'
        have := Nat.mul_le_mul_left (queryShapes sk).length (hrest.trans hrest0)
        have := digestFromHalves_price_le (x, y)
        have := (append_le [(Common.KeccakHash.digestFromHalves (x, y), h, w, row)] roots).trans
          (loop_mono (show roots.length ≤ 64 by omega) le_rfl)
        dsimp only at *
        simp only [List.length_nil] at *
        kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
      · dsimp only; kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
    | query i depth count =>
      dsimp only at hs hplen hr hro ⊢
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes, queryShapes_query,
        Nat.add_mul, Nat.one_mul]
      obtain ⟨hi, hdep, hcnt⟩ := hop
      have hG := (getInternal_le roots i (by omega)).trans
        (Nat.add_le_add_right (loop_mono (n' := 64) hi le_rfl) _)
      rcases hri : roots[i]? with _ | ⟨root, height, width, row⟩
      · dsimp only; kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
      obtain ⟨hht, hrow⟩ : height ≤ 64 ∧ row ≤ 64 := hro _ (List.mem_of_getElem? hri)
      have hrev := reverseAux_le cs []
      have hpos := positionsOf_price_le hdep count count cs.reverse (by omega) (by omega)
      have hpl := (length_positionsOf_le depth count count cs.reverse).trans hcnt
      have hpm : ∀ p ∈ positionsOf depth count count cs.reverse, p < 2 ^ 64 := fun p hp ↦
        lt_of_lt_of_le (positionsOf_lt depth _ _ _ p hp) (Nat.pow_le_pow_right (by norm_num) hdep)
      have hol := openingLength_price_le hht hrow hpl hpm
      have hn : openingLength height row (positionsOf depth count count cs.reverse) < 2 ^ 64 := by
        have h1 := openingLength_le height row (positionsOf depth count count cs.reverse)
        have h2 := Nat.mul_le_mul hpl (show 8 * row + 32 * height ≤ 2560 by omega)
        omega
      have hdrop := dropBytesBack_le
        (openingLength height row (positionsOf depth count count cs.reverse)) proof hn hplen
      simp only [backByteM] at hdrop
      dsimp only
      rcases hsk : skipOpeningBytes height row (positionsOf depth count count cs.reverse) proof
        with _ | rest
      · dsimp only
        simp only [loop_eq] at *
        kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
      · have hrest : proof.length =
            rest.length + openingLength height row (positionsOf depth count count cs.reverse) := by
          obtain ⟨pre, hpre, rfl⟩ := dropBytesBack_eq_some hsk
          rw [List.length_append, hpre]
        have := ih [] ⟨sp, rest, roots⟩ hs (show rest.length < 2 ^ 64 by omega)
          (by simpa [commitShapes] using hr) hro hsk'
        have := Nat.mul_le_mul_left (queryShapes sk).length (show rest.length ≤ proof.length by omega)
        dsimp only at *
        simp only [loop_eq, List.length_nil] at *
        kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]

/-! ## The parse without the sponge -/

/-- **The parse without the sponge appends its skeleton's commitments' shapes** to the roots. -/
theorem skelBlindD_roots : ∀ {sk : List Op} {b : Bytes} {r : List (Digest256 × ℕ × ℕ × ℕ)}
    {x : List EvP × Bytes × List (Digest256 × ℕ × ℕ × ℕ)}, skelBlindD sk b r = some x →
      x.2.2.map rootShape = r.map rootShape ++ commitShapes sk ∧ x.1.length = sk.length ∧
        x.2.1.length ≤ b.length
  | [], b, r, x, h => by
    simp only [skelBlindD, Option.some.injEq] at h
    subst h
    simp [commitShapes]
  | op :: sk, b, r, x, h => by
    cases op with
    | read =>
      simp only [skelBlindD] at h
      rcases ht : takeScalar b with _ | ⟨y, rest⟩
      · simp [ht] at h
      simp only [ht, Option.map_eq_some_iff] at h
      obtain ⟨x', h', rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := skelBlindD_roots h'
      obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht
      exact ⟨by simpa [commitShapes] using h1, by simp [h2],
        by simp only [List.length_append]; omega⟩
    | sample =>
      simp only [skelBlindD, Option.map_eq_some_iff] at h
      obtain ⟨x', h', rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := skelBlindD_roots h'
      exact ⟨by simpa [commitShapes] using h1, by simp [h2], h3⟩
    | grind bits =>
      simp only [skelBlindD] at h
      rcases ht : takeScalar b with _ | ⟨y, rest⟩
      · simp [ht] at h
      simp only [ht, Option.map_eq_some_iff] at h
      obtain ⟨x', h', rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := skelBlindD_roots h'
      obtain ⟨pre, -, rfl⟩ := takeScalar_eq_some ht
      exact ⟨by simpa [commitShapes] using h1, by simp [h2],
        by simp only [List.length_append]; omega⟩
    | commit height width row =>
      simp only [skelBlindD] at h
      rcases ht : takeScalar b with _ | ⟨x0, rest0⟩
      · simp [ht] at h
      rcases ht1 : takeScalar rest0 with _ | ⟨x1, rest⟩
      · simp [ht, ht1] at h
      simp only [ht, ht1, Option.map_eq_some_iff] at h
      obtain ⟨x', h', rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := skelBlindD_roots h'
      obtain ⟨p0, -, rfl⟩ := takeScalar_eq_some ht
      obtain ⟨p1, -, rfl⟩ := takeScalar_eq_some ht1
      exact ⟨by simpa [commitShapes, rootShape] using h1, by simp [h2],
        by simp only [List.length_append] at h3 ⊢; omega⟩
    | query i depth count =>
      simp only [skelBlindD, Option.map_eq_some_iff] at h
      obtain ⟨x', h', rfl⟩ := h
      obtain ⟨h1, h2, h3⟩ := skelBlindD_roots h'
      exact ⟨by simpa [commitShapes] using h1, by simp [h2], h3⟩

/-- An operation of the parse without the sponge, at most: two scalars, a root appended to at most
`64`, the entry. -/
def blindOpM : ℕ := 100000

theorem blindLam0_le (x : E) (r : List EvP × Bytes × List (Digest256 × ℕ × ℕ × ℕ)) :
    skelBlindDC.lam0.price x r + capture 1 ≤ 300 := by
  rw [skelBlindDC.lam0.price_eq]; kit_omega [sponge_atoms]

theorem blindLam1_le (r : List EvP × Bytes × List (Digest256 × ℕ × ℕ × ℕ)) :
    skelBlindDC.lam1.price r + capture 0 ≤ 300 := by
  rw [skelBlindDC.lam1.price_eq]; kit_omega [sponge_atoms]

theorem blindLam2_le (r : List EvP × Bytes × List (Digest256 × ℕ × ℕ × ℕ)) :
    skelBlindDC.lam2.price r + capture 0 ≤ 300 := by
  rw [skelBlindDC.lam2.price_eq]; kit_omega [sponge_atoms]

/-- **The parse without the sponge**: within `blindOpM` an operation, at most `64` roots in all. -/
theorem skelBlindD_price_le : ∀ (sk : List Op) (b : Bytes) (r : List (Digest256 × ℕ × ℕ × ℕ)),
    r.length + (commitShapes sk).length ≤ 64 →
      skelBlindDC.price sk b r ≤ sk.length * blindOpM + 200
  | [], b, r, _ => by rw [skelBlindDC.price_eq]; dsimp only; kit_omega [sponge_atoms]
  | op :: sk, b, r, hr => by
    have ih := skelBlindD_price_le sk
    have hbo : blindOpM = 100000 := rfl
    rw [skelBlindDC.price_eq]
    rw [hbo] at ih ⊢
    cases op with
    | read =>
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes] at hr ⊢
      have hT := takeScalar_le b
      rcases ht : takeScalar b with _ | ⟨x, rest⟩
      · dsimp only; kit_omega [sponge_atoms]
      · have := ih rest r hr
        have := optionMap_le (fun r' ↦ ((some x, none) :: r'.1, r'.2))
          (fun r' ↦ skelBlindDC.lam0.price x r' + capture 1) (skelBlindD sk rest r) (blindLam0_le x)
        dsimp only at *
        kit_omega [sponge_atoms]
    | sample =>
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes] at hr ⊢
      have := ih b r hr
      have := optionMap_le (fun r' ↦ ((none, some 0) :: r'.1, r'.2))
        (fun r' ↦ skelBlindDC.lam1.price r' + capture 0) (skelBlindD sk b r) blindLam1_le
      kit_omega [sponge_atoms]
    | grind bits =>
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes] at hr ⊢
      have hT := takeScalar_le b
      rcases ht : takeScalar b with _ | ⟨x, rest⟩
      · dsimp only; kit_omega [sponge_atoms]
      · have := ih rest r hr
        have := optionMap_le (fun r' ↦ ((none, none) :: r'.1, r'.2))
          (fun r' ↦ skelBlindDC.lam2.price r' + capture 0) (skelBlindD sk rest r) blindLam2_le
        dsimp only at *
        kit_omega [sponge_atoms]
    | commit h w row =>
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte] at ⊢
      simp only [commitShapes, List.length_cons] at hr
      have hT := takeScalar_le b
      rcases ht : takeScalar b with _ | ⟨x, rest0⟩
      · dsimp only; kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
      have hT' := takeScalar_le rest0
      dsimp only
      rcases ht' : takeScalar rest0 with _ | ⟨y, rest⟩
      · dsimp only; kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
      have hl : (r ++ [(Common.KeccakHash.digestFromHalves (x, y), h, w, row)]).length +
          (commitShapes sk).length ≤ 64 := by
        rw [List.length_append, List.length_singleton]
        omega
      have := ih rest _ hl
      have := optionMap_le (fun r' ↦ ((none, none) :: r'.1, r'.2))
        (fun r' ↦ skelBlindDC.lam2.price r' + capture 0)
        (skelBlindD sk rest (r ++ [(Common.KeccakHash.digestFromHalves (x, y), h, w, row)])) blindLam2_le
      have := digestFromHalves_price_le (x, y)
      have := (append_le [(Common.KeccakHash.digestFromHalves (x, y), h, w, row)] r).trans
        (loop_mono (show r.length ≤ 64 by omega) le_rfl)
      dsimp only at *
      kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]
    | query i depth count =>
      simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte, commitShapes] at hr ⊢
      have := ih b r hr
      have := optionMap_le (fun r' ↦ ((none, none) :: r'.1, r'.2))
        (fun r' ↦ skelBlindDC.lam2.price r' + capture 0) (skelBlindD sk b r) blindLam2_le
      kit_omega [sponge_atoms, show Cost.Ram.Price.fields 3 = 36 from rfl]

/-! ## The rounds known -/

section Known

open LeanVM.Extraction.AgreementSet LeanVM.Extraction.Fast

/-- The rounds the levels' first `n` events hold, on small shapes. -/
theorem levelsKnown_price_le {logN : ℕ} (hN : logN ≤ 64) : ∀ (index A : ℕ)
    (levels : List Whir.Level) (n : ℕ), LevelsSmall levels → index + levels.length ≤ 64 →
      A + (levels.map (·.fold)).sum ≤ 64 → n < 2 ^ 64 →
      levelsKnown.c0.price logN index A levels n ≤ 2000000 * levels.length + 100000
  | _, _, [], _, _, _, _, _ => by rw [levelsKnown.c0.price_eq]; simp only []; kit_omega [dec_atoms]
  | _, A, [l], n, h, _, hA, hn => by
    have := skFoldRound_le
    have hfl := skFoldRound_length
    have := (length_le skFoldRound (by omega)).trans (loop_mono (n' := 7) hfl le_rfl)
    have := op_le_word (o := .divide) hn (b := skFoldRound.length) (by omega)
    rw [levelsKnown.c0.price_eq]
    simp only [loop_eq] at *
    kit_omega [dec_atoms]
  | index, A, l :: m :: rest, n, h, hI, hA, hn => by
    have hl := h l List.mem_cons_self
    have hm := h m (by simp)
    simp only [List.length_cons] at hI
    simp only [List.map_cons, List.sum_cons] at hA
    have ih := levelsKnown_price_le hN (index + 1) (A + l.fold) (m :: rest)
      (n - (skFoldRounds l.fold).length - (skMidTail logN index (A + l.fold) l m).length) h.tail
      (by simp only [List.length_cons]; omega)
      (by simp only [List.map_cons, List.sum_cons]; omega) (by omega)
    simp only [List.length_cons] at ih
    have := skFoldRound_le
    have hfl := skFoldRound_length
    have := (length_le skFoldRound (by omega)).trans (loop_mono (n' := 7) hfl le_rfl)
    have := op_le_word (o := .divide) hn (b := skFoldRound.length) (by omega)
    have := skFoldRounds_le l.fold (by omega)
    have hfs := skFoldRounds_length l.fold
    have := (length_le (skFoldRounds l.fold) (by omega)).trans
      (loop_mono (n' := 56) (by omega) le_rfl)
    have := op_le_word (o := .lessThan) hn (b := (skFoldRounds l.fold).length) (by omega)
    have := op_le_word (o := .truncatedSubtract) hn (b := (skFoldRounds l.fold).length) (by omega)
    have := op_le_word (o := .add) (a := A) (b := l.fold) (by omega) (by omega)
    have := op_le_word (o := .add) (a := index) (b := 1) (by omega) (by omega)
    have := skMidTail_le (logN := logN) (index := index) (A := A + l.fold) (level := l)
      (next := m) hN (by omega) hl.1 hm.1 hl.2.1 hm.2.1 hl.2.2
    have hml := skMidTail_length (index := index) (A := A + l.fold) (next := m) hN hl.1 hl.2.2
    have := (length_le (skMidTail logN index (A + l.fold) l m) (by omega)).trans
      (loop_mono (n' := 340) hml le_rfl)
    have := op_le_word (o := .truncatedSubtract) (a := n - (skFoldRounds l.fold).length)
      (b := (skMidTail logN index (A + l.fold) l m).length) (by omega) (by omega)
    have hk := levelsKnown_le logN (index + 1) (A + l.fold) (m :: rest)
      (n - (skFoldRounds l.fold).length - (skMidTail logN index (A + l.fold) l m).length)
    have := op_le_word (o := .add) (a := l.fold)
      (b := levelsKnown logN (index + 1) (A + l.fold) (m :: rest)
        (n - (skFoldRounds l.fold).length - (skMidTail logN index (A + l.fold) l m).length))
      (by omega) (by omega)
    rw [levelsKnown.c0.price_eq]
    simp only [List.length_cons, show rest.length + 1 < rest.length + 1 + 1 by omega, ↓reduceIte,
      loop_eq] at *
    split <;> kit_omega [dec_atoms]

/-- **The rounds known from the body skeleton's length**, at an admissible stack and rate. -/
theorem bodyKnownS_price_le {skLen μ ρ n : ℕ} (hadm : Whir.Admissible μ ρ) (hs : skLen < 2 ^ 64)
    (hn : n < 2 ^ 64) : bodyKnownSC.price skLen μ ρ n ≤ 20000000 := by
  obtain ⟨-, -, cfg, hcfg, hlen, -, hsm, hsum, -⟩ := ladder_facts hadm
  have hμ : μ ≤ 30 := hadm.2.1
  have := ladder_le hadm
  have hw := skWhir_le hadm
  have hwl := skWhir_length hadm
  have := (length_le (skWhir μ ρ) (by omega)).trans (loop_mono (n' := 2400) hwl le_rfl)
  have := op_le_word (o := .truncatedSubtract) hs (b := (skWhir μ ρ).length) (by omega)
  have := op_le_word (o := .truncatedSubtract) hn (b := skLen - (skWhir μ ρ).length) (by omega)
  have := levelsKnown_price_le (logN := μ) (by omega) 0 0 cfg
    (n - (skLen - (skWhir μ ρ).length)) hsm (by omega) (by omega) (by omega)
  rw [bodyKnownSC.price_eq, hcfg]
  simp only [loop_eq] at *
  kit_omega [dec_atoms]

end Known

end

end LeanVM.Ram.Price.Ext

module

public import LeanVM.Ram.Price.Decoder.LinkWalkSkel
import LeanVM.Guest.DecodeR.BytesLength
import LeanVM.Ram.Price.Decoder.LinkWalkOpen
import LeanVM.Ram.Price.Decoder.LinkConst
import LeanVM.Ram.Price.Decoder.LinkKit
public import LeanVM.Ram.Decoder.CompiledSigs

/-!
# The decoder compiled: a child's walk

The walk of the deferring verifier's skeleton over what a child's frame read (`skelBytesK`,
`Ram/Decoder/CompiledWalk.lean`) within its bound, on a skeleton that fits (`SkelFit`) and openings whose
leaves have at most `128` words and positions below `2^64`, at most `512` in all
(**`skelBytesK_price_le`**): `7000` an operation, `20000` a commitment, `60000` an opening's
operation, and for the `N` openings read, `926000` each (its part of the pruned bytes: its row and
a sibling a level) and `1300·N²` for the scans that find each position's leaf and first opening.
**`readOutK_price_le`**: a child's walk, its skeleton built from the bytecode's length.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Guest.DecodeR

@[expose] public section

/-! ## The walk's parts -/

/-- A word's twenty-four bytes before a tail. -/
theorem eBytesOnto_price (x : E) (tl : Bytes) : eBytesOntoC.price x tl ≤ 2800 := by
  rw [eBytesOntoC.price_eq]
  simp only [wordBytesOnto_price]
  link_norm
  omega

/-- A root's thirty-two bytes, from its halves, before a tail. -/
theorem rootBytesOnto_price (x0 x1 : E) (tl : Bytes) : rootBytesOntoC.price x0 x1 tl ≤ 3800 := by
  rw [rootBytesOntoC.price_eq]
  simp only [wordBytesOnto_price]
  link_norm
  omega

/-- A digest of its two halves (`digestFromHalves`). -/
theorem digestFromHalves_le (p : E × E) :
    Auto.LeanVM.Protocol.KeccakHash.digestFromHalves.c0.price p ≤ 500 := by
  rw [Auto.LeanVM.Protocol.KeccakHash.digestFromHalves.c0.price_eq]
  link_norm
  omega

/-- The openings read, over the phases. -/
def openCount (os : List (List Opening)) : ℕ := (os.map List.length).sum

/-- What the walk reads of the openings: leaves of at most `128` words, positions below
`2^64`. -/
def OpeningsFit (os : List (List Opening)) : Prop :=
  ∀ phase ∈ os, ∀ o ∈ phase, o.leaf.length ≤ 128 ∧ o.leafIndex < 2 ^ 64

/-- What the walk reads of the roots: heights at most `28`, rows at most `64`. -/
def RootsFit (roots : List (Digest256 × ℕ × ℕ × ℕ)) : Prop :=
  ∀ x ∈ roots, x.2.1 ≤ 28 ∧ x.2.2.2 ≤ 64

/-- **A phase's pruned bytes put before the back**, against a root of height at most `28` and
row at most `64`. -/
theorem phasePruned_price_le {h r : ℕ} (hh : h ≤ 28) (hr : r ≤ 64) (phase : List Opening)
    (hn : phase.length ≤ 512)
    (hp : ∀ o ∈ phase, o.leaf.length ≤ 128 ∧ o.leafIndex < 2 ^ 64) (acc : Bytes) :
    prunedKC.price h r phase acc ≤
      phase.length * 926000 + phase.length * phase.length * 1300 + 20200 := by
  have e1 := prunedK_price_le h r (by omega) (by omega) phase hn (fun o ho ↦ (hp o ho).2)
    (fun o ho ↦ (hp o ho).1) acc
  have h2 := Nat.mul_le_mul_left phase.length
    (show phase.length * 1300 + 327500 + h * 10400 ≤ phase.length * 1300 + 618700 by omega)
  have h3 : phase.length * (phase.length * 1300 + 618700) =
      phase.length * phase.length * 1300 + phase.length * 618700 := by ring
  omega

/-! ## The walk -/

/-- **The walk of a skeleton over the scalars and the openings.** -/
theorem skelBytesK_price_le : ∀ (sk : List Op) (roots : List (Digest256 × ℕ × ℕ × ℕ))
    (xs : List E) (os : List (List Opening)) (acc : Bytes), (∀ op ∈ sk, OpFit op) →
    roots.length + (commitShapes sk).length ≤ 64 → RootsFit roots → OpeningsFit os →
    openCount os ≤ 512 →
      skelBytesKC.price sk roots xs os acc ≤ sk.length * 7000 + (commitShapes sk).length * 20000 +
        (queryShapes sk).length * 60000 + openCount os * 926000 +
        openCount os * openCount os * 1300 + 100
  | [], roots, xs, os, acc, _, _, _, _, _ => by
    rw [skelBytesKC.price_eq]
    simp only [List.length_nil]
    link_norm
    omega
  | op :: sk, roots, xs, os, acc, hop, hc, hr, hos, hN => by
    have hop' : ∀ o ∈ sk, OpFit o := fun o ho ↦ hop o (List.mem_cons_of_mem _ ho)
    have hfit := hop op List.mem_cons_self
    rw [skelBytesKC.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    cases op with
    | read =>
      simp only [cs_read, queryShapes_read] at hc ⊢
      rcases xs with _ | ⟨x, xs⟩
      · simp only []
        link_norm
        omega
      · have ih := skelBytesK_price_le sk roots xs os acc hop' hc hr hos hN
        have e1 := eBytesOnto_price x (skelBytesK sk roots xs os acc)
        simp only []
        link_norm
        omega
    | sample =>
      simp only [cs_sample, queryShapes_sample] at hc ⊢
      have ih := skelBytesK_price_le sk roots xs os acc hop' hc hr hos hN
      link_norm
      omega
    | grind bits =>
      simp only [cs_grind, queryShapes_grind] at hc ⊢
      rcases xs with _ | ⟨x, xs⟩
      · simp only []
        link_norm
        omega
      · have ih := skelBytesK_price_le sk roots xs os acc hop' hc hr hos hN
        have e1 := eBytesOnto_price x (skelBytesK sk roots xs os acc)
        simp only []
        link_norm
        omega
    | commit ht w r =>
      simp only [cs_commit, queryShapes_commit, List.length_cons] at hc ⊢
      rcases xs with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · simp only []
        link_norm
        omega
      · simp only []
        link_norm
        omega
      · have ih := skelBytesK_price_le sk
          (roots ++ [(KeccakHash.digestFromHalves (x0, x1), ht, w, r)]) xs os acc hop'
          (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
          (fun x hx ↦ by
            rcases List.mem_append.1 hx with hx | hx
            · exact hr x hx
            · rw [List.mem_singleton.1 hx]
              exact hfit)
          hos hN
        have e1 := rootBytesOnto_price x0 x1 (skelBytesK sk
          (roots ++ [(KeccakHash.digestFromHalves (x0, x1), ht, w, r)]) xs os acc)
        have e4 := digestFromHalves_le (x0, x1)
        have e5 := append_c0_le roots [(KeccakHash.digestFromHalves (x0, x1), ht, w, r)]
        simp only []
        link_norm
        omega
    | query i dp c =>
      simp only [cs_query, queryShapes_query, List.length_cons] at hc ⊢
      have hi : i ≤ 64 := hfit
      rcases os with _ | ⟨phase, os⟩
      · simp only []
        link_norm
        omega
      · have hos' : OpeningsFit os := fun p hp ↦ hos p (List.mem_cons_of_mem _ hp)
        have hph := hos phase List.mem_cons_self
        have hNe : openCount (phase :: os) = phase.length + openCount os := by
          simp [openCount]
        simp only [hNe] at hN ⊢
        clear hNe
        have hih := fun acc' ↦ skelBytesK_price_le sk roots xs os acc' hop' hc hr hos' (by omega)
        have e0 := getInternal_le roots i (by omega)
        have e0' := loop_mono (c := 0) (c' := 0) (show i ≤ 64 by omega) le_rfl
        have hsq : phase.length * phase.length + openCount os * openCount os ≤
            (phase.length + openCount os) * (phase.length + openCount os) := by nlinarith
        rcases hroot : roots[i]? with _ | ⟨root, h, w, r⟩
        · simp only []
          simp only [loop] at *
          link_norm
          omega
        · obtain ⟨hh, hrr⟩ := hr _ (List.mem_of_getElem? hroot)
          have e2 := phasePruned_price_le hh hrr phase (by omega) hph acc
          have ih := hih (prunedK h r phase acc)
          clear hih
          simp only []
          simp only [loop] at *
          link_norm
          ring_nf at *
          omega

/-- **A child's walk**: the skeleton from the bytecode's length, then the walk over what the
child's frame read, at most `512` openings. -/
theorem readOutK_price_le {n : ℕ} (hn : n < 2 ^ 64) (r : Read) (hos : OpeningsFit r.openings)
    (hN : openCount r.openings ≤ 512) :
    decoderSkelNC.price n r.scalars +
        skelBytesKC.price (decoderSkelN n r.scalars) [] r.scalars r.openings [] ≤
      1031800000 + openCount r.openings * 926000 +
        openCount r.openings * openCount r.openings * 1300 := by
  have hf := decoderSkelN_fit n r.scalars
  have e1 := decoderSkelN_price_le hn r.scalars
  have e2 := skelBytesK_price_le (decoderSkelN n r.scalars) [] r.scalars r.openings [] hf.ops
    (by simpa using hf.commits) (fun x hx ↦ absurd hx List.not_mem_nil) hos hN
  have h1 := Nat.mul_le_mul_right 7000 hf.len
  have h2 := Nat.mul_le_mul_right 20000 hf.commits
  have h3 := Nat.mul_le_mul_right 60000 hf.queries
  omega

end

end LeanVM.Ram.Price.Dec

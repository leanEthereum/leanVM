/-
  LeanVM.Guest.B1.VerifySub.Proof

  What `verify_sub` read of the child proof, off its valuation, the memory and the frame map, and
  the proof's bytes.
-/

module

public import LeanVM.Guest.B1.Whir.Witness
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.DecodeR.Bytes
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.Guest.Value.Bits
import LeanVM.Parameters.Generator

/-!
# The child proof, decoded

`vsPiOf rd σ V` reads what `verify_sub` read of the child proof (`Read`: its scalars and its
openings) off `verify_sub`'s valuation `σ`, the memory `rd` and the
frame map `V`, choosing nothing and computing no hash: the scalars are the memory's words at
`stream` (`σ 25`) up to the cursor handed to `open_stacked` (`σ 1989`, found by comparing
`g`-powers, `cursorLen`), then `open_stacked`'s words, and the openings are `open_stacked`'s
(`open_stacked_osW` at its frame, the specialization read off the dispatch's selector `σ 278`, the
rate off its selector `σ 66`). `vsBytesOf` is the proof's bytes, `DecodeR.decoderBytes` of them.

`wordsAt_eq`, `cursorLen_eq`, `gIdx_eq`: the decoding gives what a run read.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The `n` memory words at `p`, `p·g^k` for `k < n` (`0` where there is none). -/
def wordsAt (rd : Reader) (p : E) (n : ℕ) : List E :=
  (List.range n).map fun k ↦ (rd (p.limb 0 * Parameters.addressOfIndex k)).getD 0

/-- The `n ≤ 2^32` with `q = p·g^n`, the first one (`0` if there is none). -/
def cursorLen (p q : E) : ℕ :=
  ((List.range (2 ^ 32 + 1)).find? fun n ↦ decide (q = p * gen ^ n)).getD 0

/-- The `j < N` with `x = g^j`, the first one (`0` if there is none). -/
def gIdx (N : ℕ) (x : E) : ℕ :=
  ((List.range N).find? fun j ↦ decide (x = ofK (Parameters.addressOfIndex j))).getD 0

/-- The size's index the dispatch selects: the `j < 11` with `x = g^j`. -/
def dispatchIdx (x : E) : ℕ := gIdx 11 x

/-- The rate whose selector is `x`: one plus the `j < 4` with `x = g^j`. -/
def rateOf (x : E) : ℕ := gIdx 4 x + 1

/-- `open_stacked`'s argument words in `verify_sub`. -/
def vsOsArgs (σ : Val) : List E :=
  [σ (.n (val% «verify_sub» "rate_sel")), σ (.n (val% «verify_sub» "nxt[8]@36")), σ (.n (val% «verify_sub» "nxt[9]@36")), σ (.n (val% «verify_sub» "nxt[10]@36")), σ (.n (val% «verify_sub» "nxt[11]@36")), σ (.n (val% «verify_sub» "nxt[12]@36")), σ (.n (val% «verify_sub» "target@136")),
    σ (.n (val% «verify_sub» "x@9")), σ (.n (val% «verify_sub» "x@10")), σ (.n (val% «verify_sub» "g_total")), σ (.n (val% «verify_sub» "sumcheck_target~2")), σ (.n (val% «verify_sub» "sumcheck_target~4")),
    σ (.n (val% «verify_sub» "g_squares"))]

/-- `open_stacked`'s return words in `verify_sub`. -/
def vsOsRets (σ : Val) : List E := [σ (.n (val% «verify_sub» "sumcheck_target")), σ (.n (val% «verify_sub» "point")), σ (.n (val% «verify_sub» "point1")), σ (.n (val% «verify_sub» "inner_total")), σ (.n (val% «verify_sub» "yr_at_tail"))]

/-- What was read of the child proof, given `open_stacked`'s witness function `osW` (size's index,
rate, arguments, returns ↦ stream words, openings). -/
def piOfW (osW : ℕ → ℕ → List E → List E → List E × List (List Opening)) (rd : Reader) (σ : Val) :
    Read :=
  let w := osW (dispatchIdx (σ (.n (val% «verify_sub» "size_sel")))) (rateOf (σ (.n (val% «verify_sub» "rate_sel")))) (vsOsArgs σ) (vsOsRets σ)
  ⟨wordsAt rd (σ (.n (val% «verify_sub» "stream"))) (cursorLen (σ (.n (val% «verify_sub» "stream"))) (σ (.n (val% «verify_sub» "sumcheck_target~2")))) ++ w.1, w.2⟩

/-- `open_stacked`'s witness function at the frame map `V`. -/
def vsOsW (rd : Reader) (V : FrameMap) : ℕ → ℕ → List E → List E → List E × List (List Opening) :=
  fun m r args rets ↦ B1.Whir.open_stacked_osW rd m r (V (B1.Whir.openNames.getD m 0) args rets) V

/-- **What `verify_sub` read of the child proof**, off its valuation, the memory and the frame
map. -/
def vsPiOf (rd : Reader) (σ : Val) (V : FrameMap) : Read := piOfW (vsOsW rd V) rd σ

/-- **The child proof `verify_sub` checks**: the bytes of what it read. -/
def vsBytesOf (bytecode : List K) (rd : Reader) (σ : Val) (V : FrameMap) : Proof :=
  DecodeR.decoderBytes bytecode (vsPiOf rd σ V).scalars (vsPiOf rd σ V).openings

/-! ## The decoding gives what a run read -/

theorem wordsAt_eq {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) :
    wordsAt rd p xs.length = xs := by
  apply List.ext_getElem (by simp [wordsAt])
  intro k h1 h2
  simp only [wordsAt, List.getElem_map, List.getElem_range]
  rw [(h k h2).2]
  rfl

theorem find?_range_unique {N : ℕ} {P : ℕ → Bool} {n : ℕ} (hn : n < N) (hP : P n = true)
    (huniq : ∀ m < N, P m = true → m = n) : (List.range N).find? P = some n := by
  obtain ⟨m, hm⟩ : ∃ m, (List.range N).find? P = some m := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨n, List.mem_range.2 hn, hP⟩)
  have hmP := List.find?_some hm
  have hmN := List.mem_range.1 (List.mem_of_find?_eq_some hm)
  rw [hm, huniq m hmN hmP]

theorem ne_zero_of_load {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) {p : E} {k : ℕ} {v : E}
    (h : LoadHolds L.read p k v) : p ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi, -⟩ := (read_some_iff hκ L _ _).mp h.2
  have : (0 : E).limb 0 = 0 := by simp [limb_zero]
  rw [this, zero_mul] at hi
  exact Parameters.gpow_ne_zero _ hi.symm

theorem cursorLen_eq {p q : E} {n : ℕ} (hp : p ≠ 0) (hq : q = p * gen ^ n) (hn : n ≤ 2 ^ 32) :
    cursorLen p q = n := by
  unfold cursorLen
  rw [find?_range_unique (n := n) (by omega) (by simp [hq]) (fun m hm hP ↦ by
    have e := of_decide_eq_true hP
    rw [hq] at e
    exact gen_pow_inj (by omega) (by omega) (mul_left_cancel₀ hp e).symm)]
  rfl

theorem gIdx_eq {N : ℕ} (hN : N ≤ 2 ^ 32) {x : E} {j : ℕ} (hj : j < N)
    (hx : x = ofK (Parameters.addressOfIndex j)) : gIdx N x = j := by
  unfold gIdx
  rw [find?_range_unique (n := j) hj (by simp [hx]) (fun m hm hP ↦ by
    have e := of_decide_eq_true hP
    rw [hx] at e
    exact (gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega)
      (ofK_injective e)).symm)]
  rfl

theorem dispatchIdx_eq {x : E} {j : ℕ} (hj : j < 11) (hx : x = ofK (Parameters.addressOfIndex j)) :
    dispatchIdx x = j := gIdx_eq (by norm_num) hj hx

theorem rateOf_eq {r : ℕ} (h1 : 1 ≤ r) (h4 : r ≤ 4) : rateOf (B1.Whir.rateSel r) = r := by
  unfold rateOf
  rw [gIdx_eq (x := B1.Whir.rateSel r) (j := r - 1) (by norm_num) (by omega) rfl]
  omega

end
end LeanVM.Guest.B1.VerifySub

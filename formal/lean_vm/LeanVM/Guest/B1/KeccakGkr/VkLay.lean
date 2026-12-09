/-
  LeanVM.Guest.B1.KeccakGkr.VkLay

  `verify_keccak`'s layout on its honest data: its buffers, its caller's words, its arguments and
  its twelve layers placed.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkRun
public import LeanVM.Guest.B1.KeccakGkr.LayerPlaced
public import LeanVM.Guest.B1.KeccakGkr.FlatG
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Keccak.Rmfe

/-!
# `verify_keccak`'s layout

On a `VkData` `D` (`y = τ - 3` pack coordinates):

* `sizes`: the buffers in allocation order: the opening's records (`5` words a record, one per
  pack coordinate from the fourth), the claims' records (`13` of `22` words), the instance's
  equality table (`eqtree` of the instance's first four coordinates, `2 + 4 + 8 + 16`) and the
  segment's (`2`).
* `lin`, `args`: the caller's words (the stream at `curE`, the instance coordinates and the
  segment at `rhoE`, the output and input words' weights at `wtsE`, the opening's point at `zvE`,
  the slices at `slE`, the window tables at `tbE`) and the arguments.
* `lcur k`: layer `k`'s cursor's offset from `curE` (the committed word, then the earlier layers'
  words, `84 + 2y` each).
* `CLk fs B rhoE wtsE k pp`: layer `k`'s claim layout, the records' buffer at `B`: the first claim
  points at the instance's coordinates after the fourth (`rhoE + 4`) and the output words' weights
  (`wtsE`); claim `k + 1` is layer `k`'s next claim, pointing into layer `k`'s buffers, which start
  `fs (layerName (firstOf k))` words after its frame pointer `pp`.
* `recW`: the claims' records: the first claim's (`cw0`), then each layer's next claim's
  (`LayerData.outW`), the layers' frame pointers `fps`.
* `layKid fs B rhoE wtsE curE tbE stream k`: layer `k` as a call of `verify_keccak`
  (`completeAt_flatGB`'s `KidG`): its words `layerLin` at its own frame pointer (the last of the
  frame pointers it is given) and the previous layer's (the one before), its arguments, its result
  `[0, cur·g^|xs|]` and its buffers (`layerBufs`). The layers' tokens are `0` (any token completes a
  layer, `layer_completeAtFBE`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace VkData

variable (D : VkData)

/-- **The buffers' sizes**, in allocation order: the opening's records, the claims' records, the
instance's and the segment's equality tables. -/
def sizes : List ℕ := [5 * (D.τ - 3), 286, 30, 2]

theorem sizes_sum : D.sizes.sum = 318 + 5 * (D.τ - 3) := by
  simp only [sizes, List.sum_cons, List.sum_nil]; omega

/-- Layer `k`'s cursor's offset from `curE`: the committed word, then `84 + 2y` words a layer. -/
def lcur (k : ℕ) : ℕ := 1 + k * (84 + 2 * (D.τ - 3))

/-- **The caller's words**: the stream, the instance coordinates and the segment, the output and
input words' weights, the opening's point, the slices, the window tables. -/
noncomputable def lin (curE rhoE wtsE zvE slE tbE : ℕ) : Main.Layout :=
  [(curE, D.xs), (rhoE, D.inst ++ D.q.1), (wtsE, D.cs ++ D.es), (zvE, D.point), (slE, D.slices),
    (tbE, winTabWords)]

/-- **The arguments.** -/
noncomputable def args (fs0 stream : E) (curE rhoE wtsE zvE slE tbE : ℕ) : List E :=
  [fs0, ptr curE, gen ^ D.τ, ptr rhoE, ptr wtsE, D.inv, D.outv, ptr zvE, ptr slE, ptr tbE, stream]

/-- The first claim's record: its value, `Σ μ = 1`, its point after the instance's fourth
coordinate, the output words' weights, then `μ`. -/
noncomputable def cw0 (rhoE wtsE : ℕ) : List E :=
  [D.c0.value, 1, ptr (rhoE + 4), ptr wtsE, 0, 0] ++ D.c0.mu

/-- Layer `k`'s buffers' base, at its frame pointer `p`. -/
def lb (fs : FnId → ℕ) (k p : ℕ) : ℕ := p + fs (layerName (firstOf k))

/-- Claim `k + 1`'s record: layer `k`'s next claim, pointing into its buffers at `b`. -/
noncomputable def outRec (k b : ℕ) : List E :=
  (D.layer k).outW (firstOf k) (ptr b) (ptr (b + (D.τ - 3) + 44)) (ptr (b + (D.τ - 3) + 33))
    (ptr (b + (D.τ - 3) + 69))

/-- **Layer `k`'s claim layout**, the records at `B`, the previous layer's frame pointer `pp`. -/
noncomputable def CLk (fs : FnId → ℕ) (B rhoE wtsE : ℕ) : ℕ → ℕ → ClaimLay
  | 0, _ => ⟨B, D.cw0 rhoE wtsE, rhoE + 4, wtsE, D.cs, 0, [], 0⟩
  | k + 1, pp =>
    let b := lb fs k pp
    ⟨B + 22 * (k + 1), D.outRec k b, b, b + (D.τ - 3) + 44, (D.layer k).lanes (firstOf k),
      b + (D.τ - 3) + 33, (D.layer k).locPt (firstOf k), b + (D.τ - 3) + 69⟩

/-- **The claims' records**: the first claim's, then each layer's next claim's, the layers at the
frame pointers `fps`. -/
noncomputable def recW (fs : FnId → ℕ) (rhoE wtsE : ℕ) (fps : List ℕ) : List E :=
  D.cw0 rhoE wtsE ++ (List.range 12).flatMap fun k ↦ D.outRec k (lb fs k (fps.getD k 0))

/-- The instance's equality table: `eqKernel` of its first `t` coordinates, `t = 1 .. 4`. -/
noncomputable def eqInstW : List E :=
  (List.range 4).flatMap fun t ↦ eqKernel (D.inst.take (t + 1))

/-- The segment's equality table. -/
noncomputable def eqSegW : List E := eqKernel D.q.1

/-- **Layer `k` as a call**: at the frame pointers `qs` (its own the last, the previous layer's
the one before), its words, arguments, result and buffers. -/
noncomputable def layKid (fs : FnId → ℕ) (B rhoE wtsE curE tbE : ℕ) (stream : E) (k : ℕ) : KidG where
  f := layerName (firstOf k)
  taken := true
  args _ := [0, if k = 0 then D.committed else 0, if k = 0 then word 0 dsObserve else 0,
    ptr (curE + D.lcur k), gen ^ (D.τ - 3), gen ^ ((D.τ - 3) / 8), gen ^ ((D.τ - 3) % 8),
    ptr (B + 22 * k), ptr (B + 22 * (k + 1)), keccakIota D.τ k (D.layer k).c, ptr tbE, stream]
  Lin qs := layerLin (D.layer k) (firstOf k) (D.CLk fs B rhoE wtsE k (qs.dropLast.getLast?.getD 0))
    (curE + D.lcur k) (B + 22 * (k + 1)) tbE (lb fs k (qs.getLast?.getD 0))
  Out qs rets Lout := rets = [0, ptr (curE + D.lcur k) * gen ^ (D.layer k).xs.length] ∧
    Lout = layerBufs (D.layer k) (firstOf k) (ptr (curE + D.lcur k)) (lb fs k (qs.getLast?.getD 0))

/-- The opening's first value: the last claim's, batched with the committed and the input words'. -/
noncomputable def v0 : E := D.L.1.value + D.g.1 * (D.committed + D.g.1 * D.inv)

/-- **The opening's record `j`** (`OpenLoop`'s, `j` rounds after the plain rounds' first four): the
token `0`, the cursor, the claim, `eqEval` of the last claim's point and of the instance's against
the challenges so far. -/
noncomputable def openRec (curE j : ℕ) : List E :=
  let r := plainRun (D.ms.take (4 + j)) D.v0 D.g.2
  [0, ptr (curE + D.lcur 12 + 8 + 2 * j), r.2.1, eqEval (D.L.1.point.take j) (r.1.drop 4),
    eqEval (D.inst.take 4) (r.1.take 4) * eqEval ((D.inst.drop 4).take j) (r.1.drop 4)]

/-- The opening's records, one per pack coordinate from the fourth. -/
noncomputable def openW (curE : ℕ) : List E := (List.range (D.τ - 3)).flatMap (D.openRec curE)

/-- **The buffers' words**, the layers at the frame pointers `fps`. -/
noncomputable def own (fs : FnId → ℕ) (curE rhoE wtsE : ℕ) (fps : List ℕ) : List (List E) :=
  [D.openW curE, D.recW fs rhoE wtsE fps, D.eqInstW, D.eqSegW]

theorem cw0_length (h : D.Ok) (rhoE wtsE : ℕ) : (D.cw0 rhoE wtsE).length = 22 := by
  have h1 := h.1
  have h2 := h.2.2.1
  have hl : (D.inst.take 4).length = 4 := by simp only [inst, List.length_take]; omega
  simp only [cw0, c0, keccakFirstClaim, List.length_append, List.length_cons, List.length_nil,
    eqKernel_length, hl]
  norm_num

theorem outRec_length (k b : ℕ) : (D.outRec k b).length = 22 := by
  simp [outRec, LayerData.outW, LayerData.next, layerClaim, keccakInstanceWeights_length]

theorem own_fit (h : D.Ok) (fs : FnId → ℕ) (curE rhoE wtsE : ℕ) (fps : List ℕ) :
    List.Forall₂ (fun c s ↦ c.length ≤ s) (D.own fs curE rhoE wtsE fps) D.sizes := by
  have h1 := h.1
  have h2 := h.2.2.1
  have hi : ∀ t < 4, (D.inst.take (t + 1)).length = t + 1 := fun t ht ↦ by
    simp only [inst, List.length_take]; omega
  simp only [own, sizes, List.forall₂_cons, List.Forall₂.nil, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [openW, openRec]; omega
  · simp [recW, cw0_length D h, outRec_length]
  · simp only [eqInstW, List.length_flatMap, eqKernel_length]
    rw [show (List.range 4).map (fun t ↦ 2 ^ (D.inst.take (t + 1)).length) = [2, 4, 8, 16] by
      simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil,
        hi 0 (by norm_num), hi 1 (by norm_num), hi 2 (by norm_num), hi 3 (by norm_num)]; rfl]
    norm_num
  · simp [eqSegW, q, Fs.squeezeN, eqKernel_length]

end VkData

end
end LeanVM.Guest.B1.VerifySub

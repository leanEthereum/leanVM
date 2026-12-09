/-
  LeanVM.Guest.B1.Digest.ClaimListComplete

  `claim_list_digest`'s big frame loop evaluated, and the units of cells hashed after each frame.
-/

module

import LeanVM.Guest.B1.Digest.ClaimListCLast
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.claim_list_digest
import LeanVM.Guest.B1.Digest.ClaimListCBig2
import LeanVM.Guest.B1.Digest.ClaimListCBig4
import LeanVM.Guest.B1.Digest.ClaimListCBig5
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Digest.ClaimListCBigDefs
public import LeanVM.Guest.B1.Digest.ClaimListCChk
public import LeanVM.Guest.B1.Digest.LoopComplete
import Mathlib.Tactic.Ring

/-!
# `claim_list_digest`, completely

`grpc_big`: the big frame loop `claim_list_chain_loop0` evaluated (`grpcOk`), from its parts.
`clU a t`: the units of `102` cells hashed after `t` frames. The cells' reads: `readsAt_take'`,
`readsAt_drop'`, `memRun_take`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.B1.Fwd

@[expose] public section

theorem big_split : (splitLoop bigFn.body).isSome = true := by
  have h : (splitLoopR bigFn.body []).isSome = true := by decide +kernel
  rwa [splitLoopR_eq, Option.isSome_map] at h

theorem big_shape : loopShape bigFn fn_idx% «claim_list_chain_loop0» = true := by
  rw [← loopShapeK_eq, bigLA, bigIdx_eq]
  decide +kernel

theorem big_chk : (chk 5 bigFn.body).isSome = true := by decide +kernel

theorem big_c1 : grpcHead bigFn fn_idx% «claim_list_chain_loop0» = true := by
  rw [grpcHead, loopHeadF_eq _ _ big_split, big_shape, big_chk]; rfl

theorem grpc_big : grpcOk bigFn fn_idx% «claim_list_chain_loop0» 136 4648 5464 23 = true := by
  rw [grpcOk, big_c1, big_c2, big_c3, big_c4, big_c5]; rfl

end
end LeanVM.Guest.B1.Digest

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section

variable {rd : Reader}

/-- The claims hashed after `t` frames of a list with `a` big frames, in groups of `17`: eight a
big frame, one a group frame. -/
def clU (a t : ℕ) : ℕ := 8 * min t a + (t - a)

theorem readsAt_take' {p : E} {cells : List E} (hr : ReadsAt rd p cells) (k : ℕ) :
    ReadsAt rd p (cells.take k) := fun i hi => by
  rw [List.getElem_take]; exact hr i (by simp at hi; omega)

theorem readsAt_drop' {p : E} {cells : List E} (hr : ReadsAt rd p cells) (k : ℕ) :
    ReadsAt rd (p * gen ^ k) (cells.drop k) := fun i hi => by
  rw [loadHolds_mul_gen_pow, List.getElem_drop]; exact hr _ (by simp at hi; omega)

theorem memRun_take {p : E} {cells : List E} (hr : ReadsAt rd p cells) {k : ℕ}
    (hk : k ≤ cells.length) : memRun rd p k = cells.take k := by
  rw [readsAt_memRun (readsAt_take' hr k), List.length_take, Nat.min_eq_left hk]

theorem grpc_shapeF {j : ℕ} {f : FnId} {m c0 st0 ep : ℕ}
    (h : grpcOk (coreProgram.getD j default) f m c0 st0 ep = true) :
    loopShapeF (coreProgram.getD j default) f = true := by
  simp only [grpcOk, grpcHead, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1

theorem cl_param (σ : Val) : (Fn.params fn% «claim_list_digest»).map σ = [σ (.n (val% «claim_list_digest» "entries_ptr")), σ (.n (val% «claim_list_digest» "n_g")),
    σ (.n (val% «claim_list_digest» "byte_bits"))] := rfl

end
end LeanVM.Guest.B1.Digest

/-
  Guest.Functions.KeccakGkr.VkCJ

  What the kernel checks of `verify_keccak`'s body as a flat function: its statements, buffers,
  frame runs, calls.
-/

module

public import Guest.Functions.Exact.VkExact
public import Guest.Functions.Tables.FlatAt
public import Guest.Data.NameStrings

/-!
# The body, flat

`vkT = vkPre ++ [.ret vkVs]` (`vkT_pre`, `Exact.VkExact`). `vkPre_kernel`: its statements are
flat, load nothing in a branch, keep three sponge states in frame runs (`vkAddrs`: the segment's
permutation's, handed to the first layer; `gamma`'s, handed to the plain rounds over the pack; the
slices' last, returned), allocate three buffers (`vkAllocs`: the opening's records, `(pack_g·g)^5`
words; the claims' records; the instance's equality table), and dispatch nothing, so its calls
are `vkCalls` (`vkPre_callSF`): the twelve layers, the plain rounds over the pack, the opening's
loop and the plain rounds over the slot.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
open LeanVM.Guest.Memory
open Common.KeccakHash

@[expose] public section

/-- The buffers. -/
def vkAllocs : List (V × (ℕ ⊕ V)) := [(.n 54, .inr (.n 53)), (.n 84, .inl 286), (.n 88, .inl 30)]

/-- The frame runs' pointers and first values. -/
def vkAddrs : List (V × V) :=
  [(.n step0I, .n 68), (.n 668, .n 650), (.n (vkE + 6), .n (slP 715 15))]

/-- Step `s ≥ 1`'s call, from `b`, on the pointer `tok` and the cursor `cur`. -/
def stepCall (s b tok cur : ℕ) : Option V × FnId × List V × List V :=
  let e := iotaSegEnd s (flipsEnd s (b + 6))
  (none, fn_idx% «keccak_layer__L0»,
    [.n tok, .n e, .n (e + 1), .n cur, .n (e + 3), .n 28, .n 42, .n (e + 5), .n (e + 7), .n (e - 1),
      .n 9, .n 10], [.n (e + 8), .n (e + 9)])

/-- **The calls.** -/
def vkCalls : List (Option V × FnId × List V × List V) :=
  [(none, fn_idx% «keccak_layer__L1»,
      [.n step0I, .n 82, .n 83, .n (step0I + 2), .n (step0I + 4), .n 28, .n 42, .n 84, .n (step0I + 6),
        .n (step0I - 1), .n 9, .n 10], [.n (step0I + 7), .n (step0I + 8)]),
    stepCall 1 257 255 256, stepCall 2 288 286 287, stepCall 3 318 316 317, stepCall 4 357 355 356,
    stepCall 5 394 392 393, stepCall 6 433 431 432, stepCall 7 462 460 461, stepCall 8 499 497 498,
    stepCall 9 533 531 532, stepCall 10 572 570 571, stepCall 11 609 607 608,
    (none, fn_idx% «keccak_plain_rounds__L4», [.n 668, .n 644, .n 667, .n 7, .n 9],
      [.n 669, .n 670, .n 671]),
    (some (.n 698), fn_idx% «verify_keccak_loop0», [.n 699, .n 12, .n 54, .n 9, .n 701, .n 695, .n 703], []),
    (none, fn_idx% «keccak_plain_rounds__L6», [.n 709, .n 710, .n 711, .n 708, .n 9],
      [.n 712, .n 713, .n 714])]

theorem vkPre_kernel :
    vkPre.all Stmt.flat = true ∧ vkPre.all noLoadIte = true ∧
    vkPre.filterMap Main.Stmt.addrS = vkAddrs ∧ vkPre.filterMap Main.Stmt.allocSz = vkAllocs ∧
    vkPre.filterMap Main.Stmt.callS = vkCalls := by
  decide +kernel

theorem vk_callSF_of_noDisp (σ : Val) {s : Stmt} (h : vkNoDispB s = true) :
    s.callSF σ = Main.Stmt.callS s := by
  cases s with
  | dispatch x fs args rets => simp [vkNoDispB] at h
  | _ => rfl

theorem vkPre_callSF (σ : Val) : vkPre.filterMap (Stmt.callSF σ) = vkCalls := by
  rw [← vkPre_kernel.2.2.2.2]
  exact List.filterMap_congr fun _ hs ↦
    vk_callSF_of_noDisp σ (List.all_eq_true.mp vkPre_flat.2 _ hs)

theorem vk_loop : coreProgram.loop fn_idx% «verify_keccak» = false := by decide +kernel

end
end LeanVM.Guest.Functions.VerifySub

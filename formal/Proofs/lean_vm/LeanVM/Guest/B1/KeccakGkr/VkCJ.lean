/-
  LeanVM.Guest.B1.KeccakGkr.VkCJ

  What the kernel checks of `verify_keccak`'s body as a flat function: its statements, buffers,
  frame runs, calls.
-/

module

public import LeanVM.Guest.B1.Exact.VkExact
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.Data.NameStrings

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

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- The buffers. -/
def vkAllocs : List (V × (ℕ ⊕ V)) := [(.n 53, .inr (.n 52)), (.n 92, .inl 286), (.n 96, .inl 30)]

/-- The frame runs' pointers and first values. -/
def vkAddrs : List (V × V) :=
  [(.n step0I, .n 67), (.n 633, .n 612), (.n (vkE + 6), .n (slP 680 15))]

/-- Step `s ≥ 1`'s call, from `b`, on the pointer `tok` and the cursor `cur`. -/
def stepCall (s b tok cur : ℕ) : Option V × FnId × List V × List V :=
  let e := iotaSegEnd s (flipsEnd s (b + 6))
  (none, fn_idx% «keccak_layer__L0»,
    [.n tok, .n e, .n (e + 1), .n cur, .n (e + 3), .n 27, .n 41, .n (e + 5), .n (e + 7), .n (e - 1),
      .n 9], [.n (e + 8), .n (e + 9)])

/-- **The calls.** -/
def vkCalls : List (Option V × FnId × List V × List V) :=
  [(none, fn_idx% «keccak_layer__L1»,
      [.n step0I, .n 89, .n 91, .n (step0I + 2), .n (step0I + 4), .n 27, .n 41, .n 92, .n (step0I + 6),
        .n (step0I - 1), .n 9], [.n (step0I + 7), .n (step0I + 8)]),
    stepCall 1 219 217 218, stepCall 2 250 248 249, stepCall 3 280 278 279, stepCall 4 319 317 318,
    stepCall 5 356 354 355, stepCall 6 395 393 394, stepCall 7 424 422 423, stepCall 8 461 459 460,
    stepCall 9 495 493 494, stepCall 10 534 532 533, stepCall 11 571 569 570,
    (none, fn_idx% «keccak_plain_rounds__L4», [.n 633, .n 606, .n 632, .n 7], [.n 634, .n 635, .n 636]),
    (some (.n 663), fn_idx% «verify_keccak_loop0», [.n 664, .n 11, .n 53, .n 666, .n 660, .n 668], []),
    (none, fn_idx% «keccak_plain_rounds__L6», [.n 674, .n 675, .n 676, .n 673], [.n 677, .n 678, .n 679])]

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
end LeanVM.Guest.B1.VerifySub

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
  [(.n step0I, .n 67), (.n 679, .n 658), (.n (vkE + 6), .n (slP 726 15))]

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
    stepCall 1 265 263 264, stepCall 2 296 294 295, stepCall 3 326 324 325, stepCall 4 365 363 364,
    stepCall 5 402 400 401, stepCall 6 441 439 440, stepCall 7 470 468 469, stepCall 8 507 505 506,
    stepCall 9 541 539 540, stepCall 10 580 578 579, stepCall 11 617 615 616,
    (none, fn_idx% «keccak_plain_rounds__L4», [.n 679, .n 652, .n 678, .n 7], [.n 680, .n 681, .n 682]),
    (some (.n 709), fn_idx% «verify_keccak_loop0», [.n 710, .n 11, .n 53, .n 712, .n 706, .n 714], []),
    (none, fn_idx% «keccak_plain_rounds__L6», [.n 720, .n 721, .n 722, .n 719], [.n 723, .n 724, .n 725])]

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

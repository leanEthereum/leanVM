/-
  LeanVM.Guest.B1.KeccakGkr.VkCJ

  What the kernel checks of `verify_keccak`'s body as a flat function: its statements, buffers,
  frame runs, calls.
-/

module

public import LeanVM.Guest.B1.Exact.VkExact
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_keccak»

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

set_option guest.valFn "verify_keccak"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- The buffers. -/
def vkAllocs : List (V × (ℕ ⊕ V)) := [(.n v% "rounds", .inr (.n v% "rounds~4")), (.n v% "claims", .inl 286),
    (.n v% "inst_tree", .inl 30)]

/-- The frame runs' pointers and first values. -/
def vkAddrs : List (V × V) :=
  [(.n step0I, .n v% "seg_run"), (.n v% "fs0@13~4", .n v% "gamma_run"), (.n (vkE + 6), .n (slP v% "slice" 15))]

/-- Step `s ≥ 1`'s call. -/
def stepCall (s : ℕ) : Option V × FnId × List V × List V :=
  let b := stepB s
  let e := iotaSegEnd s (flipsEnd s (b + 6))
  (none, fn_idx% «keccak_layer__L0»,
    [.n (b - 2), .n e, .n (e + 1), .n (b - 1), .n (e + 3), .n v% "step_g@2", .n v% "rem_g@3", .n (e + 5), .n (e + 7),
      .n (e - 1),
      .n v% "stream"], [.n (e + 8), .n (e + 9)])

/-- **The calls.** -/
def vkCalls : List (Option V × FnId × List V × List V) :=
  [(none, fn_idx% «keccak_layer__L1»,
      [.n step0I, .n v% "committed_cell[0]", .n v% "committed_cell[1]", .n (step0I + 2), .n (step0I + 4),
        .n v% "step_g@2", .n v% "rem_g@3", .n v% "claims", .n (step0I + 6),
        .n (step0I - 1), .n v% "stream"], [.n (step0I + 7), .n (step0I + 8)])] ++
  (List.range' 1 11).map stepCall ++
  [(none, fn_idx% «keccak_plain_rounds__L4», [.n v% "fs0@13~4", .n v% "cursor@13", .n v% "value@1", .n v% "z_vals"],
      [.n v% "fs0@13", .n v% "cursor@14", .n v% "value@2"]),
    (some (.n v% "s45#1"), fn_idx% «verify_keccak_loop0», [.n v% "s45#2", .n v% "pack_g", .n v% "rounds",
        .n v% "s45#4", .n v% "last_point", .n v% "s45#6"], []),
    (none, fn_idx% «keccak_plain_rounds__L6», [.n v% "opened_fs", .n v% "sp@2~4", .n v% "opened_value",
        .n v% "slot_z"], [.n v% "slot_fs", .n v% "slot_cursor", .n v% "final_claim"])]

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

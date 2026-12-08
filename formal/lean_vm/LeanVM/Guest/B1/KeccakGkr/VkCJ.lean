/-
  LeanVM.Guest.B1.KeccakGkr.VkCJ

  What the kernel checks of `verify_keccak`'s body as a flat function: its statements, buffers,
  calls.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.Tables.FlatAt
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak
import LeanVM.Guest.KernelLit
import LeanVM.Guest.StmtsAppend

/-!
# The body, flat

`vkT = vkPre ++ [.ret vkVs]` (`vkT_pre`). `vkPre_kernel`: its statements are flat, it takes no
frame addresses, its five buffers (`vkAllocs`: `r_word`, `claims`, `mu_tree`, `word_tree`,
`low_tree`); it dispatches nothing, so its calls are `vkCalls` (`vkPre_callSF`): the first layer
(`step0Call`), the twenty-three later ones (`stepsLCalls`), the two plain rounds and the copy loop.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The check and the copy of the claim's point, the return aside. -/
def vkFinPre : List Stmt := vkFinT.dropLast

/-- The returned values. -/
def vkVs : List V :=
  [.n (val% «verify_keccak» "s59#0"), .n (val% «verify_keccak» "s59#0" + 1), .n (val% «verify_keccak» "s59#0" + 2),
    .n (val% «verify_keccak» "s59#0" + 3), .n (val% «verify_keccak» "s59#0" + 4), .n (val% «verify_keccak» "s59#0[5]")]

/-- The body but its return. -/
def vkPre : List Stmt := vkHeadT ⧺ vkWordT ⧺ vkFirstT ⧺ vkStepsT ⧺ vkInT ⧺ vkFinPre

open LeanVM.Guest.KernelLit in
kernel_rfl vkFinT_pre : vkFinT = vkFinPre ⧺ [.ret vkVs]

theorem vkT_pre : vkT = vkPre ⧺ [.ret vkVs] := by
  rw [vkT, vkPre, vkFinT_pre]; simp only [List.append_assoc]

/-- The buffers. -/
def vkAllocs : List (V × (ℕ ⊕ V)) :=
  [(.n (val% «verify_keccak» "r_word"), .inl 6), (.n (val% «verify_keccak» "claims"), .inl 550),
    (.n (val% «verify_keccak» "mu_tree"), .inl 30), (.n (val% «verify_keccak» "word_tree"), .inl 126),
    (.n (val% «verify_keccak» "low_tree"), .inl 30)]

/-- Not a dispatch. -/
def vkNoDispB : Stmt → Bool
  | .dispatch .. => false
  | _ => true

/-- The first step's call from `b` (`step0T`). -/
def step0Call (b : ℕ) : Option V × FnId × List V × List V :=
  let B := iota0V b + 1
  (none, fn_idx% «keccak_layer__L1»,
    cap5 (val% «verify_keccak» "nxt[8]@6") ++
      layerArgs (val% «verify_keccak» "cursor@1") (val% «verify_keccak» "claims") (B + 1) (iota0V b),
    (List.range 6).map fun j ↦ .n (B + 2 + j))

/-- A later step's call from `b` (`stepLT`). -/
def stepLCall (s b : ℕ) : Option V × FnId × List V × List V :=
  let B := iotaLV s b + 1
  (none, fn_idx% «keccak_layer__L0», cap5 (b - 6) ++ layerArgs (b - 1) (B + 1) (B + 3) (iotaLV s b),
    (List.range 6).map fun j ↦ .n (B + 4 + j))

/-- The calls of `stepsLT`. -/
def stepsLCalls : ℕ → ℕ → ℕ → List (Option V × FnId × List V × List V)
  | 0, _, _ => []
  | k + 1, s, b => stepLCall s b :: stepsLCalls k (s + 1) (stepLEnd s b)

/-- The pack's plain rounds' call. -/
def plain4Call : Option V × FnId × List V × List V :=
  (none, fn_idx% «keccak_plain_rounds__L4»,
    cap5 (val% «verify_keccak» "fs0@25") ++ [.n (val% «verify_keccak» "cursor@25"), .n (val% «verify_keccak» "s36#7"),
      .n (val% «verify_keccak» "in_point"), .n (val% «verify_keccak» "tabs")],
    (List.range 7).map fun j ↦ .n (val% «verify_keccak» "fs0@26" + j))

/-- The slot's plain rounds' call. -/
def plain5Call : Option V × FnId × List V × List V :=
  (none, fn_idx% «keccak_plain_rounds__L5»,
    cap5 (val% «verify_keccak» "fs0@26") ++ [.n (val% «verify_keccak» "cursor@26"), .n (val% «verify_keccak» "low_value"),
      .n (val% «verify_keccak» "in_slot"), .n (val% «verify_keccak» "tabs")],
    (List.range 7).map fun j ↦ .n (val% «verify_keccak» "fs0@27" + j))

/-- The copy loop's call: the last claim's point into `in_point·g^4`. -/
def copyCall : Option V × FnId × List V × List V :=
  (some (.n (val% «verify_keccak» "s58#1")), fn_idx% «verify_keccak_loop0»,
    [.n (val% «verify_keccak» "s58#2"), .n (val% «verify_keccak» "pack_g"), .n (val% «verify_keccak» "s58#4"),
      .n (val% «verify_keccak» "last_point")], [])

/-- **The calls.** -/
def vkCalls : List (Option V × FnId × List V × List V) :=
  [step0Call (val% «verify_keccak» "iota@1~0")] ++
    stepsLCalls 23 1 (val% «verify_keccak» "claim_flips@1") ++
    [plain4Call, plain5Call, copyCall]

theorem vkPre_kernel :
    vkPre.all Stmt.flat = true ∧ vkPre.filterMap Main.Stmt.addrS = [] ∧
    vkPre.filterMap Main.Stmt.allocSz = vkAllocs ∧ vkPre.all vkNoDispB = true ∧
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
    vk_callSF_of_noDisp σ (List.all_eq_true.mp vkPre_kernel.2.2.2.1 _ hs)

theorem vkPre_disp (σ : Val) : ∀ s ∈ vkPre, DispOk σ s := by
  intro s hs
  have h := List.all_eq_true.mp vkPre_kernel.2.2.2.1 s hs
  cases s with
  | dispatch x fs args rets => simp [vkNoDispB] at h
  | _ => trivial

theorem stepsLCalls_length : ∀ k s b, (stepsLCalls k s b).length = k
  | 0, _, _ => rfl
  | k + 1, s, b => by rw [stepsLCalls, List.length_cons, stepsLCalls_length]

theorem vkCalls_length : vkCalls.length = 27 := by
  simp [vkCalls, stepsLCalls_length]

end
end LeanVM.Guest.B1.VerifySub

/-
  Guest.Functions.Whir.InterfaceW

  `open_stacked`'s soundness with its witness named: the stream words and the openings it reads,
  as functions of its valuation and the frame map.
-/

module

public import Guest.Functions.Whir.Interface
public import Guest.Functions.Main.FramesP
public import Zkvm.OpenDecode
public import Guest.Functions.Whir.Split

/-!
# `open_stacked`, its witness named

The witness convention (G6, 2026-10-23, `Functions/Main/Frames.lean`): a witness is a function of the
function's own valuation `σ` and the frame map `V`, reading words only. `open_stacked`'s witness
`osW rd m r σ V` at the size `m` and the rate `r` is the stream words at the cursor `σ 10` and the openings, one phase
per level, read off the frames of its `level_queries` dispatches' `opening_queries` calls and the
caps' cells; it is defined with the template of the body (`Whir/Witness.lean`).

`OpenOutW`: what a call establishes, at given words and openings, the openings of each level
agreeing where they meet (`PhaseAgrees`: the guest ties each opened position's path to the one
before it and covers every sampled query). `open_stacked_sound_w_SpecP P osW`: in the
program `P` (`InterfaceAt.lean`: at `coreProgram`), under a call
relation `C ≤ Rel` unfolding at `V`, a valuation `σ` holding the size's body on the arguments
`[rateSel r, fs0, target, root0, root1, g^placed, cur, tabs, sq]`, the window and split tables
at `tabs`, the exponent table at `sq`, gives
`OpenOutW` at `osW rd (μ - minOpenLog) r σ V`.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Common
  Common.Transcript

@[expose] public section

/-! ## What a call establishes, at given words and openings -/

/-- **What a call establishes, at the words `xs` and the openings `os`**, from the state `S` its
pointer names. -/
def OpenOutW (rd : Reader) (μ r lanes : ℕ) (root : Digest256) (S : KeccakState) (target cur : E)
    (rets : List E) (xs : List E) (os : List (List Opening)) : Prop :=
  ∃ (w : WhirEnd) (s' : Fs) (roots' : List (Digest256 × ℕ × ℕ × ℕ)),
    ReadsAt rd cur xs ∧
    RunsWith (whirOpen μ r target) ⟨S, []⟩ xs os [(root, stackRow μ r lanes)] w s' roots' ∧
    w.point.length = μ ∧
    (∀ phase ∈ os, PhaseAgrees keccak256 phase) ∧
    ∃ pt pt1 : E, rets = [w.target, pt, pt1, w.inner, w.residual] ∧
      ReadsAt rd pt (w.point ++ List.replicate (pointCap - μ) 0) ∧
      ReadsAt rd pt1 (w.point.map (1 + ·) ++ List.replicate (pointCap - μ) 1)

/-! ## The statement -/

/-- **`open_stacked` is sound with its witness `osW`**, in the program `P`: on a reader
`rd` of a memory image of `2^κ` words, `11 ≤ κ ≤ 32` (the query windows' range checks), under a
call relation `C ≤ Rel` unfolding at the frame map `V`, a valuation `σ` holding the body of the
size of `μ` on the rate's selector, the pointer `fs0` naming the state `S`, the claim `target`, the
root's two cells, `g^placed` for the `placed ≤ 2^μ` words stacked, the cursor, the window and split
tables `tabs` and the exponent table at `sq`, returning `rets`, gives `OpenOutW` at the words and
openings `osW rd (μ - minOpenLog) r σ V`, the stack's root committed with the lanes the placed
words fill (`committedLanes placed μ`, which the body pins). -/
def open_stacked_sound_w_SpecP (P : Program)
    (osW : Reader → ℕ → ℕ → Val → FrameMap → List E × List (List Opening)) :
    Prop :=
  ∀ {κ : ℕ}, κ ≤ 32 → winTabBits ≤ κ → ∀ (L : MemoryImage κ) (rd : Reader), rd = L.read →
    ∀ (C : CallRel) (V : FrameMap),
    UnfoldsVP P rd C V →
    CallRel.Le C (P.Rel rd) →
    ∀ (μ r placed : ℕ), minOpenLog ≤ μ → μ ≤ 30 → 1 ≤ r → r ≤ 4 → placed ≤ 2 ^ μ →
      ∀ (root : Digest256) (fs0 : E) (S : KeccakState) (target root0 root1 cur tabs sq : E)
        (rets : List E) (fn : Fn) (σ : Val), PtrOf rd fs0 S → (root0, root1) = digestHalves root →
        WinTabs rd tabs → SplitTabs rd tabs → ExpTables rd sq →
        P.find? (openName μ) = some fn →
        fn.params.map σ = [rateSel r, fs0, target, root0, root1, gen ^ placed, cur, tabs, sq] →
        Stmt.HoldsList C rd σ fn.body False (fun rs ↦ rs = rets) →
        OpenOutW rd μ r (committedLanes placed μ) root S target cur rets
          (osW rd (μ - minOpenLog) r σ V).1 (osW rd (μ - minOpenLog) r σ V).2

end
end LeanVM.Guest.Functions.Whir

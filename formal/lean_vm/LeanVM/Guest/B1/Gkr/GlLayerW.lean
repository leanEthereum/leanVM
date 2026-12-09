/-
  LeanVM.Guest.B1.Gkr.GlLayerW

  A radix-four layer `gkr_layer__L{p}_L{o}` with its combiner as one more parameter, and its
  condition as `vc` computes it for any call relation: `GlLayerW`, which the kernel compares with
  each of the eight bodies.
-/

module

public import LeanVM.Guest.B1.Gkr.GlLayerS
public import LeanVM.Guest.Memory.Fresh
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Vc
import LeanVM.KernelRfl

/-!
# A radix-four layer, its combiner pinned

The combiner `λ` (`.n 20`, `layer_lam`) is a challenge the layer keeps and never stores, so a
valuation its relation gives may hold any word the constraints allow there. `pinLam fn` is `fn` with
`.n 20` as one more parameter, so that a valuation of its relation holds the word given
(`pinLam_val`).

* `GlLayerW C rd p o nm … lam`: `GlLayerV` at the combiner `lam`, its loop's call under `C`;
* `glLayerW_iff`: `gkr_layer__L{p}_L{o}` pinned is `GlLayerW`, `vc` then the kernel compares, for each
  of the eight bodies (`glLayerFn`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- `fn` with the combiner `.n 20` as one more parameter. -/
def pinLam (fn : Fn) : Fn := { fn with params := fn.params ++ [.n 20] }

/-- **A valuation of the pinned body**: the parameters, the combiner, the body. -/
theorem pinLam_val {C : CallRel} {rd : Reader} {fn : Fn} {args : List E} {lam : E} {rets : List E}
    (h : (pinLam fn).Sem C rd (args ++ [lam]) rets) :
    ∃ σ : Val, fn.params.map σ = args ∧ σ (.n 20) = lam ∧
      Stmt.HoldsList C rd σ fn.body False (· = rets) := by
  obtain ⟨σ, hp, hh⟩ := h
  simp only [pinLam, List.map_append, List.map_cons, List.map_nil] at hp
  obtain ⟨h1, h2⟩ := List.append_inj' hp rfl
  exact ⟨σ, h1, List.singleton_injective h2, hh⟩

/-- **`gkr_layer__L{p}_L{o}`'s condition at the combiner `lam`**, its loop `nm` under `C`, as `vc`
computes it. -/
def GlLayerW (C : CallRel) (rd : Reader) (p o : ℕ) (nm : FnId) (layers rounds pts xm xj start tabs lam : E) :
    Prop :=
  let L := layers * sqE (sqE (xj * xj * start) * (xj * xj * start))
  let row := pts * pow40 (xj * gen)
  ∃ t, LoadHolds rd.read L 0 t ∧ ∃ cur, LoadHolds rd.read L 1 cur ∧ 3 ≤ 3 ∧
  ∃ d0 t0, PermV rd [0, 0, 0, 0, 0, 0, 0, 0, 0] t lam d0 t0 ∧
  ∃ v0, LoadHolds rd.read L 2 v0 ∧ ∃ v1, LoadHolds rd.read L 3 v1 ∧
  ∃ v2, LoadHolds rd.read L 4 v2 ∧ ∃ pos, LoadHolds rd.read L 5 pos ∧
  GkLoopV rd cur row row 42 (fun hclaim htok ↦
    LoadHolds rd.read (rounds * pos) 0 htok ∧ LoadHolds rd.read (rounds * pos) 1 (mulG (8 * p) cur) ∧
    LoadHolds rd.read (rounds * pos) 2 hclaim ∧ IsInK (1 + xm) ∧
    (1 + xm ≠ 0 → C nm [1, xm, rounds * pos, mulG (2 * p) row, row * word (2 ^ (42 + 2 * p)) 0, tabs] []) ∧
    ∃ tt, LoadHolds rd.read (rounds * pos * (sqE xm * xm)) 0 tt ∧
    ∃ tcur, LoadHolds rd.read (rounds * pos * (sqE xm * xm)) 1 tcur ∧
    ∃ tclaim, LoadHolds rd.read (rounds * pos * (sqE xm * xm)) 2 tclaim ∧
    GkLoopV rd tcur (mulG (2 * p) row * sqE (sqE (sqE xm)))
      (row * word (2 ^ (42 + 2 * p)) 0 * sqE (sqE (sqE xm))) 0
      (fun c t ↦ oddPad rd o (row * word (2 ^ (42 + 2 * p)) 0 * sqE (sqE (sqE xm)))
        (GlKidsV rd o L row pos xm lam tcur c t)) 0 (2 - o) tclaim tt)
    0 (2 * p) (v0 + lam * (v1 + lam * v2)) t0

/-- `gkr_layer__L{p}_L{o}`'s body. -/
noncomputable def glLayerFn : ℕ → ℕ → Fn
  | 0, 0 => fn% «gkr_layer__L0_L0»
  | 1, 0 => fn% «gkr_layer__L1_L0»
  | 2, 0 => fn% «gkr_layer__L2_L0»
  | 3, 0 => fn% «gkr_layer__L3_L0»
  | 0, _ => fn% «gkr_layer__L0_L1»
  | 1, _ => fn% «gkr_layer__L1_L1»
  | 2, _ => fn% «gkr_layer__L2_L1»
  | _, _ => fn% «gkr_layer__L3_L1»

private theorem glLayerW_iff00 (C : CallRel) (rd : Reader) (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (fn% «gkr_layer__L0_L0»)).Sem C rd
      ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd 0 0 fn_idx% «gkr_layer__L0_L0_loop0» layers rounds pts xm xj start tabs lam := by
  simp only [List.cons_append, List.nil_append]
  unfold pinLam
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLayerW_iff10 (C : CallRel) (rd : Reader) (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (fn% «gkr_layer__L1_L0»)).Sem C rd
      ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd 1 0 fn_idx% «gkr_layer__L1_L0_loop0» layers rounds pts xm xj start tabs lam := by
  simp only [List.cons_append, List.nil_append]
  unfold pinLam
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLayerW_iff20 (C : CallRel) (rd : Reader) (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (fn% «gkr_layer__L2_L0»)).Sem C rd
      ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd 2 0 fn_idx% «gkr_layer__L2_L0_loop0» layers rounds pts xm xj start tabs lam := by
  simp only [List.cons_append, List.nil_append]
  unfold pinLam
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLayerW_iff30 (C : CallRel) (rd : Reader) (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (fn% «gkr_layer__L3_L0»)).Sem C rd
      ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd 3 0 fn_idx% «gkr_layer__L3_L0_loop0» layers rounds pts xm xj start tabs lam := by
  simp only [List.cons_append, List.nil_append]
  unfold pinLam
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLayerW_iff01 (C : CallRel) (rd : Reader) (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (fn% «gkr_layer__L0_L1»)).Sem C rd
      ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd 0 1 fn_idx% «gkr_layer__L0_L1_loop0» layers rounds pts xm xj start tabs lam := by
  simp only [List.cons_append, List.nil_append]
  unfold pinLam
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLayerW_iff11 (C : CallRel) (rd : Reader) (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (fn% «gkr_layer__L1_L1»)).Sem C rd
      ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd 1 1 fn_idx% «gkr_layer__L1_L1_loop0» layers rounds pts xm xj start tabs lam := by
  simp only [List.cons_append, List.nil_append]
  unfold pinLam
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLayerW_iff21 (C : CallRel) (rd : Reader) (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (fn% «gkr_layer__L2_L1»)).Sem C rd
      ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd 2 1 fn_idx% «gkr_layer__L2_L1_loop0» layers rounds pts xm xj start tabs lam := by
  simp only [List.cons_append, List.nil_append]
  unfold pinLam
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

private theorem glLayerW_iff31 (C : CallRel) (rd : Reader) (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (fn% «gkr_layer__L3_L1»)).Sem C rd
      ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd 3 1 fn_idx% «gkr_layer__L3_L1_loop0» layers rounds pts xm xj start tabs lam := by
  simp only [List.cons_append, List.nil_append]
  unfold pinLam
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

/-- **A layer's pinned body is its condition.** -/
theorem glLayerW_iff (p o : ℕ) (hp : p < 4) (ho : o < 2) (C : CallRel) (rd : Reader)
    (layers rounds pts xm xj start gmu tabs stream lam : E) :
    (pinLam (glLayerFn p o)).Sem C rd ([layers, rounds, pts, xm, xj, start, gmu, tabs, stream] ++ [lam]) [] ↔
      GlLayerW C rd p o (glLoopName p o) layers rounds pts xm xj start tabs lam :=
  match p, o, hp, ho with
  | 0, 0, _, _ => glLayerW_iff00 C rd layers rounds pts xm xj start gmu tabs stream lam
  | 1, 0, _, _ => glLayerW_iff10 C rd layers rounds pts xm xj start gmu tabs stream lam
  | 2, 0, _, _ => glLayerW_iff20 C rd layers rounds pts xm xj start gmu tabs stream lam
  | 3, 0, _, _ => glLayerW_iff30 C rd layers rounds pts xm xj start gmu tabs stream lam
  | 0, 1, _, _ => glLayerW_iff01 C rd layers rounds pts xm xj start gmu tabs stream lam
  | 1, 1, _, _ => glLayerW_iff11 C rd layers rounds pts xm xj start gmu tabs stream lam
  | 2, 1, _, _ => glLayerW_iff21 C rd layers rounds pts xm xj start gmu tabs stream lam
  | 3, 1, _, _ => glLayerW_iff31 C rd layers rounds pts xm xj start gmu tabs stream lam

/-- `gkr_layer__L{p}_L{o}` is `glLayerFn p o`. -/
theorem glLayerFn_find (p o : ℕ) (hp : p < 4) (ho : o < 2) :
    coreProgram.find? (glLayerName p o) = some (glLayerFn p o) :=
  match p, o, hp, ho with
  | 0, 0, _, _ => coreProgram_find?_nth (j := idx% «gkr_layer__L0_L0») (f := fn% «gkr_layer__L0_L0»)
      (by kernel_rfl) (by kernel_rfl)
  | 1, 0, _, _ => coreProgram_find?_nth (j := idx% «gkr_layer__L1_L0») (f := fn% «gkr_layer__L1_L0»)
      (by kernel_rfl) (by kernel_rfl)
  | 2, 0, _, _ => coreProgram_find?_nth (j := idx% «gkr_layer__L2_L0») (f := fn% «gkr_layer__L2_L0»)
      (by kernel_rfl) (by kernel_rfl)
  | 3, 0, _, _ => coreProgram_find?_nth (j := idx% «gkr_layer__L3_L0») (f := fn% «gkr_layer__L3_L0»)
      (by kernel_rfl) (by kernel_rfl)
  | 0, 1, _, _ => coreProgram_find?_nth (j := idx% «gkr_layer__L0_L1») (f := fn% «gkr_layer__L0_L1»)
      (by kernel_rfl) (by kernel_rfl)
  | 1, 1, _, _ => coreProgram_find?_nth (j := idx% «gkr_layer__L1_L1») (f := fn% «gkr_layer__L1_L1»)
      (by kernel_rfl) (by kernel_rfl)
  | 2, 1, _, _ => coreProgram_find?_nth (j := idx% «gkr_layer__L2_L1») (f := fn% «gkr_layer__L2_L1»)
      (by kernel_rfl) (by kernel_rfl)
  | 3, 1, _, _ => coreProgram_find?_nth (j := idx% «gkr_layer__L3_L1») (f := fn% «gkr_layer__L3_L1»)
      (by kernel_rfl) (by kernel_rfl)

/-- A layer's parameters are `.n 0, …, .n 8`, and neither `x_j` (`.n 4`) nor the combiner (`.n 20`) is a
temporary of its body. -/
theorem glLayerFn_vals : ∀ p < 4, ∀ o < 2,
    (glLayerFn p o).params = [.n 0, .n 1, .n 2, .n 3, .n 4, .n 5, .n 6, .n 7, .n 8] ∧
    (Memory.Stmt.tmpsList (glLayerFn p o).body).contains (.n 4) = false ∧
    (Memory.Stmt.tmpsList (glLayerFn p o).body).contains (.n 20) = false := by
  decide +kernel

end
end LeanVM.Guest.B1.Tables

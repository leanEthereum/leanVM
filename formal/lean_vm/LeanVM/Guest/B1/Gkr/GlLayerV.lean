/-
  LeanVM.Guest.B1.Gkr.GlLayerV

  A radix-four layer `gkr_layer__L{p}_L{o}` as `vc` computes its condition: `GlLayerV p o`, which
  the kernel compares with each of the eight bodies.
-/

module

public import LeanVM.Guest.B1.Sumcheck.Gkr
public import LeanVM.Guest.B1.Fs.Steps
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Vc
import LeanVM.Guest.ValRef
import LeanVM.KernelRfl

/-!
# A radix-four layer's condition

`gkr_layer(layers, rounds, gkr_pts, x_m, x_j, start_g, stream)` at `par = p`,
`odd = o` (`guests/lean_ethereum.py`): the layer's slot `layers·(x_j^2·start_g)^6` (a pointer to
the sponge's state, cursor, three values, round position), the combiner squeezed from the five
words loaded through the pointer (`PermFrom` over zeros), the claim `v0 + λ (v1 + λ v2)`; `2p`
rounds (`GkLoopV`, eq factors at the point row `gkr_pts·(x_j·g)^40`, challenges `42` cells on), a
pointer to their last state stored in the head record `rounds·pos`; the loop called from `1` below
`x_m` (`glLoopName p o`); the last record `head·x_m^3` read and its `2 - o` rounds run (eq factors
at `qrow·x_m^8`, challenges at `nqrow·x_m^8`), at an odd `o` a zero after them; the twelve children
read, absorbed four a permutation, checked against the claim, the two coordinates `y0, y1`
squeezed into the next row's cells `0`, `1`, and the next slot (`12` words on) written: a pointer
to the last state, the cursor, the three trees' values at `(y0, y1)` and the position
`pos·(x_m·g)^3`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A square, as the guest multiplies it. -/
def sqE (x : E) : E := x * x

/-- `x^40` (`MU_CAP`) as the guest computes it. -/
def pow40 (x : E) : E := sqE (sqE (sqE (sqE (sqE x) * x)))

/-- A word times `g^k`, the factor left out at `k = 0`. -/
def mulG : ℕ → E → E
  | 0, x => x
  | k, x => x * word (2 ^ k) 0

/-- At an odd `o`, the zero after the last challenges. -/
def oddPad (rd : Reader) (o : ℕ) (ntpt : E) (P : Prop) : Prop :=
  match o with
  | 1 => LoadHolds rd ntpt 1 0 ∧ P
  | _ => P

/-- A tree's value at `(y0, y1)` from its four children. -/
def glVal (e0 e1 e2 e3 y0 y1 : E) : E :=
  e0 + y0 * (e0 + e1) + y1 * (e0 + y0 * (e0 + e1) + (e2 + y0 * (e2 + e3)))

/-- The layer's tail past its rounds, as `vc` computes it: the children at `tcur[b ..]`, each with
its hinted top limb, absorbed four a permutation from the state `ST` the last round wrote, the
check of the claim `c` against them at the combiner `lam`, `y0` and `y1` squeezed, the next row's
cells and the next slot, its first word a pointer to the last state. -/
def GlKidsV (rd : Reader) (o : ℕ) (L row pos xm lam tt tcur : E) (c : E) (ST : KeccakState) : Prop :=
  ∃ e0, LoadHolds rd tcur (4 * (2 - o)) e0 ∧ ∃ l0, IsInK l0 ∧ IsInK l0 ∧
  ∃ e1, LoadHolds rd tcur (4 * (2 - o) + 1) e1 ∧ ∃ l1, IsInK l1 ∧ IsInK l1 ∧
  ∃ e2, LoadHolds rd tcur (4 * (2 - o) + 2) e2 ∧ ∃ l2, IsInK l2 ∧ IsInK l2 ∧
  ∃ e3, LoadHolds rd tcur (4 * (2 - o) + 3) e3 ∧ ∃ l3, IsInK l3 ∧ IsInK l3 ∧
  PermFrom rd tt (scalarRate [e0, e1, e2, e3] [l0, l1, l2, l3] dsObserve ++ List.replicate 0 0) (some ST) fun K0 ↦
  ∃ e4, LoadHolds rd tcur (4 * (2 - o) + 4) e4 ∧ ∃ l4, IsInK l4 ∧ IsInK l4 ∧
  ∃ e5, LoadHolds rd tcur (4 * (2 - o) + 5) e5 ∧ ∃ l5, IsInK l5 ∧ IsInK l5 ∧
  ∃ e6, LoadHolds rd tcur (4 * (2 - o) + 6) e6 ∧ ∃ l6, IsInK l6 ∧ IsInK l6 ∧
  ∃ e7, LoadHolds rd tcur (4 * (2 - o) + 7) e7 ∧ ∃ l7, IsInK l7 ∧ IsInK l7 ∧
  PermFrom rd tt (scalarRate [e4, e5, e6, e7] [l4, l5, l6, l7] dsObserve ++ List.replicate 0 0) (some K0) fun K1 ↦
  ∃ e8, LoadHolds rd tcur (4 * (2 - o) + 8) e8 ∧ ∃ l8, IsInK l8 ∧ IsInK l8 ∧
  ∃ e9, LoadHolds rd tcur (4 * (2 - o) + 9) e9 ∧ ∃ l9, IsInK l9 ∧ IsInK l9 ∧
  ∃ e10, LoadHolds rd tcur (4 * (2 - o) + 10) e10 ∧ ∃ l10, IsInK l10 ∧ IsInK l10 ∧
  ∃ e11, LoadHolds rd tcur (4 * (2 - o) + 11) e11 ∧ ∃ l11, IsInK l11 ∧ IsInK l11 ∧
  c + (e0 * e1 * e2 * e3 + lam * (e4 * e5 * e6 * e7 + lam * (e8 * e9 * e10 * e11 + lam * 0))) = 0 ∧
  PermFrom rd tt (scalarRate [e8, e9, e10, e11] [l8, l9, l10, l11] dsObserve ++ List.replicate 0 0) (some K1) fun Y0 ↦
  PermFrom rd tt (tagRate []) (some Y0) fun Y1 ↦
  LoadHolds rd row 40 (chCells Y0) ∧ LoadHolds rd row 41 (chCells Y1) ∧
  RetRun rd Y1 fun k ↦ LoadHolds rd L 12 k ∧
  LoadHolds rd L 13 (tcur * word (2 ^ (4 * (2 - o) + 12)) 0) ∧
  LoadHolds rd L 14 (glVal e0 e1 e2 e3 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd L 15 (glVal e4 e5 e6 e7 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd L 16 (glVal e8 e9 e10 e11 (chCells Y0) (chCells Y1)) ∧
  LoadHolds rd L 17 (pos * (sqE (xm * gen) * (xm * gen))) ∧ True

/-- **`gkr_layer__L{p}_L{o}`'s condition**, its loop `nm`, as `vc` computes it. -/
def GlLayerV (rd : Reader) (p o : ℕ) (nm : FnId) (layers rounds pts xm xj start : E) : Prop :=
  let L := layers * sqE (sqE (xj * xj * start) * (xj * xj * start))
  let row := pts * pow40 (xj * gen)
  ∃ t, LoadHolds rd L 0 t ∧
  PermFrom rd t (tagRate []) none fun S0 ↦
  ∃ cur, LoadHolds rd L 1 cur ∧
  ∃ v0, LoadHolds rd L 2 v0 ∧ ∃ v1, LoadHolds rd L 3 v1 ∧
  ∃ v2, LoadHolds rd L 4 v2 ∧ ∃ pos, LoadHolds rd L 5 pos ∧
  GkLoopV rd t cur row row 42 (fun hclaim SH ↦ RetRun rd SH fun htok ↦
    LoadHolds rd (rounds * pos) 0 htok ∧ LoadHolds rd (rounds * pos) 1 (mulG (8 * p) cur) ∧
    LoadHolds rd (rounds * pos) 2 hclaim ∧ IsInK (1 + xm) ∧
    (1 + xm ≠ 0 → coreProgram.Rel rd nm [1, xm, rounds * pos, mulG (2 * p) row,
      row * word (2 ^ (42 + 2 * p)) 0] []) ∧
    ∃ tt, LoadHolds rd (rounds * pos * (sqE xm * xm)) 0 tt ∧
    ∃ tcur, LoadHolds rd (rounds * pos * (sqE xm * xm)) 1 tcur ∧
    ∃ tclaim, LoadHolds rd (rounds * pos * (sqE xm * xm)) 2 tclaim ∧
    GkLoopV rd tt tcur (mulG (2 * p) row * sqE (sqE (sqE xm)))
      (row * word (2 ^ (42 + 2 * p)) 0 * sqE (sqE (sqE xm))) 0
      (fun c ST ↦ oddPad rd o (row * word (2 ^ (42 + 2 * p)) 0 * sqE (sqE (sqE xm)))
        (GlKidsV rd o L row pos xm (chCells S0) tt tcur c ST)) 0 (2 - o) tclaim none)
    0 (2 * p) (v0 + chCells S0 * (v1 + chCells S0 * v2)) (some S0)

theorem glLayer_iff00 (rd : Reader) (layers rounds pts xm xj start stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L0_L0» [layers, rounds, pts, xm, xj, start, stream] [] ↔
      GlLayerV rd 0 0 fn_idx% «gkr_layer__L0_L0_loop0» layers rounds pts xm xj start := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L0_L0») (f := fn% «gkr_layer__L0_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem glLayer_iff10 (rd : Reader) (layers rounds pts xm xj start stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L1_L0» [layers, rounds, pts, xm, xj, start, stream] [] ↔
      GlLayerV rd 1 0 fn_idx% «gkr_layer__L1_L0_loop0» layers rounds pts xm xj start := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L1_L0») (f := fn% «gkr_layer__L1_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem glLayer_iff20 (rd : Reader) (layers rounds pts xm xj start stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L2_L0» [layers, rounds, pts, xm, xj, start, stream] [] ↔
      GlLayerV rd 2 0 fn_idx% «gkr_layer__L2_L0_loop0» layers rounds pts xm xj start := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L2_L0») (f := fn% «gkr_layer__L2_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem glLayer_iff30 (rd : Reader) (layers rounds pts xm xj start stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L3_L0» [layers, rounds, pts, xm, xj, start, stream] [] ↔
      GlLayerV rd 3 0 fn_idx% «gkr_layer__L3_L0_loop0» layers rounds pts xm xj start := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L3_L0») (f := fn% «gkr_layer__L3_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem glLayer_iff01 (rd : Reader) (layers rounds pts xm xj start stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L0_L1» [layers, rounds, pts, xm, xj, start, stream] [] ↔
      GlLayerV rd 0 1 fn_idx% «gkr_layer__L0_L1_loop0» layers rounds pts xm xj start := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L0_L1») (f := fn% «gkr_layer__L0_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem glLayer_iff11 (rd : Reader) (layers rounds pts xm xj start stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L1_L1» [layers, rounds, pts, xm, xj, start, stream] [] ↔
      GlLayerV rd 1 1 fn_idx% «gkr_layer__L1_L1_loop0» layers rounds pts xm xj start := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L1_L1») (f := fn% «gkr_layer__L1_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem glLayer_iff21 (rd : Reader) (layers rounds pts xm xj start stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L2_L1» [layers, rounds, pts, xm, xj, start, stream] [] ↔
      GlLayerV rd 2 1 fn_idx% «gkr_layer__L2_L1_loop0» layers rounds pts xm xj start := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L2_L1») (f := fn% «gkr_layer__L2_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

theorem glLayer_iff31 (rd : Reader) (layers rounds pts xm xj start stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L3_L1» [layers, rounds, pts, xm, xj, start, stream] [] ↔
      GlLayerV rd 3 1 fn_idx% «gkr_layer__L3_L1_loop0» layers rounds pts xm xj start := by
  rw [rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L3_L1») (f := fn% «gkr_layer__L3_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [word_gen, word_zero, word_one, word_y_sq]
  kernel_rfl

end
end LeanVM.Guest.B1.Tables

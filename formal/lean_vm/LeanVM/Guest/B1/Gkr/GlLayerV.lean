/-
  LeanVM.Guest.B1.Gkr.GlLayerV

  A radix-four layer `gkr_layer__L{p}_L{o}` as `vc` computes its condition: `GlLayerV p o`, which
  the kernel compares with each of the eight bodies.
-/

module

public import LeanVM.Guest.B1.Sumcheck.Gkr
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Vc
import LeanVM.Guest.ValRef
import LeanVM.KernelRfl

/-!
# A radix-four layer's condition

`gkr_layer(layers, rounds, gkr_pts, x_m, x_j, start_g, g_bus_mu, tabs, stream)` at `par = p`,
`odd = o` (`guests/lean_ethereum.py`): the layer's slot `layers·(x_j^2·start_g)^6` (token, cursor,
three values, round position), the combiner squeezed from the slot's token (`PermV` over zeros),
the claim `v0 + λ (v1 + λ v2)`; `2p` rounds (`GkLoopV`, eq factors at the point row
`gkr_pts·(x_j·g)^40`, challenges `42` cells on), stored in the head record `rounds·pos`; the loop
called from `1` below `x_m` (`glLoopName p o`); the last record `head·x_m^3` read and its `2 - o`
rounds run (eq factors at `qrow·x_m^8`, challenges at `nqrow·x_m^8`), at an odd `o` a zero after
them; the twelve children read, absorbed four a permutation, checked against the claim, the
two coordinates `y0, y1` squeezed into the next row's cells `0`, `1`, and the next slot (`12`
words on) written: the token, the cursor, the three trees' values at `(y0, y1)` and the position
`pos·(x_m·g)^3`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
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
  | 1 => LoadHolds rd.read ntpt 1 0 ∧ P
  | _ => P

/-- A tree's value at `(y0, y1)` from its four children. -/
def glVal (e0 e1 e2 e3 y0 y1 : E) : E :=
  e0 + y0 * (e0 + e1) + y1 * (e0 + y0 * (e0 + e1) + (e2 + y0 * (e2 + e3)))

/-- The layer's tail past its rounds, as `vc` computes it: the children at `tcur[b ..]`, their
permutations from the token `t`, the check of the claim `c` against them at the combiner `lam`,
`y0` and `y1`, the next row's cells and the next slot. -/
def GlKidsV (rd : Reader) (o : ℕ) (L row pos xm lam tcur : E) (c t : E) : Prop :=
  ∃ e0, LoadHolds rd.read tcur (4 * (2 - o)) e0 ∧ ∃ e1, LoadHolds rd.read tcur (4 * (2 - o) + 1) e1 ∧
  ∃ e2, LoadHolds rd.read tcur (4 * (2 - o) + 2) e2 ∧ ∃ e3, LoadHolds rd.read tcur (4 * (2 - o) + 3) e3 ∧
  3 ≤ 3 ∧ ∃ k0 k1 k2, PermV rd [e0, word 0 1, e1, word 0 1, e2, word 0 1, e3, word 0 1, 0] t k0 k1 k2 ∧
  ∃ e4, LoadHolds rd.read tcur (4 * (2 - o) + 4) e4 ∧ ∃ e5, LoadHolds rd.read tcur (4 * (2 - o) + 5) e5 ∧
  ∃ e6, LoadHolds rd.read tcur (4 * (2 - o) + 6) e6 ∧ ∃ e7, LoadHolds rd.read tcur (4 * (2 - o) + 7) e7 ∧
  3 ≤ 3 ∧ ∃ k3 k4 k5, PermV rd [e4, word 0 1, e5, word 0 1, e6, word 0 1, e7, word 0 1, 0] k2 k3 k4 k5 ∧
  ∃ e8, LoadHolds rd.read tcur (4 * (2 - o) + 8) e8 ∧ ∃ e9, LoadHolds rd.read tcur (4 * (2 - o) + 9) e9 ∧
  ∃ e10, LoadHolds rd.read tcur (4 * (2 - o) + 10) e10 ∧
  ∃ e11, LoadHolds rd.read tcur (4 * (2 - o) + 11) e11 ∧
  c + (e0 * e1 * e2 * e3 + lam * (e4 * e5 * e6 * e7 + lam * (e8 * e9 * e10 * e11 + lam * 0))) = 0 ∧
  3 ≤ 3 ∧ ∃ y0 k7 k8, PermV rd [e8, word 0 1, e9, word 0 1, e10, word 0 1, e11, word 0 1, 0] k5 y0 k7 k8 ∧
  3 ≤ 3 ∧ ∃ y1 k10 k11, PermV rd [0, 0, 0, 0, 0, 0, 0, 0, 0] k8 y1 k10 k11 ∧
  LoadHolds rd.read row 40 y0 ∧ LoadHolds rd.read row 41 y1 ∧ LoadHolds rd.read L 12 k11 ∧
  LoadHolds rd.read L 13 (tcur * word (2 ^ (4 * (2 - o) + 12)) 0) ∧
  LoadHolds rd.read L 14 (glVal e0 e1 e2 e3 y0 y1) ∧ LoadHolds rd.read L 15 (glVal e4 e5 e6 e7 y0 y1) ∧
  LoadHolds rd.read L 16 (glVal e8 e9 e10 e11 y0 y1) ∧
  LoadHolds rd.read L 17 (pos * (sqE (xm * gen) * (xm * gen))) ∧ True

/-- **`gkr_layer__L{p}_L{o}`'s condition**, its loop `nm`, as `vc` computes it. -/
def GlLayerV (rd : Reader) (p o : ℕ) (nm : FnId) (layers rounds pts xm xj start : E)
    (tabs : E) : Prop :=
  let L := layers * sqE (sqE (xj * xj * start) * (xj * xj * start))
  let row := pts * pow40 (xj * gen)
  ∃ t, LoadHolds rd.read L 0 t ∧ ∃ cur, LoadHolds rd.read L 1 cur ∧ 3 ≤ 3 ∧
  ∃ lam d0 t0, PermV rd [0, 0, 0, 0, 0, 0, 0, 0, 0] t lam d0 t0 ∧
  ∃ v0, LoadHolds rd.read L 2 v0 ∧ ∃ v1, LoadHolds rd.read L 3 v1 ∧
  ∃ v2, LoadHolds rd.read L 4 v2 ∧ ∃ pos, LoadHolds rd.read L 5 pos ∧
  GkLoopV rd cur row row 42 (fun hclaim htok ↦
    LoadHolds rd.read (rounds * pos) 0 htok ∧ LoadHolds rd.read (rounds * pos) 1 (mulG (8 * p) cur) ∧
    LoadHolds rd.read (rounds * pos) 2 hclaim ∧ IsInK (1 + xm) ∧
    (1 + xm ≠ 0 → coreProgram.Rel rd nm [1, xm, rounds * pos, mulG (2 * p) row,
      row * word (2 ^ (42 + 2 * p)) 0, tabs] []) ∧
    ∃ tt, LoadHolds rd.read (rounds * pos * (sqE xm * xm)) 0 tt ∧
    ∃ tcur, LoadHolds rd.read (rounds * pos * (sqE xm * xm)) 1 tcur ∧
    ∃ tclaim, LoadHolds rd.read (rounds * pos * (sqE xm * xm)) 2 tclaim ∧
    GkLoopV rd tcur (mulG (2 * p) row * sqE (sqE (sqE xm)))
      (row * word (2 ^ (42 + 2 * p)) 0 * sqE (sqE (sqE xm))) 0
      (fun c t ↦ oddPad rd o (row * word (2 ^ (42 + 2 * p)) 0 * sqE (sqE (sqE xm)))
        (GlKidsV rd o L row pos xm lam tcur c t)) 0 (2 - o) tclaim tt)
    0 (2 * p) (v0 + lam * (v1 + lam * v2)) t0

theorem glLayer_iff00 (rd : Reader) (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L0_L0» [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd 0 0 fn_idx% «gkr_layer__L0_L0_loop0» layers rounds pts xm xj start tabs := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L0_L0») (f := fn% «gkr_layer__L0_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem glLayer_iff10 (rd : Reader) (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L1_L0» [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd 1 0 fn_idx% «gkr_layer__L1_L0_loop0» layers rounds pts xm xj start tabs := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L1_L0») (f := fn% «gkr_layer__L1_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem glLayer_iff20 (rd : Reader) (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L2_L0» [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd 2 0 fn_idx% «gkr_layer__L2_L0_loop0» layers rounds pts xm xj start tabs := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L2_L0») (f := fn% «gkr_layer__L2_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem glLayer_iff30 (rd : Reader) (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L3_L0» [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd 3 0 fn_idx% «gkr_layer__L3_L0_loop0» layers rounds pts xm xj start tabs := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L3_L0») (f := fn% «gkr_layer__L3_L0»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem glLayer_iff01 (rd : Reader) (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L0_L1» [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd 0 1 fn_idx% «gkr_layer__L0_L1_loop0» layers rounds pts xm xj start tabs := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L0_L1») (f := fn% «gkr_layer__L0_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem glLayer_iff11 (rd : Reader) (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L1_L1» [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd 1 1 fn_idx% «gkr_layer__L1_L1_loop0» layers rounds pts xm xj start tabs := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L1_L1») (f := fn% «gkr_layer__L1_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem glLayer_iff21 (rd : Reader) (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L2_L1» [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd 2 1 fn_idx% «gkr_layer__L2_L1_loop0» layers rounds pts xm xj start tabs := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L2_L1») (f := fn% «gkr_layer__L2_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

theorem glLayer_iff31 (rd : Reader) (layers rounds pts xm xj start gmu tabs stream : E) :
    coreProgram.Rel rd fn_idx% «gkr_layer__L3_L1» [layers, rounds, pts, xm, xj, start, gmu, tabs, stream] [] ↔
      GlLayerV rd 3 1 fn_idx% «gkr_layer__L3_L1_loop0» layers rounds pts xm xj start tabs := by
  rw [B1.rel_iff_fnSem (coreProgram_find?_nth (j := idx% «gkr_layer__L3_L1») (f := fn% «gkr_layer__L3_L1»)
    (by kernel_rfl) (by kernel_rfl))]
  vc [B1.word_gen, word_zero, word_one]
  kernel_rfl

end
end LeanVM.Guest.B1.Tables

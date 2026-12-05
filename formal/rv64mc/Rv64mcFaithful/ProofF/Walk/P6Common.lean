/-
  Rv64mcFaithful.ProofF.Walk.P6Common

  **What part P6 shares** (labels 586 to 639): the frame slots the stores 591 to 630 write (`S6`, `W6`), a word
  outside them kept, a store's read-back on a frame slot (`gm_sl6`), a `(Vec<E>, Vec<E>)` and a vector of them moved
  by their words and blocks, and the heap at a cut up to the order of its blocks.

  ## Main definitions

  * `S6`, `W6`

  ## Main results

  * `gm_sl6`, `Ok.w6_toNat`, `Ok.keep6`, `Ok.keep6s`, `Ok.wk6`, `rowAt_move6`, `rows_move6`, `heapAt_perm6`
  * `Ok.w6_frame`, `Ok.w6_stk`
-/

import Rv64mcFaithful.ProofF.Walk.P6Model
import Rv64mcFaithful.ProofF.Walk.P3Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK vec_move evec_move)
open Rv64mc.ProofF.Bus.TableSumcheck (RowAtH RowsAtH)

variable {V : Ent} {L : Link} {need : Nat}

/-- **The frame slots labels 591 to 630 write**, in program order. -/
def S6 : List Nat := [0x40, 0x58, 0x48, 0x50, 0x310, 0x318, 0x320, 0x38, 0x328, 0x330, 0x338, 0xb8, 0x420, 0x430,
  0x438, 0x440, 0x448, 0x450, 0x458, 0x460, 0x468, 0x470, 0x30, 0xb0]

/-- **The words labels 591 to 630 write**: the slots of `S6`. -/
def W6 (V : Ent) (a : Word) : Prop := ∃ o ∈ S6, a = V.sp + BitVec.ofNat 64 o

/-- **A store's read-back on the frame**: a slot read after a store to a slot, both below `0x620`. -/
theorem gm_sl6 {sp : Word} (hsp : sp.toNat + 0x620 ≤ 2 ^ 64) {M : MachineState} {o o' : Nat} {v : Word}
    (ho : o < 0x620) (ho' : o' < 0x620) :
    (M.setMem (sp + BitVec.ofNat 64 o) v).getMem (sp + BitVec.ofNat 64 o') =
      if o = o' then v else M.getMem (sp + BitVec.ofNat 64 o') := by
  split
  · subst o'; exact MachineState.getMem_setMem_eq
  · rename_i hne
    refine MachineState.getMem_setMem_ne fun he => hne ?_
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)] at this
    omega

/-- `W6`'s words as offsets in `S6` from `sp`. -/
theorem Ok.w6_toNat (hO : Ok V L need) {a : Word} (h : W6 V a) : ∃ o ∈ S6, a.toNat = V.sp.toNat + o := by
  obtain ⟨o, ho, rfl⟩ := h
  refine ⟨o, ho, hO.sl_toNat ?_⟩
  simp only [S6, List.mem_cons, List.not_mem_nil, or_false] at ho
  omega

/-- `W6`'s words lie in the frame below `0x478`. -/
theorem Ok.w6_frame (hO : Ok V L need) {a : Word} (h : W6 V a) :
    V.sp.toNat + 0x30 ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x478 := by
  obtain ⟨o, ho, e⟩ := hO.w6_toNat h
  simp only [S6, List.mem_cons, List.not_mem_nil, or_false] at ho
  omega

/-- **A word outside `S6`'s slots kept**: in a frame range that none of them meets, or outside the frame. -/
theorem Ok.keep6 (hO : Ok V L need) {M M' : MachineState} (hf : FrameW (W6 V) M M') {lo hi : Nat}
    (hS : ∀ o ∈ S6, o < lo ∨ hi ≤ o) {y : Word} (h1 : V.sp.toNat + lo ≤ y.toNat) (h2 : y.toNat < V.sp.toNat + hi) :
    M'.getMem y = M.getMem y :=
  hf y fun hw => by obtain ⟨o, ho, e⟩ := hO.w6_toNat hw; have := hS o ho; omega

/-- **A frame slot outside `S6` kept.** -/
theorem Ok.keep6s (hO : Ok V L need) {M M' : MachineState} (hf : FrameW (W6 V) M M') {o : Nat} (ho : o < 0x620)
    (hS : ∀ o' ∈ S6, o' < o ∨ o + 1 ≤ o') : M'.getMem (Cut.sl V.R0 o) = M.getMem (Cut.sl V.R0 o) := by
  rw [hO.sl_eq]
  exact hO.keep6 hf hS (by rw [hO.sl_toNat ho]) (by rw [hO.sl_toNat ho]; omega)

/-- **A frame range outside `S6` kept**, in `WK`'s form. -/
theorem Ok.wk6 (hO : Ok V L need) {M M' : MachineState} (hf : FrameW (W6 V) M M') {o n : Nat}
    (hn : o + n < 0x620) (hS : ∀ o' ∈ S6, o' < o ∨ o + n ≤ o') : WK M M' (Cut.sl V.R0 o) (Cut.sl V.R0 o) n := by
  have hfrn := hO.frn
  refine WK.of_rk (fun y h1 h2 => hO.keep6 hf hS ?_ ?_) ?_ <;> rw [hO.sl_eq] at * <;>
    rw [hO.sl_toNat (by omega)] at * <;> omega

/-- `W6`'s words lie in the stack below the saves. -/
theorem Ok.w6_stk (hO : Ok V L need) {a : Word} (h : W6 V a) :
    V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat + 0x5b8 := by
  have := hO.w6_frame h; have := hO.frn; omega

/-- **A `(Vec<E>, Vec<E>)` kept** by its 48 bytes and its blocks. -/
theorem rowAt_move6 (M M' : MachineState) (p : Word) (x : List E × List E) (eb : List Hole) (h : RowAtH M p x eb)
    (hp : p.toNat + 48 < 2 ^ 64)
    (hk : ∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 48 → M'.getMem y = M.getMem y)
    (hb : ∀ y, Layout.InBlocks eb y → M'.getMem y = M.getMem y) : RowAtH M' p x eb := by
  obtain ⟨b1, b2, h1, h2, rfl⟩ := h
  have hw := WK.of_rk hk hp
  exact ⟨b1, b2, evec_move h1 (hw.sub (by decide) (by decide)) (BK.left hb),
    evec_move h2 (hw.sub (by decide) (by decide)) (BK.right hb), rfl⟩

/-- **A vector of `(Vec<E>, Vec<E>)` moved** by its header's words and its blocks. -/
theorem rows_move6 {M M' : MachineState} {p q : Word} {rows : List (List E × List E)} {bs : List Hole}
    (h : RowsAtH M p rows bs) (hw : WK M M' p q 24) (hb : BK M M' bs) : RowsAtH M' q rows bs :=
  vec_move (sz := 48) (El := RowAtH) rowAt_move6 (by decide) h hw hb

/-- **The heap at a cut up to the order of its blocks.** -/
theorem heapAt_perm6 {M : MachineState} {lv own own' : List Hole} {j oc : Nat}
    (h : Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own j oc) (hp : own.Perm own') :
    Cut.HeapAt V.env V.bc V.pi V.pf V.live V.τ lv M own' j oc :=
  ⟨h.perm.trans (hp.append_right _), fun b hb => h.fresh b (hp.symm.subset hb), hp.nodup_iff.1 h.nodup, h.budget,
    h.charged⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gm_sl6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gm_sl6

/-- info: 'Rv64mc.ProofF.Walk.Ok.w6_toNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.w6_toNat

/-- info: 'Rv64mc.ProofF.Walk.Ok.w6_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.w6_frame

/-- info: 'Rv64mc.ProofF.Walk.Ok.keep6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.keep6

/-- info: 'Rv64mc.ProofF.Walk.Ok.keep6s' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.keep6s

/-- info: 'Rv64mc.ProofF.Walk.Ok.wk6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.wk6

/-- info: 'Rv64mc.ProofF.Walk.Ok.w6_stk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ok.w6_stk

/-- info: 'Rv64mc.ProofF.Walk.rowAt_move6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms rowAt_move6

/-- info: 'Rv64mc.ProofF.Walk.rows_move6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rows_move6

/-- info: 'Rv64mc.ProofF.Walk.heapAt_perm6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heapAt_perm6

end Rv64mc.ProofF.Walk

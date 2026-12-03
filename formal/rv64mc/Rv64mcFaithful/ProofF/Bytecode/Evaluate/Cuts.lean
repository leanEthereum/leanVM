/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts

  **`Bytecode::evaluate`'s cut predicates** (`campaign/faithful/maps/bytecode_evaluate.md`): what the loops read
  from the memory `M1` after the entry (`Dt`: both tables, the blocks, their members and positions, each word
  readable through `Fr`), and the states at the outer head (label 160, `HO`), the member head (label 649, `HMb`),
  the weight (label 96, `HW`) and the exit (label 691, `HX`).

  ## Main definitions

  * `RdV`, `RdH`, `MemD`, `BlkD`, `TabD`, `Dt`, `StopE`, `Acc`, `Wt`, `GoodJ`, `HO`, `HMb`, `HW`, `HX`

  ## Main results

  * `lt_blocks`, `lt_hw`, `good_zero`, `good_succ`, `goodJ_zero`, `goodJ_succ`, `ofNat_succ`, `ptr_succ`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Basic
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Model

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters

theorem lt_blocks {bc : Model.BytecodeRust} {pt : List E} {k : Nat} (h : k < nZ bc pt) : k < bc.blocks.length := by
  rw [nZ_eq] at h; omega

theorem lt_hw {bc : Model.BytecodeRust} {pt : List E} {k : Nat} (h : k < nZ bc pt) : k < (hw pt).length := by
  rw [nZ_eq] at h; omega

/-- **A word of `M1`** read through `Fr`. -/
def RdV (env : EnvH) (top : Word) (M1 : MachineState) (a v : Word) : Prop := Rd env top a ∧ M1.getMem a = v

/-- **A halfword of `M1`** read through `Fr`: 2-aligned, in a window, its doubleword outside the frame. -/
def RdH (env : EnvH) (top : Word) (M1 : MachineState) (a : Word) (h : BitVec 16) : Prop :=
  inWindow a 2 = true ∧ a.toNat % 2 = 0 ∧
    ¬ (env.stackLimit.toNat ≤ (alignToDword a).toNat ∧ (alignToDword a).toNat < top.toNat - 104) ∧
    M1.getHalfword a = h

/-- **A member `(word, positions)` at `a`**: the word, the positions' pointer at `a + 16` and length at `a + 24`,
each position a halfword. -/
def MemD (env : EnvH) (top : Word) (M1 : MachineState) (a : Word) (mb : BitVec 64 × List (BitVec 16)) : Prop :=
  RdV env top M1 a mb.1 ∧ Rd env top (a + 16#64) ∧ RdV env top M1 (a + 24#64) (BitVec.ofNat 64 mb.2.length) ∧
    mb.2.length < 2 ^ 62 ∧
    ∀ i (h : i < mb.2.length), RdH env top M1 (M1.getMem (a + 16#64) + BitVec.ofNat 64 (2 * i)) mb.2[i]

/-- **A block's header at `h`**: its length at `h + 16`, its members' pointer at `h + 8`, member `j` at `32 j`. -/
def BlkD (env : EnvH) (top : Word) (M1 : MachineState) (h : Word) (blk : List (BitVec 64 × List (BitVec 16))) :
    Prop :=
  RdV env top M1 (h + 16#64) (BitVec.ofNat 64 blk.length) ∧ Rd env top (h + 8#64) ∧ blk.length < 2 ^ 58 ∧
    ∀ j (hj : j < blk.length), MemD env top M1 (M1.getMem (h + 8#64) + BitVec.ofNat 64 (32 * j)) blk[j]

/-- **A table of `E`s at `t`**: element `k`'s limbs at `t + 16 k` and `t + 16 k + 8`. -/
def TabD (env : EnvH) (top : Word) (M1 : MachineState) (t : Word) (es : List E) : Prop :=
  ∀ k (h : k < es.length), RdV env top M1 (t + BitVec.ofNat 64 (16 * k)) (Model.limbs es[k]).1 ∧
    RdV env top M1 (t + BitVec.ofNat 64 (16 * k) + 8#64) (Model.limbs es[k]).2

/-- **The data the loops read**, in `M1`: the size check passed, both tables, the zip's length, each block the zip
reaches. -/
structure Dt (env : EnvH) (top : Word) (M1 : MachineState) (bc : Model.BytecodeRust) (pt : List E) (c : Cs) :
    Prop where
  size : SizeOk bc pt.length
  llen : c.llen = BitVec.ofNat 64 (2 ^ lowLog pt.length)
  low : TabD env top M1 c.lptr (lw pt)
  high : TabD env top M1 c.hptr (hw pt)
  nn : c.nn = BitVec.ofNat 64 (nZ bc pt)
  nzb : nZ bc pt < 2 ^ 58
  blks : ∀ k (h : k < nZ bc pt), BlkD env top M1 (c.bptr + BitVec.ofNat 64 (24 * k)) (bc.blocks[k]'(lt_blocks h))

/-- **The panic's stop**, `ScopedXTH`'s exact stop on `EvaluateFail`. -/
abbrev StopE (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (bc : Model.BytecodeRust) (pt : List E) : Prop :=
  ∀ (fr : Frame) (st : List Frame) (r' : Reg → Word) (m' : MachineState),
    r' .x10 = 2 ∧ EvaluateFail bc pt → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- The outer loop's frame words: the accumulator after `k` blocks (`0x048`, `0x050`), `k` (`0x040`). -/
def Acc (bc : Model.BytecodeRust) (pt : List E) (top : Word) (k : Nat) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551224#64) = (Model.limbs (accK bc pt k)).1 ∧
    M.getMem (top + 18446744073709551232#64) = (Model.limbs (accK bc pt k)).2 ∧
    M.getMem (top + 18446744073709551216#64) = BitVec.ofNat 64 k

/-- The block's weight in the frame (`0x038`, `0x030`). -/
def Wt (top : Word) (e : E) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551208#64) = (Model.limbs e).1 ∧
    M.getMem (top + 18446744073709551200#64) = (Model.limbs e).2

/-- The block value in the frame (`0x100`, `0x0f8`). -/
def Bv (top : Word) (e : E) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551408#64) = (Model.limbs e).1 ∧
    M.getMem (top + 18446744073709551400#64) = (Model.limbs e).2

/-- **The positions of a block's first `j` members are in the low table.** -/
def GoodJ (pt : List E) (blk : List (BitVec 64 × List (BitVec 16))) (j : Nat) : Prop :=
  ∀ j' (h : j' < blk.length), j' < j → ∀ p ∈ blk[j'].2, p.toNat < 2 ^ lowLog pt.length

theorem good_zero (bc : Model.BytecodeRust) (pt : List E) : GoodK bc pt 0 := fun _ _ h => absurd h (by omega)

theorem good_succ {bc : Model.BytecodeRust} {pt : List E} {k : Nat} (hk : k < bc.blocks.length)
    (h : GoodK bc pt k) (hb : GoodJ pt bc.blocks[k] bc.blocks[k].length) : GoodK bc pt (k + 1) := by
  intro k' hk' hlt mb hmb q hq
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | rfl
  · exact h k' hk' h' mb hmb q hq
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmb
    exact hb j hj hj q hq

theorem goodJ_zero (pt : List E) (blk : List (BitVec 64 × List (BitVec 16))) : GoodJ pt blk 0 :=
  fun _ _ h => absurd h (by omega)

theorem goodJ_succ {pt : List E} {blk : List (BitVec 64 × List (BitVec 16))} {j : Nat} (hj : j < blk.length)
    (h : GoodJ pt blk j) (hm : ∀ i (hi : i < blk[j].2.length), blk[j].2[i].toNat < 2 ^ lowLog pt.length) :
    GoodJ pt blk (j + 1) := by
  intro j' hj' hlt q hq
  rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | rfl
  · exact h j' hj' h' q hq
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    exact hm i hi

theorem ofNat_succ (n : Nat) : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega

theorem ptr_succ (q : Word) (s n : Nat) :
    q + BitVec.ofNat 64 (s * n) + BitVec.ofNat 64 s = q + BitVec.ofNat 64 (s * (n + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

/-- **The outer head** (label 160): block `k` next, `k` in `a5`, the accumulator in `(a4, a3)`. -/
def HO (env : EnvH) (top : Word) (M1 : MachineState) (bc : Model.BytecodeRust) (pt : List E) (c : Cs) (k : Nat)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ r .x15 = BitVec.ofNat 64 k ∧
    r .x14 = (Model.limbs (accK bc pt k)).1 ∧ r .x13 = (Model.limbs (accK bc pt k)).2 ∧ k < nZ bc pt ∧
    GoodK bc pt k ∧ Cst top c M ∧ Fr env top M1 M

/-- **The member head** (label 649): block `k`, member `j` next, `j` in `t1`; the outer loop's words, the members'
count and pointer, the block value after `j` members in the frame. -/
def HMb (env : EnvH) (top : Word) (M1 : MachineState) (bc : Model.BytecodeRust) (pt : List E) (c : Cs) (k j : Nat)
    (hk : k < nZ bc pt) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ r .x6 = BitVec.ofNat 64 j ∧
    j < (bc.blocks[k]'(lt_blocks hk)).length ∧ Acc bc pt top k M ∧ Wt top ((hw pt)[k]'(lt_hw hk)) M ∧
    M.getMem (top + 18446744073709551288#64) = BitVec.ofNat 64 (bc.blocks[k]'(lt_blocks hk)).length ∧
    M.getMem (top + 18446744073709551280#64) = M1.getMem (c.bptr + BitVec.ofNat 64 (24 * k) + 8#64) ∧
    Bv top (bvJ (lw pt) (bc.blocks[k]'(lt_blocks hk)) j) M ∧ GoodK bc pt k ∧
    GoodJ pt (bc.blocks[k]'(lt_blocks hk)) j ∧ Cst top c M ∧ Fr env top M1 M

/-- **The weight** (label 96): block `k`'s value in the frame, its positions in the low table. -/
def HW (env : EnvH) (top : Word) (M1 : MachineState) (bc : Model.BytecodeRust) (pt : List E) (c : Cs) (k : Nat)
    (hk : k < nZ bc pt) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ Acc bc pt top k M ∧ Wt top ((hw pt)[k]'(lt_hw hk)) M ∧
    Bv top (Model.blockValueRust (lw pt) (bc.blocks[k]'(lt_blocks hk))) M ∧ GoodK bc pt (k + 1) ∧ Cst top c M ∧
    Fr env top M1 M

/-- **The exit** (label 691): the weighted sum over the zip in `(a4, a3)`, every position in the low table. -/
def HX (env : EnvH) (top : Word) (M1 : MachineState) (bc : Model.BytecodeRust) (pt : List E) (c : Cs)
    (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551152#64 ∧ r .x14 = (Model.limbs (accK bc pt (nZ bc pt))).1 ∧
    r .x13 = (Model.limbs (accK bc pt (nZ bc pt))).2 ∧ GoodK bc pt (nZ bc pt) ∧ Cst top c M ∧ Fr env top M1 M

theorem Keep.get {top o : Word} {M M' : MachineState} (h : Keep top M M') (ho : o ∈ keepOffs := by decide) :
    M'.getMem (top + o) = M.getMem (top + o) := h o ho

theorem Keep.acc {bc : Model.BytecodeRust} {pt : List E} {top : Word} {k : Nat} {M M' : MachineState}
    (h : Keep top M M') (hA : Acc bc pt top k M) : Acc bc pt top k M' :=
  ⟨h.get.trans hA.1, h.get.trans hA.2.1, h.get.trans hA.2.2⟩

theorem Keep.wt {top : Word} {e : E} {M M' : MachineState} (h : Keep top M M') (hw : Wt top e M) : Wt top e M' :=
  ⟨h.get.trans hw.1, h.get.trans hw.2⟩

/-- **A store to a frame slot apart from `Cst`'s keeps it.** -/
theorem Cst.set {top d v : Word} {c : Cs} {M : MachineState} (hC : Cst top c M)
    (hd : d ∉ keepOffs.take 17 := by decide) : Cst top c (M.setMem (top + d) v) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hC
  simp only [keepOffs, List.take, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15, n16, n17⟩ := hd
  exact ⟨(getMem_setMem_off fun h => n1 h.symm).trans c1, (getMem_setMem_off fun h => n2 h.symm).trans c2,
    (getMem_setMem_off fun h => n3 h.symm).trans c3, (getMem_setMem_off fun h => n4 h.symm).trans c4,
    (getMem_setMem_off fun h => n5 h.symm).trans c5, (getMem_setMem_off fun h => n6 h.symm).trans c6,
    (getMem_setMem_off fun h => n7 h.symm).trans c7, (getMem_setMem_off fun h => n8 h.symm).trans c8,
    (getMem_setMem_off fun h => n9 h.symm).trans d1, (getMem_setMem_off fun h => n10 h.symm).trans d2,
    (getMem_setMem_off fun h => n11 h.symm).trans d3, (getMem_setMem_off fun h => n12 h.symm).trans d4,
    (getMem_setMem_off fun h => n13 h.symm).trans d5, (getMem_setMem_off fun h => n14 h.symm).trans d6,
    (getMem_setMem_off fun h => n15 h.symm).trans d7, (getMem_setMem_off fun h => n16 h.symm).trans d8,
    (getMem_setMem_off fun h => n17 h.symm).trans d9⟩

theorem shl43_ofNat {n : Nat} (h : n < 2 ^ 58) :
    BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (24 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

theorem shl4_ofNat {n : Nat} (h : n < 2 ^ 58) : BitVec.ofNat 64 n <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  omega

/-- **A frame store keeps a word read through `Fr`.** -/
theorem getMem_setMem_rd {env : EnvH} {top a o v : Word} {M : MachineState} (hr : Rd env top a)
    (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat)
    (ho : 2 ^ 64 - 0x1d0 ≤ o.toNat ∧ o.toNat < 2 ^ 64 - 104) :
    (M.setMem (top + o) v).getMem a = M.getMem a := by
  refine MachineState.getMem_setMem_ne fun h => hr.2.2 ?_
  have e : (top + o).toNat = top.toNat + o.toNat - 2 ^ 64 := by
    rw [BitVec.toNat_add]; have := top.isLt; omega
  rw [h, e]; omega

theorem limbs_add_mul (a x y : E) : Model.limbs (a + x * y) =
    ((Model.limbs a).1 ^^^ (Model.eMul (Model.limbs x) (Model.limbs y)).1,
      (Model.limbs a).2 ^^^ (Model.eMul (Model.limbs x) (Model.limbs y)).2) := by
  rw [Model.eMul_eq, ← Model.eAdd_eq, Model.eAdd]

/-- **A callee's run below `sp` keeps `Fr`.** -/
theorem Fr.callee {env : EnvH} {top : Word} {M M' : MachineState}
    (hroom : env.stackLimit.toNat + 0x1d0 ≤ top.toNat)
    (h : ∀ a, ¬ StackW env (top + 18446744073709551152#64) (fun _ => False) a → M'.getMem a = M.getMem a)
    (hs : env.Static M') (hc : M'.code = M.code) : Fr env top M M' := by
  refine ⟨fun a ha => h a fun hw => ha ?_, hs, hc⟩
  have e : (top + 18446744073709551152#64).toNat = top.toNat - 0x1d0 := by
    rw [BitVec.toNat_add]; have := top.isLt; simp only [BitVec.toNat_ofNat]; omega
  rcases hw with ⟨h1, h2⟩ | h
  · rw [e] at h2; exact ⟨h1, by omega⟩
  · exact h.elim

/-- **A callee's run keeps the frame's words** from `sp` up. -/
theorem keep_of_above {top : Word} {M M' : MachineState} (htop : 0x1d0 ≤ top.toNat)
    (h : ∀ a : Word, top + 18446744073709551152#64 ≤ a → M'.getMem a = M.getMem a) :
    ∀ o : Word, 2 ^ 64 - 0x1d0 ≤ o.toNat → M'.getMem (top + o) = M.getMem (top + o) := by
  intro o ho
  apply h
  rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  have := top.isLt; have := o.isLt
  omega

theorem Keep.of_above {top : Word} {M M' : MachineState} (htop : 0x1d0 ≤ top.toNat)
    (h : ∀ a : Word, top + 18446744073709551152#64 ≤ a → M'.getMem a = M.getMem a) : Keep top M M' := by
  intro o ho
  apply keep_of_above htop h
  simp only [keepOffs, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Rv64mc.ProofF.Bytecode.Evaluate

/-
  Rv64mc.Proof.Bytecode.EvaluateW.Tail

  `Bytecode::evaluate` after its second `eq_kernel` (instruction 66), with values: `EvaluateT.tail`'s run, the blocks'
  sum by its functional contract (`ESumBlocksW.SumFnT`) for the zip's blocks, high weights and low weights, and `Ok`
  of `evalVal` stored into the slot. The sum's `ZipData` is read from the bytecode's blocks (`BlocksAt`) and the two
  eq tables (`LiveVecAt`), kept across the iterator's eight frame stores (`heapKept_chain`, `zip_ok`); its value is
  `evalVal`'s limbs (`value_eq`).

  ## Main results

  * `heapKept_chain`, `zip_ok`, `res_ok`, `post_okF`, `tailF`
-/

import Rv64mc.Proof.Bytecode.EvaluateW.Base

namespace Rv64mc.Proof.Bytecode.EvaluateW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Spec.Transcript (LiveVecAt HeapKept ResultEAt)
open Rv64mc.Proof.Field.ESumBlocksW (Block ZipData)
open Rv64mc.Proof.Field.ESumBlockW (BlockData)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.Evaluate (Link tmpl)
open Rv64mc.Proof.Bytecode.EvaluateT

/-- **The iterator's eight frame stores keep the heap.** -/
theorem heapKept_chain {env : Env} {M : MachineState} {top v0 v1 v2 v3 v4 v5 v6 v7 : Word}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    HeapKept env M (chain M top v0 v1 v2 v3 v4 v5 v6 v7) := by
  have := env.layout
  refine ⟨by rw [ch_next hlim], fun b hb => ch_keep (by omega) (.inl (by omega))⟩

/-- `EListAt` of a prefix. -/
theorem elist_take {m : MachineState} {a : Word} {es : List (Word × Word)} (h : EListAt m a es) (n : Nat) :
    EListAt m a (es.take n) := by
  refine ⟨by have := h.1; simp only [List.length_take, Layouts.E.byteSize] at this ⊢; omega, fun k hk => ?_⟩
  rw [List.getElem_take]
  exact h.2 k (by simp at hk; omega)

/-- **The sum's `ZipData`** from the iterator's words: the blocks' pointer, the high weights' pointer, the index `0`,
    the length, the reference to the low weights' header, with the blocks', high weights' and low weights' data. -/
theorem zip_ok {env : Env} {top it bp hp lh : Word} {MS : MachineState} {blocks : List Block}
    {hw lw : List Model.Limbs} (h0 : MS.getMem it = bp) (h16 : MS.getMem (it + 16#64) = hp)
    (h32 : MS.getMem (it + 32#64) = 0#64) (h40 : (MS.getMem (it + 40#64)).toNat = blocks.length)
    (h48 : MS.getMem (MS.getMem (it + 48#64)) = lh)
    (hd : ∀ k (h : k < blocks.length),
      BlockData env top MS (MS.getMem (bp + BitVec.ofNat 64 (24 * k) + 8#64)) blocks[k] ∧
        MS.getMem (bp + BitVec.ofNat 64 (24 * k) + 16#64) = BitVec.ofNat 64 blocks[k].length)
    (hh : EListAt MS hp hw) (hl : LiveVecAt env 16 EListAt MS lh lw) (hlen : hw.length = blocks.length) :
    ZipData env top MS it blocks hw lw := by
  obtain ⟨ptr, cap, hv, hlv⟩ := hl
  have hz : (0#64 : Word).toNat = 0 := rfl
  have hp0 : hp + BitVec.ofNat 64 (16 * (0#64 : Word).toNat) = hp := BitVec.add_zero hp
  have hptr : MS.getMem (MS.getMem (MS.getMem (it + 48#64)) + 8#64) = ptr := by rw [h48]; exact hv.ptr_eq
  refine ⟨by rw [h40, h32]; rfl, hlen, fun k h => ?_, fun k h => ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, h32, hz, Nat.zero_add]; exact (hd k h).1
  · rw [h0, h32, hz, Nat.zero_add]; exact (hd k h).2
  · rw [h16, h32, hp0]; exact hh
  · rw [hptr]; exact hv.elems
  · rw [h48]; exact hv.len_eq
  · rw [hptr]
    unfold Env.Live at hlv
    exact ⟨.inl hlv, by have := (env.next MS).isLt; omega⟩

/-- **`Ok` of `v` at the slot `a`**: the tag `0`, then `v`'s limbs. -/
theorem res_ok {m : MachineState} {a x y : Word} {v : E} (ha : a.toNat + 24 < 2 ^ 64) (hv : Model.limbs v = (x, y)) :
    ResultEAt (((m.setMem a 0#64).setMem (a + 8#64) x).setMem (a + 16#64) y) a (some v) := by
  have e8 : (a + 8#64).toNat = a.toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (a + 16#64).toNat = a.toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have n8 : a ≠ a + 8#64 := Tactic.ne_of_toNat (by omega)
  have n16 : a ≠ a + 16#64 := Tactic.ne_of_toNat (by omega)
  have n816 : a + 8#64 ≠ a + 16#64 := Tactic.ne_of_toNat (by omega)
  have a0 : a + BitVec.ofNat 64 Layouts.ResultE.tagOffset = a := BitVec.add_zero a
  have a8 : a + BitVec.ofNat 64 Layouts.ResultE.Ok.f0 + BitVec.ofNat 64 Layouts.E.c0 = a + 8#64 :=
    BitVec.add_zero _
  have a16 : a + BitVec.ofNat 64 Layouts.ResultE.Ok.f0 + BitVec.ofNat 64 Layouts.E.c1 = a + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [a0, rd_ne n16, rd_ne n8, rd_eq rfl]
  · rw [a8, rd_ne n816, rd_eq rfl, hv]
  · rw [a16, rd_eq rfl, hv]

/-- **The return with a postcondition**: `EvaluateT.post_ok`'s, `Post` of the final memory given. -/
theorem post_okF {env : Env} {ret top v0 v1 v2 v3 v4 v5 v6 v7 a b : Word} {regs R : Reg → Word}
    {m M m1 : MachineState} {Post : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
    (hlim : env.stackLimit.toNat + 160 ≤ top.toNat) (hM : Mem env ret top regs m M)
    (hwS : InWin env (regs .x10) 24)
    (hf : env.Frame (top + 18446744073709551456#64) (fun _ => False) (chain M top v0 v1 v2 v3 v4 v5 v6 v7) m1)
    (hk : ∀ x : Word, top + 18446744073709551456#64 ≤ x →
      m1.getMem x = (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem x)
    (hc : m1.code = (chain M top v0 v1 v2 v3 v4 v5 v6 v7).code) (hs : env.Static m1)
    (habi : AbiRegs top regs R)
    (hP : Post regs m R (((m1.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) a).setMem (regs .x10 + 16#64) b)) :
    Holds.post env Post (Spec.Whir.SretOut 24) ret top regs m R
      (((m1.setMem (regs .x10) 0#64).setMem (regs .x10 + 8#64) a).setMem (regs .x10 + 16#64) b) := by
  obtain ⟨h1, h2, h3, -⟩ := post_ok (a := a) (b := b) hlim hM hwS hf hk hc hs habi
  exact ⟨h1, h2, h3, hP⟩

set_option hygiene false in
/-- `tail`'s goals after the zip's (`BlocksW` kept by the frame stores, the `low_weights` header's facts and its
    `TabW`), for a zip of length `len` at most the blocks' `L`: `EvaluateT`'s. -/
local macro "tail_rest" : tactic => `(tactic| (
  · rcases hB with h0 | ⟨b1, b2, b3⟩
    · exact fun j _ hj => absurd hj (by omega)
    have hoa : env.Owned M top (M.getMem (regs .x11 + 8#64)) (24 * (M.getMem (regs .x11 + 16#64)).toNat) :=
      ⟨.inl (by omega), by omega⟩
    refine fun j _ hj => blocksW_keep (hBl trivial) hoa ?_ ?_ ?_ j (Nat.zero_le _) ?_
    · intro b hb; exact ch_keep (by omega) (by rcases hb with h | h <;> omega)
    · rw [ch_next hlim]
    · omega
    · omega
  · omega
  · exact .inr ⟨by omega, by omega⟩
  · exact .inr (Nat.le_refl _)
  · omega
  · simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [ch_keep (x := top + 18446744073709551472#64) (by omega) (.inl (by omega)),
      ch_keep (x := top + 18446744073709551464#64) (by omega) (.inl (by omega))]
    rcases hLw with h0 | ⟨d1, d2, d3⟩
    · exact .inl h0
    · exact .inr ⟨.inl ⟨d1, by omega⟩, d3⟩))

-- One run of the executor over the iterator's eight frame stores and the sum's call, both branches of the zip's
-- length, their `ZipData` and closings in one declaration, exceed the default budget.
set_option maxHeartbeats 515000 in
set_option rv_sym.heap true in
/-- **After the second `eq_kernel`** (instruction 66), with values: the sum's iterator built in the frame, the sum
    (`ESumBlocksW`) of the zip's blocks and weights, `Ok` of `evalVal` stored into the slot, the return. -/
theorem tailF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS : Nat} (hnS : 160 + needS ≤ need)
    (hsum : Field.ESumBlocksW.SumFnT env p L.sumMapZipIterVecTKVecU16H3bc86957.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : Model.BytecodeRust} {pt : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' m', HoldsT.post env (Spec.Bytecode.Evaluate.Post bc pt) (Spec.Whir.SretOut 24) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hwS : InWin env (regs .x10) 24) (haS : (regs .x10).toNat % 8 = 0) (hoS : env.Owned m top (regs .x10) 24)
    (hwB : InWin env (regs .x11) 32) (haB : (regs .x11).toNat % 8 = 0) (hoB : env.Owned m top (regs .x11) 32)
    {R : Reg → Word} {M : MachineState} (hI : TInv env ret top regs m R M)
    (hLo : VecT env M (top + 18446744073709551456#64) 16) (hHi : VecT env M (top + 18446744073709551480#64) 16)
    (hS : VecT env M (regs .x11) 24) (hBl : Field.ESumBlocksT.BlocksW env M top (vecPtr M (regs .x11)) 0
      (vecLen M (regs .x11)).toNat)
    (hev : Model.evaluateRust bc pt = some (evalVal bc pt))
    (hBc : BlocksAt env M (regs .x11) bc.blocks)
    (hLv : LiveVecAt env 16 EListAt M (top + 18446744073709551456#64)
      ((Model.eqKernelRust (pt.take (min pt.length Model.blockLog))).map Model.limbs))
    (hHv : LiveVecAt env 16 EListAt M (top + 18446744073709551480#64)
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs)) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
  have hlay := env.layout
  have hnM := hI.2.2.2.2.2.2.2.2.2.2.2.1.2.1
  -- the data the sum's `ZipData` reads, kept across the frame stores
  have hzd : ∀ v0 v1 v2 v3 v4 v5 v6 v7 : Word, ∀ n : Nat,
      (∀ k (h : k < (bc.blocks.take n).length),
        BlockData env (top + 18446744073709551456#64) (chain M top v0 v1 v2 v3 v4 v5 v6 v7)
          ((chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem
            (M.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (24 * k) + 8#64)) (bc.blocks.take n)[k] ∧
        (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem
            (M.getMem (regs .x11 + 8#64) + BitVec.ofNat 64 (24 * k) + 16#64) =
          BitVec.ofNat 64 (bc.blocks.take n)[k].length) ∧
      EListAt (chain M top v0 v1 v2 v3 v4 v5 v6 v7) (M.getMem (top + 18446744073709551488#64))
        (((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).take n) ∧
      LiveVecAt env 16 EListAt (chain M top v0 v1 v2 v3 v4 v5 v6 v7) (top + 18446744073709551456#64)
        ((Model.eqKernelRust (pt.take (min pt.length Model.blockLog))).map Model.limbs) := by
    intro v0 v1 v2 v3 v4 v5 v6 v7 n
    have hK := heapKept_chain (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (v4 := v4) (v5 := v5) (v6 := v6)
      (v7 := v7) hlim hnM
    have hl := hwB.lt
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hI.2.2.2.2.2.2.2.2.2.2.2.1.1
    have hbx : ∀ b : Word, InRange (regs .x11) 24 b →
        (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem b = M.getMem b := fun b hb => by
      unfold InRange at hb
      exact ch_keep (by omega) (by rcases hoB.1 with h | h <;> omega)
    have h8 : (chain M top v0 v1 v2 v3 v4 v5 v6 v7).getMem (regs .x11 + 8#64) = M.getMem (regs .x11 + 8#64) :=
      hbx _ ⟨by rw [toNat_add_ofNat (k := 8) (by omega)]; omega, by rw [toNat_add_ofNat (k := 8) (by omega)]; omega⟩
    refine ⟨?_, ?_, ?_⟩
    · have := blocksData_of (top := top + 18446744073709551456#64)
        (blocksAt_keep hK hBc (by simp only [Layouts.Vec.byteSize]; omega) hbx) n
      rwa [h8] at this
    · obtain ⟨ptr, cap, hv, hlv⟩ := hHv
      have hp : M.getMem (top + 18446744073709551488#64) = ptr := by
        rw [← hv.ptr_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
      rw [hp]
      refine Spec.Transcript.keepEList hK (elist_take hv.elems n) ?_
      unfold Env.Live at hlv ⊢
      simp only [List.length_take, Layouts.E.byteSize] at hlv ⊢
      have : min n _ ≤ _ := Nat.min_le_right n
        ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).length
      omega
    · have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      refine hLv.keep' hK (by simp only [Layouts.Vec.byteSize]; omega) (fun b hb => ?_)
        fun _ hl' he => Spec.Transcript.keepEList hK he hl'
      unfold InRange at hb
      simp only [Layouts.Vec.byteSize] at hb
      exact ch_keep (by omega) (.inl (by omega))
  replace hLo := fun (_ : True) => hLo
  replace hHi := fun (_ : True) => hHi
  replace hS := fun (_ : True) => hS
  replace hBl := fun (_ : True) => hBl
  -- the lengths: the blocks' and the high weights'
  have hbL : (M.getMem (regs .x11 + 16#64)).toNat = bc.blocks.length := by
    obtain ⟨ptr, cap, hv, hlv⟩ := hBc
    have := hv.len_eq
    rw [Runtime.VecHdrT.vecLen_eq] at this
    rw [this, BitVec.toNat_ofNat]
    unfold Env.Live at hlv
    have := (env.next M).isLt
    simp only [Layouts.Vec.byteSize] at hlv
    omega
  have hhL : (M.getMem (top + 18446744073709551496#64)).toNat =
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).length := by
    obtain ⟨ptr, cap, hv, hlv⟩ := hHv
    have := hv.len_eq
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at this
    rw [show top + 18446744073709551496#64 = top + (18446744073709551480#64 + 16#64) from rfl, this,
      BitVec.toNat_ofNat]
    have := hv.cap_lt
    have := hv.len_le
    omega
  have hval := value_eq bc pt rfl
  have hsu := hsum (bc.blocks.take (min bc.blocks.length
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).length))
    (((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).take (min bc.blocks.length
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).length))
    ((Model.eqKernelRust (pt.take (min pt.length Model.blockLog))).map Model.limbs)
  clear hsum hBc hLv hHv
  obtain ⟨-, -, -, -, k21, k22, k23, k24, k25, k26, k27, hM⟩ := id hI
  rv_introT hI
  rv_symT hp with [hL, hlim] using [hsu]
  all_goals try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
  all_goals try simp only [ch_0, ch_48, ch_c]
  all_goals
    have hhe := hW.heapEnd_le
    have hnm := hM.1.1
    have e456 : (top + 18446744073709551456#64).toNat = top.toNat - 160 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hB := buf_num (hS trivial)
    have hH := buf_num (hHi trivial)
    have hLw := buf_num (hLo trivial)
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hB hH hLw
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hH hLw
    have hle : ∀ x : Word, (x <<< 4).toNat ≤ x.toNat * 16 := fun x => by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; exact Nat.mod_le _ _
    have e472 : (top + 18446744073709551472#64).toNat = top.toNat - 144 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e464 : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have htl := hW.top_le
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq] at hBl
  -- the blocks shorter: the zip's length is theirs
  · simp only [Env.Owned, ch_next hlim]
    rcases hB with h0 | ⟨b1, b2, b3⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using h0))
    · have := BitVec.lt_def.1 hc
      rcases hH with h0 | ⟨c1, c2, c3⟩
      · omega
      exact .inr ⟨.inl ⟨b1, by omega⟩, b3, ⟨.inl (by omega), by omega⟩, .inl ⟨c1, by omega⟩, c3,
        ⟨.inl (by omega), by omega⟩⟩
  all_goals try have hlt := BitVec.lt_def.1 hc
  tail_rest
  · obtain ⟨z1, z2, z3⟩ := hzd _ _ _ _ _ _ _ _ (min bc.blocks.length
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).length)
    exact zip_ok ch_0 ch_16 ch_32 (by rw [ch_40, List.length_take]; omega) (by rw [ch_48, ch_c]) z1 z2 z3
      (by simp only [List.length_take]; omega)
  · obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, -⟩ := id hM
    refine post_okF hlim hM hwS hret1_14 keep1_1 hret1_18 hret1_15
      (by simp only [AbiRegs, Tactic.rf]
          exact ⟨trivial, s2, s3, s4, s5, s6, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) ?_
    show ResultEAt _ _ _
    rw [hev]
    exact res_ok hwS.lt (by rw [← hval])
  -- the weights shorter: the zip's length is theirs
  · simp only [Env.Owned, ch_next hlim]
    by_cases hz : (M.getMem (top + 18446744073709551496#64)).toNat = 0
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hz))
    · have := BitVec.le_def.1 hc
      rcases hH with h0 | ⟨c1, c2, c3⟩
      · omega
      rcases hB with h0 | ⟨b1, b2, b3⟩
      · omega
      exact .inr ⟨.inl ⟨b1, by omega⟩, b3, ⟨.inl (by omega), by omega⟩, .inl ⟨c1, by omega⟩, c3,
        ⟨.inl (by omega), by omega⟩⟩
  all_goals have hlt := BitVec.le_def.1 hc
  tail_rest
  · obtain ⟨z1, z2, z3⟩ := hzd _ _ _ _ _ _ _ _ (min bc.blocks.length
      ((Model.eqKernelRust (pt.drop (min pt.length Model.blockLog))).map Model.limbs).length)
    exact zip_ok ch_0 ch_16 ch_32 (by rw [ch_40, List.length_take]; omega) (by rw [ch_48, ch_c]) z1 z2 z3
      (by simp only [List.length_take]; omega)
  · obtain ⟨-, -, -, s1, s2, s3, s4, s5, s6, -⟩ := id hM
    refine post_okF hlim hM hwS hret2_14 keep2_1 hret2_18 hret2_15
      (by simp only [AbiRegs, Tactic.rf]
          exact ⟨trivial, s2, s3, s4, s5, s6, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩) ?_
    show ResultEAt _ _ _
    rw [hev]
    exact res_ok hwS.lt (by rw [← hval])

end Rv64mc.Proof.Bytecode.EvaluateW

/-
  Rv64mcFaithful.ProofF.Bytecode.Evaluate.Data

  **The data `Bytecode::evaluate`'s loops read** (`Dt`), from the entry's facts: each table's elements from its
  `EVecAtH` (`tab_of`), each block, member and position from `BytecodeAtH` (`blks_of`), all in the heap and so read
  through `Fr`.

  ## Main results

  * `rd_heap`, `evec_one`, `tab_of`, `blks_of`
-/

import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts
import Rv64mcFaithful.ProofF.BytecodeNew.Group.GDefs
import Rv64mcFaithful.ProofF.Shared.Lemmas.Block
import Rv64mcFaithful.ProofF.Shared.Lemmas.Layout

namespace Rv64mc.ProofF.Bytecode.Evaluate

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters
open Rv64mc.ProofF.BytecodeNew (BytecodeAtH MemberAtH ResAt BlockAtH)

/-- A heap word is read through `Fr`: below `alloc.top`, so below the stack. -/
theorem rd_heap {env : EnvH} {top : Word} {M : MachineState} (hW : WindowsH env top M) {y : Word}
    (h1 : env.alloc.bottom ≤ y.toNat) (h2 : y.toNat + 8 ≤ env.alloc.top) (h8 : y.toNat % 8 = 0) : Rd env top y := by
  have hlay := env.layout
  exact ⟨hW.heap h1 h2, h8, fun h => by omega⟩

/-- **A nonempty table's one block**: its capacity and pointer words. -/
theorem evec_one {M : MachineState} {a : Word} {es : List (Word × Word)} {bs : List Hole} (h : EVecAtH M a es bs)
    (hne : es ≠ []) : ∃ b, bs = [b] ∧ (M.getMem (a + 8#64)).toNat = b.addr ∧ (M.getMem a).toNat ≠ 0 ∧
      16 * (M.getMem a).toNat < 2 ^ 64 ∧ b.size = alignSize (16 * (M.getMem a).toNat) := by
  have hP : PVecAtH GenF.Layouts.E.byteSize EAtH M a es bs := h
  have hV : VecAtH GenF.Layouts.E.byteSize (fun M a x eb => EAtH M a x ∧ eb = []) M a es bs := hP
  obtain ⟨cap, buf, hc, hle, hlt, hw, -, -⟩ := hV.header
  obtain ⟨buf', hb', rfl⟩ := hP.blocks
  have hl : 0 < es.length := List.length_pos_iff.2 hne
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero, GenF.Layouts.E.byteSize] at hc hw hb'
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hb' ⊢
  rcases hb' with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · omega
  · exact ⟨b, rfl, ha.symm, by omega, by omega, hs⟩

/-- **A table's elements are read through `Fr`**: its buffer in the heap. -/
theorem tab_of {env : EnvH} {top : Word} {M : MachineState} (hW : WindowsH env top M) {a : Word} {es : List E}
    {bs : List Hole} (h : EVecAtH M a (es.map Model.limbs) bs)
    (hbs : ∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0) :
    TabD env top M (M.getMem (a + 8#64)) es := by
  intro k hk
  have hk' : k < (es.map Model.limbs).length := by rw [List.length_map]; exact hk
  have hP : PVecAtH GenF.Layouts.E.byteSize EAtH M a (es.map Model.limbs) bs := h
  have hV : VecAtH GenF.Layouts.E.byteSize (fun M a x eb => EAtH M a x ∧ eb = []) M a (es.map Model.limbs) bs := hP
  obtain ⟨cap, buf, hc, hle, hlt, hw, hb, -⟩ := hV.header
  obtain ⟨buf', hb', rfl⟩ := hP.blocks
  have he := hP.elem hk'
  simp only [GenF.Layouts.Vec.cap, GenF.Layouts.Vec.ptr, BitVec.add_zero, GenF.Layouts.E.byteSize,
    List.length_map] at hc hw hb' he hle
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hb'
  rcases hb' with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · omega
  obtain ⟨b1, b2, b3⟩ := hbs b (List.mem_singleton_self _)
  have := le_alignSize (16 * cap)
  have hkc : 16 * k + 16 ≤ 16 * cap := by omega
  have e0 : (M.getMem (a + 8#64) + BitVec.ofNat 64 (16 * k)).toNat = (M.getMem (a + 8#64)).toNat + 16 * k :=
    toNat_add_ofNat (by omega)
  have e8 : (M.getMem (a + 8#64) + BitVec.ofNat 64 (16 * k) + 8#64).toNat =
      (M.getMem (a + 8#64)).toNat + 16 * k + 8 := by rw [toNat_add_ofNat (k := 8) (by omega), e0]
  simp only [EAtH, GenF.Layouts.E.c0, GenF.Layouts.E.c1, BitVec.add_zero, List.getElem_map] at he
  exact ⟨⟨rd_heap hW (by rw [e0]; omega) (by rw [e0]; omega) (by rw [e0]; omega), he.1⟩,
    ⟨rd_heap hW (by rw [e8]; omega) (by rw [e8]; omega) (by rw [e8]; omega), he.2⟩⟩

/-- **The blocks the loops read**, through `Fr`: each header, member and position in a block of `bbs`, in use and
kept since the entry. -/
theorem blks_of {env : EnvH} {top : Word} {live : List Hole} {m M1 : MachineState} {x : Word}
    {bc : Model.BytecodeRust} {bbs : List Hole} (hW : WindowsH env top M1) (hat : env.alloc.top ≤ 0xc0000000)
    (hblk : ∀ b ∈ live, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top)
    (hkp : ∀ b ∈ live, ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.addr + b.size → M1.getMem y = m.getMem y)
    (hbc : BytecodeAtH m x bc bbs) (hbb : ∀ b ∈ bbs, b ∈ live ∧ b.addr % 8 = 0) :
    bc.blocks.length < 2 ^ 58 ∧ ∀ k (h : k < bc.blocks.length),
      BlkD env top M1 (m.getMem (x + 8#64) + BitVec.ofNat 64 (24 * k)) bc.blocks[k] := by
  have hlay := env.layout
  obtain ⟨o, bbsL, ho, hos, ⟨hlen, hB⟩, rfl⟩ := hbc.blocks
  obtain ⟨ho1, ho8⟩ := hbb o (List.mem_cons_self ..)
  obtain ⟨o1, o2⟩ := hblk o ho1
  have hoa := le_alignSize (24 * bc.blocks.length)
  refine ⟨by omega, fun k hk => ?_⟩
  have hk' : k < bbsL.length := by omega
  obtain ⟨hc, hl16, hres⟩ := hB k hk hk'
  have kin := hkp o ho1
  have eh : (m.getMem (x + 8#64) + BitVec.ofNat 64 (24 * k)).toNat = o.addr + 24 * k := by
    rw [toNat_add_ofNat (by omega), ho]
  have eh8 : (m.getMem (x + 8#64) + BitVec.ofNat 64 (24 * k) + 8#64).toNat = o.addr + 24 * k + 8 := by
    rw [toNat_add_ofNat (k := 8) (by omega), eh]
  have eh16 : (m.getMem (x + 8#64) + BitVec.ofNat 64 (24 * k) + 16#64).toNat = o.addr + 24 * k + 16 := by
    rw [toNat_add_ofNat (k := 16) (by omega), eh]
  refine ⟨⟨rd_heap hW (by rw [eh16]; omega) (by rw [eh16]; omega) (by rw [eh16]; omega),
    (kin _ (by rw [eh16]; omega) (by rw [eh16]; omega)).trans hl16⟩,
    rd_heap hW (by rw [eh8]; omega) (by rw [eh8]; omega) (by rw [eh8]; omega), ?_⟩
  rw [kin _ (by rw [eh8]; omega) (by rw [eh8]; omega)]
  rcases hres with ⟨hnil, -, -⟩ | ⟨r, pbs, hbk, hqr, hrs, hpl, hqfit, hM⟩
  · rw [hnil]; exact ⟨by simp, fun j hj => absurd hj (by simp)⟩
  have hsub : ∀ b ∈ bbsL[k], b ∈ o :: bbsL.flatten := fun b hb =>
    List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨bbsL[k], List.getElem_mem hk', hb⟩)
  obtain ⟨hr1, hr8⟩ := hbb r (hsub r (by rw [hbk]; exact List.mem_cons_self ..))
  obtain ⟨r1, r2⟩ := hblk r hr1
  have hra := le_alignSize (32 * bc.blocks[k].length)
  have kr := hkp r hr1
  refine ⟨by omega, fun j hj => ?_⟩
  have hj' : j < pbs.length := by omega
  obtain ⟨hw0, c, hc8, hp16, hl24, hlec, hpbs, hhalves⟩ := hM j hj hj'
  have hpb := hsub pbs[j] (by rw [hbk]; exact List.mem_cons_of_mem _ (List.getElem_mem hj'))
  obtain ⟨hp1, hp8⟩ := hbb _ hpb
  obtain ⟨p1, p2⟩ := hblk _ hp1
  have hpa := le_alignSize (2 * c)
  have kp := hkp _ hp1
  set q := m.getMem (m.getMem (x + 8#64) + BitVec.ofNat 64 (24 * k) + 8#64)
  have ea : (q + BitVec.ofNat 64 (32 * j)).toNat = r.addr + 32 * j := by rw [toNat_add_ofNat (by omega), hqr]
  have ea16 : (q + BitVec.ofNat 64 (32 * j) + 16#64).toNat = r.addr + 32 * j + 16 := by
    rw [toNat_add_ofNat (k := 16) (by omega), ea]
  have ea24 : (q + BitVec.ofNat 64 (32 * j) + 24#64).toNat = r.addr + 32 * j + 24 := by
    rw [toNat_add_ofNat (k := 24) (by omega), ea]
  refine ⟨⟨rd_heap hW (by rw [ea]; omega) (by rw [ea]; omega) (by rw [ea]; omega),
      (kr _ (by rw [ea]; omega) (by rw [ea]; omega)).trans hw0⟩,
    rd_heap hW (by rw [ea16]; omega) (by rw [ea16]; omega) (by rw [ea16]; omega),
    ⟨rd_heap hW (by rw [ea24]; omega) (by rw [ea24]; omega) (by rw [ea24]; omega),
      (kr _ (by rw [ea24]; omega) (by rw [ea24]; omega)).trans hl24⟩, by omega, fun i hi => ?_⟩
  rw [kr _ (by rw [ea16]; omega) (by rw [ea16]; omega), hp16]
  have eb : (BitVec.ofNat 64 pbs[j].addr).toNat = pbs[j].addr := by rw [BitVec.toNat_ofNat]; omega
  have ep : (BitVec.ofNat 64 pbs[j].addr + BitVec.ofNat 64 (2 * i)).toNat = pbs[j].addr + 2 * i := by
    rw [toNat_add_ofNat (by omega), eb]
  have hal := toNat_alignToDword (BitVec.ofNat 64 pbs[j].addr + BitVec.ofNat 64 (2 * i))
  rw [ep] at hal
  have hH := (Rv64mc.ProofF.BytecodeNew.Grp.halvesAt_iff (by rw [eb]; omega) (by rw [eb]; omega)).1 hhalves i hi
  refine ⟨hW.heap (by rw [ep]; omega) (by rw [ep]; omega), by rw [ep]; omega, fun h => by omega, ?_⟩
  rw [Rv64mc.ProofF.BytecodeNew.Grp.getHalfword_keep
    (W := fun y => ¬ (pbs[j].addr ≤ y.toNat ∧ y.toNat < pbs[j].addr + pbs[j].size))
    (fun y hy => kp y (not_not.1 hy).1 (not_not.1 hy).2) (not_not.2 ⟨by omega, by omega⟩)]
  exact hH

end Rv64mc.ProofF.Bytecode.Evaluate

/-
  Rv64mcFaithful.ProofF.BytecodeNew.Members.RunDrop

  The end of the second `counting_sort` and the result's allocation in `Bytecode::new`'s `block_members` (labels 687
  to 709, regions R14 and R15's start): `starts` freed (`deallocate`, `Alloc.Deallocate.DeallocSpecTC` through its
  site contract `DeallocSpecTC.site`, `used` lowered, the model's `deallocate`), the `32 d ≤ isize::MAX` check (never
  failing: `d ≤ 2^14`), then with no group the empty result (pointer 8) to label 743 (`drop_zero`), else
  `__rust_alloc(32 d, 8)` (`Hyps.RustAllocSpecT`, exact, through `RustAllocSpecT.site`) and the map loop's set-up,
  to its head (label 710, `drop_some`).

  ## Main results

  * `drop_run`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Members.RunPlace
import Rv64mcFaithful.ProofF.Auto.Site

namespace Rv64mc.ProofF.BytecodeNew.Members

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.BlockMembers Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps (RustAllocSpecT RustAllocPost RustAllocStop)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)
open Rv64mc.ProofF.Auto (AllocAtS allocAt_setMem keepA_out)

theorem shl5_ofNat {d : Nat} (_h : 32 * d < 2 ^ 64) : BitVec.ofNat 64 d <<< 5 = BitVec.ofNat 64 (32 * d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **`starts` freed, then the result's buffer** (labels 687 to 709): the model's `deallocate` of `starts`; no group:
to label 743 with the empty result; else `__rust_alloc(32 d, 8)` (the stop only where `galloc` fails), to the map
loop's head (label 710). -/
theorem drop_run {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD needA : Nat}
    {sp : Word} (F : Fx env p i L needS needC needD sp) (hra : RustAllocSpecT env p L.rustAlloc.idx needA)
    (hstkA : env.stackLimit.toNat + needA ≤ sp.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {M0 : MachineState} (hw : WindowsH env sp M0)
    {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole} {d n : Nat} {S : Word}
    (hd : d ≤ 16384) (hn : n ≤ 16384)
    (hR : R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
      R .x27 = S ∧ R .x24 = BitVec.ofNat 64 (8 * (n + 2)) ∧ R .x25 = BitVec.ofNat 64 d)
    (h48 : M.getMem (sp + 72#64) = 0x7ffffffffffffff8#64)
    (hA : AllocAt env.alloc M g (⟨S.toNat, alignSize (8 * (n + 2))⟩ :: lv)) (hSt : env.Static M)
    (hc : M.code = M0.code)
    (hstop : ∀ l', 0 < d → g.list.deallocate S.toNat (alignSize (8 * (n + 2))) = some l' →
      galloc ⟨l', g.used - alignSize (8 * (n + 2))⟩ (32 * d) 8 = none → ∀ fr st r' m', r' .x10 = 2 →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hz : ∀ l' R' M', d = 0 → g.list.deallocate S.toNat (alignSize (8 * (n + 2))) = some l' →
      (R' .x2 = sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧ R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧
        R' .x21 = R .x21 ∧ R' .x22 = R .x22 ∧ R' .x23 = R .x23 ∧ R' .x25 = R .x25 ∧ R' .x26 = R .x26 ∧
        R' .x18 = 2#64 ∧ R' .x24 = 0#64 ∧ R' .x27 = 8#64) →
      AllocAt env.alloc M' ⟨l', g.used - alignSize (8 * (n + 2))⟩ lv → FrameW (StepW env lv sp) M M' →
      env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1486, ret, top⟩ :: rest, R', M'⟩)
    (hnz : ∀ l' (Rs : Word) g'' R' M', 0 < d → g.list.deallocate S.toNat (alignSize (8 * (n + 2))) = some l' →
      galloc ⟨l', g.used - alignSize (8 * (n + 2))⟩ (32 * d) 8 = some (Rs.toNat, g'') →
      (R' .x2 = sp ∧ R' .x8 = R .x8 ∧ R' .x9 = R .x9 ∧ R' .x19 = R .x19 ∧ R' .x20 = R .x20 ∧
        R' .x21 = R .x21 ∧ R' .x22 = R .x22 ∧ R' .x23 = R .x23 ∧ R' .x25 = R .x25 ∧ R' .x26 = R .x26 ∧
        R' .x18 = 2#64 ∧ R' .x24 = 0#64 ∧ R' .x27 = BitVec.ofNat 64 (8 * d) ∧ R' .x11 = Rs + 8#64 ∧
        R' .x12 = BitVec.ofNat 64 (8 * d) ∧ R' .x13 = R .x26) →
      M'.getMem (sp + 80#64) = Rs →
      AllocAt env.alloc M' g'' (⟨Rs.toNat, alignSize (32 * d)⟩ :: lv) →
      (⟨Rs.toNat, alignSize (32 * d)⟩ : Hole) ∉ lv → env.alloc.bottom ≤ Rs.toNat →
      Rs.toNat + alignSize (32 * d) ≤ env.alloc.top → Rs.toNat % 8 = 0 →
      FrameW (fun a => a.toNat = sp.toNat + 80 ∨ StepW env lv sp a) M M' → env.Static M' → M'.code = M.code →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1420, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1374, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hal := F.al
  have htop := F.top
  have hstk := F.stk
  have hsl := hw.stackLimit_ge
  have hle := hw.heapEnd_le
  have hlay := env.layout
  have hss := env.stat_le_stack
  obtain ⟨r2, r9, r8, r27, r24, r25⟩ := id hR
  have I := img_of F.hae
  have e8 : (BitVec.ofNat 64 env.alloc.heap + 8#64).toNat = env.alloc.heap + 8 := by rw [I.heap]; rfl
  have eH : (BitVec.ofNat 64 env.alloc.heap).toNat = env.alloc.heap := by rw [I.heap]; rfl
  have hsz : (BitVec.ofNat 64 (8 * (n + 2))).toNat = 8 * (n + 2) := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨l', hd', -, -, -⟩ := deallocate_canon _ _ _ hA.1.2.2.1 (List.mem_cons_self ..)
  have hgD := F.hdea.site F.hae (b := ⟨S.toNat, alignSize (8 * (n + 2))⟩) (lv := _ :: lv) (List.mem_cons_self ..)
    (List.erase_cons_head ..) hd' eH
  have hgA := hra.site F.hae (g := ⟨l', g.used - alignSize (8 * (n + 2))⟩) (lv := lv) le_rfl
  have hA' := AllocAtS.intro hA
  have e72 : (sp + 72#64).toNat = sp.toNat + 72 := toNat_add_ofNat (by omega)
  have e80 : (sp + 80#64).toNat = sp.toNat + 80 := toNat_add_ofNat (by omega)
  have hok' := env.alloc_ok.2.2.2.2
  have hheap := I.heap
  have hstat := I.stat
  have e32 : (BitVec.ofNat 64 d <<< 5).toNat = 32 * d := by
    rw [shl5_ofNat (by omega), BitVec.toNat_ofNat]; omega
  have hd0 : ¬ BitVec.ofNat 64 d = 0#64 → 0 < d := fun hc => Nat.pos_of_ne_zero fun h => hc (by rw [h])
  rv_introT hR
  rv_symTH hp stop [1420, 1486] with [hL] using [hgD, hgA]
  · rw [hsz]
  · -- `capacity_overflow`, never: `32 d` is far below the bound
    exfalso
    rw [hret1_14 _ fun hw' => stepW_not hw' (by omega) (by omega), h48, shl5_ofNat (by omega),
      ofNat_lt (by omega) (by omega)] at hc
    omega
  · -- no group
    have hz0 : d = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    exact hz l' _ _ hz0 hd' ⟨rfl, r8.symm, r9.symm, rfl, rfl, rfl, rfl, rfl, r25.symm, rfl, rfl, rfl, rfl⟩
      hret1_18.get (FrameW.setMem hret1_14 (StepW.static (by rw [eH]) (by rw [eH]; omega)))
      (EnvH.static_setMem hret1_15 (by rw [eH]; omega)) (by rw [MachineState.code_setMem, hret1_19])
  · exact fun fr st r' m' hs => hstop l' (hd0 hc) hd' (by rw [← e32]; exact hs.2) fr st r' m' hs.1
  obtain ⟨g'', hN⟩ := hret3_16
  rw [e32] at hN
  have hA6 := allocAt_setMem (v := r3 .x10) (a := sp + 80#64) hN.mem (keepA_out hN.mem.1 (by rw [e80]; omega))
  refine hnz l' (r3 .x10) g'' _ _ (hd0 hc) hd' hN.eq ⟨rfl, r8.symm, r9.symm, rfl, rfl, rfl, rfl, rfl, r25.symm, rfl,
    rfl, rfl, by simp only [Tactic.rf]; rw [shl3_ofNat (by omega)], rfl,
    by simp only [Tactic.rf]; rw [shl3_ofNat (by omega)], rfl⟩ MachineState.getMem_setMem_eq hA6 hN.fresh hN.lo hN.hi
    hN.al8 ?_ (EnvH.static_setMem_stack hret3_15 (by omega))
    (by rw [MachineState.code_setMem, hret3_17, MachineState.code_setMem]; exact hret1_19)
  exact (((FrameW.setMem hret1_14 (StepW.static (by rw [eH]) (by rw [eH]; omega))).mono fun a ha => .inr ha).trans
    hret3_14 fun a ha => .inr ha).setMem (.inl e80)

end Rv64mc.ProofF.BytecodeNew.Members

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.BytecodeNew.Members.drop_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.BytecodeNew.Members.drop_run

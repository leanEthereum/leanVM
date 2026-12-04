/-
  Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols

  **`Flushes::memory_cols` is total** (`MemoryColsC`, `Layout/Flushes/Defs.lean`) over any program holding its
  template (`Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols`, 173 labels), from the contracts of
  `allocate_first_fit` (`AffSpecT`), `col` (`ColC`), `Flushes::memory` (`MemoryC`), `deallocate` (`DeallocSpecTC`)
  and `halt`.

  `memory_cols(f, address, count, columns)` builds the limbs `col(columns[0], 0)` and `col(columns[1], 0)` (or
  `constant(ZERO)` in a one-term buffer, the inlined `allocate_first_fit`, halting on `Err`), calls `memory` on them
  and drops them.

  **The proof**: the run's fixed facts (`MemoryCols/Defs.lean`'s `Fx`) from the contract's precondition, then
  `MemoryCols/Entry.lean`'s `entry`, `MemoryCols/Copy.lean`'s `copy`, `MemoryCols/Limb2.lean`'s `brA` and `brB`,
  `MemoryCols/Mem.lean`'s `mem_step`, `MemoryCols/Drop.lean`'s `headT`, `loopT` and `bufT` for each limb, and
  `MemoryCols/Exit.lean`'s `exit_ok`.

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.MemoryCols.Exit

namespace Rv64mc.ProofF.Layout.Flushes.MemoryCols

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Drop.VecVecForm (formB)
open Rv64mc.GenF.Verifier.Layout.Flushes.MemoryCols (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needC needM needD : Nat} {top ret : Word}
  {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes} {address : Form}
  {cols : List Word} {ebs abs : List Hole} {Q : State rvIsa → Prop} {rest : List Frame}

/-- **The drops and the exit**, from `S5` at label 88. -/
theorem drops (F : Fx env p i L needC needM needD top m0 R0 live own τ f address cols ebs abs)
    {cbs0 cbs1 : List Hole} {R : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hS : S5 env top ret R0 m0 live own τ f address cols ebs cbs0 cbs1 R M g lv)
    (hk : ∀ r' m', HoldsTH.post env (fun regs m r' m' => HeapPost env.alloc live own τ
        (memoryColsP f.push.length f.pull.length address (regs .x12).toNat (cols.map BitVec.toNat))
        (MemoryColsPost f address cols ebs abs live own τ regs m r' m') m') (HeapW env live own FlushesOut) ret top
        R0 m0 r' m' → rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 176, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨_, -, hol, -⟩ := F.hheap
  obtain ⟨hnd, hlv, -⟩ := own5_ok hS hol
  obtain ⟨v0, h0⟩ := hS.f0
  obtain ⟨v1, h1⟩ := hS.f1
  have hok0 := Rv64mc.ProofF.Layout.DropBridge.formOk_of (Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat _) h0
  have hok1 := Rv64mc.ProofF.Layout.DropBridge.formOk_of (c := (top + 18446744073709551368#64).toNat) (by
    rw [Rv64mc.ProofF.Layout.DropBridge.ofNat_toNat, spOf, BitVec.add_assoc]; rfl) h1
  have hX0 : X5 env top R0 m0 M lv (own5 M top) (R .x8) (own5 M top) (lv.diff (own5 M top)) R M :=
    ⟨⟨hS.r2, hS.r21, rfl, hS.r22, hS.r23, hS.r24, hS.r25, hS.r26, hS.r27, fun _ _ => rfl, fun _ _ => rfl, hS.static,
      hS.code⟩, ⟨g, lv, hS.mem, hnd, fun c hc => ⟨hlv c hc, hc⟩, rfl, fun c hc _ => hc, fun _ _ _ _ => rfl⟩⟩
  have kB : ∀ w8 r' M', X5 env top R0 m0 M lv (own5 M top) w8 (formB M (top + 18446744073709551368#64).toNat)
      (lv.diff (own5 M top)) r' M' → At p i Q ret top rest 250 r' M' := fun w8 r' M' hX =>
    headTB F hok1 (by rwa [List.append_nil])
      (fun _ _ _ hH => loopTB F _ _ _ _ hH fun _ _ hX' => bufTB F hX' fun _ _ hX'' => exit_ok F hS hX'' hk)
      fun _ _ hX' => bufTB F hX' fun _ _ hX'' => exit_ok F hS hX'' hk
  exact headTA F hok0 hX0 (fun _ _ _ hH => loopTA F _ _ _ _ hH fun _ _ hX => bufTA F hX (kB _))
    fun _ _ hX => bufTA F hX (kB _)

/-- **`memory_cols` is total** (`MemoryColsC`), with `col`'s, `memory`'s and `deallocate`'s contracts at `needC`,
`needM` and `needD` bytes of stack below its own 272. -/
theorem total {need : Nat} (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hnC : 272 + needC ≤ need) (hnM : 272 + needM ≤ need)
    (hnD : 272 + needD ≤ need) (hF : AffSpecT env p L.allocateFirstFit.idx) (hC : ColC env p L.col.idx needC)
    (hM : MemoryC env p L.memory.idx needM) (hDe : DeallocSpecTC env p L.deallocate.idx needD)
    (hH : HaltH env p L.halt.idx) :
    MemoryColsC env p i need := by
  rintro f address cols ebs abs live own τ Q ret top rest regs m ⟨⟨⟨he1, he2⟩, hstk, hst, hpre, hal⟩, hw⟩ hstop hk
  obtain ⟨hpre, hheap⟩ := hpre
  have F : Fx env p i L needC needM needD top m regs live own τ f address cols ebs abs :=
    ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, hF, hC, hM, hDe, hH, by omega, by omega, by omega, hal, hw, he2, hpre,
      hheap⟩
  exact entry F hstop he1 hst fun _ _ _ _ _ hS2 => copy F hS2
    (fun _ _ hS3 h2l => brA F hstop hS3 h2l fun _ _ _ _ _ hS4 => mem_step F hstop hS4 fun _ _ _ _ hS5 => drops F hS5 hk)
    fun _ _ hS3 h1 => brB F hstop hS3 h1 fun _ _ _ _ _ hS4 => mem_step F hstop hS4 fun _ _ _ _ hS5 => drops F hS5 hk

end Rv64mc.ProofF.Layout.Flushes.MemoryCols

/--
info: 'Rv64mc.ProofF.Layout.Flushes.MemoryCols.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Flushes.MemoryCols.total

/-
  Rv64mc.Proof.Layout.TablesHeadF

  The entry of `tables` (function 175) with values, up to the loop's head (`TablesT.Head` again). `flushes_keccak`'s
  value at `top - 896` is held as of `NEXT` after it (`FlIn`); `from_elem` fills a fresh buffer `P` with 92 pairs
  `(0, 0)` and its header is copied to `top - 920`; `memset` zeroes the state at `top - 848` (`zero_state`),
  `keccak_f` makes it `outW` (`kf_state`), `memcpy` copies it to `top - 616`. Every later write lies in
  `[top - 848, top - 400)` or above `NEXT` (`kept_cp`), so the loop's head holds `KV` with no lane stored
  (`head_valsF`).

  ## Main definitions

  * `KPostF`, `MPostV`, `CPostV`

  ## Main results

  * `zero_state`, `kf_state`, `kept_cp`, `head_valsF`
-/

import Rv64mc.Proof.Layout.TablesLoopF
import Rv64mc.Proof.Layout.TablesRoundsF
import Rv64mc.Proof.Layout.FlushesKeccakF
import Rv64mc.Spec.Runtime.MemsetOwned
import Rv64mc.Spec.Hash.KeccakF
import Rv64mc.Proof.Transcript.Bytes

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecHdrT (vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn)
open Rv64mc.Proof.Layout.TablesVals (outW padW)
open Rv64mc.Proof.Layout.TablesBaseT

variable {env : Env}

/-- `flushes_keccak`'s functional postcondition, sealed. -/
@[irreducible] def KPostF (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  FlushesKeccakF.PostF env regs m r' m'

/-- `memset`'s total and partial postconditions, sealed. -/
@[irreducible] def MPostV (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  Runtime.MemsetT.MemsetPostT regs m r' m' ∧ SetPost regs m r' m'

/-- `keccak_f`'s total and partial postconditions at the zero state, sealed. -/
@[irreducible] def CPostV (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  True ∧ Spec.Hash.KeccakF.Post (List.replicate 25 0#64) regs m r' m'

/-- **`memset(top - 848, 0, 200)`** leaves the zero state. -/
theorem zero_state {M M' : MachineState} {top : Word} {R R' : Reg → Word} (htl : 928 ≤ top.toNat)
    (htl2 : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (r10 : R .x10 = top + 18446744073709550768#64) (r11 : R .x11 = 0#64) (r12 : R .x12 = 200#64)
    (h : MPostV R M R' M') : WordsAt M' (top + 18446744073709550768#64) (List.replicate 25 0#64) := by
  unfold MPostV SetPost at h
  obtain ⟨-, -, hb, -⟩ := h
  rw [r10, r11, r12] at hb
  have q848 := top_sub (top := top) (c := 18446744073709550768#64) (k := 848) rfl (by omega)
  refine ⟨by simp only [List.length_replicate]; omega, fun j hj => ?_⟩
  simp only [List.length_replicate] at hj
  rw [List.getElem_replicate]
  have ej : (top + 18446744073709550768#64 + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 848 + 8 * j := by
    rw [toNat_add_ofNat (by omega), q848]
  refine Proof.Transcript.getMem_of_zero_bytes (by rw [ej]; omega) fun k hk => ?_
  have e : top + 18446744073709550768#64 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 k =
      top + 18446744073709550768#64 + BitVec.ofNat 64 (8 * j + k) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  rw [e, hb _ (by rw [show (200#64 : Word).toNat = 200 from rfl]; omega)]
  rfl

/-- **`keccak_f` on the zero state at `top - 848`** leaves `outW`. -/
theorem kf_state {M M' : MachineState} {top : Word} {R R' : Reg → Word}
    (r10 : R .x10 = top + 18446744073709550768#64) (h : CPostV R M R' M') :
    WordsAt M' (top + 18446744073709550768#64) outW := by
  unfold CPostV Spec.Hash.KeccakF.Post at h
  rw [r10] at h
  exact h.2

/-- **Agreement from the header's copy to the loop's head**: below `NEXT` after `from_elem`, and in the frame outside
    `[top - 848, top - 400)` below the saved words. -/
theorem kept_cp {M2 M3 M4 M6 : MachineState} {top : Word} {R3 R4 R6 : Reg → Word}
    (htl : top.toNat ≤ 3221225472) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hx2 : (env.next M2).toNat ≤ env.heapEnd.toNat)
    (f3 : env.Frame (top + 18446744073709550688#64) (CopyOut R3 (cp M2 top)) (cp M2 top) M3)
    (r3 : R3 .x10 = top + 18446744073709550768#64) (r3' : R3 .x12 = 200#64)
    (f4 : env.Frame (top + 18446744073709550688#64) (Spec.Hash.KeccakF.Out R4 M3) M3 M4)
    (r4 : R4 .x10 = top + 18446744073709550768#64)
    (f6 : env.Frame (top + 18446744073709550688#64) (CopyOut R6 M4) M4 M6)
    (r6 : R6 .x10 = top + 18446744073709551000#64) (r6' : R6 .x12 = 200#64) :
    ∀ x : Word, (x.toNat < (env.next M2).toNat ∨ top.toNat ≤ x.toNat + 928 ∧
      (x.toNat + 848 < top.toNat ∨ top.toNat ≤ x.toNat + 400)) →
      ((M6.setMem (top + 18446744073709551200#64) 0#64).setMem (top + 18446744073709551208#64) 0#64).getMem x =
        (cp M2 top).getMem x := by
  have hlay := env.layout
  have q848 := top_sub (top := top) (c := 18446744073709550768#64) (k := 848) rfl (by omega)
  have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
  have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
  have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have q928 := top_sub (top := top) (c := 18446744073709550688#64) (k := 928) rfl (by omega)
  have hn : env.next (cp M2 top) = env.next M2 := by
    show (cp M2 top).getMem env.nextAddr = M2.getMem env.nextAddr
    have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
    have q912 := top_sub (top := top) (c := 18446744073709550704#64) (k := 912) rfl (by omega)
    have q904 := top_sub (top := top) (c := 18446744073709550712#64) (k := 904) rfl (by omega)
    unfold cp; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]
  have n3 := f3.1; have n4 := f4.1; have n6 := f6.1
  have x3 := f3.2.1; have x4 := f4.2.1; have x6 := f6.2.1
  rw [hn] at n3
  intro x hx
  have hxa : x ≠ env.nextAddr := fun e => by rw [e] at hx; omega
  rw [get_ne (by omega), get_ne (by omega)]
  rw [fkeep f6 (by omega) (by omega) hxa fun ha => by
      have := Hash.KeccakFT.copyOut_frame (o := 616) q616 (by omega) r6 ha
      rw [r6', show (200#64 : Word).toNat = 200 from rfl] at this; omega,
    fkeep f4 (by omega) (by omega) hxa fun ha => by
      unfold Spec.Hash.KeccakF.Out InRange at ha; rw [r4] at ha
      have e : Spec.Hash.KeccakF.stateBytes = 200 := rfl
      omega,
    fkeep f3 (by omega) (by rw [hn]; omega) hxa fun ha => by
      have := Hash.KeccakFT.copyOut_frame (o := 848) q848 (by omega) r3 ha
      rw [r3', show (200#64 : Word).toNat = 200 from rfl] at this; omega]

/-- **The header's copy** writes only `[top - 920, top - 896)`. -/
theorem cp_keep {M : MachineState} {top x : Word} (htl : 928 ≤ top.toNat)
    (hx : x.toNat + 920 < top.toNat ∨ top.toNat ≤ x.toNat + 896) : (cp M top).getMem x = M.getMem x := by
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  have q912 := top_sub (top := top) (c := 18446744073709550704#64) (k := 912) rfl (by omega)
  have q904 := top_sub (top := top) (c := 18446744073709550712#64) (k := 904) rfl (by omega)
  unfold cp; rw [get_ne (by omega), get_ne (by omega), get_ne (by omega)]

/-- **The `KECCAK` `Table` at the loop's head**: `KV` with no lane stored, its `Flushes` as of `NEXT` after
    `flushes_keccak`, given a memory `M` that agrees with the header's copy below `NEXT` after `from_elem` and in the
    frame outside `[top - 848, top - 400)` (`kept_cp`). -/
theorem head_valsF {m M1 M2 M : MachineState} {top ret : Word} {regs R1 R1' R2 R2' : Reg → Word}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat)
    (f2 : env.Frame (top + 18446744073709550688#64) (SretVecOut R2 M1) M1 M2)
    (r1 : R1 .x10 = top + 18446744073709550720#64) (p1 : KPostF env R1 (ent m top ret regs) R1' M1)
    (r2 : R2 .x10 = top + 18446744073709551552#64) (r2' : R2 .x12 = 92#64) (r2'' : R2 .x11 = 0#64)
    (p2 : EPostV env R2 M1 R2' M2)
    (kc : ∀ x : Word, (x.toNat < (env.next M2).toNat ∨ top.toNat ≤ x.toNat + 928 ∧
      (x.toNat + 848 < top.toNat ∨ top.toNat ≤ x.toNat + 400)) → M.getMem x = (cp M2 top).getMem x) :
    KV env top (env.next M1).toNat 0 M := by
  have hlay := env.layout
  have htl := hW.top_le
  have q928 := top_sub (top := top) (c := 18446744073709550688#64) (k := 928) rfl (by omega)
  have q896 := top_sub (top := top) (c := 18446744073709550720#64) (k := 896) rfl (by omega)
  have q64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have q920 := top_sub (top := top) (c := 18446744073709550696#64) (k := 920) rfl (by omega)
  have n2 := f2.1
  have x2 := f2.2.1
  have k2 : ∀ x : Word, (x.toNat < (env.next M1).toNat ∨ top.toNat ≤ x.toNat + 928) →
      (x.toNat + 64 < top.toNat ∨ top.toNat ≤ x.toNat + 40 ∨ x.toNat < (env.next M1).toNat) →
      M2.getMem x = M1.getMem x := fun x h1 h2 =>
    fkeep f2 (by omega) (by omega) (fun e => by rw [e] at h1; omega) fun ha => by
      unfold SretVecOut InRange at ha; rw [r2] at ha; simp only [Layouts.Vec.byteSize] at ha; omega
  have kM2 : ∀ x : Word, (x.toNat < (env.next M2).toNat ∨ top.toNat ≤ x.toNat + 928 ∧
      (x.toNat + 848 < top.toNat ∨ top.toNat ≤ x.toNat + 400)) → (x.toNat + 920 < top.toNat ∨
      top.toNat ≤ x.toNat + 896) → M.getMem x = M2.getMem x := fun x h1 h2 => by
    rw [kc x h1, cp_keep (by omega) h2]
  unfold KPostF FlushesKeccakF.PostF FlushesKeccakBaseT.PostT at p1
  rw [r1] at p1
  obtain ⟨hFF, hFI⟩ := p1
  obtain ⟨p2, v2⟩ := epostV p2
  unfold EPost Runtime.CloneT.ClonePostT at p2
  unfold EVal Runtime.FromElemEW.Post at v2
  rw [r2, r2'] at p2
  rw [r2, r2', r2''] at v2
  obtain ⟨-, hl, hfr⟩ := p2
  rcases hfr with h0 | ⟨fr1, fr2⟩
  · exact absurd h0 (by decide)
  have e92 : (92#64 : Word).toNat = 92 := rfl
  rw [e92] at fr2 v2
  have q56 : (top + 18446744073709551552#64 + 8#64).toNat = top.toNat - 56 := by
    rw [toNat_add_ofNat (by omega), q64]; omega
  have q48 : (top + 18446744073709551552#64 + 16#64).toNat = top.toNat - 48 := by
    rw [toNat_add_ofNat (by omega), q64]; omega
  have q912 : (top + 18446744073709550696#64 + 8#64).toNat = top.toNat - 912 := by
    rw [toNat_add_ofNat (by omega), q920]; omega
  have q904 : (top + 18446744073709550696#64 + 16#64).toNat = top.toNat - 904 := by
    rw [toNat_add_ofNat (by omega), q920]; omega
  have q704 := top_sub (top := top) (c := 18446744073709550704#64) (k := 912) rfl (by omega)
  have q712 := top_sub (top := top) (c := 18446744073709550712#64) (k := 904) rfl (by omega)
  have ep64 : vecPtr M (top + 18446744073709551552#64) = vecPtr M2 (top + 18446744073709551552#64) := by
    rw [vecPtr_eq, vecPtr_eq, kM2 _ (.inr ⟨by omega, .inr (by omega)⟩) (.inr (by omega))]
  have ep920 : vecPtr M (top + 18446744073709550696#64) = vecPtr M2 (top + 18446744073709551552#64) := by
    rw [vecPtr_eq, vecPtr_eq, kc _ (.inr ⟨by omega, .inl (by omega)⟩)]
    unfold cp
    rw [get_ne (by omega), show top + 18446744073709550696#64 + 8#64 = top + 18446744073709550704#64 by
      rw [BitVec.add_assoc]; rfl, MachineState.getMem_setMem_eq, BitVec.add_assoc]
    rfl
  have el920 : vecLen M (top + 18446744073709550696#64) = 92#64 := by
    rw [vecLen_eq, kc _ (.inr ⟨by omega, .inl (by omega)⟩)]
    unfold cp
    rw [show top + 18446744073709550696#64 + 16#64 = top + 18446744073709550712#64 by
      rw [BitVec.add_assoc]; rfl, MachineState.getMem_setMem_eq, ← hl, vecLen_eq, BitVec.add_assoc]
    rfl
  refine ⟨by rw [ep920, ep64], el920, ?_, ?_, by rw [ep920]; omega⟩
  · rw [ep920]
    exact v2.keep fun b hb => by
      unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_replicate] at hb
      exact kM2 b (.inl (by omega)) (by omega)
  · have hlt := FormReprT.vecT_lt hFF.1
    refine (FlushesInBuild.FlIn.of hFI hFF.1 hFF.2.1).keep (fun x hx => ?_) fun b l1 l2 => ?_
    · rw [kM2 x (.inl (by omega)) (by omega), k2 x (.inl hx) (.inr (.inr hx))]
    · rw [q896] at l1 l2
      have h1 := kM2 b (.inr ⟨by omega, .inl (by omega)⟩) (.inr (by omega))
      rw [h1, k2 b (.inr (by omega)) (.inl (by omega))]

/-- **`top - 64`'s pointer** at the loop's head is `from_elem`'s. -/
theorem ptr64_kept {M2 M : MachineState} {top : Word} (htl : 928 ≤ top.toNat)
    (kc : ∀ x : Word, (x.toNat < (env.next M2).toNat ∨ top.toNat ≤ x.toNat + 928 ∧
      (x.toNat + 848 < top.toNat ∨ top.toNat ≤ x.toNat + 400)) → M.getMem x = (cp M2 top).getMem x) :
    vecPtr M (top + 18446744073709551552#64) = vecPtr M2 (top + 18446744073709551552#64) := by
  have q64 := top_sub (top := top) (c := 18446744073709551552#64) (k := 64) rfl (by omega)
  have q56 : (top + 18446744073709551552#64 + 8#64).toNat = top.toNat - 56 := by
    rw [toNat_add_ofNat (by omega), q64]; omega
  rw [vecPtr_eq, vecPtr_eq, kc _ (.inr ⟨by omega, .inr (by omega)⟩), cp_keep htl (.inr (by omega))]

/-- **The state copied to `top - 616`**, then the two stores past it: `outW`. -/
theorem state_copy {M4 M6 : MachineState} {top : Word} (htl : 928 ≤ top.toNat) (htl2 : top.toNat ≤ 3221225472)
    (h16 : top.toNat % 16 = 0)
    (hb : ∀ k < (200#64 : Word).toNat, M6.getByte (top + 18446744073709551000#64 + BitVec.ofNat 64 k) =
      M4.getByte (top + 18446744073709550768#64 + BitVec.ofNat 64 k))
    (hw : WordsAt M4 (top + 18446744073709550768#64) outW) :
    WordsAt ((M6.setMem (top + 18446744073709551200#64) 0#64).setMem (top + 18446744073709551208#64) 0#64)
      (top + 18446744073709551000#64) outW := by
  have q848 := top_sub (top := top) (c := 18446744073709550768#64) (k := 848) rfl (by omega)
  have q616 := top_sub (top := top) (c := 18446744073709551000#64) (k := 616) rfl (by omega)
  have q416 := top_sub (top := top) (c := 18446744073709551200#64) (k := 416) rfl (by omega)
  have q408 := top_sub (top := top) (c := 18446744073709551208#64) (k := 408) rfl (by omega)
  have hl := outW_length
  refine ⟨by rw [hl]; omega, fun j hj => ?_⟩
  rw [hl] at hj
  have ej : (top + 18446744073709551000#64 + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 616 + 8 * j := by
    rw [toNat_add_ofNat (by omega), q616]
  rw [get_ne (by omega), get_ne (by omega), ← hw.2 j (by rw [hl]; exact hj)]
  exact SumFlatT.cp_word (n := 200) (by omega) (by omega) (by omega) (by omega) (by omega)
    fun k hk => hb k (by rw [show (200#64 : Word).toNat = 200 from rfl]; exact hk)

theorem kpost_of {R R' : Reg → Word} {M M' : MachineState} (h : KPostF env R M R' M') : KPost env R M R' M' := by
  unfold KPostF FlushesKeccakF.PostF at h; unfold KPost; exact h.1

end Rv64mc.Proof.Layout.TablesT

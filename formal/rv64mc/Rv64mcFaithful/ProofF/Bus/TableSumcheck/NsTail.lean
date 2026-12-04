/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.NsTail

  **`table_sumcheck`'s exit from the rows loop's error composed** (labels 1378 to 1397, 1446 to 1520): `next_scalars`'
  `Err` at row `n` stored to the slot, the row's prefix freed, the `n` rows dropped (none when `n = 0`), the three
  frees, to the epilogue (label 1521).

  ## Main results

  * `ns_tail`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Back
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ErrOut

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The block in flight as a list: none when its count `w` is zero. -/
def blkL (w : Word) (b : Hole) : List Hole := if w = 0#64 then [] else [b]

theorem foldl_blkL {w : Word} {b : Hole} {lv lv' : List Hole} (h0 : w = 0#64 → lv' = lv)
    (h1 : w ≠ 0#64 → lv' = lv.erase b) : lv' = (blkL w b).foldl List.erase lv := by
  unfold blkL; split
  · exact h0 ‹_›
  · exact h1 ‹_›

theorem not_mem_blkL {w : Word} {b c : Hole} (h : w ≠ 0#64 → c ≠ b) : c ∉ blkL w b := by
  unfold blkL; split
  · exact List.not_mem_nil
  · exact fun hc => h ‹_› (List.mem_singleton.1 hc)

/-- **Labels 1378 to 1520**, `next_scalars`' `Err` with `n` rows written at `R` (the frame's `0x1c8`): `Err` to the
slot, the block in flight `⟨s4, alignSize s3⟩` freed when `s2` is not zero, the rows dropped, the three frees, to the
epilogue. -/
theorem ns_tail (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hae : env.alloc = AllocEnv.image)
    (hDA11 : L.d_ALLOCATOR_11.addr = 0xa0002008#64)
    (hDA12 : L.d_ALLOCATOR_12.addr = 0xa0002008#64) (hDA13 : L.d_ALLOCATOR_13.addr = 0xa0002008#64)
    (hDA14 : L.d_ALLOCATOR_14.addr = 0xa0002008#64) (hDA8 : L.d_c48_17b0761f_at8_2.addr = 0xa0002010#64) {nD : Nat}
    (hDe : DeallocSpecTC env p L.deallocate.idx nD) (hroom : env.stackLimit.toNat + 0x240 + nD ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {sl : Word} (hsl : M.getMem (top + 18446744073709551080#64) = sl) (hS : SlotH top Out live sl)
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h22 : (r .x22).toNat = env.alloc.heap)
    (hb : r .x18 ≠ 0#64 → (⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ : Hole) ∈ lv ∧
      (⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ : Hole) ∉ live)
    {R a21 : Word} (m1c8 : M.getMem (top + 18446744073709551496#64) = R)
    (m30 : M.getMem (top + 18446744073709551088#64) = a21)
    {n : Nat} (hn : r .x8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (hov : (R + 32#64).toNat + 48 * n < 2 ^ 64) (ha8 : (R + 32#64).toNat % 8 = 0) (ha32 : 32 ≤ (R + 32#64).toNat)
    (hw : ∀ k < n, inWindow (dA (R + 32#64) k + 18446744073709551584#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551592#64) 8 = true ∧
      inWindow (dA (R + 32#64) k + 18446744073709551608#64) 8 = true ∧ inWindow (dA (R + 32#64) k) 8 = true)
    (hD : (dAll M (R + 32#64) n).Nodup)
    (hDl : ∀ b ∈ dAll M (R + 32#64) n, b ∈ lv ∧ b ∉ live ∧
      (r .x18 ≠ 0#64 → b ≠ ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩))
    (hrw : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → ∃ rb ∈ lv, rb ∉ dAll M (R + 32#64) n ∧
      (r .x18 ≠ 0#64 → rb ≠ ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩) ∧ rb.Mem y.toNat)
    (hsr : ∀ k < n, ∀ y, dWord (dA (R + 32#64) k) y → y ≠ sl ∧ y ≠ sl + 8#64 ∧ y ≠ sl + 16#64)
    (hB : TailB top M R a21 live lv
      (blkL (r .x18) ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ ++ dAll M (R + 32#64) n))
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 →
      Mx env Out live (tailLv top M R a21 ((dAll M (R + 32#64) n).foldl List.erase
        ((blkL (r .x18) ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩).foldl List.erase lv))) τ' top ret regs m M' →
      M'.getMem sl = 18446744073709551615#64 → M'.getMem (sl + 8#64) = r .x25 → M'.getMem (sl + 16#64) = r .x9 →
      At p i Q ret top rest 3042 r' M') :
    At p i Q ret top rest 2756 r M := by
  have h576 : 576 ≤ top.toNat := by omega
  have hnb : ∀ b ∈ live, b ∉ blkL (r .x18) ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩ :=
    fun b hb' => not_mem_blkL fun h0 e => (hb h0).2 (e ▸ hb')
  have hl1 : ∀ b ∈ live, b ∈ (blkL (r .x18) ⟨(r .x20).toNat, alignSize (r .x19).toNat⟩).foldl List.erase lv :=
    fun b hb' => mem_foldl_erase (hl b hb') (hnb b hb')
  refine err_out hp hL hae hDe hroom h16 hM hx2 hl hOs hsl hS.st hS.sw hS.sa hS.w0 hS.w8 hS.w16 hS.o0 hS.o8 hS.o16
    h2 h22 hb fun pc r1 M1 lv1 hpc0 hpc1 e2 _ e13 e9 e21 g0 g1 hM1 s0 s8 s16 hF1 hK1 => ?_
  have hlv1 := foldl_blkL g0 g1
  subst hlv1
  rw [m1c8] at e9
  rw [m30] at e21
  have hF : FrEq top M M1 := fun y h1 h2 _ _ => hF1 y h1 h2
  by_cases h8 : r .x8 = 0#64
  · have hpc := hpc0 h8
    subst hpc
    have hn0 : n = 0 := by rw [hn] at h8; bv_omega
    subst hn0
    exact tail_free' hp hL hae hDA12 hDA13 hDA14 hDA8 hDe hroom h16 hM1 hx2 hl1 (fun y hy => (hOs y hy).1) e2 e9
      e21 (hB.erase.keep h576 hF) fun r2 M2 f2 hM2 hk2 => hk r2 M2 f2 (by rwa [tailLv_keep h576 hF] at hM2)
        (by rw [hk2 _ (frame_or hS.q0), s0]) (by rw [hk2 _ (frame_or hS.q8), s8])
        (by rw [hk2 _ (frame_or hS.q16), s16])
  · have hpc := hpc1 h8
    subst hpc
    have hn0 : 0 < n := Nat.pos_of_ne_zero fun e => h8 (by rw [hn, e])
    have eD : dAll M1 (R + 32#64) n = dAll M (R + 32#64) n := dAll_keep fun k hk y hy => by
      obtain ⟨rb, h1, -, h3, h4⟩ := hrw k hk y hy
      obtain ⟨n0, n8, n16⟩ := hsr k hk y hy
      exact hK1 y ⟨rb, mem_foldl_erase h1 (not_mem_blkL h3), h4⟩ n0 n8 n16
    refine drop_tail hp hL hae hDA11 hDA12 hDA13 hDA14 hDA8 hDe hroom h16 hx2 (fun y hy => (hOs y hy).1) hn0 hov
      ha8 ha32 hw (by rw [eD]; exact hD)
      (by rw [eD]; exact fun b hb' => ⟨mem_foldl_erase (hDl b hb').1 (not_mem_blkL (hDl b hb').2.2), (hDl b hb').2.1⟩)
      hl1 (fun k hk y hy => by
        rw [eD]
        obtain ⟨rb, h1, h2', h3, h4⟩ := hrw k hk y hy
        exact ⟨rb, mem_foldl_erase h1 (not_mem_blkL h3), h2', h4⟩)
      e2 e9 (e13.trans hn) hM1 (by rw [eD, e21]; exact hB.erase.keep h576 hF) fun r2 M2 f2 hM2 hk2 => ?_
    rw [tailLv_keep h576 hF, eD, e21] at hM2
    exact hk r2 M2 f2 hM2 (by rw [hk2 _ (frame_or hS.q0), s0]) (by rw [hk2 _ (frame_or hS.q8), s8])
      (by rw [hk2 _ (frame_or hS.q16), s16])

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.ns_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ns_tail

end Rv64mc.ProofF.Bus.TableSumcheck

/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.ChkdPartBc

  **The bytecode in a memory that keeps it** (wave B2, part B28): `BytecodeAtH` reads only its 64-byte header and its
  blocks, so it holds in any memory agreeing with the old one on them; `Bytecode::evaluate` at label 2452 reads the
  bytecode the entry gave.

  ## Main results

  * `byte_keep`: a byte read in an aligned region a memory keeps
  * `bytecodeAtH_congr`: `BytecodeAtH` across such a memory
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Cut
import Rv64mcFaithful.ProofF.Shared.Repr.Vec

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.BytecodeNew (BytecodeAtH)
open Rv64mc.ProofF.Shared (le_alignSize)

variable {M M' : MachineState}

/-- **A byte in a region a memory keeps**, the region starting aligned. -/
theorem byte_keep {lo hi : Nat} (hk : ∀ y : Word, lo ≤ y.toNat → y.toNat < hi → M'.getMem y = M.getMem y)
    (hlo : lo % 8 = 0) {a : Word} (h1 : lo ≤ a.toNat) (h2 : a.toNat < hi) : M'.getByte a = M.getByte a :=
  getByte_congr (hk _ (by rw [toNat_alignToDword]; omega) (by rw [toNat_alignToDword]; omega))

/-- **`BytecodeAtH` in a memory agreeing on the header** (64 bytes at `x`, aligned) **and on every block**
(aligned, below `2^64`). -/
theorem bytecodeAtH_congr {x : Word} {bc : Model.BytecodeRust} {bufs : List Hole} (h : BytecodeAtH M x bc bufs)
    (hx : x.toNat % 8 = 0) (hxe : x.toNat + 64 < 2 ^ 64)
    (hhd : ∀ y : Word, x.toNat ≤ y.toNat → y.toNat < x.toNat + 64 → M'.getMem y = M.getMem y)
    (hb : ∀ b ∈ bufs, b.addr % 8 = 0 ∧ b.addr + b.size < 2 ^ 64 ∧
      ∀ y : Word, b.addr ≤ y.toNat → y.toNat < b.addr + b.size → M'.getMem y = M.getMem y) :
    BytecodeAtH M' x bc bufs := by
  obtain ⟨hlen, ⟨hdl, hbd, hbytes⟩, hcap, hnlen, ⟨o, bbs, ho, hos, ⟨hbl, hB⟩, rfl⟩, hnd⟩ := h
  have ex : ∀ c, c < 64 → (x + BitVec.ofNat 64 c).toNat = x.toNat + c := fun c hc => toNat_add_ofNat (by omega)
  have hw : ∀ c, c < 64 → M'.getMem (x + BitVec.ofNat 64 c) = M.getMem (x + BitVec.ofNat 64 c) := fun c hc =>
    hhd _ (by rw [ex c hc]; omega) (by rw [ex c hc]; omega)
  have e8 : M'.getMem (x + 8#64) = M.getMem (x + 8#64) := hw 8 (by decide)
  simp only [Layouts.Digest.byteSize] at hdl
  refine ⟨(hw 24 (by decide)).trans hlen, ⟨hdl, hbd, fun k hk => ?_⟩,
    (hhd x (Nat.le_refl _) (by omega)).trans hcap, (hw 16 (by decide)).trans hnlen,
    ⟨o, bbs, by rw [e8]; exact ho, hos, ⟨hbl, fun i hi hi' => ?_⟩, rfl⟩, hnd⟩
  · have e : (x + 32#64 + BitVec.ofNat 64 k).toNat = x.toNat + 32 + k := by
      rw [toNat_add_ofNat (by rw [ex 32 (by decide)]; omega), ex 32 (by decide)]
    rw [byte_keep hhd hx (by rw [e]; omega) (by rw [e]; omega)]
    exact hbytes k hk
  -- block `i`'s header in the outer buffer `o`
  obtain ⟨o8, oe, ko⟩ := hb o (List.mem_cons_self ..)
  have hoa := le_alignSize (24 * bc.blocks.length)
  obtain ⟨hc, hl16, hres⟩ := hB i hi hi'
  rw [e8]
  have eh : (M.getMem (x + 8#64) + BitVec.ofNat 64 (24 * i)).toNat = o.addr + 24 * i := by
    rw [toNat_add_ofNat (by omega), ho]
  have eh' : ∀ c, c < 24 → (M.getMem (x + 8#64) + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 c).toNat =
      o.addr + 24 * i + c := fun c hc => by rw [toNat_add_ofNat (by omega), eh]
  have kh : ∀ c, c < 24 → M'.getMem (M.getMem (x + 8#64) + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 c) =
      M.getMem (M.getMem (x + 8#64) + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 c) := fun c hc =>
    ko _ (by rw [eh' c hc]; omega) (by rw [eh' c hc]; omega)
  refine ⟨(ko _ (by rw [eh]; omega) (by rw [eh]; omega)).trans hc, (kh 16 (by decide)).trans hl16, ?_⟩
  rw [kh 8 (by decide)]
  rcases hres with hnil | ⟨r, pbs, hbk, hqr, hrs, hpl, hqfit, hM⟩
  · exact .inl hnil
  refine .inr ⟨r, pbs, hbk, hqr, hrs, hpl, hqfit, fun j hj hj' => ?_⟩
  -- member `j` in the block's buffer `r`, its positions in `pbs[j]`
  have hsub : ∀ b ∈ bbs[i], b ∈ o :: bbs.flatten := fun b hb' =>
    List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨bbs[i], List.getElem_mem hi', hb'⟩)
  obtain ⟨r8, re, kr⟩ := hb r (hsub r (by rw [hbk]; exact List.mem_cons_self ..))
  obtain ⟨p8, pe, kp⟩ := hb _ (hsub pbs[j] (by rw [hbk]; exact List.mem_cons_of_mem _ (List.getElem_mem hj')))
  have hra := le_alignSize (32 * bc.blocks[i].length)
  obtain ⟨hw0, c, hc8, hp16, hl24, hlec, hpbs, hfit, hhv⟩ := hM j hj hj'
  set q := M.getMem (M.getMem (x + 8#64) + BitVec.ofNat 64 (24 * i) + 8#64)
  have ea : (q + BitVec.ofNat 64 (32 * j)).toNat = r.addr + 32 * j := by rw [toNat_add_ofNat (by omega), hqr]
  have km : ∀ c, c < 32 → M'.getMem (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 c) =
      M.getMem (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 c) := fun c hc => by
    have e : (q + BitVec.ofNat 64 (32 * j) + BitVec.ofNat 64 c).toNat = r.addr + 32 * j + c := by
      rw [toNat_add_ofNat (by omega), ea]
    exact kr _ (by rw [e]; omega) (by rw [e]; omega)
  have hpa := le_alignSize (2 * c)
  have eb : (BitVec.ofNat 64 pbs[j].addr).toNat = pbs[j].addr := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨(kr _ (by rw [ea]; omega) (by rw [ea]; omega)).trans hw0, c, (km 8 (by decide)).trans hc8,
    (km 16 (by decide)).trans hp16, (km 24 (by decide)).trans hl24, hlec, hpbs, hfit, fun k hk => ?_⟩
  have e1 : (BitVec.ofNat 64 pbs[j].addr + BitVec.ofNat 64 (2 * k + 1)).toNat = pbs[j].addr + 2 * k + 1 := by
    rw [toNat_add_ofNat (by omega), eb]; omega
  have e0 : (BitVec.ofNat 64 pbs[j].addr + BitVec.ofNat 64 (2 * k)).toNat = pbs[j].addr + 2 * k := by
    rw [toNat_add_ofNat (by omega), eb]
  rw [byte_keep kp p8 (by rw [e1]; omega) (by rw [e1]; omega), byte_keep kp p8 (by rw [e0]; omega) (by rw [e0]; omega)]
  exact hhv k hk

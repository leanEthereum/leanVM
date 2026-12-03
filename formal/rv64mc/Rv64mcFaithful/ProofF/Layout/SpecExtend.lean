/-
  Rv64mcFaithful.ProofF.Layout.SpecExtend

  **`<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend` is total** (`SpecExtendFormC`,
  `Layout/Defs.lean`) over any program holding its template
  (`Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend`, 146 instructions), from
  `allocate_first_fit`'s contract (`AffSpecT`), `memcpy`'s (`MemcpyGH`), `do_reserve_and_handle`'s
  (`DoReserveSpecT`) and `halt`'s.

  `spec_extend(self, begin, end)` reserves room for the source's `n` forms (`do_reserve_and_handle` where
  `cap - len < n`), then clones each source form into the buffer and stores the new length.

  **The proof**: the run's fixed facts (`SpecExtend/Defs.lean`'s `Fx`) from the contract's precondition, the old
  elements' blocks `ebs` split per element as the vector's array gives them (`VecAtH.arr`), then
  `SpecExtend/Entry.lean`'s `entry_ok`: the prologue and the reserve, the loops (`SpecExtend/Loop.lean`) and the
  exit (`SpecExtend/Exit.lean`).

  ## Main results

  * `total`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend.Entry

namespace Rv64mc.ProofF.Layout.SpecExtend

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.ProofF.BytecodeNew (MemcpyGH)
open Rv64mc.GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend (Link tmpl)

/-- **A vector's buffer as `BufH` names it** is the block `oldBlocks` of its capacity and pointer. -/
theorem bufH_oldBlocks {ptr : Word} {cap : Nat} {buf : List Hole} (h : BufH ptr (24 * cap) buf) :
    buf = oldBlocks cap ptr.toNat 24 := by
  unfold oldBlocks
  rcases h with ⟨h0, rfl⟩ | ⟨h0, b, rfl, hb1, hb2⟩
  · simp only [show cap = 0 by omega, ↓reduceIte]
  · simp only [show cap ≠ 0 by omega, ↓reduceIte]
    cases b
    simp_all

/-- **`spec_extend` is total** (`SpecExtendFormC`), with `memcpy`'s contract at `needM` and
`do_reserve_and_handle`'s at `needR` bytes of stack below its own 176. -/
theorem total {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need needM needR : Nat}
    (hae : env.alloc = AllocEnv.image) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hD : L.d_ALLOCATOR.addr = 0xa0002008#64) (hn : 176 + max needM needR ≤ need)
    (hF : AffSpecT env p L.allocateFirstFit.idx) (hM : MemcpyGH env p L.memcpy.idx needM)
    (hR : DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR) (hH : HaltH env p L.halt.idx) :
    SpecExtendFormC env p i need := by
  intro fs src ebs live own τ Q ret top rest regs m
    ⟨⟨⟨he1, he2⟩, hstk, hst, ⟨hpre, h, hA, hown, hτ⟩, hal⟩, hw⟩ hstop hk
  subst he2
  obtain ⟨hhdr, hownE, hfs, hebs, hend, hsrc, happ, sbs, hsl, hsbs⟩ := hpre
  obtain ⟨cap, buf, ebsL, hc, hl, hle, hlt, hov, hbuf, harr, hbs⟩ := VecAtH.arr hfs
  rw [show regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap = regs .x10 by simp] at hc
  have hbo : buf = own := by
    rw [bufH_oldBlocks hbuf, hownE]
    congr 1
    unfold memNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  subst hbo
  obtain rfl : ebs = ebsL.flatten := List.append_cancel_left hbs
  exact entry_ok ⟨hp, hL, hae, hL.d_ALLOCATOR.trans hD, hF, hM, hR, hH, by omega, hal, hw, rfl, hhdr, hownE, hfs,
    hend, hsrc, happ, hsl, hsbs, hebs, ⟨h, hA, hown, hτ⟩⟩ he1 hst hstop hk hc hl hle hlt hov hbuf harr

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms total

end Rv64mc.ProofF.Layout.SpecExtend

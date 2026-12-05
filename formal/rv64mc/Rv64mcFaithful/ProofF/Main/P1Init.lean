/-
  Rv64mcFaithful.ProofF.Main.P1Init

  **The memory after `main`'s prologue and `Heap::init`** (labels 0 to 26): `initMem`, the entry's memory with the
  thirteen saves below the entry's `sp`, the allocator's static (`used = 0`, `first.size = 0`, `first.next` the hole,
  `bottom`, `top`, `pending_extend = 0`) and the one hole's header at `0x20000000` (size `0x58000000`, no next). It
  holds the saves (`initMem_saved`), is a frame of the stack, the static and the hole's header (`initMem_frame`), and
  holds the image's allocator at `Heap::init`'s heap with nothing in use (`initMem_alloc`).

  ## Main definitions

  * `initMem`

  ## Main results

  * `pend_zero`, `initMem_saved`, `initMem_frame`, `initMem_alloc`
-/

import Rv64mcFaithful.ProofF.Main.Cut
import Rv64mc.Core.ReprBytes

namespace Rv64mc.ProofF.Main

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Main.Cut

/-- **The memory at label 27**: the saves below `sp + 0x1a0`, then `Heap::init`'s stores. -/
def initMem (m : MachineState) (sp : Word) (R : Reg → Word) : MachineState :=
  ((((((((((((((((((((m.setMem (sp + 408#64) (R .x1)).setMem (sp + 400#64) (R .x8)).setMem
    (sp + 392#64) (R .x9)).setMem (sp + 384#64) (R .x18)).setMem (sp + 376#64) (R .x19)).setMem
    (sp + 368#64) (R .x20)).setMem (sp + 360#64) (R .x21)).setMem (sp + 352#64) (R .x22)).setMem
    (sp + 344#64) (R .x23)).setMem (sp + 336#64) (R .x24)).setMem (sp + 328#64) (R .x25)).setMem
    (sp + 320#64) (R .x26)).setMem (sp + 312#64) (R .x27)).setMem
    0xa0002008#64 0#64).setMem 536870912#64 1476395008#64).setMem 536870920#64 0#64).setMem
    (0xa0002008#64 + 8#64) 0#64).setMem (0xa0002008#64 + 16#64) 536870912#64).setMem
    (0xa0002008#64 + 24#64) 536870912#64).setMem (0xa0002008#64 + 32#64) 2013265920#64).setByte
    (0xa0002008#64 + 40#64) (BitVec.truncate 8 0#64)

/-- `pending_extend`'s byte cleared. -/
theorem pend_zero (w : Word) : (replaceByte w 0 (BitVec.truncate 8 0#64)).toNat % 256 = 0 := by
  have h : (replaceByte w 0 (BitVec.truncate 8 0#64)).setWidth 8 = 0#8 := by
    unfold replaceByte
    simp only [BitVec.setWidth_or, BitVec.setWidth_and]
    have e : (~~~(0xFF#64 <<< (0 * 8))).setWidth 8 = 0#8 := by decide
    rw [e]
    simp
  have := congrArg BitVec.toNat h
  simpa [BitVec.toNat_setWidth] using this

/-- Discharges an address (in)equality between a word and a literal or `sp + k`, as numbers. -/
local macro "addr_ne" : tactic => `(tactic| first
  | omega
  | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; done)
  | (simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

private theorem gne {m : MachineState} {a b v : Word} (h : b.toNat ≠ a.toNat) :
    (m.setMem a v).getMem b = m.getMem b :=
  MachineState.getMem_setMem_ne fun e => h (congrArg BitVec.toNat e)

private theorem gbne {m : MachineState} {b : Word} {c : BitVec 8} (h : b.toNat ≠ 0xa0002030) :
    (m.setByte (0xa0002008#64 + 40#64) c).getMem b = m.getMem b :=
  getMem_setByte_ne fun e => h (by rw [e]; decide)

private theorem geq {m : MachineState} {a b v : Word} (h : b.toNat = a.toNat) :
    (m.setMem a v).getMem b = v := by
  rw [BitVec.eq_of_toNat_eq h]; exact MachineState.getMem_setMem_eq

/-- The pending byte's doubleword. -/
private theorem gbeq {m : MachineState} {c : BitVec 8} :
    (m.setByte (0xa0002008#64 + 40#64) c).getMem 0xa0002030#64 =
      replaceByte (m.getMem 0xa0002030#64) 0 c :=
  getMem_setByte_eq (by decide)

/-- **The saves**, `sp` above the allocator's static. -/
theorem initMem_saved {m : MachineState} {R0 : Reg → Word} (hs : 0xa0002038 ≤ (spOf R0).toNat)
    (hs' : (spOf R0).toNat + 0x1a0 < 2 ^ 64) : Saved R0 (initMem m (spOf R0) R0) := by
  unfold Saved initMem sl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := addr_ne) only [gne, gbne,
      MachineState.getMem_setMem_eq]

/-- What `initMem` writes: the frame's top `0x1a0` bytes, the allocator's static and the hole's header. -/
def InitW (sp a : Word) : Prop :=
  (sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0x1a0) ∨ (0xa0002008 ≤ a.toNat ∧ a.toNat < 0xa0002038) ∨
    (0x20000000 ≤ a.toNat ∧ a.toNat < 0x20000010)

/-- **`initMem` writes only `InitW`.** -/
theorem initMem_frame {m : MachineState} {sp : Word} {R : Reg → Word} (hs' : sp.toNat + 0x1a0 < 2 ^ 64) :
    FrameW (InitW sp) m (initMem m sp R) := by
  intro a ha
  unfold InitW at ha
  unfold initMem
  simp (disch := addr_ne) only [gbne, gne]

/-- **`Heap::init`'s heap, nothing in use**, in `initMem`. -/
theorem initMem_alloc (m : MachineState) (sp : Word) (R : Reg → Word) :
    AllocAt AllocEnv.image (initMem m sp R) (LHeap.init 0x20000000 (0x78000000 - 0x20000000)) [] := by
  refine ⟨⟨rfl, rfl, canon_init_guest, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [memNat, AllocEnv.image, LHeap.init, HolesAt, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceMul] <;> unfold initMem
  · simp (disch := addr_ne) only [gbne, geq, gne]
    rfl
  · rw [show (BitVec.ofNat 64 2684362800 : Word) = 0xa0002030#64 from rfl, gbeq]; exact pend_zero _
  all_goals simp (disch := addr_ne) only
    [gbne, geq, gne, BitVec.toNat_ofNat, and_self]

/-- info: 'Rv64mc.ProofF.Main.initMem_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initMem_saved

/-- info: 'Rv64mc.ProofF.Main.initMem_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initMem_frame

/-- info: 'Rv64mc.ProofF.Main.initMem_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initMem_alloc

end Rv64mc.ProofF.Main

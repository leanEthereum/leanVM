module

public import X86.Pilot.NC35TurnKit
public import X86.Pilot.NC35TurnWalks

/-!
# `Terms::project`'s pool task (`New_call_35`): `transpose_bits`' constants

A read-only object's bytes at any cut are the entry's (`ob_bytes`); a load from a region whose bytes are known
(`load_bytes`); the vectors 266 to 269 (and 436 to 439, 578 to 581) load are `VK`'s (`vk_eval`).
-/

namespace X86.Pilot.NC35TurnConst

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC35Model X86.Pilot.NC35Body X86.Pilot.NC35BodyKit
open X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit X86.Pilot.NC35TurnWalks

@[expose] public section

/-- **A load from known bytes.** -/
theorem load_bytes {E : Env} {r off n N : Nat} {a : BitVec 64} (hb : E.base r = a) {l : List UInt8}
    (hl : bytesOf E.mem0 a N = l) (hN : off + n ≤ N) :
    E.load r off n = BitVec.ofInt 64 (Int.ofBytes ((l.drop off).take n)) := by
  unfold Env.load
  rw [hb, ← hl]
  congr 2
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop, bytesOf]
    omega
  · intro i h1 h2
    simp only [bytesOf, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]

section
variable [AllocModel] [XHostV]

/-- **A read-only object's bytes** at any cut are the entry's. -/
theorem ob_bytes {m : MachineData} (hpre : Pre m) (hP : BP m) {o : Ob} (ho : o.ok m) {t : Nat} {d0 : DataMem}
    {A : Alc} {st : MachineState} (hB : Body m t d0 A st) :
    bytesOf st.data.dmem (oAt m o).1 (oAt m o).2 = bytesOf m.dmem (oAt m o).1 (oAt m o).2 := by
  rw [SameOutside.bytesOf hB.fr fun i hi => (ro_out hpre hP ho hB.k0 hB.hi hi).2,
    SameOutside.bytesOf hB.h0 fun i hi => (ro_out hpre hP ho hB.k0 hB.hi hi).1]

end

/-- The constants' words. -/
theorem k_loads {E : Env} {r : Nat} {a : BitVec 64} (hb : E.base r = a) :
    (bytesOf E.mem0 a 16 = k4B → E.load r 0 8 = 0x0109010900080008#64 ∧ E.load r 8 8 = 0x030B030B020A020A#64) ∧
    (bytesOf E.mem0 a 16 = k5B → E.load r 0 8 = 0x050D050D040C040C#64 ∧ E.load r 8 8 = 0x070F070F060E060E#64) ∧
    (bytesOf E.mem0 a 8 = k6B → E.load r 0 8 = 0x0703060205010400#64) ∧
    (bytesOf E.mem0 a 8 = k7B → E.load r 0 8 = 0x8040201008040201#64) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ?_, fun h => ?_⟩ <;>
    rw [load_bytes hb h (by decide)] <;> decide +kernel

/-- **The constants' vectors** from their words. -/
theorem vk_eval [Labels] {E : Env}
    (h1 : E.load 1 0 8 = 0x0109010900080008#64) (h1' : E.load 1 8 8 = 0x030B030B020A020A#64)
    (h2 : E.load 2 0 8 = 0x050D050D040C040C#64) (h2' : E.load 2 8 8 = 0x070F070F060E060E#64)
    (h3 : E.load 3 0 8 = 0x0703060205010400#64) (h4 : E.load 4 0 8 = 0x8040201008040201#64) :
    v4S.eval E = vc4 ∧ v5S.eval E = vc5 ∧ v6S.eval E = vc6 ∧ v7S.eval E = vc7 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [v4S, VSym.eval, Sym.eval, h1, h1']; decide +kernel
  · simp only [v5S, VSym.eval, Sym.eval, h2, h2']; decide +kernel
  · simp only [v6S, VSym.eval, Sym.eval, h3]; decide +kernel
  · simp only [v7S, VSym.eval, Sym.eval, h4]; rfl

end

end X86.Pilot.NC35TurnConst

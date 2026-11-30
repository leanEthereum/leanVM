module

public import X86.Cfg.SpecWNC35Kit2
public import X86.Pilot.NC35TurnPatT3

/-!
# `Terms::project`'s pool task, every step's writes confined: `q`'s and the runs' slots

An element of `q`'s block and bytes of a run (both blocks allocated by the task) in the window.
-/

@[expose] public section

namespace X86.Pilot.NC35Model

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC35Body

variable [AllocModel]

/-- Element `i` of `q`'s block, at `b`. -/
theorem qCov {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hk : Kept m.dmem d0) (hH : Heap m t d0 d A)
    {i : Nat} (hi : i < nq m t) {b : BitVec 64} (e : b.toNat = A.qp.toNat + 16 * i) (a : BitVec 64)
    (h1 : b.toNat + 0 ≤ a.toNat) (h2 : a.toNat < b.toNat + 16) : Wt m a :=
  wtNone hk (X86.Pilot.NC35TurnPatT3.qByte hH hi (by omega_only [h1, e]) (by omega_only [h2, e])).1

/-- Bytes `[lo, hi)` of run `b` (in the runs' block, allocated by the task). -/
theorem runCov {m : MachineData} {t : Nat} {d0 : DataMem} {A : Alc} {st : MachineState} (hB : Body m t d0 A st)
    {b : Nat} (hb : b < rgN m) (e : (runA A b).toNat = A.rp.toNat + 3136 * b) {lo hi : Nat} (hhi : hi ≤ 3136)
    (a : BitVec 64) (h1 : (runA A b).toNat + lo ≤ a.toNat) (h2 : a.toNat < (runA A b).toNat + hi) : Wt m a :=
  covNB (lo := 0) (hi := 3136 * rgN m) hB.k0 (hB.heap.rb (by omega_only [hb])) (Nat.le_refl _) a
    (by omega_only [h1, e]) (by omega_only [h2, e, hb, hhi])

end X86.Pilot.NC35Model

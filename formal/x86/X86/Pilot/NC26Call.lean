module

public import X86.Pilot.NC26Out
public import X86.Pilot.NC26Entry
public import X86.Code.F.Layers_5895b2a7

/-!
# `New_call_26`: a task through `layers`

From the loop's head with task `t` next (`Hd`): `n_runs` checked (nonzero), `t / n_runs` by `DIV`, `layers` on the
task's runs (its precondition by `layPre`), the state back at directive 44 (`AtB`).
-/

namespace X86.Pilot.NC26

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Cfg X86.Code.F.New_call_7e7516b8 X86.Pilot.NC26Walks
open X86.Pilot.DispatchAlloc (RegKept)

@[expose] public section

def layL : Label := X86.Code.F.Layers_5895b2a7.sym

theorem ofIn {a q : BitVec 64} {n : Nat} (h : InRange a n q) : ∃ i < n, q = a + BitVec.ofNat 64 i := by
  refine ⟨(q - a).toNat, h, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

section
variable [AllocModel] [XHostV]

/-- The head's environment: the frame (region 0), `n_runs` (1), `layer` (2), the return address after the call. -/
abbrev EH (m d : MachineData) (k : Nat) : Env :=
  Env.ofMachine d [(B m, 88), (nrP m, 8), (layP m, 8)] (fun _ => 0) (Host.addrOf (k + 44)).toBitVec

theorem eh_wf {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (k : Nat) : (EH m d k).WF := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  obtain ⟨fm, fn⟩ := frame_ok hpre hk
  have nm := hpre.nrA.map.of_kept hk
  have lm := hpre.lay.map.of_kept hk
  have nn := hpre.nrA.nw
  have ln := hpre.lay.nw
  have nk := hpre.nrA.ks
  have lk := hpre.lay.ks
  have nl := hpre.ln
  unfold NoWrap at fn nn ln
  unfold Apart at nk lk nl
  have h1 : (nrP m).toNat + 8 ≤ (B m).toNat ∨ (B m).toNat + 88 ≤ (nrP m).toNat := by omega_only [nk, g0, g1, g2]
  have h2 : (layP m).toNat + 8 ≤ (B m).toNat ∨ (B m).toNat + 88 ≤ (layP m).toNat := by omega_only [lk, g0, g1, g2]
  clear nk lk
  env_auto

/-- A byte of the frame above `layers`' window, the return address included: neither in the task's runs nor in
what `layers` may write. -/
theorem frNot {m d : MachineData} {t : Nat} (hpre : Pre m) (h : Args m t d) {a : BitVec 64}
    (h1 : (B m).toNat ≤ a.toNat) (h2 : a.toNat < (B m).toNat + 88) : ¬(Lay.InRuns d a ∨ Lay.Fr d a) := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  have kN := hpre.kNw
  unfold NoWrap at kN
  have hK : InRange (K m) (stack + 280) a := by rw [inRange_iff kN]; omega_only [h1, h2, g0, g1, g2, g3]
  rintro (⟨j, hj, hin⟩ | hG | hW | hn)
  · rw [h.nOf] at hj
    obtain ⟨k1, k2⟩ := h.kIn hj
    have r := hpre.runs _ k1 k2
    rw [h.rpD hpre hj, ← h.len hpre hj] at hin
    obtain ⟨i, hi, e⟩ := ofIn hin
    rw [e] at hK
    exact not_inRange_of_apart r.ks r.nw hpre.kNw hi hK
  · obtain ⟨i, hi, e⟩ := ofIn hK
    rw [e] at hG
    exact not_inRange_of_apart hpre.kG hpre.kNw base_nw hi hG
  · rw [show Lay.W d = K m from h.wK hpre, inRange_iff (hpre.kNw.mono (by omega))] at hW
    omega_only [hW, h1, g0, g1, g2]
  · obtain ⟨i, hi, e⟩ := ofIn hK
    have := (hpre.kMap.of_kept h.kept) i hi
    rw [← e, hn] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.NC26

module

public import X86.Pilot.NC35TurnPatTC
public import X86.Pilot.NC35TurnConst
import all X86.Pilot.NC35TurnWalks
import all X86.Pilot.NC35TurnPatTW

/-!
# `Terms::project`'s pool task (`New_call_35`): a pattern's turn, `q[i]`'s store and the second scan's end test

`q`'s block (`qBlk`): its 16-byte elements mapped, apart from anything data memory at the head (`q_apart`).
`finStore`: the turn's end after a walk that stores `q[i]` alone (the copy at 451, or `dot_block`'s result), to the
next pattern's head or 457. From the second scan's head (315, `step315`): past the pattern's claims, `h - 1` is not
active and the turn computes `dot_block` (349); else to the scan's body (318).
-/

namespace X86.Pilot.NC35TurnPatT3

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_77bcc9ac X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.Pilot.NC35Steps1 X86.Pilot.NC35Steps2 X86.Pilot.NC35BodyWalks X86.Pilot.NC35BodyKit X86.Pilot.NC35BodyPre1
open X86.Pilot.NC35BodyPre2 X86.Pilot.NC35BodyPre3 X86.Pilot.NC35TurnDefs X86.Pilot.NC35TurnKit
open X86.Pilot.NC35TurnKit2 X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnConst X86.Pilot.NC35TurnPatTM
open X86.Pilot.NC35TurnPatTC X86.Pilot.NC35TurnPatTW
open X86.Pilot.NC35BodyPre6

@[expose] public section

section
variable [AllocModel]

/-- `q`'s block is allocated (`q` has an element of index `i`). -/
theorem qBlk {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {i : Nat}
    (hi : i < nq m t) : A.qc ≠ 0 ∧ NB d0 d A.qp (16 * A.qc.toNat) ∧ i < A.qc.toNat := by
  have hcap := hH.qcap
  have hq0 : A.qc ≠ 0 := fun h => by
    have : A.qc.toNat = 0 := by rw [h]; rfl
    omega_only [hcap, this, hi]
  exact ⟨hq0, hH.qb hq0, by omega_only [hcap, hi]⟩

/-- `q[i]`'s 16 bytes: mapped, not wrapping, at `qp + 16 i` as a number. -/
theorem qEl {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {i : Nat}
    (hi : i < nq m t) : Mapped d (A.qp + BitVec.ofNat 64 (16 * i)) 16 ∧ NoWrap (A.qp + BitVec.ofNat 64 (16 * i)) 16 ∧
      (A.qp + BitVec.ofNat 64 (16 * i)).toNat = A.qp.toNat + 16 * i := by
  obtain ⟨_, hb, hc⟩ := qBlk hH hi
  have hn := hb.nw
  unfold NoWrap at hn
  have e : (A.qp + BitVec.ofNat 64 (16 * i)).toNat = A.qp.toNat + 16 * i :=
    toNat_add_ofNat _ _ (by omega_only [hn, hc])
  exact ⟨mapped_sub hb.map hb.nw (by omega_only [e]) (by omega_only [e, hc]),
    by unfold NoWrap; omega_only [e, hn, hc], e⟩

/-- A byte of `q`'s block is fresh at the head and not the registry's. -/
theorem qByte {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {i : Nat}
    (hi : i < nq m t) {q : BitVec 64} (h1 : A.qp.toNat + 16 * i ≤ q.toNat) (h2 : q.toNat < A.qp.toNat + 16 * i + 16) :
    d0.get? q = none ∧ ¬InRange base size q := by
  obtain ⟨_, hb, hc⟩ := qBlk hH hi
  have hn := hb.nw
  unfold NoWrap at hn
  have e : q = A.qp + BitVec.ofNat 64 (q.toNat - A.qp.toNat) := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega_only [h1, h2, hn, hc])]; omega_only [h1])
  refine ⟨by rw [e]; exact hb.fresh _ (by omega_only [h1, h2, hc]), fun hin => ?_⟩
  have rg := hb.rg
  have hbw := AllocModel.base_nw
  unfold Apart at rg
  unfold NoWrap at hbw
  rw [inRange_iff hbw] at hin
  omega_only [hin, rg, h1, h2, hc]

/-- A range of data memory at the head and `q[i]` are apart. -/
theorem q_apart {m : MachineData} {t : Nat} {d0 d : DataMem} {A : Alc} (hH : Heap m t d0 d A) {i : Nat}
    (hi : i < nq m t) {a : BitVec 64} {n : Nat} (hm : Mapped d0 a n) (hn : NoWrap a n) (h0 : 0 < n) :
    Apart a n (A.qp + BitVec.ofNat 64 (16 * i)) 16 := by
  obtain ⟨_, hb, hc⟩ := qBlk hH hi
  have hnw := hb.nw
  unfold NoWrap at hnw
  refine apart_fresh hm hn h0 (fun j hj => ?_) (by unfold NoWrap; rw [(qEl hH hi).2.2]; omega_only [hnw, hc])
    (by decide)
  rw [add_off]
  exact hb.fresh _ (by omega_only [hj, hc])

end

variable [AllocModel] [XHostV]

end

end X86.Pilot.NC35TurnPatT3

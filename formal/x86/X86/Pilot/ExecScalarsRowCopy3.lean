module

public import X86.Pilot.ExecScalarsRowCopy
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the trace after the row

From `McAt` and the length's write (`AppW`): the copy's destination lies in row `t`'s block (`dst_blk`), so the frame
and the other blocks are kept (`notY_fr`, `notY_oth`); the trace is the row appended (`tr_app`).
-/

namespace X86.Pilot.ExecScalarsRowCopy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsVecKeep X86.Pilot.ExecScalarsRow
open X86.Pilot.ExecScalarsRowDefs X86.Pilot.ExecScalarsMvKeep X86.Pilot.ExecScalarsMemCall

@[expose] public section

variable [AllocModel] [XHostV]

/-- The bytes the copy and the length's write change: the callees' stack, the destination, the length word. -/
def Y {S : Sem} (m : MachineData) (d0 : DataMem) (s : StW S.G) (r : ArmR S) (q : BitVec 64) : Prop :=
  WinM m q ∨ InRange (dstA d0 m r.1 (s.tr.rows r.1).length) (12 + 4 * rowW r.1) q ∨
    InRange (at' (Fr m) (752 + 24 * r.1)) 8 q

omit [AllocModel] [XHostV] in
theorem tgt_eq {m : MachineData} {d : DataMem} {t : Nat} (h0 : capAt d (tv (Fr m) t) ≠ 0) :
    tgt d (Fr m) t = (ptrAt d (tv (Fr m) t), capAt d (tv (Fr m) t) * 4) := by
  unfold tgt vblk blkAt; simp only [h0, ↓reduceIte]

section
variable {S : Sem} {GR : GRep S} {k : Nat} {m : MachineData} {s : StW S.G} {r : ArmR S} {st0 st : MachineState}
  (hM : McAt GR k m s r st0 st)
include hM

/-- The destination lies in row `t`'s block, after its first `len` elements. -/
theorem dst_blk {q : BitVec 64} (h : InRange (dstA st0.data.dmem m r.1 (s.tr.rows r.1).length) (12 + 4 * rowW r.1) q) :
    ∃ j, 4 * (s.tr.rows r.1).length ≤ j ∧ j < capAt st0.data.dmem (tv (Fr m) r.1) * 4 ∧
      q = ptrAt st0.data.dmem (tv (Fr m) r.1) + BitVec.ofNat 64 j := by
  have hC := hM.cp
  have hroom := hC.room
  have hn := rowW_le r.1
  have hc0 : capAt st0.data.dmem (tv (Fr m) r.1) ≠ 0 := by omega
  have hv : VecAt st0.data.dmem (tv (Fr m) r.1) 4 := hC.bd.rep.rows r.1 hC.wid.1
  obtain ⟨-, -, -, bN, -, -⟩ := hv.own hc0
  unfold NoWrap at bN
  have eD : (dstA st0.data.dmem m r.1 (s.tr.rows r.1).length).toNat =
      (ptrAt st0.data.dmem (tv (Fr m) r.1)).toNat + 4 * (s.tr.rows r.1).length := by
    unfold dstA at'; rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
  rw [X86.Sym.inRange_iff (by rw [eD]; omega), eD] at h
  refine ⟨q.toNat - (ptrAt st0.data.dmem (tv (Fr m) r.1)).toNat, by omega, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]
  omega

/-- A byte of row `t`'s block was not the entry's data memory. -/
theorem blk_fresh {j : Nat} (hj : j < capAt st0.data.dmem (tv (Fr m) r.1) * 4) :
    m.dmem.get? (ptrAt st0.data.dmem (tv (Fr m) r.1) + BitVec.ofNat 64 j) = none := by
  have hC := hM.cp
  have hc0 : capAt st0.data.dmem (tv (Fr m) r.1) ≠ 0 := by omega
  have e := hC.bd.rep.fresh _ (tgtB' (GR := GR) hC.wid.1) j (by rw [tgt_eq hc0]; exact hj)
  rwa [tgt_eq hc0] at e

/-- A frame byte outside the length word is kept. -/
theorem notY_fr {o n i : Nat} (hon : o + n ≤ 1744) (hh : o + n ≤ 752 + 24 * r.1 ∨ 760 + 24 * r.1 ≤ o) (hi : i < n) :
    ¬Y m st0.data.dmem s r (at' (Fr m) o + BitVec.ofNat 64 i) := by
  have hC := hM.cp
  have bd := hC.bd
  have hs := bd.stk
  have ht := hC.wid.1
  rintro (h | h | h)
  · exact winM_fr hs hon hi h
  · obtain ⟨j, -, hj, he⟩ := dst_blk hM h
    have h1 := win_some bd (fr_win hs hon hi)
    rw [he, blk_fresh hM hj] at h1
    exact absurd h1 (by decide)
  · exact fr_apart hs hon (by omega) (by omega) hi h

/-- Another block's byte is kept. -/
theorem notY_oth {b : BitVec 64 × Nat} (hb : Other GR st0.data.dmem (Fr m) (ctx m).nops r.1 b) {i : Nat}
    (hi : i < b.2) : ¬Y m st0.data.dmem s r (b.1 + BitVec.ofNat 64 i) := by
  have hC := hM.cp
  have bd := hC.bd
  have hs := bd.stk
  have hr := bd.rep
  have ht := hC.wid.1
  have hbB := other_mem hb
  have hf := hr.fresh b hbB i hi
  rintro (h | h | h)
  · have := win_some bd (scr_win hs (.inr h))
    rw [hf] at this
    exact absurd this (by decide)
  · obtain ⟨j, -, hj, he⟩ := dst_blk hM h
    have hc0 : capAt st0.data.dmem (tv (Fr m) r.1) ≠ 0 := by omega
    have hb0 : b.2 ≠ 0 := by omega
    have ht0 : (tgt st0.data.dmem (Fr m) r.1).2 ≠ 0 := by rw [tgt_eq hc0]; omega
    have ha := tgt_apart (by omega) hr.apart hb hb0 ht0
    rw [tgt_eq hc0] at ha ht0
    have hin : InRange (ptrAt st0.data.dmem (tv (Fr m) r.1)) (capAt st0.data.dmem (tv (Fr m) r.1) * 4)
        (b.1 + BitVec.ofNat 64 i) := by
      rw [he]
      unfold InRange
      have hcap : capAt st0.data.dmem (tv (Fr m) r.1) * 4 < 2 ^ 63 := (hr.rows r.1 ht).capOk
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    have h2 := (hr.own _ (tgtB' (GR := GR) ht) (by rw [tgt_eq hc0]; omega)).2
    rw [tgt_eq hc0] at h2
    exact not_inRange_of_apart ha (hr.own b hbB hb0).2 h2 hi hin
  · obtain ⟨hk, he⟩ := inRange_eq h
    have h1 := win_some bd (fr_win hs (o := 752 + 24 * r.1) (n := 8) (by omega) hk)
    rw [he, hf] at h1
    exact absurd h1 (by decide)

end

end

end X86.Pilot.ExecScalarsRowCopy

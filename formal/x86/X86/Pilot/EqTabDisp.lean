module

public import X86.Pilot.EqTabDispPre

/-!
# `multilinear::eq_table`: through `dispatch`

`DispatchSpec` over the bounded family runs `New_call_38` on every range; on the join every entry `i < 2^n` of the
output is `high[i >> 10] * low[i % 1024]`, which is `eqTab r n i` (`eqTab_ge`). `At116`: back from `dispatch`.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks
open X86.Code.F.Multilinear_eq_table_522dbc3e
open X86.Pilot.EqTableSerial (El mulEl eqT TblAt outOf rP nOf rV lenOf szOf blk)
open X86.Pilot.LayerMulAdd (mulE)
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Back from `dispatch`**: the output's entries `eqTab r n`, its capacity and pointer. -/
structure At116 (D k : Nat) (m : MachineData) (q h o : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 116)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (lenOf m)
  r15 : reg st.data .r15 = outOf m
  mid : Mid D m q h st.data
  l8 : word st.data.dmem (B m + BitVec.ofNat 64 8) = BitVec.ofNat 64 1024
  l16 : word st.data.dmem (B m + BitVec.ofNat 64 16) = q
  o0 : o ≠ 0
  oal : o.toNat % 16 = 0
  oF : Fresh m.dmem st.data.dmem o (szOf m)
  lo : live st.data.dmem o = some (szOf m)
  oq : Apart o (szOf m) q 16384
  oh : Apart o (szOf m) h (16 * 2 ^ (nOf m - 10))
  w0 : word st.data.dmem (outOf m) = BitVec.ofNat 64 (lenOf m)
  w8 : word st.data.dmem (outOf m + BitVec.ofNat 64 8) = o
  rows : TblAt st.data.dmem o (eqTab (rV m) (nOf m)) (lenOf m)

/-- A product of the task, over `high` and `low`. -/
theorem prod_eq {D : Nat} {m d : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m) {q h o : BitVec 64}
    (hD : AtD D m q h o d) {j : Nat} (hj : j < lenOf m) (hh : Nat) :
    EqTabFam.prod d j hh = mulE (eqTab (fun k => rV m (k + 10)) (nOf m - 10) (j / 1024)).1
      (eqTab (fun k => rV m (k + 10)) (nOf m - 10) (j / 1024)).2 (eqT (rV m) 10 (j % 1024)).1
      (eqT (rV m) 10 (j % 1024)).2 hh := by
  have hv := vals hpre hD
  have e2 := (dn hpre h16 hD).e2
  have hM := hD.mid
  unfold lenOf at hj
  have hjl : j / 1024 < 2 ^ (nOf m - 10) := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega_only [hj, e2])
  obtain ⟨a0, a1⟩ := hM.htbl (j / 1024) hjl
  obtain ⟨b0, b1⟩ := hM.ltbl (j % 1024) (Nat.mod_lt _ (by decide))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at a1 b1
  unfold EqTabFam.prod EqTabFam.aW EqTabFam.bW
  rw [hv.aP, hv.bP, hv.bLen]
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one]
  rw [a0, a1, b0, b1]

end

end

end X86.Pilot.EqTab

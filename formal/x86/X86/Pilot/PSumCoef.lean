module

public import X86.Pilot.PSumStep
public import X86.Pilot.RoundKit
public meta import X86.Code.F.Sumcheck_product_sumcheck_79cce789
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the coefficients (142 to 154)

`mul(scale, zero)` (`w142`, then `field::mul`) and `mul(scale, infinity)` (`w147`, then `field::mul`): each walk
writes only the return slot, `field::mul` no byte, so `Rd` and `Tr` carry over (`Rd.keep`); the products are `mulX`
(`PSumStep.prod_eq`).
-/

namespace X86.Pilot.PSumCoef

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumChunk X86.Pilot.PSumStep X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck_79cce789

@[expose] public section

variable [AllocModel] [XHostV]

/-- **Back from `field::mul`**: `Rd` and `Tr` as at the cut. -/
theorem afterMul {m : MachineData} (hpre : Pre m) {g : G} {st st2 st3 : MachineState} (h : Rd m g st)
    {rest : Mv (List P × List P × List P)} {sl : Nat} (ht : Tr m st.data.dmem rest sl)
    (hf : SameOutside st.data.dmem st2.data.dmem (Scr m)) (hk : Kept st.data.dmem st2.data.dmem)
    (hsp : rspOf st2.data = r0 m + BitVec.ofNat 64 8) (hdf : st2.data.df = st.data.df)
    (h14 : reg st2.data .r14 = reg st.data .r14) (hsp3 : rspOf st3.data = rspOf st2.data + 8#64)
    (hq : FieldMul.Post st2.data st3.data) : Rd m g st3 ∧ Tr m st3.data.dmem rest sl := by
  obtain ⟨-, -, hd, hcs, -, hdf3⟩ := hq
  refine h.keep hpre (inStk_scr hpre) ht (by rw [hd]; exact hf) (by rw [hd]; exact hk) ?_
    (hdf3.trans (hdf.trans h.bd.df)) ((hcs .r14 rfl).trans (h14.trans h.r14))
  rw [hsp3, hsp, b_r0, BitVec.add_assoc]
  rfl

end

end X86.Pilot.PSumCoef

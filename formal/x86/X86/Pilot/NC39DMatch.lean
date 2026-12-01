module

public import X86.Pilot.NC39DEnv

/-!
# `eq_sums`' fold block task: a column's turn, the `Match` at 135
-/

namespace X86.Pilot.NC39DMatch

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_08289a04 X86.Pilot.NC39Walks X86.Pilot.NC39Model
open X86.Pilot.NC39DKit X86.Pilot.NC39DKeep X86.Pilot.NC39DEnv

@[expose] public section

variable [AllocModel] [XHostV]

theorem m135 {k : Nat} {m : MachineData} (hpre : Pre m) {b i h t : Nat} {p : BitVec 64} {st : MachineState}
    (hT : T135 k m b i h t p st) (ret : BitVec 64) :
    Match (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret) S135 st.data := by
  have hc := hT.tc.hc
  have hK := hc.rw.bk
  have hb : b ≤ eOf m := Nat.le_of_lt hK.lt
  have ht : t < colL m := Nat.lt_of_lt_of_le hT.t2 (Nat.min_le_left _ _)
  have hh : h < hiL m := Nat.lt_of_lt_of_le hc.hlt (h1_le m i)
  obtain ⟨g1, g2, g3, g4⟩ := gp hpre
  obtain ⟨l0, -, -, -, -, l38, -, -, -⟩ := ld135 hpre hb hK.bs ht hh ret
  obtain ⟨e1, e2⟩ := geo135 hpre ht hh
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 16 := hK.rg.rsp
  have h12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 264 := hK.rg.r12
  have h13 : st.data.regs.get64 .r13 = G m + BitVec.ofNat 64 80 := hK.rg.r13
  match_with using [S135, SB, ptrs, hiES] [] [g3]
  · exact h12.trans (eval_ptr rfl 264).symm
  · exact h13.trans (eval_ptr rfl 80).symm
  · exact hrsp.trans (eval_ptr rfl 16).symm
  · show st.data.regs.get64 .rax = _
    rw [hT.rax, Env.base_eq (r := 1) rfl, BitVec.sub_eq_add_neg, show -16#64 = BitVec.ofInt 64 (-16) by decide]
  · show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rax) = _
    rw [hT.rax, Env.base_eq (r := 1) rfl, add_eq, BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.add_comm,
      BitVec.sub_add_cancel]
  · show st.data.regs.get64 .r8 = _
    rw [hT.tc.r8, Env.base_eq (r := 2) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
  · show (Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret).load 0 176 8 = _
    rw [l0 176 (by decide), hc.rw.w176, Env.base_eq (r := 3) rfl, BitVec.ofInt_ofNat, BitVec.add_zero]
  · show BinOp.apply .add .W64 ((Env.ofMachine st.data (R135 m t h) (fun _ => 0) ret).load 3 8 8)
      (BinOp.apply .shl .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 4)) = _
    rw [l38, hT.tc.rbp, shl4, Env.base_eq (r := 4) rfl, BitVec.ofInt_ofNat, BitVec.add_zero, add_eq,
      lt64 (Nat.lt_trans hh (hiLW m).isLt)]

end

end X86.Pilot.NC39DMatch

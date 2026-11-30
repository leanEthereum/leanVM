module

public import X86.Pilot.FvPHS250c
public import X86.Pilot.FvPHRec

/-!
# `leanvm_fv_prove`'s guest: the stored record's `u32`s

`st250`: after `w250`, the slot's ten `u32`s are the record's (`rvOf`), for `rdec_of`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPHSWalks
open X86.Pilot.FvPGOpWalks (tr)

@[expose] public section

section
variable [XHost] [AllocModel] {k K Kn : Nat} {M : Ms} {m : MachineData} {j : Nat} {hd : List Nat}
  {ops : List (List Nat)} {l : Nat} {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV}
  {rest2 : List UInt8} {n' : Nat} {st : MachineState} {F : List (BitVec 64 × Nat)} {st1 : MachineState}

/-- **The slot's `u32`s after the store**: the record's. -/
theorem st250 (hpre : Pre K Kn M m) (hA : A250 k K m j hd ops l hs rest pc h rest2 n' st)
    (hS : HS m st.data.dmem F) (hm1 : Match (E250 m st.data n' 0) w250.S0 st1.data) :
    ∀ i < 10, Mem.loadInt st1.data.dmem (slotH m st.data.dmem n' + BitVec.ofNat 64 (4 * i)) 4 =
      some (((rvOf m st.data.dmem st.data (h.w.getD 0 0)).getD i 0 : Nat) : Int) := by
  have hk := hA.bd.kept
  have hwf := E250_wf hpre hk hS hA.hl.hints hA.hn hA.room 0
  ok_split f250 with sp rg kp ww l24 t0 t4 t8 t12 t16 t20 q24 t24 t28 t32 t36
  have e64 : (Sym.load 0 80 4).eval (E250 m st.data n' 0) = wordN st.data.dmem (fa m 64) 4 :=
    ldN hpre hk _ 0 (o := 64) (w := 4) (by decide)
  have e72 : (Sym.load 0 88 4).eval (E250 m st.data n' 0) = wordN st.data.dmem (fa m 72) 4 :=
    ldN hpre hk _ 0 (o := 72) (w := 4) (by decide)
  have ht := hA.t16
  have hbx := (reg st.data .rbx).isLt
  intro i hi
  obtain ⟨a, b⟩ := Match.loadSym hm1 hwf (r := 2) (b := slotH m st.data.dmem n') rfl (o := 4 * i) (n := 4)
    (by omega) (by decide)
  rw [a]
  refine congrArg (fun x : Nat => some (x : Int)) ?_
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Nat.reduceMul, rvOf, lo32, List.getD_cons_zero, List.getD_cons_succ] at b ⊢
  · rw [t0, tr, FvPG.ev_tr]
    show (reg st.data .rdx).toNat % 2 ^ 32 = _
    rw [hA.rdx, BitVec.toNat_ofNat]
    omega
  · rw [t4, e64] at b ⊢
    omega
  · rw [t8, tr, FvPG.ev_tr]
    rfl
  · rw [t12, tr, FvPG.ev_tr]
    rfl
  · rw [t16, tr, FvPG.ev_tr]
    rfl
  · rw [t20, tr, FvPG.ev_tr]
    rfl
  · rw [t24, FvPG.ev_bytes]
    show (reg st.data .rbx).toNat / 2 ^ (8 * 0) % 2 ^ 32 = _
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  · rw [t28, FvPG.ev_bytes]
    show (reg st.data .rbx).toNat / 2 ^ (8 * 4) % 2 ^ 32 = _
    simp only [Nat.reduceMul, Nat.reducePow]
    omega
  · rw [t32, tr, FvPG.ev_tr]
    rfl
  · rw [t36, e72] at b ⊢
    omega

end

end

end X86.Pilot.FvPH

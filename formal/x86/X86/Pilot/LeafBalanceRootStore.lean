module

public import X86.Pilot.LeafBalanceRootKit
public import X86.Pilot.LeafBalanceRW

/-!
# `prove_balance`: a tree's root stored (745 to 665, trees 0 and 1)

Walk `wF t` writes the root at frame `672 + 16 t` and moves RBX and R13 to the next tree (`storeAt`).
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Cfg X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.StackOpenModel X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts
open X86.Pilot.LeafBalanceCongr X86.Pilot.LeafBalanceLayer X86.Pilot.LeafBalanceRW X86.Code.F.Leaf_prove_balance

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {k K : Nat} {m : MachineData}

/-- **Tree 0's root stored**, the next tree's head. -/
theorem store0 (hK : 32 ≤ K) (hp : Placed code k) (hpre : Pre C I K m) {al : List V} {be : V}
    {st : MachineState} (h : R745 C I k K m al be 0 st) : Eventually stepX (CR C I k K m al be 1) st := by
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hrbx : st.data.regs.get64 .rbx = b0 m + BitVec.ofNat 64 432 :=
    h.rbx.trans (b0_off m (o := 432) (by decide)).symm
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 0 := h.r13
  have hm : Match E (SF 0) st.data := by
    match_with using [SF] [hrsp, hrbx, hr13] [hal]
    all_goals exact hrbx.trans (eval_ptr (env := E) (r := 0) rfl _).symm
  ok_split wF0_ok with k0 sp0 bx0 r130 m0a m0b ww0 rg0
  walk_open hp wF0 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have wf : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
      word st1.data.dmem (fa m (o - 32)) = (loadSym wF0.S0.mem 0 o 8).eval E := fun o h1 h2 => by
    rw [← b0_off m h1, hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2]
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
  refine .done _ (storeAt hpre (by omega) h (by decide) (by decide) hpc1 (frR hm1 hwf ww0 (r := 0) rfl rfl)
    (hm1.kept hwf) (hsp1.trans (b0_add m)) (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df ?_ ?_
    ((wf 704 (by decide) (by decide)).trans (by rw [m0a]; rfl))
    ((wf 712 (by decide) (by decide)).trans (by rw [m0b]; rfl)))
  · show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx0]
    exact (eval_ptr (env := E) (r := 0) rfl 440).trans (b0_off m (by decide))
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 r130]
    rfl

/-- **Tree 1's root stored**, the next tree's head. -/
theorem store1 (hK : 32 ≤ K) (hp : Placed code k) (hpre : Pre C I K m) {al : List V} {be : V}
    {st : MachineState} (h : R745 C I k K m al be 1 st) : Eventually stepX (CR C I k K m al be 2) st := by
  have hbd := h.bd
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨e0, eB⟩ := b0_toNat hpre (by omega)
  obtain ⟨fM, fN⟩ := frame_ok hpre (by omega) hbd
  have hal : (b0 m).toNat % 32 = 0 := by rw [e0]; omega
  let E := Env.ofMachine st.data [(b0 m, 2400)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨fM, fN⟩] []
  have hrsp : st.data.regs.get64 .rsp = b0 m + BitVec.ofNat 64 32 := hbd.rsp.trans (b0_add m).symm
  have hrbx : st.data.regs.get64 .rbx = b0 m + BitVec.ofNat 64 440 :=
    h.rbx.trans (b0_off m (o := 440) (by decide)).symm
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 1 := h.r13
  have hm : Match E (SF 1) st.data := by
    match_with using [SF] [hrsp, hrbx, hr13] [hal]
    all_goals exact hrbx.trans (eval_ptr (env := E) (r := 0) rfl _).symm
  ok_split wF1_ok with k0 sp0 bx0 r130 m0a m0b ww0 rg0
  walk_open hp wF1 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  have wf : ∀ o, 32 ≤ o → o + 8 ≤ 2400 →
      word st1.data.dmem (fa m (o - 32)) = (loadSym wF1.S0.mem 0 o 8).eval E := fun o h1 h2 => by
    rw [← b0_off m h1, hm1.word hwf (r := 0) (sz := 2400) (by rw [rg0]; rfl) rfl h2]
  have hsp1 : rspOf st1.data = b0 m + BitVec.ofNat 64 32 := by reg_fast [] []
  refine .done _ (storeAt hpre (by omega) h (by decide) (by decide) hpc1 (frR hm1 hwf ww0 (r := 0) rfl rfl)
    (hm1.kept hwf) (hsp1.trans (b0_add m)) (reg_all hm1 k0 (q := .rbp) (by simp)) hm1.df ?_ ?_
    ((wf 720 (by decide) (by decide)).trans (by rw [m0a]; rfl))
    ((wf 728 (by decide) (by decide)).trans (by rw [m0b]; rfl)))
  · show st1.data.regs.get64 .rbx = _
    rw [reg_of hm1 bx0]
    exact (eval_ptr (env := E) (r := 0) rfl 448).trans (b0_off m (by decide))
  · show st1.data.regs.get64 .r13 = _
    rw [reg_of hm1 r130]
    rfl

end

end

end X86.Pilot.LeafBalanceRoot

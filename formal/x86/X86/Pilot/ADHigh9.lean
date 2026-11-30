module

public import X86.Pilot.ADHigh8
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s high rounds: the loop's foot (522 to 514 or 527) and `highRoundOk`
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `RdA` through a walk that writes no memory. -/
theorem RdA.keep (hpre : Pre K Kc m) {n j : Nat} {st : MachineState} (h : RdA K m n j st) {d' : MachineData}
    {pc : Int64} (hd : d'.dmem = st.data.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) :
    RdA K m n j ⟨d', pc⟩ := by
  refine ⟨body_lo hpre h.bd (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
    (by rw [hd]; exact Kept.refl _) hdf hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [hd]
  · exact h.ws
  · exact h.fs
  · exact h.hp
  · exact h.ms
  · exact h.cs
  · exact h.lo
  · exact h.rw
  · exact h.wt

/-- **The high rounds' foot** (522 to 514, or past the last round 527). -/
theorem step522 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n j : Nat} {st : MachineState}
    (hA : A522 k K m n j st) :
    Eventually stepX (fun st' => C6 k K m n (j + 1) st' ∨ (10 + j + 1 = vars m ∧ C7 k K m n st')) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hA.rd.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 522)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rd.bd.rsp.trans (r0_8 m).symm
  have hbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hA.rbx.trans (r0_fa m rfl).symm
  have h14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 240 := hA.r14.trans (r0_fa m rfl).symm
  have h15 : st.data.regs.get64 .r15 = R0 m + BitVec.ofNat 64 64 := hA.r15.trans (r0_fa m rfl).symm
  have h12 : st.data.regs.get64 .r12 = R0 m + BitVec.ofNat 64 136 := hA.r12.trans (r0_fa m rfl).symm
  have h13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 88 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S522 st.data := by match_with using [S522] [hrsp, hbx, h12, h13, h14, h15] []
  ok_split w522_ok with k0 ax0 bx0 sp0 r120 r130 r140 r150 m0 rg0 k1 ax1 bx1 cx1 bp1 sp1 r121 r131 r141 r151 m1 rg1
  have hlt := hA.lt
  have hv40 := hpre.v40
  have hcl : vars m - 10 - j < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : vars m - 10 - j < 64) (by decide)
  refine walk_then hp w522 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hcn := c522 E (c := vars m - 10 - j) (by omega) hcl hA.rbp hc1.1
    have hne : vars m - 10 - j ≠ 1 := fun h => by simp [h] at hcn
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m0
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
    have hR1 := hA.rd.keep hpre (pc := st1.pc) hd hm1.df hsp1
    refine .done _ (.inl ⟨hpc1, hR1.bd, hA.nonce, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hR1.ws, hR1.fs, hR1.hp,
      hR1.ms, hR1.cs, hR1.lo, hR1.rw, hR1.wt⟩)
    · rw [reg_of hm1 ax0]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 1) = _
      rw [hA.rbp]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
      omega
    · exact (reg_of hm1 bx0).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
    · exact (reg_of hm1 r140).trans ((eval_ptr rfl 240).trans (r0_fa m rfl))
    · exact (reg_of hm1 r150).trans ((eval_ptr rfl 64).trans (r0_fa m rfl))
    · exact (reg_of hm1 r120).trans ((eval_ptr rfl 136).trans (r0_fa m rfl))
    · exact (reg_of hm1 r130).trans ((eval_ptr rfl 88).trans (r0_fa m rfl))
  · have hcn := c522 E (c := vars m - 10 - j) (by omega) hcl hA.rbp hc1.1
    have he : vars m - 10 - j = 1 := Decidable.byContradiction fun h => by simp [h] at hcn
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m1
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp1).trans ((eval_ptr rfl 8).trans (r0_8 m))
    have hR1 := hA.rd.keep hpre (pc := st1.pc) hd hm1.df hsp1
    have ev : vars m - 10 = j + 1 := by omega
    have elog : Nat.log2 (inOf m).nW - 10 = j + 1 := by rw [inOf_nW]; exact ev
    have hrun := run_eq gS (inOf m) n
    rw [elog] at hrun
    refine .done _ (.inr ⟨by omega, hpc1, hR1.bd, hA.nonce, ?_, ?_, hR1.ws, hR1.hp, ?_, ?_, hR1.lo, ?_, ?_⟩)
    · rw [reg_of hm1 cx1]
      show E.load 0 152 8 = _
      rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 144) rfl, hd]
      unfold lenAt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, fa_off]
    · rw [reg_of hm1 bp1]
      show E.load 0 1024 8 = _
      rw [load_eq (r := 0) rfl hR.1 (by decide), r0_1024 hpre]
      exact hA.rd.bd.args.2
    · rw [hrun]; exact hR1.ms
    · rw [hrun]; exact hR1.cs
    · rw [ev]; exact hR1.rw
    · rw [ev]; exact hR1.wt

/-- **A high round** (514 to 514 or 527), given `round`'s contract with the held-challenge word and the other
registry entries kept (`RdZ`) and `480` bytes of its stack. -/
theorem highRoundOk (hz : RdZ Kc) (hKc : 480 ≤ Kc) {k : Nat} : HighRoundOk k K Kc D :=
  fun hp _ _ hpre _ _ _ hC => Eventually.bind (step514 hz hKc hp hpre hC) fun _ hA => step522 hp hpre hA

end

end

end X86.Pilot.ADHigh

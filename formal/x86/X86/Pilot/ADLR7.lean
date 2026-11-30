module

public import X86.Pilot.ADLR6
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low rounds: the loop's foot (333 to 326) and `lowRoundOk` from the rows' step

`RowsOk`: from the tenth round's return (333) through the rows and the weights' vector to the weights' loop (472).
-/

namespace X86.Pilot.ADLR

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- `RdL` through a walk that writes no memory. -/
theorem RdL.keep (hpre : Pre K Kc m) {n j : Nat} {st : MachineState} (h : RdL K m n j st) {d' : MachineData}
    {pc : Int64} (hd : d'.dmem = st.data.dmem) (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m) :
    RdL K m n j ⟨d', pc⟩ := by
  refine ⟨body_lo hpre h.bd (X := fun _ => False) (fun q _ => by rw [hd]) (fun _ h => h.elim)
    (by rw [hd]; exact Kept.refl _) hdf hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [hd]
  · exact h.ws
  · exact h.fs
  · exact h.hp
  · exact h.ms
  · exact h.cs
  · exact h.us
  · exact h.lw

/-- **The low rounds' foot** before the tenth round (333 to 326). -/
theorem step333 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n j : Nat} {st : MachineState}
    (hA : A333 k K m n j st) (hj : j < 9) : Eventually stepX (C4 k K m n (j + 1)) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hA.rd.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 344)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rd.bd.rsp.trans (r0_8 m).symm
  have hbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hA.rbx.trans (r0_fa m rfl).symm
  have h14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 240 := hA.r14.trans (r0_fa m rfl).symm
  have h12 : st.data.regs.get64 .r12 = R0 m + BitVec.ofNat 64 64 := hA.r12.trans (r0_fa m rfl).symm
  have h13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 112 := hA.r13.trans (r0_fa m rfl).symm
  have hm : Match E S333 st.data := by match_with using [S333] [hrsp, hbx, h12, h13, h14] []
  ok_split w333_ok with k0 bx0 sp0 r120 r130 r140 r150 m0 rg0 k1 bx1 sp1 r121 r131 r141 r151 m1 rg1 k2 bx2 si2 di2
    bp2 sp2 r122 r132 r142 r152 ra2 ww2 rg2
  have hlt := hA.lt
  have hcl : 10 - j < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega : 10 - j < 64) (by decide)
  have hcnd := fun {b : Bool} => c333 E (b := b) (c := 10 - j) (by omega) hcl hA.r15
  refine walk_then hp w333 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf m0
    have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
    have hR1 := hA.rd.keep hpre (pc := st1.pc) hd hm1.df hsp1
    refine .done _ ⟨hpc1, hR1.bd, hA.nonce, by omega, ?_, ?_, ?_, ?_, ?_, ?_, hR1.ws, hR1.fs, hR1.hp, hR1.ms,
      hR1.cs, hR1.us, hR1.lw⟩
    · rw [reg_of hm1 r150]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 1) = _
      rw [hA.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
      omega
    · exact (reg_of hm1 bx0).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
    · exact (reg_of hm1 r140).trans ((eval_ptr rfl 240).trans (r0_fa m rfl))
    · exact (reg_of hm1 r120).trans ((eval_ptr rfl 64).trans (r0_fa m rfl))
    · exact (reg_of hm1 r130).trans ((eval_ptr rfl 112).trans (r0_fa m rfl))
    · exact (reg_all hm1 k0 (by simp)).trans hA.rbp
  · exfalso
    have := hcnd hc1.2.1
    simp at this
    omega
  · exfalso
    have := hcnd hc1.2.1
    simp at this
    omega

end

variable (k K Kc D : Nat)

/-- **The rows** (333 after the tenth round, to 472 or 514): the per-slot check, the rows' vector (`from_elem`), the
low challenges' `eq` table (`eq_table_serial`, `from_iter`, `free`), the dot products (`__rust_alloc`, `dispatch`), the
copy into the rows, `free`, the weights' vector (`from_elem`). -/
def RowsOk [XHost] [AllocModel] : Prop := Placed code k → Calls Kc D → ∀ m, Pre K Kc m → ∀ n st,
  A333 k K m n 9 st → Eventually stepX (fun st' => C5 k K m n 0 st' ∨ (nc m = 0 ∧ C6 k K m n 0 st')) st

variable {k K Kc D}

/-- **A low round** (326 to 326, or past the tenth through the rows), given `round`'s contract (`RdZ`), `480` bytes
of its stack and the rows' step. -/
theorem lowRoundOk [XHost] [AllocModel] (hz : RdZ Kc) (hKc : 480 ≤ Kc) (hr : RowsOk k K Kc D) :
    LowRoundOk k K Kc D := fun hp hc m hpre n j st hC =>
  Eventually.bind (step326 hz hKc hp hpre hC) fun st1 hA => by
    by_cases hj : j < 9
    · exact Eventually.mono (step333 hp hpre hA hj) fun _ h => .inl h
    · have e : j = 9 := by have := hA.lt; omega
      subst e
      exact Eventually.mono (hr hp hc m hpre n st1 hA) fun _ h => .inr ⟨rfl, h⟩

end

end X86.Pilot.ADLR

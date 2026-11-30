module

public import X86.Pilot.ExecScalarsSetStep1
public import X86.Pilot.ExecScalarsSetStep2

/-!
# `cpu::execute::execute_scalars`: the `SET` arm (`SetOk`)

`wS3` from `bump_access_counts`' return to the row (table 2, one count, the next `fp` kept), then `setOk`: the three
steps composed under the model's success (`set_ok`).
-/

namespace X86.Pilot.ExecScalarsSetOk

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsSetDefs X86.Pilot.ExecScalarsSet X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsSetStep1 X86.Pilot.ExecScalarsSetStep2 X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem set3 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G}
    {st : MachineState} {c : Nat} {mw : MemW} (hQ : SetQ GR k m s c mw st) :
    Eventually stepX (RowAt GR k m s (2, (MemW.bump [c] mw).1, (MemW.bump [c] mw).2, s.g, s.pc + 1, s.fp)) st := by
  have bd := hQ.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wS3 hwf hQ.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wS3_f0 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf wS3_f1 (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hQ.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
  have hlen : (MemW.bump [c] mw).1.length = 1 := rfl
  have hr14 : (wS3.S0.reg .r14 == some (.reg .r14)) = true := List.all_eq_true.mp g8 .r14 (by simp)
  have hfp := hQ.ok.fp
  refine .done _ ⟨hpc1, b1, (reg_of hm1 g6).trans rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, d1, hQ.ok,
    ⟨hQ.pc1, hfp⟩, hQ.ok.fpc, by show 2 < 6; decide, rfl⟩
  · rw [hlen]
    exact (reg_of hm1 g4).trans ((eval_ptr rfl 524).trans (f8_at hs 516))
  · rw [hlen]
    exact (reg_of hm1 g5).trans ((eval_ptr rfl 536).trans (f8_at hs 528))
  · refine (reg_of hm1 g7).trans ?_
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r14) = _
    have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 s.fp := hQ.r14
    rw [h14, trunc_ofNat hfp]
  · exact (reg_of hm1 (beq_iff_eq.mp hr14)).trans hQ.r14
  · unfold u32
    rw [(hag _ 4).wdN (Nat.le_refl 4)]
    exact hQ.w60
  · rw [(hag _ 8).wd (Nat.le_refl 8)]
    exact hQ.w48
  · intro i hi
    rw [hlen] at hi
    obtain rfl : i = 0 := by omega
    unfold u32
    rw [(hag _ 4).wdN (Nat.le_refl 4)]
    exact hQ.row
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans hQ.sv.1
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans hQ.sv.2

/-- **The `SET` arm**, from `Mem::put`'s and `bump_access_counts`' contracts. -/
theorem setOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hput : PutSpec) (hbump : BumpSpec) :
    SetOk GR k := by
  intro m s r st ⟨o, kv, hop⟩ hA hok
  rw [hop] at hok
  obtain ⟨hc, mw, hpt, rfl⟩ := set_ok hok
  exact (set1 GR hp hput hop hA hc hpt).bind fun _ h1 => (set2 GR hp hbump h1).bind fun _ h2 => set3 GR hp h2

end

end X86.Pilot.ExecScalarsSetOk

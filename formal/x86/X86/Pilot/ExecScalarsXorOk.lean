module

public import X86.Pilot.ExecScalarsXorStep2
public import X86.Pilot.ExecScalarsXorStep3
public import X86.Pilot.ExecScalarsXorStep4

/-!
# `cpu::execute::execute_scalars`: the `XOR` arm

`x5`: from `bump_access_counts`' return to the row (869). `xorOk`: the arm from the four call steps, given
`BodyFit` (every cut's reads vector within `Mem::read`'s growth bound, `ReadPre`'s third part). `BodyFit` is not yet
derivable: `ReadPost` and the `MemEff` of `put` and `bump_access_counts` say nothing of the reads vector's capacity,
so no invariant on it survives a call (see the notes).
-/

namespace X86.Pilot.ExecScalarsXorOk

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsXorKit X86.Pilot.ExecScalarsXorStep1 X86.Pilot.ExecScalarsXorStep2
open X86.Pilot.ExecScalarsXorStep3 X86.Pilot.ExecScalarsXorStep4 X86.Pilot.ExecScalarsRead
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem x5 {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G}
    {st : MachineState} {ca cb cc : Nat} {mw : MemW} (hX : XD GR k m s ca cb cc mw st) :
    Eventually stepX (RowAt GR k m s (0, (MemW.bump [ca, cb, cc] mw).1, (MemW.bump [ca, cb, cc] mw).2, s.g,
      s.pc + 1, s.fp)) st := by
  have bd := hX.bd
  have hs := bd.stk
  have kp := hX.kp
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E SF st.data := by
    match_with using [SF] [hrsp8] []
  walk_open hp wX5 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wX5_f0 with g1 g2 g3 g4 g5 g6 g7
  have hf1 := frR hm1 hwf wX5_f1 (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hX.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
  have hlen : (MemW.bump [ca, cb, cc] mw).1.length = 3 := rfl
  have hkp : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g7 q hq))
  have hfp := kp.ok.fp
  have hr := hX.row
  rw [u32s_three] at hr
  refine .done _ ⟨hpc1, b1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, d1, kp.ok, ⟨kp.pc1, hfp⟩, kp.ok.fpc,
    by show 0 < 6; decide, by rw [hlen]; rfl⟩
  · rw [reg, hkp .rbx (by simp)]
    exact hX.rbx
  · rw [hlen]
    exact (reg_of hm1 g4).trans ((eval_ptr rfl 532).trans (f8_at hs 524))
  · rw [hlen]
    exact (reg_of hm1 g5).trans ((eval_ptr rfl 544).trans (f8_at hs 536))
  · refine (reg_of hm1 g6).trans ?_
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r14) = _
    have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 s.fp := kp.r14
    rw [h14, trunc_ofNat hfp]
  · rw [reg, hkp .r14 (by simp)]
    exact kp.r14
  · unfold u32
    rw [(hag _ 4).wdN (Nat.le_refl 4)]
    exact kp.w60
  · rw [(hag _ 8).wd (Nat.le_refl 8)]
    exact kp.w48
  · intro i hi
    rw [hlen] at hi
    rw [← hr]
    unfold u32
    rw [(hag _ 4).wdN (Nat.le_refl 4)]
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans kp.sv.1
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans kp.sv.2

/-- Every cut's reads vector within `Mem::read`'s growth bound: the invariant `xorOk` assumes (see the module doc). -/
def BodyFit {S : Sem} (GR : GRep S) : Prop := ∀ m st, Body GR m st → UFit st.data.dmem (Fr m)

/-- **The `XOR` arm**, from the callees' contracts and `BodyFit`. -/
theorem xorOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hrd : ReadSpec) (hput : PutSpec)
    (hbump : BumpSpec) (hfit : BodyFit GR) : XorOk GR k := by
  intro m s r st ⟨a, b, c, hop⟩ hA hok
  rw [hop] at hok
  obtain ⟨ha, hb, hc, mw, hpt, rfl⟩ := xor_ok hok
  exact (x1 GR hp hrd hop hA ha hb hc (hfit _ _ hA.bd)).bind fun _ h1 =>
    (x2 GR hp hrd h1 (hfit _ _ h1.bd)).bind fun _ h2 => (x3 GR hp hput h2 hpt).bind fun _ h3 =>
      (x4 GR hp hbump h3).bind fun _ h4 => x5 GR hp h4

end

end X86.Pilot.ExecScalarsXorOk

module

public import X86.Pilot.ExecScalarsFetchPost
public import X86.Pilot.ExecScalarsFetchGStep
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the fetch

`fetchA`: from 301, by the instruction's tag, `wA t` to the arm (the two bounds checks refuted: the counts' length
and the program's are `B`, above `pc`), then `post_wA`. `fetchOk`: `FetchOk` from `GPow::extend`'s contract
(`GrowSpec`) and `grow_to`'s identity below the length (`GrowSkip`).
-/

namespace X86.Pilot.ExecScalarsFetch

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsLiveKit
open X86.Pilot.ExecScalarsGSpec X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

theorem fetchA {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) {m : MachineData} {s : StW S.G}
    {x : MemW × S.G × AdvW} {st : MachineState} (hF : F1At GR k m s x st) (hj : JtOk m) (hlt : s.pc < (ctx m).nops) :
    Eventually stepX (ArmAt GR k m (preStep s x)) st := by
  have bd := hF.bd
  have hs := bd.stk
  have hr := bd.rep
  have hP := bd.prog
  have htg := hP.tag s.pc hlt
  generalize htag : (wordN m.dmem (opA m s.pc) 1).toNat = t at htg
  have hwf := envA bd hj htg hlt
  have hm := matchA hF hj htg hlt htag
  have hF8 := f8_map hs bd
  have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 s.pc := hF.rbx
  have hsm := hP.small
  have hbl := hr.bcLen
  have h904 : (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 0 904 8 =
      BitVec.ofNat 64 (ctx m).nops := by
    rw [load_eq (r := 0) rfl hF8.1 (by decide), ← hbl]
    unfold lenAt
    have e2 : at' (Fr m) 880 + BitVec.ofNat 64 16 = F8 m + BitVec.ofNat 64 904 :=
      (at_add _ 880 16).trans (f8_at hs 896).symm
    rw [e2]
    exact (ofNat_toNat' _).symm
  have aH := agree_m bd hP.hMap hP.hNw hP.hW hP.hG
  have h216 : (Env.ofMachine st.data (RA st.data.dmem m s.pc t) (fun _ => 0) 0).load 2 16 8 =
      BitVec.ofNat 64 (ctx m).nops := by
    rw [load_eq (r := 2) rfl (Agree.mapped aH hP.hMap) (by decide), aH.atR (o := 16) (by decide)]
    exact (ofNat_toNat' _).symm
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  · walk_open hp wA0 hwf hF.pc hm [h904, h216, hrbx] [hlt, hsm] as st1 hm1 hc1 hpc1
    exact .done _ (post_wA hF hj (by decide) hlt htag hm1 wA_f.1 wA_r10.1 wA_k.1 hpc1)
  · walk_open hp wA1 hwf hF.pc hm [h904, h216, hrbx] [hlt, hsm] as st1 hm1 hc1 hpc1
    exact .done _ (post_wA hF hj (by decide) hlt htag hm1 wA_f.2.1 wA_r10.2.1 wA_k.2.1 hpc1)
  · walk_open hp wA2 hwf hF.pc hm [h904, h216, hrbx] [hlt, hsm] as st1 hm1 hc1 hpc1
    exact .done _ (post_wA hF hj (by decide) hlt htag hm1 wA_f.2.2.1 wA_r10.2.2.1 wA_k.2.2.1 hpc1)
  · walk_open hp wA3 hwf hF.pc hm [h904, h216, hrbx] [hlt, hsm] as st1 hm1 hc1 hpc1
    exact .done _ (post_wA hF hj (by decide) hlt htag hm1 wA_f.2.2.2.1 wA_r10.2.2.2.1 wA_k.2.2.2.1 hpc1)
  · walk_open hp wA4 hwf hF.pc hm [h904, h216, hrbx] [hlt, hsm] as st1 hm1 hc1 hpc1
    exact .done _ (post_wA hF hj (by decide) hlt htag hm1 wA_f.2.2.2.2.1 wA_r10.2.2.2.2.1 wA_k.2.2.2.2.1 hpc1)
  · walk_open hp wA5 hwf hF.pc hm [h904, h216, hrbx] [hlt, hsm] as st1 hm1 hc1 hpc1
    exact .done _ (post_wA hF hj (by decide) hlt htag hm1 wA_f.2.2.2.2.2 wA_r10.2.2.2.2.2 wA_k.2.2.2.2.2 hpc1)

/-- **The fetch**, from `GPow::extend`'s contract and `grow_to`'s identity below the powers' length. -/
theorem fetchOk {S : Sem} (GR : GRep S) {k : Nat} (hp : Placed code k) (hgrow : GrowSpec GR) (hskip : GrowSkip GR) :
    FetchOk GR k :=
  fun _ _ _ _ hj hA hlt => Eventually.bind (fetchG GR hp hgrow hskip hA hlt) fun _ h1 => fetchA GR hp h1 hj hlt

end

end X86.Pilot.ExecScalarsFetch

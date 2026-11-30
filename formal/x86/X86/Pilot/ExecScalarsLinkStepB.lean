module

public import X86.Pilot.ExecScalarsLinkStepA

/-!
# `cpu::execute::execute_scalars`: the link's `get_or_insert`

`lb`: `wB` from `LB` (944), `get_or_insert(&mut links, x, n)` with `n` the chains' length (`GoiSpec`), to `LC`.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

/-- The chains' length word at a cut, the model's `nch`. -/
theorem nch_word {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G} {st : MachineState}
    (kk : LK GR m s a1 a2 a3 mw g st) :
    word st.data.dmem (at' (Fr m) 344) = BitVec.ofNat 64 mw.nch := by
  have hd : memOf st.data.dmem (at' (Fr m) 272) = mw := kk.dec.1
  have h : mw.nch = lenAt st.data.dmem (at' (at' (Fr m) 272) 56) := by rw [← hd]; rfl
  rw [h]
  unfold lenAt
  rw [at_add, show at' (Fr m) (272 + 56) + BitVec.ofNat 64 16 = at' (Fr m) 344 from at_add (Fr m) 328 16]
  exact (BitVec.ofNat_toNat _ _).trans (BitVec.setWidth_eq _) |>.symm

theorem lb {k : Nat} (hp : Placed code k) (hgoi : GoiSpec) {m : MachineData} {s : StW S.G} {st : MachineState}
    {a1 a2 a3 : Nat} {mw0 : MemW} {g : S.G} {j : Nat} (hX : LB GR k m s a1 a2 a3 mw0 g j st) :
    Eventually stepX (LC GR k m s a1 a2 a3 mw0 g j) st := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  have hok := hX.tg.ok
  have hn1 := ok_nch hok
  have hlen := ok_len hok
  have hl0 := ok_l0 hok
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 950)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  walk_open hp wB hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wB_f with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hrsp1 : rspOf st1.data = F8 m := (reg_of hm1 g1).trans (ptr0 rfl)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => keeps_reg hm1 g8 hq
  have hx : tx a2 a3 j < 2 ^ 32 := by
    have h2 : a2 < 268435456 := kk.kp.b28
    have h3 : a3 < 268435456 := kk.kp.c28
    unfold tx; split <;> omega
  have hnch : (lkA (tm mw0 a2 a3 j) (tx a2 a3 j)).nch = (tm mw0 a2 a3 j).nch := lkA_nch _ _
  have hu : u32 st.data.dmem (at' (Fr m) 344) = (tm mw0 a2 a3 j).nch :=
    u32_of_word ((fr_map hs).1.of_kept bd.cf.kept |>.shift (by decide)) (by omega)
      ((nch_word GR kk).trans (by rw [hnch]))
  have hld : E.load 0 352 4 = BitVec.ofNat 64 (tm mw0 a2 a3 j).nch := by
    rw [show (352 : Nat) = 8 + 344 from rfl, load_eqN (r := 0) rfl hF8.1 (by decide), f8_at hs 344]
    apply BitVec.eq_of_toNat_eq
    show _ = _ % 2 ^ 64
    rw [← hu]
    unfold u32
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  have hdi : st1.data.regs.get64 .rdi = at' (at' (Fr m) 272) 24 :=
    (reg_of hm1 g4).trans ((eval_ptr rfl 304).trans ((f8_at hs 296).trans (e296 _).symm))
  have hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (tx a2 a3 j) := (reg_of hm1 g5).trans hX.r12
  have hdx : st1.data.regs.get64 .rdx = BitVec.ofNat 64 (tm mw0 a2 a3 j).nch := (reg_of hm1 g6).trans hld
  have hdxN : (st1.data.regs.get64 .rdx).toNat = (tm mw0 a2 a3 j).nch := by
    rw [hdx]; show _ % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hsiN : (st1.data.regs.get64 .rsi).toNat = tx a2 a3 j := by
    rw [hsi]; show _ % 2 ^ 64 = _; exact Nat.mod_eq_of_lt (by omega)
  have hpre : MemCallAt st1.data (at' (Fr m) 272) → memOf st1.data.dmem (at' (Fr m) 272) =
      lkA (tm mw0 a2 a3 j) (tx a2 a3 j) → GoiPre st1.data := fun hMC hd =>
    ⟨_, hdi, hMC, by rw [reg, hsiN]; exact hx, by rw [reg, hdxN]; omega,
      by rw [hd, lkA_links]; exact hlen, by rw [hd, lkA_links]; exact hl0⟩
  refine lk_call kk hgoi hf1 (hm1.kept hwf) hm1.df hrsp1 hpc1 (hkp .r14 (by simp)) hpre
    (R := fun mw' m' => mw' = tB mw0 a2 a3 j ∧ (reg m' .rax).toNat = tI mw0 a2 a3 j)
    (fun m' hd hq => ?_) fun st2 mw' hpc2 kk2 hR hcs => ?_
  · obtain ⟨hr, he, hrg⟩ := hq _ hdi (memCallAt_of hs (keep_scr (st' := frSt st st1.data) bd kk.dec
      (hf1.mono fun q hq => scr_of8 hs (by decide) hq) (hm1.kept hwf) hm1.df rfl).1 rfl rfl hrsp1)
    simp only [reg] at hr he
    rw [hsi, hdxN, hd] at hr he
    refine ⟨_, he, hrg, ?_, ?_⟩
    · rw [← hnch]; rfl
    · rw [hr, ← hnch]; rfl
  obtain ⟨rfl, hrax⟩ := hR
  refine .done _ ⟨hpc2, kk2, ?_, ?_, ?_, ?_, hrax, hX.tg⟩
  · rw [reg, hcs .rbx rfl, hkp .rbx (by simp)]; exact hX.rbx
  · rw [reg, hcs .r12 rfl, hkp .r12 (by simp)]; exact hX.r12
  · rw [reg, hcs .r15 rfl, hkp .r15 (by simp)]; exact hX.r15
  · rw [reg, hcs .r13 rfl, reg_of hm1 g7]; exact hld

end

end X86.Pilot.ExecScalarsLink

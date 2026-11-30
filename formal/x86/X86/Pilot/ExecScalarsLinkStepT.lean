module

public import X86.Pilot.ExecScalarsLinkStep0

/-!
# `cpu::execute::execute_scalars`: the turn's `Mem::at`

`lt`: from the turn's head (`LT`), `wT0` or `wT1` loads the turn's pair and calls `Mem::at(x)` (`AtSpec`), to `LA`.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsDerefDefs
open X86.Pilot.ExecScalarsDerefM X86.Pilot.ExecScalarsHeadStep
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

/-- The call leaf of `wT j`: `Mem::at(x)` and its effect. -/
theorem lt_leaf {k : Nat} (hat : AtSpec) {m : MachineData} {s : StW S.G} {st st1 : MachineState}
    {a1 a2 a3 : Nat} {mw0 : MemW} {g : S.G} {j : Nat} {E : Env} (hX : LT GR k m s a1 a2 a3 mw0 g j st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))],
      (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hrsp1 : rspOf st1.data = F8 m)
    (hpc1 : Stop.Ok E k st1 (.call atL 941)) (hdi : st1.data.regs.get64 .rdi = at' (Fr m) 272)
    (hsi : st1.data.regs.get64 .rsi = BitVec.ofNat 64 (tx a2 a3 j))
    (h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (tx a2 a3 j))
    (h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (ty a2 a3 j))
    (hbx : st1.data.regs.get64 .rbx = BitVec.ofNat 64 j) (hbp : st1.data.regs.get64 .rbp = at' (Fr m) 272)
    (h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14) :
    Eventually stepX (LA GR k m s a1 a2 a3 mw0 g j) st1 := by
  have kk := hX.lk
  have hx : tx a2 a3 j < 2 ^ 32 := by
    have h2 : a2 < 268435456 := kk.kp.b28
    have h3 : a3 < 268435456 := kk.kp.c28
    unfold tx; split <;> omega
  have hxN : (st1.data.regs.get64 .rsi).toNat = tx a2 a3 j := by
    rw [hsi]
    show tx a2 a3 j % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hpre : MemCallAt st1.data (at' (Fr m) 272) → AtPre st1.data := fun hMC =>
    ⟨by rw [reg, hdi]; exact hMC, by rw [reg, hxN]; exact hx⟩
  refine lk_call kk hat hf1 hk1 hdf1 hrsp1 hpc1 h14 (fun hMC _ => hpre hMC)
    (R := fun mw' m' => mw' = (tm mw0 a2 a3 j).ensure (tx a2 a3 j) ∧
      tx a2 a3 j / 65536 < lenAt m'.dmem (at' (Fr m) 272) ∧
      reg m' .rax = cellAddr m'.dmem (at' (Fr m) 272) (tx a2 a3 j)) (fun m' hd hq => ?_)
    fun st2 mw' hpc2 kk2 hR hcs => ?_
  · obtain ⟨he, hlt, hrax, hrg⟩ := hq
    simp only [reg] at he hlt hrax
    rw [hdi, hxN, hd] at he
    rw [hdi, hxN] at hlt
    rw [hdi, hxN] at hrax
    exact ⟨_, he, hrg, rfl, hlt, hrax⟩
  obtain ⟨rfl, hlt, hrax⟩ := hR
  refine .done _ ⟨hpc2, kk2, ?_, ?_, ?_, ?_, hrax, hlt, hX.tg⟩
  · rw [reg, hcs .rbp rfl, hbp]
  · rw [reg, hcs .rbx rfl, hbx]
  · rw [reg, hcs .r12 rfl, h12]
  · rw [reg, hcs .r15 rfl, h15]

/-- **The turn's `Mem::at`** (`LT` to `LA`). -/
theorem lt {k : Nat} (hp : Placed code k) (hat : AtSpec) {m : MachineData} {s : StW S.G} {st : MachineState}
    {a1 a2 a3 : Nat} {mw0 : MemW} {g : S.G} {j : Nat} (hX : LT GR k m s a1 a2 a3 mw0 g j st) :
    Eventually stepX (LA GR k m s a1 a2 a3 mw0 g j) st := by
  have kk := hX.lk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 941)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have ld4 : ∀ o, o + 4 ≤ 1744 → E.load 0 (8 + o) 4 = BitVec.ofNat 64 (u32 st.data.dmem (at' (Fr m) o)) :=
    fun o ho => by
      rw [load_eqN (r := 0) rfl hF8.1 (by omega), f8_at hs o]
      apply BitVec.eq_of_toNat_eq
      show _ = _ % 2 ^ 64
      unfold u32
      exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  have hdi0 : st.data.regs.get64 .rbp = at' (Fr m) 272 := hX.rbp
  rcases (show j = 0 ∨ j = 1 by have := hX.tg.1; omega) with rfl | rfl
  · have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 0 := hX.rax
    have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 0 := hX.rbx
    have hm : Match E (ST 0) st.data := by
      match_with using [ST] [hrsp8, hrax, hrbx] []
    walk_open hp wT0 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    ok_split wT0_f with g1 g2 g3 g4 g5 g6 g7 g8 g9
    exact lt_leaf GR hat hX (frR hm1 hwf g3 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
      ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1 ((reg_of hm1 g4).trans hdi0)
      ((reg_of hm1 g5).trans ((ld4 80 (by decide)).trans (by rw [kk.u80]; rfl)))
      ((reg_of hm1 g6).trans ((ld4 80 (by decide)).trans (by rw [kk.u80]; rfl)))
      ((reg_of hm1 g7).trans ((ld4 84 (by decide)).trans (by rw [kk.u84]; rfl)))
      (reg_of hm1 g8) ((keeps_reg hm1 g9 (by simp)).trans hdi0) (keeps_reg hm1 g9 (by simp))
  · have hrax : st.data.regs.get64 .rax = BitVec.ofNat 64 1 := hX.rax
    have hrbx : st.data.regs.get64 .rbx = BitVec.ofNat 64 1 := hX.rbx
    have hm : Match E (ST 1) st.data := by
      match_with using [ST] [hrsp8, hrax, hrbx] []
    walk_open hp wT1 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    ok_split wT1_f with g1 g2 g3 g4 g5 g6 g7 g8 g9
    exact lt_leaf GR hat hX (frR hm1 hwf g3 (r := 0) rfl (by decide)) (hm1.kept hwf) hm1.df
      ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1 ((reg_of hm1 g4).trans hdi0)
      ((reg_of hm1 g5).trans ((ld4 88 (by decide)).trans (by rw [kk.u88]; rfl)))
      ((reg_of hm1 g6).trans ((ld4 88 (by decide)).trans (by rw [kk.u88]; rfl)))
      ((reg_of hm1 g7).trans ((ld4 92 (by decide)).trans (by rw [kk.u92]; rfl)))
      (reg_of hm1 g8) ((keeps_reg hm1 g9 (by simp)).trans hdi0) (keeps_reg hm1 g9 (by simp))

end

end X86.Pilot.ExecScalarsLink

module

public import X86.Pilot.ExecScalarsKStep6
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm

`ke_step`: from `KB`, `wE` to the row (869). `kp_loop`: the `put` loop, `kp_step` until every output is `put`.
`keccakOk`: `KeccakOk` from `Mem::read`'s, `Mem::put`'s, `bump_access_counts`', `memcpy`'s, `lanes_of_cells`' and
`keccak_f`'s contracts: `k0`, the twelve `kr_step`s, `km_step`, `kl_step`, `kf_step`, `ko_step`, `kp0`, `kp_loop`,
`kb_step`, `ke_step`.
-/

namespace X86.Pilot.ExecScalarsK

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsHeadStep X86.Pilot.ExecScalarsKW X86.Pilot.ExecScalarsRead
open X86.Pilot.ExecScalarsRowDefs
open X86.Code.F.Execute_execute_scalars

@[expose] public section

theorem u32s_getD (d : DataMem) (p : BitVec 64) {n i : Nat} (hi : i < n) :
    (u32s d p n).getD i 0 = u32 d (at' p (4 * i)) := by
  simp [u32s, List.getD_eq_getElem?_getD, hi]

theorem getD_app_l {l l' : List Nat} {i : Nat} (h : i < l.length) : (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_r {l : List Nat} {i n : Nat} (h : l.length ≤ i) : (l ++ List.replicate n 0).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
  rcases Nat.lt_or_ge (i - l.length) n with h' | h' <;> simp [h']

/-- The `put` loop's walks. -/
theorem wH_all : ∀ j < 14, ∃ S0 S1 : SState, run code jumps [724] 645 (SP j) =
    some [⟨[(hCond j, true)], S0, .at 724⟩, ⟨[(hCond j, false)], S1, .call putL 653⟩] ∧ hLeaf j S0 S1 = true
  | 0, _ => ⟨_, _, wH0, wH_f.1⟩
  | 1, _ => ⟨_, _, wH1, wH_f.2.1⟩
  | 2, _ => ⟨_, _, wH2, wH_f.2.2.1⟩
  | 3, _ => ⟨_, _, wH3, wH_f.2.2.2.1⟩
  | 4, _ => ⟨_, _, wH4, wH_f.2.2.2.2.1⟩
  | 5, _ => ⟨_, _, wH5, wH_f.2.2.2.2.2.1⟩
  | 6, _ => ⟨_, _, wH6, wH_f.2.2.2.2.2.2.1⟩
  | 7, _ => ⟨_, _, wH7, wH_f.2.2.2.2.2.2.2.1⟩
  | 8, _ => ⟨_, _, wH8, wH_f.2.2.2.2.2.2.2.2.1⟩
  | 9, _ => ⟨_, _, wH9, wH_f.2.2.2.2.2.2.2.2.2.1⟩
  | 10, _ => ⟨_, _, wH10, wH_f.2.2.2.2.2.2.2.2.2.2.1⟩
  | 11, _ => ⟨_, _, wH11, wH_f.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 12, _ => ⟨_, _, wH12, wH_f.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 13, _ => ⟨_, _, wH13, wH_f.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

variable [AllocModel] [XHost] {S : Sem}

theorem ke_step (GR : GRep S) {kk : Nat} (hp : Placed code kk) {m : MachineData} {s : StW S.G} {k : KOp}
    {mp : MemW} {st : MachineState} (hB : KB GR kk m s k mp st) :
    Eventually stepX (RowAt GR kk m s (5, (MemW.bump (k.cells s.fp) mp).1 ++ List.replicate (26 - k.written) 0,
      (MemW.bump (k.cells s.fp) mp).2, s.g, s.pc + 1, s.fp)) st := by
  have bd := hB.bd
  have hs := bd.stk
  have kp := hB.kp
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  walk_open hp wE hwf hB.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf := wE_f
  unfold eLeaf at hf
  ok_split hf with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf wE_w (r := 0) rfl (by decide)
  have hall : ∀ q, st1.data.dmem.get? q = st.data.dmem.get? q := fun q => hf1 q fun ⟨_, hp', _⟩ => by simp at hp'
  have hrsp1 : rspOf st1.data = rspOf st.data :=
    ((reg_of hm1 g1).trans ((eval_ptr rfl 8).trans (f8_add hs))).trans bd.rsp.symm
  obtain ⟨b1, d1⟩ := keep_scr bd hB.dec (fun q _ => hall q) (hm1.kept hwf) hm1.df hrsp1
  have hag : ∀ a n, Agree st.data.dmem st1.data.dmem a n := fun _ _ _ _ => hall _
  have hW := written_ge k
  have hlen : ((MemW.bump (k.cells s.fp) mp).1 ++ List.replicate (26 - k.written) 0).length = 26 := by
    rw [List.length_append, bump_length, cells_length, List.length_replicate]
    omega
  have h14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14 :=
    reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 .r14 (by simp)))
  have hfp := kp.ok.fp
  refine .done _ ⟨hpc1, b1, (reg_of hm1 g6), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, d1, kp.ok, ⟨kp.pc1, hfp⟩,
    kp.ok.fpc, (by decide : 5 < 6), by rw [hlen]; rfl⟩
  · rw [hlen]
    exact (reg_of hm1 g4).trans ((eval_ptr rfl 624).trans (f8_at hs 616))
  · rw [hlen]
    exact (reg_of hm1 g5).trans ((eval_ptr rfl 636).trans (f8_at hs 628))
  · refine (reg_of hm1 g7).trans ?_
    show UnOp.apply .trunc .W32 (st.data.regs.get64 .r14) = _
    have h14' : st.data.regs.get64 .r14 = BitVec.ofNat 64 s.fp := kp.r14
    rw [h14', trunc_ofNat hfp]
  · rw [reg, h14]
    exact kp.r14
  · exact (congrArg BitVec.toNat ((hag _ 4).wdN (Nat.le_refl 4))).trans kp.w60
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans kp.w48
  · intro i hi
    rw [hlen] at hi
    rw [show u32 st1.data.dmem (at' (Fr m) (520 + 4 * i)) = u32 st.data.dmem (at' (Fr m) (520 + 4 * i)) from
      congrArg BitVec.toNat ((hag _ 4).wdN (Nat.le_refl 4))]
    by_cases hiw : i < k.written
    · rw [getD_app_l (by rw [bump_length, cells_length]; exact hiw), ← hB.row, u32s_getD _ _ hiw, at_at]
    · rw [getD_app_r (by rw [bump_length, cells_length]; omega)]
      exact kp.z i hi (by omega)
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans kp.sv.1
  · exact ((hag _ 8).wd (Nat.le_refl 8)).trans kp.sv.2

/-- **The `put` loop**: from `j` outputs `put` to all of them. -/
theorem kp_loop (GR : GRep S) {kk : Nat} (hp : Placed code kk) (hput : PutSpec) {m : MachineData} {s : StW S.G}
    {k : KOp} {mp : MemW} (hmp : putsW (kPs k s) (kM13 k s) = .ok mp) :
    ∀ (j : Nat) (mj : MemW) (st : MachineState), KP GR kk m s k j mj st →
      Eventually stepX (fun st' => ∃ mj', KP GR kk m s k k.outN mj' st') st
  | j, mj, st, hP =>
    if hj : j < k.outN then by
      have hn : k.outN ≤ 13 := by have := written_ge k; unfold KOp.written at this; omega
      obtain ⟨S0, S1, hw, hf⟩ := wH_all j (by omega)
      exact (kp_step GR hp hput hP hj hw hf hmp).bind fun st' ⟨mj', h'⟩ => kp_loop GR hp hput hmp (j + 1) mj' st' h'
    else .done _ ⟨mj, by obtain rfl : j = k.outN := Nat.le_antisymm hP.le (Nat.not_lt.mp hj); exact hP⟩
  termination_by j => k.outN - j

/-- **The `KECCAK` arm**, from the callees' contracts. -/
theorem keccakOk (GR : GRep S) {kk : Nat} (hp : Placed code kk) (hrd : ReadSpec) (hput : PutSpec)
    (hbump : BumpSpec) (hmc : MemcpySpec)
    (hlc : Spec (Labels.label X86.Code.F.Keccak_lanes_of_cells.sym) LanesOfCells.Pre LanesOfCells.Post)
    (hkf : Spec (Labels.label X86.Code.F.Keccak256_keccak_f.sym) Permute.Pre Permute.Post) : KeccakOk GR kk := by
  intro m s r st ⟨k, hop⟩ hA hok
  rw [hop] at hok
  have hok' := hok
  obtain ⟨-, -, mp, hmp, rfl⟩ := keccak_ok hok'
  have hn : k.outN ≤ 13 := by have := written_ge k; unfold KOp.written at this; omega
  refine (k0 GR hp hrd hop hA hok).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 0) (by decide) h wR0 wR_f.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 1) (by decide) h wR1 wR_f.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 2) (by decide) h wR2 wR_f.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 3) (by decide) h wR3 wR_f.2.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 4) (by decide) h wR4 wR_f.2.2.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 5) (by decide) h wR5 wR_f.2.2.2.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 6) (by decide) h wR6 wR_f.2.2.2.2.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 7) (by decide) h wR7 wR_f.2.2.2.2.2.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 8) (by decide) h wR8 wR_f.2.2.2.2.2.2.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 9) (by decide) h wR9 wR_f.2.2.2.2.2.2.2.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 10) (by decide) h wR10 wR_f.2.2.2.2.2.2.2.2.2.2.1).bind fun _ h => ?_
  refine (kr_step GR hp hrd (i := 11) (by decide) h wR11 wR_f.2.2.2.2.2.2.2.2.2.2.2).bind fun _ h => ?_
  refine (km_step GR hp hmc h).bind fun _ h => (kl_step GR hp hlc h).bind fun _ h => (kf_step GR hp hkf h).bind
    fun _ h => (ko_step GR hp hmc h).bind fun _ h => (kp0 GR hp h).bind fun _ h => ?_
  refine (kp_loop GR hp hput hmp 0 _ _ h).bind fun _ ⟨mj, h⟩ => ?_
  have emj : mj = mp := by
    have e := h.puts
    rw [List.take_of_length_le (Nat.le_of_eq (kPs_length k s))] at e
    rw [show putsW (kPs k s) (kM13 k s) = .ok mp from hmp] at e
    exact (Except.ok.inj e).symm
  subst emj
  obtain ⟨S0, S1, hw, hf⟩ := wH_all k.outN (by omega)
  exact (kb_step GR hp hbump h hw hf).bind fun _ h => ke_step GR hp h

end

end X86.Pilot.ExecScalarsK

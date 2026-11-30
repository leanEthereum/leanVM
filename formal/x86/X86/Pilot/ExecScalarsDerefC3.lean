module

public import X86.Pilot.ExecScalarsDerefC2
public import X86.Pilot.ExecScalarsDerefMOk

/-!
# `cpu::execute::execute_scalars`: the `Cell` mode's `put` and the mode

`c3`: `wC3`, `put(a3, a2's word)` (the word from the cell at frame offset 64); `c6`: `wC6`, `put(a2, a3's word)`
(to `MQ`). `derefCellOk`: `DerefCellOk` from `c1` to `c6` and `mq`, the link given (`DerefLinkOk`).
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsCellCall
open X86.Pilot.ExecScalarsXorStep1
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost] {S : Sem} (GR : GRep S)

omit [AllocModel] [XHost] in
/-- The cell's word at frame offset 64. -/
theorem cell_w {d : DataMem} {F : BitVec 64} {mw : MemW} {c : Nat} (h : cellOf d (at' F 64) = mw.cell c) :
    (word d (at' F 64), word d (at' F 72)) = mw.get c := by
  have hw := congrArg CellW.w h
  simp only [cellOf, at_at] at hw
  exact hw

theorem c3 {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} {s : StW S.G} {st : MachineState}
    {a1 a2 a3 : Nat} {mw mq : MemW} {g : S.G} (hX : MC2 GR k m s a1 a2 a3 mw g st)
    (hpt : mw.putS a3 (mw.get a2) = .ok mq) : Eventually stepX (MQ GR k m s a1 a2 a3 mq g) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 849)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hc : a3 < 268435456 := kk.kp.c28
  walk_open hp wC3 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wC3_f0 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have hsi : (st1.data.regs.get64 .rsi).toNat = a3 := by
    rw [reg_of hm1 g5]
    show (E.load 0 16 8).toNat = _
    rw [ld 8 (by decide), kk.w8, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show a3 < 2 ^ 64 by omega)
  have hv : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) = mw.get a2 := by
    rw [reg_of hm1 g6, reg_of hm1 g7]
    show (E.load 0 72 8, E.load 0 80 8) = _
    rw [ld 64 (by decide), ld 72 (by decide)]
    exact cell_w hX.cl
  refine put_call hput kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans hX.rbp) hsi (by omega) hv hpt (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp)) fun st2 hpc2 kk2 hrax2 hcs => .done _ ⟨hpc2, kk2, hrax2, ?_⟩
  rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]
  exact hX.rbp

theorem c6 {k : Nat} (hp : Placed code k) (hput : PutSpec) {m : MachineData} {s : StW S.G} {st : MachineState}
    {a1 a2 a3 : Nat} {mw mq : MemW} {g : S.G} (hX : MC6 GR k m s a1 a2 a3 mw g st)
    (hpt : mw.putS a2 (mw.get a3) = .ok mq) : Eventually stepX (MQ GR k m s a1 a2 a3 mq g) st := by
  have kk := hX.kk
  have bd := kk.bd
  have hs := bd.stk
  have hF8 := f8_map hs bd
  let E := Env.ofMachine st.data [(F8 m, 1752)] (fun _ => 0) (Host.addrOf (k + 849)).toBitVec
  have hwf : E.WF := by env_with [hF8] []
  have hrsp8 : st.data.regs.get64 .rsp = F8 m + BitVec.ofNat 64 8 := bd.rsp.trans (f8_add hs).symm
  have hm : Match E ExecScalarsXor.SF st.data := by
    match_with using [ExecScalarsXor.SF] [hrsp8] []
  have ld : ∀ o, o + 8 ≤ 1744 → E.load 0 (8 + o) 8 = word st.data.dmem (at' (Fr m) o) := fun o ho => by
    rw [load_eq (r := 0) rfl hF8.1 (by omega_only [ho]), f8_at hs o]
  have hb : a2 < 268435456 := kk.kp.b28
  have h12 : st.data.regs.get64 .r12 = BitVec.ofNat 64 a2 := kk.r12
  walk_open hp wC6 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split wC6_f0 with g1 g2 g3 g4 g5 g6 g7 g8
  have hf1 := frR hm1 hwf g3 (r := 0) rfl (by decide)
  have hkp : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => reg_of hm1 (beq_iff_eq.mp (List.all_eq_true.mp g8 q hq))
  have hsi : (st1.data.regs.get64 .rsi).toNat = a2 := by
    rw [reg_of hm1 g5]
    show (UnOp.apply .trunc .W32 (st.data.regs.get64 .r12)).toNat = _
    rw [h12, trunc_ofNat (by omega), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (show a2 < 2 ^ 64 by omega)
  have hv : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) = mw.get a3 := by
    rw [reg_of hm1 g6, reg_of hm1 g7]
    show (E.load 0 72 8, E.load 0 80 8) = _
    rw [ld 64 (by decide), ld 72 (by decide)]
    exact cell_w hX.cl
  refine put_call hput kk hf1 (hm1.kept hwf) hm1.df ((reg_of hm1 g1).trans (ptr0 rfl)) hpc1
    ((reg_of hm1 g4).trans hX.rbp) hsi (by omega) hv hpt (fun q hq => hkp q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp)) fun st2 hpc2 kk2 hrax2 hcs => .done _ ⟨hpc2, kk2, hrax2, ?_⟩
  rw [reg, hcs .rbp rfl, hkp .rbp (by simp)]
  exact hX.rbp

/-- **The `Cell` mode**, the link given. -/
theorem derefCellOk {k : Nat} (hp : Placed code k) (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    (hput : PutSpec) (hlink : DerefLinkOk GR k) : DerefCellOk GR k := by
  intro m s st a1 a2 a3 mw g mq gq hC hd
  simp only [derefMode, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide, ↓reduceIte] at hd
  refine (c1 GR hp hcell hC).bind fun _ h1 => c2 GR hp hcell h1 (fun hw _ h2 => ?_) (fun hw _ h4 => ?_)
  · simp only [hw, ↓reduceIte] at hd
    obtain ⟨mq', hpt, he⟩ := map_ok hd
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact (c3 GR hp hput h2 hpt).bind fun _ hQ => mq GR hp hQ
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at hd
    refine (c4 GR hp hcell h4).bind fun _ h5 => c5 GR hp hcell h5 (fun hb _ h6 => ?_) (fun hb _ hL => ?_)
    · simp only [hb, ↓reduceIte] at hd
      obtain ⟨mq', hpt, he⟩ := map_ok hd
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact (c6 GR hp hput h6 hpt).bind fun _ hQ => mq GR hp hQ
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hd
      obtain ⟨mq', hpt, he⟩ := map_ok hd
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      unfold MemW.linkS at hpt
      split at hpt
      · rename_i hok
        simp only [Except.ok.injEq] at hpt
        subst hpt
        exact hlink _ _ _ _ _ _ _ _ hL hok.1 hok.2
      · exact absurd hpt (by simp)

end

end X86.Pilot.ExecScalarsDerefM

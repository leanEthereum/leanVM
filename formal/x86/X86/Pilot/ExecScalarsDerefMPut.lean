module

public import X86.Pilot.ExecScalarsDerefMN
public import X86.Pilot.ExecScalarsPutLink

/-!
# `cpu::execute::execute_scalars`: the `DEREF` mode's `put`, and the `Pc` and `Fp` powers

`put_call`: from a call leaf whose walk wrote the return slot only, `Mem::put(c, v)` by `PutSpec` when the model's
`putS` succeeds, `MK` after it with the model's `Mem`. `pow_reg`: the power `g^n` as a region (`PowLaw`, `NoteLaw`:
inside the powers' block, apart from the frame).
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsPutLink
open X86.Pilot.ExecScalarsXorStep1
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **A `put` call from the mode**: `Mem::put(c, v)` from a call leaf whose walk wrote the return slot only, the
model's `putS` succeeding; `MK` after it with the model's `Mem`, RAX zero. -/
theorem put_call {S : Sem} {GR : GRep S} (hput : PutSpec) {m : MachineData} {s : StW S.G}
    {st st1 : MachineState} {a1 a2 a3 c : Nat} {mw mq : MemW} {g : S.G} {k i0 : Nat} {E : Env} {v : W2}
    (kk : MK GR m s a1 a2 a3 mw g st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))],
      (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hrsp1 : rspOf st1.data = F8 m)
    (hpc1 : Stop.Ok E k st1 (.call putL i0)) (hrdi : st1.data.regs.get64 .rdi = at' (Fr m) 272)
    (hsi : (st1.data.regs.get64 .rsi).toNat = c) (hc : c < 2 ^ 32)
    (hv : (st1.data.regs.get64 .rdx, st1.data.regs.get64 .rcx) = v) (hpt : mw.putS c v = .ok mq)
    (hkp : ∀ q ∈ [Reg64.r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q)
    {Q : MachineState → Prop}
    (hcont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → MK GR m s a1 a2 a3 mq g st2 →
      reg st2.data .rax = 0 → (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) →
      Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  have bd := kk.bd
  have hs := bd.stk
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd kk.dec hscr hk1 hdf1 rfl
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  have hmem : memOf st1.data.dmem (at' (Fr m) 272) = mw := dF.1
  have hpo := putS_ok hpt
  have hPre : PutPre st1.data := by
    refine ⟨by rw [reg, hrdi]; exact hMC, by rw [reg, hsi]; exact hc, ?_⟩
    rw [reg, reg, reg, reg, hrdi, hsi, hv, hmem, hpo.1]
    simp
  refine call_leaf hpc1 hput hPre fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hrax2, he⟩ := hq.1 mq (by rw [reg, reg, reg, reg, hrdi, hsi, hv, hmem]; exact hpo.2)
  rw [reg, hrdi, win_eq hs hrsp1] at he
  obtain ⟨hcs, hdf2⟩ := hq.2
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun _ h => .inr h) hdf2 hrsp2
  refine hcont st2 hpc2 (kk.mv b2 d2 (fun o ho => ?_) (agree_trans (walk_agree hs hf1 (by decide) (by decide))
    (fr_call bF he (by decide) (by decide) fun i hi => winM_fr hs (by decide) hi)) fun q hq => ?_) hrax2 hcs
  · simp only [mkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      exact agree_trans (walk_agree hs hf1 (by decide) (by decide))
        (fr_call bF he (by decide) (by decide) fun i hi => winM_fr hs (by decide) hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hcs _ rfl, hkp _ (by simp)]

omit [XHost] in
/-- **The power `g^n` as a region**: `pow + 8 i` for `i + w ≤ 8 * len`, inside the powers' block, data memory, apart
from the frame. -/
theorem pow_reg {S : Sem} {GR : GRep S} (hpl : PowLaw GR) {m : MachineData} {st : MachineState}
    (bd : Body GR m st) {i w : Nat} (hiw : 8 * i + w ≤ 8 * lenG st.data.dmem (at' (Fr m) 640)) (hw : 0 < w) :
    Mapped st.data.dmem (ptrG st.data.dmem (at' (Fr m) 640) + BitVec.ofNat 64 (8 * i)) w ∧
      NoWrap (ptrG st.data.dmem (at' (Fr m) 640) + BitVec.ofNat 64 (8 * i)) w ∧
      Apart (F8 m) 1752 (ptrG st.data.dmem (at' (Fr m) 640) + BitVec.ofNat 64 (8 * i)) w := by
  have hs := bd.stk
  have hrep := bd.rep
  obtain ⟨⟨b, hb, hb1, hb2⟩, -⟩ := hpl _ _ hrep.g
  have hbm : b ∈ ExecScalarsDec.blocks GR st.data.dmem (Fr m) (ctx m).nops := by
    unfold ExecScalarsDec.blocks othBlocks
    simp [hb]
  have hb0 : b.2 ≠ 0 := by omega
  obtain ⟨bM, bN⟩ := hrep.own b hbm hb0
  have bW := hrep.win b hbm hb0
  rw [hb1] at bM bN bW
  generalize ptrG st.data.dmem (at' (Fr m) 640) = P at bM bN bW ⊢
  unfold NoWrap at bN
  have hB : (P + BitVec.ofNat 64 (8 * i)).toNat = P.toNat + 8 * i := X86.Sym.toNat_add_ofNat _ _ (by omega)
  have e3 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  refine ⟨bM.shift (by omega), by unfold NoWrap; rw [hB]; omega, ?_⟩
  exact apart_sub (apart_symm bW) (by omega_only [e3, e2, hsp, hc]) (by unfold nWn; omega_only [e3, e2, hsp, hc])
    (by rw [hB]; omega) (by rw [hB]; omega)

end

end X86.Pilot.ExecScalarsDerefM

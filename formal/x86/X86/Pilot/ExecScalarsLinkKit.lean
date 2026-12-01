module

public import X86.Pilot.ExecScalarsLinkCuts
public import X86.Pilot.ExecScalarsLinkCells
public import X86.Pilot.ExecScalarsDerefMDefs
public import X86.Pilot.ExecScalarsJumpCuts
public import X86.Pilot.ExecScalarsXorWalks
public import X86.Code.F.Execute_execute_scalars_3f9f3033
public import X86.Spec.Kit
public import X86.Pilot.ExecScalarsXorStep1
public import X86.Sym
public import X86.Pilot.ExecScalarsXorStep4
public import X86.Pilot.ExecScalarsFetchEnv
public import X86.Pilot.ExecScalarsGKeep2
public import X86.Pilot.ExecScalarsPutLink
public import X86.Pilot.ExecScalarsCellCall
public import X86.Pilot.ExecScalarsBackCuts

/-!
# `cpu::execute::execute_scalars`: the link's step kit

`memHd`: the `Mem`'s entry facts at a cut (`MemCallAt` under RSP `F8`). `lk_call`: a walk that writes its return
slot, then a `Mem` callee whose effect is a `MemEff` with its window, `LK` after it. `lk_wr`: `LK` through a change
of the `Mem` in place (`WrIn`). `blk_out8`: a byte of a `Mem` block is outside the frame and the registry.
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsDerefDefs
open X86.Pilot.ExecScalarsMemKeep

@[expose] public section

variable [AllocModel] [XHostV] {S : Sem} {GR : GRep S}

/-- The cut's machine under RSP `F8`, as at a call. -/
def at8 (m : MachineData) (d : MachineData) : MachineData := { d with regs := d.regs.set64 .rsp (F8 m) }

omit [XHostV] in
/-- **The `Mem`'s entry facts at a cut.** -/
theorem memHd {m : MachineData} {st : MachineState} (bd : Body GR m st) :
    MemCallAt (at8 m st.data) (at' (Fr m) 272) :=
  memCallAt_of bd.stk bd rfl rfl (by
    show (st.data.regs.set64 .rsp (F8 m)).get64 .rsp = F8 m
    exact get64_set64_self _ _ _)

omit [XHostV] in
/-- A byte of a `Mem` block is outside the frame, the callees' window and the registry. -/
theorem blk_out8 {m : MachineData} {st : MachineState} (bd : Body GR m st) {b : BitVec 64 × Nat}
    (hb : b ∈ memBlocks st.data.dmem (at' (Fr m) 272)) {q : BitVec 64} (hq : InRange b.1 b.2 q) :
    ¬InRange (Wn m) nWn q ∧ ¬InRange base size q := by
  have hr := bd.rep
  have hbB : b ∈ blocks GR st.data.dmem (Fr m) (ctx m).nops := List.mem_append_left _ hb
  have h0 : b.2 ≠ 0 := ExecScalarsRead.ne0 hq
  have hnw := (hr.own b hbB h0).2
  exact ⟨ExecScalarsRead.nin (hr.win b hbB h0) hnw (win_facts bd.stk).1 hq,
    ExecScalarsRead.nin (hr.gh b hbB h0) hnw base_nw hq⟩

/-- **A walk to a `Mem` callee's call, then the callee**: `LK` after it, its `Mem` the effect's. -/
theorem lk_call {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw : MemW} {g : S.G} {st st1 : MachineState}
    {E : Env} {k i0 : Nat} {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (kk : LK GR m s a1 a2 a3 mw g st) (hspec : Spec (Labels.label l) P Q)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))],
      (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hrsp1 : rspOf st1.data = F8 m)
    (hpc1 : Stop.Ok E k st1 (.call l i0)) (hr14 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hP : MemCallAt st1.data (at' (Fr m) 272) → memOf st1.data.dmem (at' (Fr m) 272) = mw → P st1.data)
    {R : MemW → MachineData → Prop}
    (hQ : ∀ m', memOf st1.data.dmem (at' (Fr m) 272) = mw → Q st1.data m' →
      ∃ mw', MemEff st1.data.dmem m'.dmem (at' (Fr m) 272) (Win st1.data) mw' ∧
      Regs st1.data m' ∧ R mw' m')
    {Q' : MachineState → Prop}
    (hcont : ∀ st2 mw', st2.pc = Host.addrOf (k + i0) → LK GR m s a1 a2 a3 mw' g st2 → R mw' st2.data →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) → Eventually stepX Q' st2) :
    Eventually stepX Q' st1 := by
  have bd := kk.bd
  have hs := bd.stk
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨bF, dF⟩ := keep_scr (st' := frSt st st1.data) bd kk.dec hscr hk1 hdf1 rfl
  have hMC := memCallAt_of hs bF (d1 := st1.data) rfl rfl hrsp1
  refine call_leaf hpc1 hspec (hP hMC dF.1) fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨mw', he, ⟨hcs, hdf2⟩, hR⟩ := hQ _ dF.1 hq
  rw [win_eq hs hrsp1] at he
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := ret_body bF dF he (fun q h => .inr h) hdf2 hrsp2
  have both : ∀ o n, o + n ≤ 1744 → (o + n ≤ 272 ∨ 416 ≤ o) → offL [(0, 0, 8)] o n = true →
      Agree st.data.dmem st2.data.dmem (at' (Fr m) o) n :=
    fun o n h0 h1 h2 => agree_trans (walk_agree hs hf1 h0 h2) (fr_call bF he h0 h1 fun i hi h => winM_fr hs h0 hi h)
  refine hcont st2 mw' hpc2 (kk.mv b2 d2 (fun o ho => ?_) (both 60 4 (by decide) (.inl (by decide)) (by decide))
    (both 80 16 (by decide) (.inl (by decide)) (by decide)) ?_) hR hcs
  · simp only [lkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl
    · exact both 8 8 (by decide) (.inl (by decide)) (by decide)
    · exact both 16 8 (by decide) (.inl (by decide)) (by decide)
    · exact both 48 8 (by decide) (.inl (by decide)) (by decide)
    · exact both 416 8 (by decide) (.inr (by decide)) (by decide)
    · exact both 424 8 (by decide) (.inr (by decide)) (by decide)
    · exact both 504 8 (by decide) (.inr (by decide)) (by decide)
  · rw [reg, reg, hcs .r14 rfl, hr14]

/-- **`LK` through a change of the `Mem` in place.** -/
theorem lk_wr {m : MachineData} {s : StW S.G} {a1 a2 a3 : Nat} {mw mw' : MemW} {g : S.G} {st st1 : MachineState}
    (kk : LK GR m s a1 a2 a3 mw g st) (hw : WrIn st.data.dmem st1.data.dmem (at' (Fr m) 272) fun _ => False)
    (hd : memOf st1.data.dmem (at' (Fr m) 272) = mw') (hdf : st1.data.df = st.data.df)
    (hrsp : rspOf st1.data = rspOf st.data)
    (hag : ∀ o ∈ lkW, Agree st.data.dmem st1.data.dmem (at' (Fr m) o) 8)
    (h60 : Agree st.data.dmem st1.data.dmem (at' (Fr m) 60) 4)
    (h80 : Agree st.data.dmem st1.data.dmem (at' (Fr m) 80) 16)
    (hr14 : reg st1.data .r14 = reg st.data .r14) : LK GR m s a1 a2 a3 mw' g st1 := by
  obtain ⟨b, d⟩ := keep_mem kk.bd (memEff_mono (hw.eff hd) fun _ h => h.elim) kk.dec hdf hrsp
  exact kk.mv b d hag h60 h80 hr14

end

end X86.Pilot.ExecScalarsLink

module

public import X86.Pilot.ExecScalarsDerefMPut
public import X86.Pilot.ExecScalarsCellCall
public import X86.Pilot.ExecScalarsBackStep1

/-!
# `cpu::execute::execute_scalars`: the `Cell` mode's `Mem::cell` calls

`cell_mk`: `Mem::cell(c)` from a call leaf whose walk wrote the return slot only, `MK` after it with the cell at
frame offset 64. The cuts: `MC1` (791, `a2`'s cell), `MC2` (798, `a2` written, its cell again), `MC4` (829, `a2` not
written), `MC5` (836, `a3`'s cell), `MC6` (843, `a3` written, its cell again), `ML` (927, neither written: the
link). `DerefLinkOk`: the link, from `ML` to `DQ`. Steps: `c1` (`MC` to `MC1`), `c2` (`MC1` to `MC2` or `MC4`), `c4`
(`MC4` to `MC5`), `c5` (`MC5` to `MC6` or `ML`).
-/

namespace X86.Pilot.ExecScalarsDerefM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec
open X86.Pilot.ExecScalarsMemAt X86.Pilot.ExecScalarsXorDefs X86.Pilot.ExecScalarsXor X86.Pilot.ExecScalarsHeadStep
open X86.Pilot.ExecScalarsFetch X86.Pilot.ExecScalarsDerefDefs X86.Pilot.ExecScalarsCellCall X86.Pilot.ExecScalarsBack
open X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel] [XHost]

/-- **A `Mem::cell` call from the mode**: `MK` after it, the cell `c` at frame offset 64. -/
theorem cell_mk {S : Sem} {GR : GRep S} (hcell : Spec (Labels.label cellL) MemCell.Pre MemCell.Post)
    {m : MachineData} {s : StW S.G} {st st1 : MachineState} {a1 a2 a3 c : Nat} {mw : MemW} {g : S.G} {k i0 : Nat}
    {E : Env} (kk : MK GR m s a1 a2 a3 mw g st)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q => ∃ p ∈ [((0 : Nat), (0 : Nat), (8 : Nat))],
      (F8 m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (F8 m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hrsp1 : rspOf st1.data = F8 m)
    (hpc1 : Stop.Ok E k st1 (.call cellL i0)) (hdi : st1.data.regs.get64 .rdi = at' (Fr m) 64)
    (hsi : st1.data.regs.get64 .rsi = word st.data.dmem (at' (Fr m) 280))
    (hdx : st1.data.regs.get64 .rdx = word st.data.dmem (at' (Fr m) 288)) (hc : c < 2 ^ 32)
    (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 c)
    (hkp : ∀ q ∈ [Reg64.r12, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q)
    {Q : MachineState → Prop}
    (hcont : ∀ st2 : MachineState, st2.pc = Host.addrOf (k + i0) → MK GR m s a1 a2 a3 mw g st2 →
      cellOf st2.data.dmem (at' (Fr m) 64) = mw.cell c →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) → Eventually stepX Q st2) :
    Eventually stepX Q st1 := by
  have bd := kk.bd
  have hs := bd.stk
  have hscr : SameOutside st.data.dmem st1.data.dmem (Scr m) := hf1.mono fun q hq => scr_of8 hs (by decide) hq
  obtain ⟨hP, hQ⟩ := cell_call bd kk.jt hscr hk1 hrsp1 hdi hsi hdx hc hcx
  refine call_leaf hpc1 hcell hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hcl, hscr2, hk2⟩ := hQ st2.data hq
  obtain ⟨-, hf2, hcs, -, hdf2⟩ := hq
  rw [hdi] at hf2
  have hrsp2 : rspOf st2.data = Fr m := hsp2.trans (by rw [hrsp1]; exact f8_add hs)
  obtain ⟨b2, d2⟩ := keep_scr bd kk.dec hscr2 hk2 (hdf2.trans hdf1) (hrsp2.trans bd.rsp.symm)
  refine hcont st2 hpc2 (kk.mv b2 d2 (fun o ho => ?_) (fun i hi => (hf2 _ (out64 hs (by decide) (by decide) hi)).trans
    (walk_agree hs hf1 (by decide) (by decide) i hi)) fun q hq => ?_) (by rw [hcl, kk.dec.1]) hcs
  · simp only [mkW, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl <;>
      exact fun i hi => (hf2 _ (out64 hs (by decide) (by decide) hi)).trans
        (walk_agree hs hf1 (by decide) (by decide) i hi)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> rw [reg, reg, hcs _ rfl, hkp _ (by simp)]

variable {S : Sem} (GR : GRep S)

/-- **`a2`'s cell** (791). -/
structure MC1 (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 791)
  kk : MK GR m s a1 a2 a3 mw g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  cl : cellOf st.data.dmem (at' (Fr m) 64) = mw.cell a2

/-- **`a2` written, its cell again** (798). -/
structure MC2 (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 798)
  kk : MK GR m s a1 a2 a3 mw g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  cl : cellOf st.data.dmem (at' (Fr m) 64) = mw.cell a2
  wa : mw.written a2 = true

/-- **`a2` not written** (829). -/
structure MC4 (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 829)
  kk : MK GR m s a1 a2 a3 mw g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  wa : mw.written a2 = false

/-- **`a3`'s cell** (836), `a3` in RBX. -/
structure MC5 (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 836)
  kk : MK GR m s a1 a2 a3 mw g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  rbx : reg st.data .rbx = BitVec.ofNat 64 a3
  cl : cellOf st.data.dmem (at' (Fr m) 64) = mw.cell a3
  wa : mw.written a2 = false

/-- **`a3` written, its cell again** (843). -/
structure MC6 (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 843)
  kk : MK GR m s a1 a2 a3 mw g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  cl : cellOf st.data.dmem (at' (Fr m) 64) = mw.cell a3
  wa : mw.written a2 = false
  wb : mw.written a3 = true

/-- **The link** (927): neither cell written, `a3` in RBX. -/
structure ML (k : Nat) (m : MachineData) (s : StW S.G) (a1 a2 a3 : Nat) (mw : MemW) (g : S.G) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 927)
  kk : MK GR m s a1 a2 a3 mw g st
  rbp : reg st.data .rbp = at' (Fr m) 272
  rbx : reg st.data .rbx = BitVec.ofNat 64 a3
  wa : mw.written a2 = false
  wb : mw.written a3 = false

/-- **The link** (927 to 999): `Mem::link(a2, a3)`, inlined, where it runs as the binary does (`linkS`). -/
def DerefLinkOk (k : Nat) : Prop :=
  ∀ m s st a1 a2 a3 mw g, ML GR k m s a1 a2 a3 mw g st → mw.link1Ok a2 → (mw.link1 a2 a3).link1Ok a3 →
    Eventually stepX (DQ GR k m s a1 a2 a3 (mw.link a2 a3) g) st

variable {GR}

/-- The cell's state test at frame offset 84. -/
theorem st_test {m : MachineData} {st : MachineState} (hs : Stk (1736 + cStk) m) (hF : Mapped st.data.dmem (F8 m) 1752)
    {vars : Nat → BitVec 64} {ret : BitVec 64} {mw : MemW} {c : Nat}
    (hcl : cellOf st.data.dmem (at' (Fr m) 64) = mw.cell c) :
    SBool.eval (Env.ofMachine st.data [(F8 m, 1752)] vars ret) (.cmp .eq .W8 (.load 0 92 1) (.lit 2)) =
      mw.written c := by
  obtain ⟨l92, lt⟩ := ld92 hs hF (vars := vars) (ret := ret) hcl
  show CmpOp.apply .eq .W8 (Env.load _ 0 92 1) (BitVec.ofNat 64 2) = _
  rw [l92, eq8 (by simp only [BitVec.toNat_ofNat]; omega) (by decide)]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (mw.cell c).st < 2 ^ 64 by omega), MemW.written]
  rfl

end

end X86.Pilot.ExecScalarsDerefM

module

public import X86.Pilot.PoolInlineMid
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# `dispatch`'s inline path: the entry condition and the composition kit

`InlineEntry D F m`: a thread count of at most 1 or at most one task, `IN_TASK` clear, `NUM_THREADS` data memory, both
apart from `dispatch`'s window, `IN_TASK` apart from the family's footprint. With it `dispatch` runs `call(data, 0, n)`
on its own stack (`PoolInlineSpec`). `callSeg`: the call, under the task's contract; `from27`: after it, to the return;
`geoW`: the window's arithmetic.
-/

namespace X86.Pilot.PoolInline

open X86 X86.Sym X86.Cfg X86.End X86.Pilot.DispatchKit X86.Pilot.PoolInlineWalks X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- **The inline path's entry**: a thread count of at most 1 or at most one task, `IN_TASK` clear, `NUM_THREADS` data
memory, not wrapping, apart from `dispatch`'s window and from `IN_TASK`; `IN_TASK` apart from the window and the
family's inputs and outputs. -/
structure InlineEntry [Labels] (D : Nat) (F : Family) (m : MachineData) : Prop where
  inline : numThreads m ≤ 1 ∨ nOf m ≤ 1
  inTask : m.dmem.get? (inTaskAddr m) = some 0
  num : Mapped m.dmem numThreadsAddr 8
  numNw : NoWrap numThreadsAddr 8
  numWin : Apart numThreadsAddr 8 (stackWin (D + F.S) m) (D + F.S + 8)
  numInTask : ¬ InRange numThreadsAddr 8 (inTaskAddr m)
  inTaskWin : ¬ InRange (stackWin (D + F.S) m) (D + F.S + 8) (inTaskAddr m)
  inTaskRo : ¬ F.ro m (inTaskAddr m)
  inTaskOut : ¬ F.out m 0 (nOf m) (inTaskAddr m)

/-- The window's arithmetic: `D + S` bytes below the entry RSP and the return address. -/
structure GeoW (D S : Nat) (m : MachineData) : Prop where
  win : (stackWin (D + S) m).toNat = (rspOf m).toNat - (D + S)
  b : (B m).toNat = (rspOf m).toNat - 144
  bs : (B m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - 144 - S
  le : D + S ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64

theorem geoW {D S : Nat} {m : MachineData} (hD : 144 ≤ D) (hs : StackOk m (D + S)) : GeoW D S m := by
  obtain ⟨h1, h2, -⟩ := hs
  have hB : (B m).toNat = (rspOf m).toNat - 144 := toNat_below (by omega)
  exact ⟨toNat_below h1, hB, by rw [toNat_below (by omega), hB], h1, h2⟩

/-- A byte between `a` and `a + n` as numbers. -/
theorem inR {a p : BitVec 64} {n : Nat} (hn : a.toNat + n ≤ 2 ^ 64) : InRange a n p ↔ a.toNat ≤ p.toNat ∧
    p.toNat < a.toNat + n := inRange_iff hn

section
variable [XHostV]

/-- **The call**: `callq *%rbx` into the task's contract, then `cont` at directive 27. -/
theorem callSeg [TrapHost] {k : Nat} (hp : Placed code k) {m : MachineData} (hg : Geo m) {d14 : DataMem}
    {st : MachineState}
    (h26 : At26 k m d14 st) {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (hspec : Spec (callOf m) P Q) (hP : P (pushed k st.data)) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + 27) → rspOf st'.data = rspOf (pushed k st.data) + 8#64 →
      Q (pushed k st.data) st'.data → Eventually stepX R st') :
    Eventually stepX R st := by
  obtain ⟨d, pc⟩ := st
  have hpc := h26.pc
  dsimp only at hpc hP cont
  subst hpc
  have hrsp : rspOf d - 8#64 = B m := by
    rw [h26.rsp, BitVec.add_sub_cancel]
  have hmap : Mapped d.dmem (rspOf d - 8#64) 8 := by
    rw [hrsp]
    exact fun i hi => Mapped.kept hg.map h26.cf.kept i (by omega)
  refine Eventually.bind (callRbx_ok hp hmap) fun st hst => ?_
  subst hst
  rw [show Int64.ofBitVec (reg d .rbx) = callOf m by rw [h26.rbx]; rfl]
  exact Eventually.bind (hspec _ hP) fun st' ⟨h1, h2, h3⟩ => cont st' (h1.trans (pushed_ret _)) h2 h3

/-- What `dispatch` leaves at its return, from `d` the memory after the task. -/
def Final (m : MachineData) (d : DataMem) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    (∀ r, calleeSaved r = true → st.data.regs.get64 r = m.regs.get64 r) ∧ st.data.df = m.df ∧
    st.data.dmem = clr d (inTaskAddr m)

/-- **From directive 27 to the return**: the jump, the `movb $0` and the exit. -/
theorem from27 [TrapHost] {k : Nat} (hp : Placed code k) (hx : ExtFs) {m : MachineData} (hg : Geo m)
    (hinB : ¬ InRange (B m) 152 (inTaskAddr m)) (hin : (m.dmem.get? (inTaskAddr m)).isSome) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 27)) (hrsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hcf : CallFrame m (B m) (ws m) st.data) (hfs : st.data.regs.fsBase = m.regs.fsBase) :
    Eventually stepX (Final m st.data.dmem) st := by
  obtain ⟨d, pc⟩ := st
  dsimp only at hpc hrsp hcf hfs ⊢
  subst hpc
  have hBn := hg.nw
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine d [(B m, 152)]
  have hwf : E.WF := by env_with [⟨Mapped.kept hg.map hcf.kept, hBn⟩] [hBn']
  have hm : Match E S8 d := by match_with using [S8] [hrsp] []
  ok_split w27_ok with h7k h7sp h7mem
  refine walk_then_fs hx hp w27 hwf (by walk_ret) rfl hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ hfs1 => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  dsimp only at hfs1 hm1
  have hd1 : d1.dmem = d.dmem := Match.dmem_eq hm1 hwf h7mem
  refine Eventually.mono (fin hp hx hg hinB hin (st := ⟨d1, _⟩) rfl ((reg_of hm1 h7sp).trans
    (eval_ptr (env := E) rfl 8)) ⟨by rw [hd1]; exact hcf.words, hm1.df.trans hcf.df, by rw [hd1]; exact hcf.kept⟩
    (hfs1.trans hfs)) fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, by rw [h5, hd1]⟩

end

end

end X86.Pilot.PoolInline

module

public import X86.Pilot.PoolInlineWalks
public import X86.Pilot.DispatchKit
public import X86.Sym.FsOps
public import X86.Sym.FsBase
public import X86.Cfg.Tac2
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# `dispatch`'s inline path: the entry and the exit

The frame: the six pushes and `subq $88, %rsp` leave RSP at `B + 8`, `B` 144 bytes below the entry RSP (the task's
return slot); the words `ws` (the pushed callee-saved registers, the return address) at offsets from `B`.

* `start`: from the entry, `IN_TASK` clear, to directive 14 (`At14`): the frame, `IN_TASK` set, the arguments `data`,
  `call`, `n` in R13, RBX, R14, memory changed only in the frame and at `IN_TASK`.
* `fin`: from directive 197 with the frame (`At197`), the `movb $0, %fs:IN_TASK`, the pops and the return: the
  callee-saved registers and DF restored, memory changed only at `IN_TASK`, which is 0 again.

Walks keep the FS base by `walk_then_fs` (`X86.Sym.eventually_fs`), so `IN_TASK`'s address stays the entry's.
-/

namespace X86.Pilot.PoolInline

open X86 X86.Sym X86.Cfg X86.End X86.Pilot.DispatchKit X86.Pilot.PoolInlineWalks X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- `IN_TASK`'s label, as the code names it. -/
theorem inTask_label :
    inTaskLabel = "_RNvNCNKNvCs6Asrera4wPK_15stable_parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL" := rfl

theorem nt_label : numThreadsLabel = ntL := rfl

/-- The frame's base: the task's return slot, 144 bytes below the entry RSP. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 144

/-- The words `dispatch` keeps of its caller: the six pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(96, reg m .rbx), (104, reg m .r12), (112, reg m .r13), (120, reg m .r14), (128, reg m .r15), (136, reg m .rbp),
    (144, word m.dmem (rspOf m))]

theorem ws_in {m : MachineData} : ∀ p ∈ ws m, p.1 + 8 ≤ 152 := by
  intro p hp
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl

/-- The stack an entry with a frame of 144 bytes needs: the 152 bytes from `B` mapped, not wrapping. -/
structure Geo (m : MachineData) : Prop where
  lo : 144 ≤ (rspOf m).toNat
  top : (rspOf m).toNat + 8 ≤ 2 ^ 64
  map : Mapped m.dmem (B m) 152
  df : m.df = false

theorem Geo.bN {m : MachineData} (g : Geo m) : (B m).toNat = (rspOf m).toNat - 144 := toNat_below g.lo

theorem Geo.nw {m : MachineData} (g : Geo m) : NoWrap (B m) 152 := by
  unfold NoWrap
  have := g.bN
  have := g.top
  omega

theorem Geo.rsp {m : MachineData} (_ : Geo m) : rspOf m = B m + BitVec.ofNat 64 144 := (below_add _ _).symm

/-- A stack of `D + S` bytes with `144 ≤ D` holds the frame. -/
theorem geo_of {D S : Nat} {m : MachineData} (hD : 144 ≤ D) (hs : StackOk m (D + S)) (hdf : m.df = false) :
    Geo m := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hb := toNat_below (x := rspOf m) (c := D + S) h1
  have hB := toNat_below (x := rspOf m) (c := 144) (by omega)
  refine ⟨by omega, h2, mapped_sub h3 (by unfold NoWrap; omega) ?_ ?_, hdf⟩
  · rw [hb, show B m = rspOf m - BitVec.ofNat 64 144 from rfl, hB]
    omega
  · rw [hb, show B m = rspOf m - BitVec.ofNat 64 144 from rfl, hB]
    omega

/-- An address outside the frame's 152 bytes is none of a word's bytes. -/
theorem ne_of_notIn {b a : BitVec 64} (hnw : NoWrap b 152) (h : ¬ InRange b 152 a) {o i : Nat} (ho : o + 8 ≤ 152)
    (hi : i < 8) : b + BitVec.ofNat 64 o + BitVec.ofNat 64 i ≠ a := by
  intro he
  apply h
  unfold NoWrap at hnw
  rw [inRange_iff hnw, ← he, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- A mapped range stays mapped. -/
theorem Mapped.kept {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Mapped d a n) (hk : Kept d d') : Mapped d' a n :=
  fun i hi => hk _ (h i hi)

section
variable [XHostV]

/-- **A walk run from a machine state, the FS base kept**: `walk_then`, each leaf with the FS base of the start. -/
theorem walk_then_fs [TrapHost] (hx : ExtFs) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
    {env : Env} (hp : Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : runU code jt cuts i S = some lv)
    (hwf : env.WF) (hret : AllOf (fun lf => lf.stop.RetOk env k) lv) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf => ∀ st', lf.Holds env k st' → st'.data.regs.fsBase = st.data.regs.fsBase →
      Eventually stepX R st') lv) :
    Eventually stepX R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bind (eventually_fs hx (run_reachesU hp hw hwf (fun _ h => mem_of_allOf hret h) hm))
    fun st ⟨⟨lf, hlf, h⟩, hf⟩ => mem_of_allOf cont hlf st h hf

/-- A directive of `dispatch`, as an infix of the program. -/
theorem at_ {k : Nat} (hp : Placed code k) {d : Directive} {j : Nat} (h : code.drop j = d :: code.drop (j + 1)) :
    (d :: code.drop (j + 1)).IsInfixAt Host.prog (k + j) :=
  List.IsInfixAt.trans (show (d :: code.drop (j + 1)).IsInfixAt code j from ⟨[], by rw [List.append_nil, ← h]⟩)
    hp.1 (List.cons_ne_nil _ _)

/-- At directive 14: the frame, the arguments in R13, RBX, R14 (`n` also in RDI), memory changed only in the frame
and at `IN_TASK`. -/
structure At14 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 14)
  rsp : rspOf st.data = B m + BitVec.ofNat 64 8
  cf : CallFrame m (B m) (ws m) st.data
  fs : st.data.regs.fsBase = m.regs.fsBase
  r13 : reg st.data .r13 = reg m .rdx
  rbx : reg st.data .rbx = reg m .rsi
  r14 : reg st.data .r14 = reg m .rdi
  rdi : reg st.data .rdi = reg m .rdi
  frame : SameOutside m.dmem st.data.dmem fun p => InRange (B m) 144 p ∨ p = inTaskAddr m

end

end

end X86.Pilot.PoolInline

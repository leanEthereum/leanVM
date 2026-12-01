module

public import X86.Pilot.LayoutBuildColDefs
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Sym
public import X86.Pilot.LayoutBuildFreeKit

/-!
# `cpu::layout::build`: the tasks' vectors freed (`FreeOk`, its loop)

The loop at 533 frees task `i`'s vector (capacity `tw`, never zero): cut `AtF i` (RBX task `i`'s pointer word, R14
`i`, R12 the tasks' vector; the vectors from `i` on and the tasks' vector the turn's buffers). `freeEnter`:
`LayoutBuildGenWalks.w529` from `At529` (the buffers reordered); `freeVec`: `w533` (region 1 task `i`'s slot, the
zero-capacity leaves refuted) to `free(vp i)` (`TS.free`), on to 538 (`AtF8`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Cfg
open X86.Code.F.Layout_build_449cb0cf (code jumps)

@[expose] public section

/-- The tasks' vectors from `i` on. -/
def vecsF (vp : Nat → BitVec 64) (i n w : Nat) : List (BitVec 64 × Nat) :=
  (List.range (n - i)).map fun j => (vp (i + j), 16 * w)

theorem vecsF_zero (vp : Nat → BitVec 64) (n w : Nat) : vecsF vp 0 n w = vecs vp n w := by
  simp [vecsF, vecs]

theorem vecsF_succ (vp : Nat → BitVec 64) {i n : Nat} (w : Nat) (h : i < n) :
    vecsF vp i n w = (vp i, 16 * w) :: vecsF vp (i + 1) n w := by
  unfold vecsF
  rw [show n - i = n - (i + 1) + 1 by omega, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, Nat.add_zero]
  congr 2
  funext j
  simp only [Function.comp, Nat.succ_eq_add_one]
  rw [show i + (j + 1) = i + 1 + j by omega]

theorem vecsF_end (vp : Nat → BitVec 64) (n w : Nat) : vecsF vp n n w = [] := by
  simp [vecsF]

theorem mem_last {α : Type} {l : List α} {a : α} : a ∈ l ++ [a] :=
  List.mem_append_right _ (List.mem_singleton_self _)

section
variable [AllocModel] [XHostV]

/-- The tasks' vector's words: task `j`'s capacity and pointer. -/
def TasksW (m : MachineData) (t : Nat) (T : BitVec 64) (vp : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ j < nT m t, word d (T + BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 (tw t) ∧
    word d (T + BitVec.ofNat 64 (24 * j + 8)) = vp j

/-- **Task `i`'s vector next** (directive 533): RBX its pointer word, R14 `i`, R12 the tasks' vector, R13 the
layout; the vectors from `i` on and the tasks' vector the turn's buffers. -/
structure AtF (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 533)
  ilt : i < nT m t
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = T + BitVec.ofNat 64 (24 * i + 8)
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = T
  r13 : reg st.data .r13 = layP m
  ts : TS D V m B t Pd pcap (vecsF vp i (nT m t) (tw t) ++ [(T, 24 * nT m t)]) [(16, BitVec.ofNat 64 (nT m t))]
    (DoneT t) st.data
  tasks : TasksW m t T vp st.data.dmem

/-- **Task `i`'s vector freed** (directive 538). -/
structure AtF8 (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 538)
  ilt : i < nT m t
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = T + BitVec.ofNat 64 (24 * i + 8)
  r14 : reg st.data .r14 = BitVec.ofNat 64 i
  r12 : reg st.data .r12 = T
  r13 : reg st.data .r13 = layP m
  ts : TS D V m B t Pd pcap (vecsF vp (i + 1) (nT m t) (tw t) ++ [(T, 24 * nT m t)])
    [(16, BitVec.ofNat 64 (nT m t))] (DoneT t) st.data
  tasks : TasksW m t T vp st.data.dmem

omit [AllocModel] [XHostV] in
/-- The tasks' vector's words through a step keeping its words. -/
theorem TasksW.keep {m : MachineData} {t : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {d d' : DataMem}
    (hw : TasksW m t T vp d)
    (hk : ∀ i, 8 * i + 8 ≤ 24 * nT m t →
      word d' (T + BitVec.ofNat 64 (8 * i)) = word d (T + BitVec.ofNat 64 (8 * i))) :
    TasksW m t T vp d' := fun j hj => by
  have e1 := hk (3 * j) (by omega)
  have e2 := hk (3 * j + 1) (by omega)
  rw [show 8 * (3 * j) = 24 * j by omega] at e1
  rw [show 8 * (3 * j + 1) = 24 * j + 8 by omega] at e2
  exact ⟨e1.trans (hw j hj).1, e2.trans (hw j hj).2⟩

/-- **The tasks' vectors freed** (directive 546): R13 the layout; no turn's buffer left but the padding row. -/
structure AtG (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 546)
  rsp : rspOf st.data = F m
  r13 : reg st.data .r13 = layP m
  ts : TS D V m B t Pd pcap [] [(16, BitVec.ofNat 64 (nT m t))] (DoneT t) st.data

end

end

end X86.Pilot.LayoutBuild

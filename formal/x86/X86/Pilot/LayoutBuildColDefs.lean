module

public import X86.Pilot.LayoutBuildVecHead
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_f142c997
public import X86.Sym

/-!
# `cpu::layout::build`: the column loop's cuts

`went`: filled column `c`'s window entry; `LK`: the words from the column's entry on (the next cursors at 80 and 48);
`AtK` (465: RDX the entry), `AtIk i` (472: task `i` next, the chunks pushed to the tasks below `i`, `TasksI`);
`TasksAt.keep`: the tasks' words through a step keeping the turn's buffers' words.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel

@[expose] public section

/-- Filled column `c`'s window entry. -/
def went (B : Bufs) (t c : Nat) : BitVec 64 := B.Wp + BitVec.ofNat 64 (16 * (tbase t + lcol t c))

/-- The words of a column's turn: the slice's end, `nT` (16, 536), the next cursors (80, 48). -/
def LK (m : MachineData) (B : Bufs) (t : Nat) (T : BitVec 64) (c : Nat) : List (Nat × BitVec 64) :=
  LCt m B t T ++ [(72, B.Wp + BitVec.ofNat 64 (16 * (tbase t + twid t))), (16, BitVec.ofNat 64 (nT m t)),
    (536, BitVec.ofNat 64 (nT m t)), (80, hd B t (c + 1)), (48, rs B t (c + 1))]

/-- The tasks with column `c`'s chunk pushed to those below `i`. -/
def TasksI (m : MachineData) (B : Bufs) (t : Nat) (T : BitVec 64) (vp : Nat → BitVec 64) (c i : Nat) (d : DataMem) :
    Prop :=
  ∀ i' < nT m t, word d (T + BitVec.ofNat 64 (24 * i')) = BitVec.ofNat 64 (tw t) ∧
    word d (T + BitVec.ofNat 64 (24 * i' + 8)) = vp i' ∧
    word d (T + BitVec.ofNat 64 (24 * i' + 16)) = BitVec.ofNat 64 (if i' < i then c + 1 else c) ∧
    ∀ c' < (if i' < i then c + 1 else c), word d (vp i' + BitVec.ofNat 64 (16 * c')) = chunkP m B t c' i' ∧
      word d (vp i' + BitVec.ofNat 64 (16 * c' + 8)) = BitVec.ofNat 64 (chunkN m t i')

section
variable [AllocModel] [XHostV]

/-- **Filled column `c`'s entry chosen** (465): RDX the entry; the next cursors at 80 and 48. -/
structure AtK (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (c : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 465)
  clt : c < tw t
  rsp : rspOf st.data = F m
  rdx : reg st.data .rdx = went B t c
  rbx : reg st.data .rbx = BitVec.ofNat 64 (ht m t)
  r12 : reg st.data .r12 = T
  ts : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t)) (LK m B t T c) (DoneB t) st.data
  tasks : TasksAt m B t T vp c st.data.dmem

/-- **Task `i` of column `c` next** (472): RBX the height left, RBP the chunk, R14 the task's vector, R12 the tasks
left. -/
structure AtIk (D : Nat) (V : Vals) (k : Nat) (m : MachineData) (B : Bufs) (t : Nat) (Pd : BitVec 64) (pcap : Nat)
    (T : BitVec 64) (vp : Nat → BitVec 64) (c i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 472)
  ilt : i < nT m t
  clt : c < tw t
  rsp : rspOf st.data = F m
  rbx : reg st.data .rbx = BitVec.ofNat 64 (ht m t - 4096 * i)
  rbp : reg st.data .rbp = chunkP m B t c i
  r14 : reg st.data .r14 = T + BitVec.ofNat 64 (24 * i)
  r12 : reg st.data .r12 = BitVec.ofNat 64 (nT m t - i)
  ts : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t)) (LK m B t T c) (DoneB t) st.data
  tasks : TasksI m B t T vp c i st.data.dmem

omit [AllocModel] [XHostV] in
/-- The tasks' vectors are in `vecs`. -/
theorem mem_vecs {vp : Nat → BitVec 64} {n w i : Nat} (hi : i < n) : (vp i, 16 * w) ∈ vecs vp n w :=
  List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩

omit [AllocModel] [XHostV] in
/-- **`TasksAt` through a step** keeping the tasks' vector's and the tasks' buffers' words. -/
theorem TasksAt.keep {m : MachineData} {B : Bufs} {t : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {c : Nat}
    {d d' : DataMem} (ht : TasksAt m B t T vp c d) (hc : c ≤ tw t)
    (hT : ∀ i, 8 * i + 8 ≤ 24 * nT m t →
      word d' (T + BitVec.ofNat 64 (8 * i)) = word d (T + BitVec.ofNat 64 (8 * i)))
    (hv : ∀ i' < nT m t, ∀ i, 8 * i + 8 ≤ 16 * tw t →
      word d' (vp i' + BitVec.ofNat 64 (8 * i)) = word d (vp i' + BitVec.ofNat 64 (8 * i))) :
    TasksAt m B t T vp c d' := by
  intro i hi
  obtain ⟨h1, h2, h3, h4⟩ := ht i hi
  have k0 := hT (3 * i) (by omega)
  have k1 := hT (3 * i + 1) (by omega)
  have k2 := hT (3 * i + 2) (by omega)
  rw [show 8 * (3 * i) = 24 * i by omega] at k0
  rw [show 8 * (3 * i + 1) = 24 * i + 8 by omega] at k1
  rw [show 8 * (3 * i + 2) = 24 * i + 16 by omega] at k2
  refine ⟨k0.trans h1, k1.trans h2, k2.trans h3, fun c' hc' => ?_⟩
  obtain ⟨g1, g2⟩ := h4 c' hc'
  have v0 := hv i hi (2 * c') (by omega)
  have v1 := hv i hi (2 * c' + 1) (by omega)
  rw [show 8 * (2 * c') = 16 * c' by omega] at v0
  rw [show 8 * (2 * c' + 1) = 16 * c' + 8 by omega] at v1
  exact ⟨v0.trans g1, v1.trans g2⟩

/-- The turn's buffers' words through a frame-only step. -/
theorem TS.tasksFrame {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {V : Vals} {B : Bufs}
    {t : Nat} {Pd : BitVec 64} {pcap : Nat} {T : BitVec 64} {vp : Nat → BitVec 64} {L : List (Nat × BitVec 64)}
    {done : Nat → Prop} {d d' : MachineData}
    (hT : TS D V m B t Pd pcap ((T, 24 * nT m t) :: vecs vp (nT m t) (tw t)) L done d)
    (hf : SameOutside d.dmem d'.dmem (InRange (B0 m) 752)) {c : Nat} (hc : c ≤ tw t)
    (ht : TasksAt m B t T vp c d.dmem) : TasksAt m B t T vp c d'.dmem :=
  ht.keep hc (TS.xsFrame h hT hf (by simp)) fun i' hi' =>
    TS.xsFrame h hT hf (List.mem_cons_of_mem _ (mem_vecs hi'))

end

end

end X86.Pilot.LayoutBuild

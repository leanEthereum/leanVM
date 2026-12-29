module

public import ProverX64V3Clmul.Shim.ProveExec.PageLoop
public import ProverX64V3Clmul.Shim.ProveExec.PadLoop
import ProverAsm.Heavy

/-!
# Three `Vec` buffers given back in `cpu::prove_execution` (x86-64)

Each site tests a `Vec`'s capacity in the frame and calls `free` on its buffer if the capacity is not zero:

- `order_free`, directives 1032 to 1038, before the pad tail: the capacity at the frame's byte 160, the buffer in RBP;
- `pages_free`, 2645 to 2650, after the loop over the memory's pages: the capacity at 480, the buffer in RBX;
- `reads_free`, 2650 to 2655: the capacity at 512, the buffer's address at 520.

`tail_free`, 2645 to 2655, is the last two in a row. The state at the first directive and `free`'s contract are hypotheses.
-/

namespace ProverX64V3Clmul.Shim.ProveExec

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Shim.Drop.Trace (sl Runs)

@[expose] public section

/-- The callee-saved registers but RSP. -/
abbrev savedRegs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The test of the capacity at the frame's byte `c`, and the jump past the call. -/
abbrev TestAt (i c : Nat) (l : Label) : Prop :=
  Runs (sl peCode i 3) fr0 fun S' x => x = .cond (.cmp .eq .W64 (.load 0 c 8) (.lit 0)) l ∧ S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 0) ∧
    Keeps savedRegs S'

/-- The code between the test and the call: `v` in RDI. -/
abbrev ArgAt (i m : Nat) (v : Sym) : Prop :=
  Runs (sl peCode i m) fr0 fun S' x => x = .fall ∧ S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ Keeps savedRegs S' ∧ S'.reg .rdi = some v

/-- **From `m` to `m'` the block `b` is given back**, or nothing if `cap` is zero: the runtime's precondition holds again, and a byte that is data memory, not the
runtime's, off the stack and off the block is as it was. -/
def FreedTo [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cap : Nat) (b : BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  ∃ σ', RtPre rt (S + 8) σ' m' ∧ σ'.live = (if cap = 0 then σ.live else σ.live.erase b) ∧
    ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet m (S + 8) q → (cap ≠ 0 → ¬ InRange b.1 b.2 q) →
      m'.dmem.get? q = m.dmem.get? q ∧ ¬ σ'.own q

end

public section

theorem test1032 : TestAt 1032 160 ".LCpuProveExecution_164" := by decide +kernel
theorem arg1035 : ArgAt 1035 2 (.reg .rbp) := by decide +kernel
theorem test2645 : TestAt 2645 480 ".LCpuProveExecution_433" := by decide +kernel
theorem arg2648 : ArgAt 2648 1 (.reg .rbx) := by decide +kernel
theorem test2650 : TestAt 2650 512 ".LCpuProveExecution_435" := by decide +kernel
theorem arg2653 : ArgAt 2653 1 (.load 0 520 8) := by decide +kernel

theorem freeCalls_ok : callOk peCode 1037 (gotS "free@GOTPCREL" "free") "free" = true ∧
    callOk peCode 2649 (gotS "free@GOTPCREL" "free") "free" = true ∧ callOk peCode 2654 (gotS "free@GOTPCREL" "free") "free" = true := by
  decide +kernel

theorem free_code : peCode[1038]? = some (.label ".LCpuProveExecution_164") ∧ peCode[2650]? = some (.label ".LCpuProveExecution_433") ∧
    peCode[2655]? = some (.label ".LCpuProveExecution_435") := by
  decide +kernel

section
variable [Host] {k S N : Nat} {rt : Runtime} {σ : RtState} {st : MachineState} {b : BitVec 64} {cap : Nat}

/-- **A capacity's test and `free`**: `i` the test's first directive, `m` the directives that put the buffer's address in RDI, the call after them, and then the
label `l` to which the test jumps if the capacity is zero. -/
theorem opt_free (hp : NativeRustcX64.Placed peCode k) {i m c : Nat} {l : Label} {v : Sym} (ht : TestAt i c l) (ha : ArgAt (i + 3) m v)
    (hc : callOk peCode (i + 3 + m) (gotS "free@GOTPCREL" "free") "free" = true) (hl : peCode[i + 3 + m + 1]? = some (.label l))
    (hi : i + 3 + m ≤ 2700) (h0 : 0 < m) (hpc : st.pc = Host.addrOf (k + i)) (hF : FrameOk st.data) (hrt : RtPre rt (S + 8) σ st.data)
    (hdf : st.data.df = false) (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + BitVec.ofNat 64 c) 8 cap) (hcap : cap < 2 ^ 64)
    (hv : ∀ m : MachineData, m.dmem = st.data.dmem → rspOf m = rspOf st.data → (∀ r ∈ savedRegs, m.regs.get64 r = st.data.regs.get64 r) →
      v.eval (Env.ofMachine m [(rspOf m, 2208)] (fun _ => 0) 0) = b)
    (hb : cap ≠ 0 → (b, N) ∈ σ.live ∧ ∀ q, InRange b N q → ¬ scratchRet st.data (S + 8) q) (hspec : FreeSpec rt S) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + (i + 3 + m + 1)) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      (∀ r ∈ savedRegs, s.data.regs.get64 r = st.data.regs.get64 r) ∧ FreedTo rt S σ cap (b, N) st.data s.data) st := by
  obtain ⟨S1, x1, hx1, rfl, hm1, hsp1, hk1⟩ := ht
  refine blkE hp hx1 (by omega) (by decide) nofun (wf_fr hF) (match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial) hpc
    fun s1 M1 hpc1 => ?_
  have hd1 : s1.data.dmem = st.data.dmem := M1.dmem_eq (wf_fr hF) hm1
  have hr1 : rspOf s1.data = rspOf st.data := (M1.regs _ _ hsp1).trans (BitVec.add_zero _)
  have hg1 : ∀ r ∈ savedRegs, s1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => M1.regs _ _ (hk1 r hr)
  have hrt1 : RtPre rt (S + 8) σ s1.data := RtPre.of_same (W := fun _ => False) hrt hr1 (by rw [hd1]; exact fun _ h => h) (fun q _ => by rw [hd1])
    (fun _ h => h.elim) fun _ _ _ _ h => h
  have hcv : (SBool.cmp .eq .W64 (.load 0 c 8) (.lit 0)).eval (Env.ofMachine st.data [(rspOf st.data, 2208)] (fun _ => 0) 0) = decide (cap = 0) := by
    show CmpOp.apply .eq .W64 (Env.load _ 0 c 8) (BitVec.ofNat 64 0) = _
    rw [load_at (r := 0) rfl hw]
    simp only [CmpOp.apply, low_W64]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  simp only [PcOk, hcv] at hpc1
  by_cases hz : cap = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    refine .done _ ⟨hpc1.trans (hp.label hl), hr1, M1.df.trans hdf, hg1, σ, hrt1, by rw [ite_eq_left hz], fun q _ h2 _ _ => ⟨by rw [hd1], h2⟩⟩
  simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
  -- the argument
  have hF1 : FrameOk s1.data := ⟨by rw [hr1, hd1]; exact hF.1, by rw [hr1]; exact hF.2⟩
  obtain ⟨S2, x2, hx2, rfl, hm2, hsp2, hk2, hdi⟩ := ha
  refine blkE hp hx2 hi h0 nofun (wf_fr hF1) (match_ofMachine ⟨rfl, trivial⟩ ⟨(BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial) hpc1
    fun s2 M2 hpc2 => ?_
  have hd2 : s2.data.dmem = st.data.dmem := (M2.dmem_eq (wf_fr hF1) hm2).trans hd1
  have hr2 : rspOf s2.data = rspOf st.data := ((M2.regs _ _ hsp2).trans (BitVec.add_zero _)).trans hr1
  have hg2 : ∀ r ∈ savedRegs, s2.data.regs.get64 r = st.data.regs.get64 r := fun r hr => (M2.regs _ _ (hk2 r hr)).trans (hg1 r hr)
  have hdi2 : reg s2.data .rdi = b := (M2.regs _ _ hdi).trans (hv s1.data hd1 hr1 hg1)
  have hrt2 : RtPre rt (S + 8) σ s2.data := RtPre.of_same (W := fun _ => False) hrt hr2 (by rw [hd2]; exact fun _ h => h) (fun q _ => by rw [hd2])
    (fun _ h => h.elim) fun _ _ _ _ h => h
  have stk : ∀ {q}, scratchRet s2.data (S + 8) q ↔ scratchRet st.data (S + 8) q := by
    unfold scratchRet
    rw [hr2]
  obtain ⟨hbl, hbs⟩ := hb hz
  obtain ⟨hbm, hbn, hb0, hb63, _, _⟩ := hrt2.2.2.1.2.2 _ hbl
  simp only at hbm hbn hb0 hb63
  -- the call
  refine .step _ _ (got_edge (l := "free") hp (by decide) (by decide +kernel) hc hrt2 hpc2) fun c' e => ?_
  have ed : reg c'.data .rdi = b := (e.args .rdi (by simp)).trans hdi2
  have hpre : FreePre rt S σ N c'.data := by
    refine ⟨e.rtPre hrt2, .inr ?_⟩
    rw [ed]
    exact ⟨hbl, fun j hj => e.kept _ (hbm j hj), hbn, fun j hj hx =>
      hbs _ (Runtime.inRange_add (by omega) hj) (stk.1 (e.scratch_in hrt2.1 hx))⟩
  refine (e.ret_of (hspec σ N) ⟨hpre, e.df.trans (M2.df.trans (M1.df.trans hdf))⟩).mono fun s ⟨h1, h2, ⟨σ', h3⟩, h4⟩ => ?_
  simp only [ed] at h3
  obtain ⟨_, post, hlive⟩ := h3.1.resolve_left fun h => hb0 h.1
  refine ⟨by rw [h1, Nat.add_assoc k], h2.trans hr2, h4, fun r hr => ((post.1.1 r ?_).trans (e.saved r hr)).trans (hg2 r hr), σ',
    rtPre_free e hrt2 h2 (fun q hq hx => hbs q hq (stk.1 hx)) post, by rw [ite_eq_right hz]; exact hlive, fun q q1 q2 q3 q4 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> rfl
  · have := free_keep e hrt2.1 post (q := q) (by rw [hd2]; exact q1) q2 (fun hx => q3 (stk.1 hx)) (q4 hz)
    rwa [hd2] at this

/-- **The sorted order's buffer** (1032 to 1038): the capacity at the frame's byte 160, the buffer in RBP. -/
theorem order_free (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 1032)) (hF : FrameOk st.data) (hrt : RtPre rt (S + 8) σ st.data)
    (hdf : st.data.df = false) (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 160#64) 8 cap) (hcap : cap < 2 ^ 64)
    (hbp : reg st.data .rbp = b) (hb : cap ≠ 0 → (b, N) ∈ σ.live ∧ ∀ q, InRange b N q → ¬ scratchRet st.data (S + 8) q) (hspec : FreeSpec rt S) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 1038) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      (∀ r ∈ savedRegs, s.data.regs.get64 r = st.data.regs.get64 r) ∧ FreedTo rt S σ cap (b, N) st.data s.data) st :=
  opt_free (m := 2) hp test1032 arg1035 freeCalls_ok.1 free_code.1 (by decide) (by decide) hpc hF hrt hdf hw hcap
    (fun m _ _ hg => (hg .rbp (by simp)).trans hbp) hb hspec

/-- **The pages' buffer** (2645 to 2650): the capacity at the frame's byte 480, the buffer in RBX. -/
theorem pages_free (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2645)) (hF : FrameOk st.data) (hrt : RtPre rt (S + 8) σ st.data)
    (hdf : st.data.df = false) (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 480#64) 8 cap) (hcap : cap < 2 ^ 64)
    (hbx : reg st.data .rbx = b) (hb : cap ≠ 0 → (b, N) ∈ σ.live ∧ ∀ q, InRange b N q → ¬ scratchRet st.data (S + 8) q) (hspec : FreeSpec rt S) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2650) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      (∀ r ∈ savedRegs, s.data.regs.get64 r = st.data.regs.get64 r) ∧ FreedTo rt S σ cap (b, N) st.data s.data) st :=
  opt_free (m := 1) hp test2645 arg2648 freeCalls_ok.2.1 free_code.2.1 (by decide) (by decide) hpc hF hrt hdf hw hcap
    (fun m _ _ hg => (hg .rbx (by simp)).trans hbx) hb hspec

/-- **The next `Vec`'s buffer** (2650 to 2655): the capacity at the frame's byte 512, the buffer's address at 520. -/
theorem reads_free (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2650)) (hF : FrameOk st.data) (hrt : RtPre rt (S + 8) σ st.data)
    (hdf : st.data.df = false) (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 512#64) 8 cap) (hcap : cap < 2 ^ 64)
    (hw' : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 520#64) 8 b.toNat)
    (hb : cap ≠ 0 → (b, N) ∈ σ.live ∧ ∀ q, InRange b N q → ¬ scratchRet st.data (S + 8) q) (hspec : FreeSpec rt S) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2655) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      (∀ r ∈ savedRegs, s.data.regs.get64 r = st.data.regs.get64 r) ∧ FreedTo rt S σ cap (b, N) st.data s.data) st :=
  opt_free (m := 1) hp test2650 arg2653 freeCalls_ok.2.2 free_code.2.2 (by decide) (by decide) hpc hF hrt hdf hw hcap
    (fun m hd hr _ => (load_at (r := 0) rfl (by rw [hd, hr]; exact hw')).trans (ofNat_toNat64 _)) hb hspec

/-- **Both `Vec`s after the pages** (2645 to 2655): the pages' buffer `b` in RBX, then the buffer `b'` named at the frame's byte 520. Each is a live block, off the stack
and the frame, if its capacity is not zero, and the two are not the same block. -/
theorem tail_free {b' : BitVec 64} {cap' N' : Nat} (hp : NativeRustcX64.Placed peCode k) (hpc : st.pc = Host.addrOf (k + 2645)) (hF : FrameOk st.data)
    (hO : FrameOff σ st.data) (hrt : RtPre rt (S + 8) σ st.data) (hdf : st.data.df = false)
    (hw : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 480#64) 8 cap) (hcap : cap < 2 ^ 64) (hbx : reg st.data .rbx = b)
    (hw1 : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 512#64) 8 cap') (hcap' : cap' < 2 ^ 64)
    (hw2 : ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + 520#64) 8 b'.toNat)
    (hb : cap ≠ 0 → (b, N) ∈ σ.live ∧ ∀ q, InRange b N q → ¬ scratchRet st.data (S + 8) q ∧ ¬ InRange (rspOf st.data) 2208 q)
    (hb' : cap' ≠ 0 → (b', N') ∈ σ.live ∧ ∀ q, InRange b' N' q → ¬ scratchRet st.data (S + 8) q)
    (hne : cap ≠ 0 → cap' ≠ 0 → (b', N') ≠ (b, N)) (hspec : FreeSpec rt S) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 2655) ∧ rspOf s.data = rspOf st.data ∧ s.data.df = false ∧
      (∀ r ∈ savedRegs, s.data.regs.get64 r = st.data.regs.get64 r) ∧ ∃ σ', RtPre rt (S + 8) σ' s.data ∧
        σ'.live = (if cap' = 0 then (if cap = 0 then σ.live else σ.live.erase (b, N)) else (if cap = 0 then σ.live else σ.live.erase (b, N)).erase (b', N')) ∧
        ∀ q, (st.data.dmem.get? q).isSome → ¬ σ.own q → ¬ scratchRet st.data (S + 8) q → (cap ≠ 0 → ¬ InRange b N q) → (cap' ≠ 0 → ¬ InRange b' N' q) →
          s.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σ'.own q) st := by
  refine Eventually.bind (pages_free hp hpc hF hrt hdf hw hcap hbx (fun h => ⟨(hb h).1, fun q hq => ((hb h).2 q hq).1⟩) hspec)
    fun s1 ⟨hpc1, hr1, hdf1, hg1, σ1, hrt1, hl1, hk1⟩ => ?_
  have stk : ∀ {q}, scratchRet s1.data (S + 8) q ↔ scratchRet st.data (S + 8) q := by
    unfold scratchRet
    rw [hr1]
  -- a byte of the frame from byte 8 on
  have fr : ∀ {o : Nat}, 8 ≤ o → o < 2208 → s1.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o) = st.data.dmem.get? (rspOf st.data + BitVec.ofNat 64 o) :=
    fun {o} h8 ho => by
      have hq : InRange (rspOf st.data) 2208 (rspOf st.data + BitVec.ofNat 64 o) := Runtime.inRange_add (by decide) ho
      exact (hk1 _ (hF.1 _ ho) (hO.own _ hq) (frame_off_stack hrt.1 hF.2 h8 ho) fun h hx => ((hb h).2 _ hx).2 hq).1
  have W : ∀ {o v : Nat}, 8 ≤ o → o + 8 ≤ 2208 → ProverAsm.Runtime.WordAt st.data.dmem (rspOf st.data + BitVec.ofNat 64 o) 8 v →
      ProverAsm.Runtime.WordAt s1.data.dmem (rspOf s1.data + BitVec.ofNat 64 o) 8 v := fun {o v} h8 ho h => by
    rw [hr1]
    refine h.of_agree fun i hi => ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact fr (by omega) (by omega)
  have hF1 : FrameOk s1.data := by
    refine ⟨fun i hi => ?_, by rw [hr1]; exact hF.2⟩
    rw [hr1]
    by_cases h8 : 8 ≤ i
    · rw [fr h8 hi]
      exact hF.1 i hi
    · have h1 := hrt1.1.1
      have h2 := hrt1.1.2.2 (S + 8 + i) (by omega)
      rwa [hr1, show rspOf st.data - BitVec.ofNat 64 (S + 8) + BitVec.ofNat 64 (S + 8 + i) = rspOf st.data + BitVec.ofNat 64 i by
        rw [BitVec.ofNat_add (S + 8) i, ← BitVec.add_assoc, BitVec.sub_add_cancel]] at h2
  refine (reads_free (N := N') hp hpc1 hF1 hrt1 hdf1 (W (o := 512) (by decide) (by decide) hw1) hcap' (W (o := 520) (by decide) (by decide) hw2)
    (fun h => ⟨?_, fun q hq hx => (hb' h).2 q hq (stk.1 hx)⟩) hspec).mono
    fun s ⟨a1, a2, a3, a4, σ2, a5, a6, a7⟩ => ⟨a1, a2.trans hr1, a3, fun r hr => (a4 r hr).trans (hg1 r hr), σ2, a5, by rw [a6, hl1], fun q q1 q2 q3 q4 q5 => ?_⟩
  · rw [hl1]
    split
    · exact (hb' h).1
    · rename_i h0
      exact (List.mem_erase_of_ne (hne h0 h)).2 (hb' h).1
  · obtain ⟨b1, b2⟩ := hk1 q q1 q2 q3 q4
    have := a7 q (by rw [b1]; exact q1) b2 (fun hx => q3 (stk.1 hx)) q5
    rwa [b1] at this

end

end

#guard_axioms opt_free
#guard_axioms order_free
#guard_axioms pages_free
#guard_axioms reads_free
#guard_axioms tail_free

end ProverX64V3Clmul.Shim.ProveExec

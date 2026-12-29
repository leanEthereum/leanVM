module

public import ProverX64V3Clmul.Pool.FinishCall.ScanPc

/-!
# The count pass's inline scan in `segments::run` (x86-64)

With fewer than `4097` pcs or one thread, `run` runs the count pass's tasks itself (`L662` to
`L682`, `ExecScan`). `scan_spec`: from `L662` (`4070`), R14 the count `P`, the environment's chain
in `run`'s frame (`cntLayout`: the closure at `R + 448`, the view at `R + 1024`, the `Vec` of the
segments' arrays at `R + 528`), the machine reaches `L731` (`4567`) with every task run in order
(`tasksRun countsTask`), RAX `IN_TASK`'s address.

What the scan keeps of memory (`ScanHyp`: the job's invariant `CountsInv`, the frame mapped, the
task count and `IN_TASK`'s address in the frame) survives each pc's pass (`ScanHyp.slotScan`),
since the counts are apart from the frame (`ScanFix.off`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall.Cnt

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Pool.FinishCall.Fix (renv_ptr run_infix rm_toNat frame_hole)
open ProverX64V3Clmul.Pool.Fixups (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Pool.FinishCounts (pcAt_of_inv inv_slotScan kept_slotScan countAddr_zero
  countAddr_succ apart_of_inRange slotScan_zero foldl_taskAt_id)
open ProverX64V3Clmul.Pool.GPowers (add_ofNat_eq_iff)
open ProverAsm.Runtime (WordAt wordOf countAddr slotScan slotReg CountsLayout CountsInv CountsNoWrap
  CountsApart countsTask rangeTask chunkLo chunkHi taskAt tasksRun slots_taskRegions)

@[expose] public section

/-- The count pass's environment in `run`'s frame at `R` (`L636`): the environment's word at
`R + 704`, the closure at `R + 448`, its reference at `R + 672` to the reference at `R + 664` to the
`Vec` of the segments' arrays at `R + 528`, the view at `R + 1024`. -/
def cntLayout (R tot sp : BitVec 64) (seg : Nat → BitVec 64) (K P : Nat) : CountsLayout :=
  ⟨R + 704#64, R + 448#64, R + 672#64, R + 664#64, R + 528#64, sp, R + 1024#64, tot, seg, K, P⟩

/-- What the scan needs that memory does not change: the count pass's words do not wrap around and
its counts are apart from each other, from the word at `cell` and from `run`'s frame. -/
structure ScanFix (R cell : BitVec 64) (C : CountsLayout) : Prop where
  data : C.data = R + 704#64
  e : C.e = R + 448#64
  r : C.r = R + 672#64
  cv : C.cv = R + 664#64
  vp : C.vp = R + 528#64
  v : C.v = R + 1024#64
  nw : CountsNoWrap C
  apart : CountsApart C.tot C.seg C.K C.P cell
  fnw : NoWrap (R - 8#64) 2456
  off : ∀ p, InRange (R - 8#64) 2456 p → ∀ j < C.P, ¬ slotReg C.tot C.seg C.K j p

/-- What the scan needs of memory `d`: the job's invariant, the frame mapped, the task count
`⌈P / 4096⌉` the frame's word at `80` and `IN_TASK`'s address `it` at `64`. -/
structure ScanHyp (R it : BitVec 64) (C : CountsLayout) (d : DataMem) : Prop where
  inv : CountsInv C d
  fm : Mapped d (R - 8#64) 2456
  nT : WordAt d (R + 80#64) 8 ((C.P + 4096 - 1) / 4096)
  itW : WordAt d (R + 64#64) 8 it.toNat

end

public section

/-- Frame offset `o` is in the frame. -/
theorem frame_in (R : BitVec 64) {o : Nat} (ho : o < 2448) :
    InRange (R - 8#64) 2456 (R + BitVec.ofNat 64 o) := by
  unfold InRange
  rw [← fr_add R o, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

section
variable {R it cell : BitVec 64} {C : CountsLayout}

/-- A frame word survives a pc's pass. -/
theorem ScanFix.word (hf : ScanFix R cell C) {j : Nat} (hj : j < C.P) {d : DataMem} {o v : Nat}
    (ho : o + 8 ≤ 2448) (h : WordAt d (R + BitVec.ofNat 64 o) 8 v) :
    WordAt (slotScan C.tot C.seg C.K j d) (R + BitVec.ofNat 64 o) 8 v :=
  h.of_agree fun i hi ↦ (slots_taskRegions hf.apart).writes j hj d _ (hf.off _ (by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact frame_in R (by omega)) j hj)

/-- **The scan's memory survives a pc's pass.** -/
theorem ScanHyp.pass (hf : ScanFix R cell C) {d : DataMem} (h : ScanHyp R it C d) {j : Nat}
    (hj : j < C.P) : ScanHyp R it C (slotScan C.tot C.seg C.K j d) :=
  ⟨inv_slotScan hf.apart h.inv hj, fun i hi ↦ kept_slotScan hf.apart hj d _ (h.fm i hi),
    hf.word hj (o := 80) (by decide) h.nT, hf.word hj (o := 64) (by decide) h.itW⟩

theorem ScanHyp.foldl (hf : ScanFix R cell C) :
    ∀ (l : List Nat) {d : DataMem}, ScanHyp R it C d →
      ScanHyp R it C (l.foldl (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) d)
  | [], _, h => h
  | j :: l, d, h => by
    rw [List.foldl_cons]
    refine ScanHyp.foldl hf l ?_
    unfold taskAt
    split
    · exact h.pass hf (by assumption)
    · exact h

theorem ScanHyp.task (hf : ScanFix R cell C) {d : DataMem} (h : ScanHyp R it C d) (t : Nat) :
    ScanHyp R it C (countsTask C.tot C.seg C.K C.P t d) :=
  h.foldl hf _

/-- A count's word `0` is apart from the frame. -/
theorem ScanFix.apart_tot (hf : ScanFix R cell C) {j : Nat} (hj : j < C.P) :
    Apart (R - 8#64) 2456 (countAddr C.tot C.seg j 0) 4 :=
  apart_of_inRange (by decide) (by decide) hf.fnw (hf.nw.count j hj 0 (by omega)) fun p hp hc ↦
    hf.off p hp j hj ⟨0, Nat.zero_le _, by omega, by omega, hc⟩

end

/-! ## The pcs of a task -/

variable [Host] {k : Nat}

section
variable {R it cell : BitVec 64} {C : CountsLayout}

/-- **A task's pcs** (`L673` to `L664`): from pc `i` of task `t`'s chunk of `len` pcs, the passes of
the pcs to the chunk's end. -/
theorem scan_pcs (hp : Placed code k) (hf : ScanFix R cell C) (hK : C.K ≠ 0) {t len : Nat}
    (hlen : 4096 * t + len ≤ C.P) {d0 : DataMem} (h0 : ScanHyp R it C d0) :
    ∀ n i (st : MachineState), i + n = len → 0 < n →
      st.pc = Host.addrOf (k + 4131) →
      st.data.dmem = (List.range' (4096 * t) i).foldl
        (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) d0 →
      reg st.data .rax = countAddr C.tot C.seg (4096 * t + i) 0 →
      reg st.data .rdx = C.tot + BitVec.ofNat 64 (4 * (4096 * t + len)) →
      reg st.data .r8 = BitVec.ofNat 64 (16384 * t) → reg st.data .r9 = BitVec.ofNat 64 i →
      reg st.data .r10 = BitVec.ofNat 64 C.K → reg st.data .rcx = R + 528#64 →
      reg st.data .rsp = R →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 4076) ∧
        st'.data.dmem = (List.range' (4096 * t) len).foldl
          (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) d0 ∧
        (∀ r ∈ [Reg64.rsi, .rdi, .rsp], reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df) st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | n + 1, i, st, hin, _, hpc, hmem, hrax, hrdx, hr8, hr9, hr10, hrcx, hrsp => by
    have hj : 4096 * t + i < C.P := by omega
    have htot := hf.nw.tot
    have hs : ScanHyp R it C st.data.dmem := by rw [hmem]; exact h0.foldl hf _
    have hbuf : WordAt st.data.dmem (R + 536#64) 8 C.sp.toNat := by
      have e : C.vp + 8#64 = R + 536#64 := by rw [hf.vp, BitVec.add_assoc]; rfl
      exact e ▸ hs.inv.env.buf
    refine Eventually.bind (scan_pc hp hpc (pcAt_of_inv hf.apart hf.nw hs.inv hj) (by omega)
      (R8 := BitVec.ofNat 64 (16384 * t)) (R9 := BitVec.ofNat 64 i)
      (fun s hs ↦ by
        rw [countAddr_succ]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega)
      hrsp hrcx hrax hr8 hr9 hr10 hs.fm hf.fnw hbuf (hf.apart_tot hj))
      fun st1 ⟨hpc1, hax1, hk1, hdf1, hmem1⟩ ↦ ?_
    have hmem1' : st1.data.dmem = slotScan C.tot C.seg C.K (4096 * t + i) st.data.dmem := by
      refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
      rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
      exact hmem1 p
    have hmem1'' : st1.data.dmem = (List.range' (4096 * t) (i + 1)).foldl
        (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) d0 := by
      rw [hmem1', List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← hmem, Nat.one_mul]
      unfold taskAt
      rw [ite_eq_left hj]
    have hnext : countAddr C.tot C.seg (4096 * t + i) 0 + 4#64 =
        C.tot + BitVec.ofNat 64 (4 * (4096 * t + i + 1)) := by
      rw [countAddr_zero, BitVec.add_assoc, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
        ← BitVec.ofNat_add, Nat.mul_succ]
    have hend : (countAddr C.tot C.seg (4096 * t + i) 0 + 4#64 = reg st.data .rdx) ↔ n = 0 := by
      have hlen' := hlen
      rw [hnext, hrdx, add_ofNat_eq_iff (by omega) (by omega)]
      omega
    have hk1' : ∀ r ∈ [Reg64.rsi, .rdi, .rsp], reg st1.data r = reg st.data r :=
      fun r hr ↦ hk1 r (by revert hr; cases r <;> simp)
    by_cases hn0 : n = 0
    · subst hn0
      refine .done _ ⟨by rw [hpc1, ite_eq_left (hend.mpr rfl)], by rw [hmem1'', show i + 1 = len by omega],
        hk1', hdf1⟩
    rw [ite_eq_right (fun h ↦ hn0 (hend.mp h))] at hpc1
    -- `L682`: the next pc.
    have hs1 : ScanHyp R it C st1.data.dmem := by rw [hmem1']; exact hs.pass hf hj
    let env : Env := renv R st1.data [] [0]
    have hwf : env.WFRo := by
      refine Env.wf_of_ro (env := env) ⟨⟨hs1.fm, hf.fnw⟩, trivial⟩ ?_
      intro r r' b b' n n' hr _ h1 _
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show r ∈ [0] by simp; omega) hr
    have hrcx1 : reg st1.data .rcx = R + 528#64 := (hk1 .rcx (by simp)).trans hrcx
    have hrsp1 : reg st1.data .rsp = R := (hk1 .rsp (by simp)).trans hrsp
    have hm : Match env scanX st1.data := by
      refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp1, ?_, trivial⟩ trivial trivial trivial
      show reg st1.data .rcx = _
      rw [hrcx1]; exact (renv_ptr 528).symm
    have hlen1 : WordAt st1.data.dmem (R + 544#64) 8 C.K := by
      have e : C.vp + 16#64 = R + 544#64 := by rw [hf.vp, BitVec.add_assoc]; rfl
      exact e ▸ hs1.inv.env.len
    have hKv : (Sym.load 0 552 8).eval env = BitVec.ofNat 64 C.K :=
      renv_word (o := 544) hlen1
    have hK64 : C.K < 2 ^ 64 := by
      have := hlen1.2; have := GPowers.wordOf_lt st1.data.dmem (R + 544#64) 8; omega
    have c_k : cK0.eval env = false := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 552 8).eval env)
        ((Sym.load 0 552 8).eval env)) (BitVec.ofNat 64 0) = false
      rw [hKv]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      rw [ProverX64V3Clmul.Trace.eq_apply hK64 (by decide)]
      exact decide_eq_false hK
    obtain ⟨h9, h10, hmemX, hcx, hspX, hkX⟩ := sX_S
    refine walk_then hp sX_eq hwf ⟨trivial, trivial, trivial, trivial⟩ hpc1 hm ⟨?_, ?_, ?_, trivial⟩
    · rintro st' ⟨-, ⟨-, hc, -⟩, -⟩; rw [c_k] at hc; cases hc
    · rintro st' ⟨-, ⟨-, hc, -⟩, -⟩; rw [c_k] at hc; cases hc
    rintro st2 ⟨hm2, -, hpc2⟩
    have hk2 : ∀ r ∈ [Reg64.rax, .rdx, .rsi, .rdi, .r8], reg st2.data r = reg st1.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkX hr
    have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro hwf hmemX
    refine (scan_pcs hp hf hK hlen h0 n (i + 1) st2 (by omega) (by omega) hpc2
      (hd2.trans hmem1'') ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono fun st' ⟨g1, g2, g3, g4⟩ ↦
        ⟨g1, g2, fun r hr ↦ (g3 r hr).trans ?_, g4.trans (hm2.df.trans hdf1)⟩
    · rw [hk2 .rax (by simp), hax1, hnext, countAddr_zero, Nat.add_assoc]
    · rw [hk2 .rdx (by simp), hk1 .rdx (by simp), hrdx]
    · rw [hk2 .r8 (by simp), hk1 .r8 (by simp), hr8]
    · refine (hm2.regs .r9 _ h9).trans ?_
      show BinOp.apply .add .W64 (reg st1.data .r9) (BitVec.ofNat 64 1) = _
      rw [hk1 .r9 (by simp), hr9]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · exact (hm2.regs .r10 _ h10).trans hKv
    · exact (hm2.regs .rcx _ hcx).trans ((renv_ptr 528).trans hrcx1.symm |>.trans hrcx1)
    · exact (hm2.regs .rsp _ hspX).trans ((renv_rsp hrsp1).symm.trans hrsp1)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hk2 .rsi (by simp), hk1' .rsi (by simp)]
      · rw [hk2 .rdi (by simp), hk1' .rdi (by simp)]
      · exact ((hm2.regs .rsp _ hspX).trans (renv_rsp hrsp1).symm).trans (hk1' .rsp (by simp))


omit [Host] in
/-- Without segments, a task leaves memory as it is. -/
theorem countsTask_K0 (hf : ScanFix R cell C) (hK : C.K = 0) {d : DataMem} (h : ScanHyp R it C d)
    (t : Nat) : countsTask C.tot C.seg C.K C.P t d = d := by
  refine foldl_taskAt_id _ fun j _ hj ↦ ?_
  have hc0 : CountsApart C.tot C.seg 0 C.P cell := hK ▸ hf.apart
  have hm := h.inv.mapped j hj 0 (by omega)
  rw [hK]
  exact slotScan_zero hc0 hj hm

/-- **A task of the inline scan** (`L665` to `L664`): task `t`'s chunk's pcs' counts made serial. -/
theorem scan_task (hp : Placed code k) (hf : ScanFix R cell C) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 4080)) (h : ScanHyp R it C st.data.dmem) {t : Nat}
    (ht : t < (C.P + 4096 - 1) / 4096) (hrdi : reg st.data .rdi = BitVec.ofNat 64 t)
    (hrsi : reg st.data .rsi = R + 448#64) (hrsp : reg st.data .rsp = R) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 4076) ∧
      st'.data.dmem = countsTask C.tot C.seg C.K C.P t st.data.dmem ∧
      (∀ r ∈ [Reg64.rsi, .rdi, .rsp], reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc hrdi hrsi hrsp h ⊢
  subst hpc
  have henv := h.inv.env
  have hP64 : C.P < 2 ^ 64 := by
    have := henv.count.2; have := GPowers.wordOf_lt m.dmem (C.v + 16#64) 8; omega
  have hK64 : C.K < 2 ^ 64 := by
    have := henv.len.2; have := GPowers.wordOf_lt m.dmem (C.vp + 16#64) 8; omega
  have ht' : 4096 * t < C.P := by omega
  let vars : Nat → BitVec 64 := fun i ↦
    if i = 0 then BitVec.ofNat 64 (C.P / 4096) else BitVec.ofNat 64 (C.P % 4096)
  let env : Env := renv R m [] [] vars
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨h.fm, hf.fnw⟩, trivial⟩ ?_
    intro r r' b b' n n' _ hne h1 h2
    have h1' := (List.getElem?_eq_some_iff.mp h1).1
    have h2' := (List.getElem?_eq_some_iff.mp h2).1
    simp [env] at h1' h2'
    omega
  -- The frame's words the task reads.
  have fw : ∀ {a : BitVec 64} {o : Nat} {x : BitVec 64}, a = R + BitVec.ofNat 64 o →
      WordAt m.dmem a 8 x.toNat → (Sym.load 0 (o + 8) 8).eval env = x := fun ha hw ↦ by
    subst ha; rw [renv_word hw, ProverX64V3Clmul.Trace.ofNat_toNat']
  have fwN : ∀ {a : BitVec 64} {o v : Nat}, a = R + BitVec.ofNat 64 o →
      WordAt m.dmem a 8 v → (Sym.load 0 (o + 8) 8).eval env = BitVec.ofNat 64 v := fun ha hw ↦ by
    subst ha; exact renv_word hw
  have hv8 : C.v + 8#64 = R + BitVec.ofNat 64 1032 := by rw [hf.v, BitVec.add_assoc]; rfl
  have hv16 : C.v + 16#64 = R + BitVec.ofNat 64 1040 := by rw [hf.v, BitVec.add_assoc]; rfl
  have hvp16 : C.vp + 16#64 = R + BitVec.ofNat 64 544 := by rw [hf.vp, BitVec.add_assoc]; rfl
  have he8 : C.e + 8#64 = R + BitVec.ofNat 64 456 := by rw [hf.e, BitVec.add_assoc]; rfl
  have hW : (Sym.load 0 1040 8).eval env = 4096#64 := fwN hv8 henv.width
  have hN : (Sym.load 0 1048 8).eval env = BitVec.ofNat 64 C.P := fwN hv16 henv.count
  have hT : (Sym.load 0 1032 8).eval env = C.tot := fw hf.v henv.tot
  have hKv : (Sym.load 0 552 8).eval env = BitVec.ofNat 64 C.K := fwN hvp16 henv.len
  have hVw : (Sym.load 0 464 8).eval env = C.v := fw he8 henv.view
  have hRw : (Sym.load 0 456 8).eval env = C.r := fw hf.e henv.ref
  have hCw : (Sym.load 0 680 8).eval env = C.cv := fw hf.r henv.ref2
  have hVp : (Sym.load 0 672 8).eval env = C.vp := fw hf.cv henv.vec
  have ptr : ∀ o : Nat, (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval env = R + BitVec.ofNat 64 o :=
    fun o ↦ renv_ptr o
  have hm : Match env scanT m := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp, ?_, trivial⟩ trivial trivial
      ⟨?_, ?_, ?_, ?_, trivial⟩
    · show reg m .rsi = (Sym.ptr 0 ((448 + 8 : Nat) : Int)).eval env
      rw [hrsi, ptr]
    · show (Sym.load 0 464 8).eval env = (Sym.ptr 0 ((1024 + 8 : Nat) : Int)).eval env
      rw [hVw, ptr, hf.v]
    · show (Sym.load 0 456 8).eval env = (Sym.ptr 0 ((672 + 8 : Nat) : Int)).eval env
      rw [hRw, ptr, hf.r]
    · show (Sym.load 0 680 8).eval env = (Sym.ptr 0 ((664 + 8 : Nat) : Int)).eval env
      rw [hCw, ptr, hf.cv]
    · show (Sym.load 0 672 8).eval env = (Sym.ptr 0 ((528 + 8 : Nat) : Int)).eval env
      rw [hVp, ptr, hf.vp]
  have hrdi' : env.regs .rdi = BitVec.ofNat 64 t := hrdi
  have hv0 : env.vars 0 = BitVec.ofNat 64 (C.P / 4096) := rfl
  have hv1 : env.vars 1 = BitVec.ofNat 64 (C.P % 4096) := rfl
  -- After either `div`: the task's head, to its pcs.
  have tail : ∀ {i : Nat} {S S0 S1 S2 S3 S4 : SState} {s : MachineState},
      TaskWalk (run code cjt scanCuts i S) S0 S1 S2 S3 S4 → s.pc = Host.addrOf (k + i) →
      Match env S s.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 4076) ∧
        st'.data.dmem = countsTask C.tot C.seg C.K C.P t m.dmem ∧
        (∀ r ∈ [Reg64.rsi, .rdi, .rsp], reg st'.data r = reg m r) ∧ st'.data.df = m.df) s := by
    intro i S S0 S1 S2 S3 S4 s hw hpcs hms
    obtain ⟨hwalk, hm2, hsp2, hsi2, hk2, hm3, hsp3, hsi3, hk3, hax3, hdx3, hcx3, h83, h93, h103⟩ := hw
    have hnT : nTS.eval env = BitVec.ofNat 64 ((C.P + 4096 - 1) / 4096) := by
      show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (env.vars 0) (BitVec.ofNat 64 18446744073709551615))
        (if CmpOp.apply .ult .W64 (env.vars 1) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1
          else BitVec.ofNat 64 0) = _
      rw [hv0, hv1]
      exact GPowers.cnt_apply hP64
    have hW' : env.load 0 1040 8 = 4096#64 := hW
    have hN' : env.load 0 1048 8 = BitVec.ofNat 64 C.P := hN
    have hT' : env.load 0 1032 8 = C.tot := hT
    have hK' : env.load 0 552 8 = BitVec.ofNat 64 C.K := hKv
    have c_past : cPast.eval env = false := by
      show (!CmpOp.apply .ult .W64 (env.regs .rdi) (nTS.eval env)) = false
      rw [hrdi', hnT, GPowers.ult_ofNat (by omega) (by omega), decide_eq_true ht]
      rfl
    have hoffM : offT.eval env = BinOp.apply .mul .W64 4096#64 (BitVec.ofNat 64 t) := by
      show BinOp.apply .mul .W64 (env.load 0 1040 8) (env.regs .rdi) = _
      rw [hW', hrdi']
    have hoff : offT.eval env = BitVec.ofNat 64 (4096 * t) := by
      rw [hoffM]; exact FinishCounts.mul4096_apply t
    have c_empty : cEmptyT.eval env = false := by
      show CmpOp.apply .eq .W64 (env.load 0 1048 8) (offT.eval env) = false
      rw [hN', hoff, ProverX64V3Clmul.Trace.eq_apply hP64 (by omega)]
      exact decide_eq_false (by omega)
    have c_k : cK0.eval env = decide (C.K = 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 0 552 8) (env.load 0 552 8))
        (BitVec.ofNat 64 0) = _
      rw [hK', show BinOp.apply .and .W64 (BitVec.ofNat 64 C.K) (BitVec.ofNat 64 C.K) =
        BitVec.ofNat 64 C.K by simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]]
      exact ProverX64V3Clmul.Trace.eq_apply hK64 (by decide)
    have hlen : lenT.eval env = BitVec.ofNat 64 (min (C.P - 4096 * t) 4096) := by
      show (if !(CmpOp.apply .ult .W64 (BinOp.apply .sub .W64 (env.load 0 1048 8) (offT.eval env))
        (env.load 0 1040 8)) then env.load 0 1040 8
        else BinOp.apply .sub .W64 (env.load 0 1048 8) (offT.eval env)) = _
      rw [hN', hW', hoffM]
      exact GPowers.len_apply hP64 ht'
    have hptr : ptrT.eval env = C.tot + BitVec.ofNat 64 (4 * (4096 * t)) := by
      show BinOp.apply .add .W64 (env.load 0 1032 8) (BinOp.apply .shl .W64 (offT.eval env)
        (BitVec.ofNat 64 2)) = _
      rw [hT', hoff, FinishCounts.shl2_apply]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hend : endT.eval env =
        C.tot + BitVec.ofNat 64 (4 * (4096 * t + min (C.P - 4096 * t) 4096)) := by
      show BinOp.apply .add .W64 (ptrT.eval env) (BinOp.apply .mul .W64 (lenT.eval env)
        (BitVec.ofNat 64 4)) = _
      rw [hptr, hlen, FinishCounts.mul4_apply]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
    have hchunk : countsTask C.tot C.seg C.K C.P t m.dmem =
        (List.range' (4096 * t) (min (C.P - 4096 * t) 4096)).foldl
          (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) m.dmem := by
      simp only [countsTask, rangeTask, chunkLo, chunkHi]
      rw [Nat.mul_comm t 4096, show min ((t + 1) * 4096) C.P - 4096 * t = min (C.P - 4096 * t) 4096
        by omega]
    have hrsiE : (Sym.ptr 0 ((448 + 8 : Nat) : Int)).eval env = reg m .rsi := by rw [ptr, hrsi]
    have hrspE : (Sym.ptr 0 8).eval env = reg m .rsp := (renv_rsp hrsp).symm
    refine walk_then hp hwalk hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hpcs hms
      ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_past] at hc; cases hc
    · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_empty] at hc; cases hc
    · rintro st' ⟨hm', ⟨hc, -⟩, hpc'⟩
      rw [c_k] at hc
      have hK0 : C.K = 0 := of_decide_eq_true hc
      refine .done _ ⟨hpc', by rw [hm'.dmem_eq_ro hwf hm2, countsTask_K0 hf hK0 h]; rfl, fun r hr ↦ ?_, hm'.df⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact (hm'.regs .rsi _ hsi2).trans hrsiE
      · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk2 (by simp)
      · exact (hm'.regs .rsp _ hsp2).trans hrspE
    · rintro st' ⟨hm', ⟨hc, -⟩, hpc'⟩
      have hK : C.K ≠ 0 := by
        simp only [SBool.eval, c_k] at hc
        simpa using hc
      have hd' : st'.data.dmem = m.dmem := hm'.dmem_eq_ro hwf hm3
      have hkr : ∀ r ∈ [Reg64.rsi, .rdi, .rsp], reg st'.data r = reg m r := fun r hr ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact (hm'.regs .rsi _ hsi3).trans hrsiE
        · exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hk3 (by simp)
        · exact (hm'.regs .rsp _ hsp3).trans hrspE
      refine (scan_pcs hp hf hK (t := t) (len := min (C.P - 4096 * t) 4096) (by omega) h
        (min (C.P - 4096 * t) 4096) 0 st' (by omega) (by omega) hpc'
        (by rw [hd']; rfl) ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono
        fun st'' ⟨g1, g2, g3, g4⟩ ↦ ⟨g1, g2.trans hchunk.symm,
          fun r hr ↦ (g3 r hr).trans (hkr r hr), g4.trans hm'.df⟩
      · refine (hm'.regs .rax _ hax3).trans ?_
        rw [hptr]
        simp [countAddr]
      · exact (hm'.regs .rdx _ hdx3).trans hend
      · refine (hm'.regs .r8 _ h83).trans ?_
        show BinOp.apply .shl .W64 (reg m .rdi) (BitVec.ofNat 64 14) = _
        rw [hrdi]
        exact FinishCounts.shl14_apply t
      · exact (hm'.regs .r9 _ h93).trans rfl
      · exact (hm'.regs .r10 _ h103).trans hKv
      · exact (hm'.regs .rcx _ hcx3).trans (hVp.trans hf.vp)
      · exact (hm'.regs .rsp _ hsp3).trans (hrspE.trans hrsp)
    · rintro st' ⟨-, ⟨-, hc2, hc3, -⟩, -⟩
      simp only [SBool.eval, hc3] at hc2
      cases hc2
    · rintro st' ⟨-, ⟨-, hc2, hc3, -⟩, -⟩
      simp only [SBool.eval, hc3] at hc2
      cases hc2
  obtain ⟨hax1, hdx1, h101, hax2, hdx2, h102⟩ := sT_S
  have c_w : cWid0.eval env = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 0 1040 8) (env.load 0 1040 8))
      (BitVec.ofNat 64 0) = false
    rw [show env.load 0 1040 8 = 4096#64 from hW]
    decide
  have c_sm : cSm.eval env = decide (C.P < 2 ^ 32) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (BinOp.apply .or .W64 (env.load 0 1048 8)
      (env.load 0 1040 8)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = _
    rw [show env.load 0 1048 8 = BitVec.ofNat 64 C.P from hN, show env.load 0 1040 8 = 4096#64 from hW]
    exact GPowers.shr_or_eq_zero hP64
  refine walk_then hp sT_eq hwf (by simp [AllOf, Stop.RetOk]) rfl hm ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc, -⟩, -⟩; rw [c_w] at hc; cases hc
  · rintro ⟨d1, pc1⟩ ⟨hm1, ⟨hc1, -⟩, hpc1⟩
    simp only [Stop.Ok] at hpc1
    subst hpc1
    rw [c_sm] at hc1
    have h32 : C.P < 2 ^ 32 := of_decide_eq_true hc1
    have hra : reg d1 .rax = UnOp.apply .trunc .W32 (BitVec.ofNat 64 C.P) :=
      (hm1.regs .rax _ hax1).trans (by
        show UnOp.apply .trunc .W32 (env.load 0 1048 8) = _
        rw [show env.load 0 1048 8 = BitVec.ofNat 64 C.P from hN])
    have hr10 : reg d1 .r10 = BitVec.ofNat 64 4096 := (hm1.regs .r10 _ h101).trans hW
    obtain ⟨hq, hrm⟩ := GPowers.div32_apply C.P h32
    refine Eventually.bind (step_div (Or.inl rfl) (r := .r10) (i := 0) (j := 1)
      (run_infix hp sT_div.1) hm1 (by rw [hm1.regs .rdx _ hdx1]; rfl)
      (by rw [show d1.regs.get64 .r10 = reg d1 .r10 from rfl, hr10]; decide)
      (by show vars 0 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .r10 = reg d1 .r10 from rfl, hra, hr10]; exact hq.symm)
      (by show vars 1 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .r10 = reg d1 .r10 from rfl, hra, hr10]; exact hrm.symm))
      fun s ⟨hps, hms⟩ ↦ tail sT32_walk (by rw [hps, Nat.add_assoc]) hms
  · rintro ⟨d1, pc1⟩ ⟨hm1, ⟨hc1, -⟩, hpc1⟩
    simp only [Stop.Ok] at hpc1
    subst hpc1
    rw [c_sm] at hc1
    have hra : reg d1 .rax = BitVec.ofNat 64 C.P := (hm1.regs .rax _ hax2).trans hN
    have hr10 : reg d1 .r10 = BitVec.ofNat 64 4096 := (hm1.regs .r10 _ h102).trans hW
    obtain ⟨hq, hrm⟩ := GPowers.div64_apply C.P hP64
    refine Eventually.bind (step_div (Or.inr rfl) (r := .r10) (i := 0) (j := 1)
      (run_infix hp sT_div.2) hm1 (by rw [hm1.regs .rdx _ hdx2]; rfl)
      (by rw [show d1.regs.get64 .r10 = reg d1 .r10 from rfl, hr10]; decide)
      (by show vars 0 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .r10 = reg d1 .r10 from rfl, hra, hr10]; exact hq.symm)
      (by show vars 1 = _; rw [show d1.regs.get64 .rax = reg d1 .rax from rfl,
            show d1.regs.get64 .r10 = reg d1 .r10 from rfl, hra, hr10]; exact hrm.symm))
      fun s ⟨hps, hms⟩ ↦ tail sT64_walk (by rw [hps, Nat.add_assoc]) hms


omit [Host] in
theorem ScanHyp.tasks (hf : ScanFix R cell C) :
    ∀ (l : List Nat) {d : DataMem}, ScanHyp R it C d →
      ScanHyp R it C (l.foldl (fun d t ↦ countsTask C.tot C.seg C.K C.P t d) d)
  | [], _, h => h
  | t :: l, _, h => by
    rw [List.foldl_cons]
    exact ScanHyp.tasks hf l (h.task hf t)

omit [Host] in
/-- The frame's environment of the scan's walks, the frame alone. -/
theorem frame_wf {m : MachineData} (hfm : Mapped m.dmem (R - 8#64) 2456) (hfnw : NoWrap (R - 8#64) 2456)
    (vars : Nat → BitVec 64) : (renv R m [] [] vars).WFRo := by
  refine Env.wf_of_ro (env := renv R m [] [] vars) ⟨⟨hfm, hfnw⟩, trivial⟩ ?_
  intro r r' b b' n n' _ hne h1 h2
  have h1' := (List.getElem?_eq_some_iff.mp h1).1
  have h2' := (List.getElem?_eq_some_iff.mp h2).1
  simp at h1' h2'
  omega

/-- **The task loop** (`L665` to `L731`): from task `t`, the tasks to the last run in order. -/
theorem scan_tasks (hp : Placed code k) (hf : ScanFix R cell C) {d0 : DataMem} (h0 : ScanHyp R it C d0) :
    ∀ n t (st : MachineState), t + n = (C.P + 4096 - 1) / 4096 → 0 < n →
      st.pc = Host.addrOf (k + 4080) →
      st.data.dmem = (List.range t).foldl (fun d t ↦ countsTask C.tot C.seg C.K C.P t d) d0 →
      reg st.data .rdi = BitVec.ofNat 64 t → reg st.data .rsi = R + 448#64 → reg st.data .rsp = R →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 4567) ∧
        st'.data.dmem = tasksRun (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096) d0 ∧
        reg st'.data .rsp = R ∧ reg st'.data .rax = it ∧ st'.data.df = st.data.df) st
  | 0, _, _, _, h, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | n + 1, t, st, hn, _, hpc, hmem, hrdi, hrsi, hrsp => by
    have hs : ScanHyp R it C st.data.dmem := by rw [hmem]; exact h0.tasks hf _
    refine Eventually.bind (scan_task hp hf hpc hs (by omega) hrdi hrsi hrsp)
      fun st1 ⟨hpc1, hd1, hk1, hdf1⟩ ↦ ?_
    have hmem1 : st1.data.dmem =
        (List.range (t + 1)).foldl (fun d t ↦ countsTask C.tot C.seg C.K C.P t d) d0 := by
      rw [hd1, hmem, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hs1 : ScanHyp R it C st1.data.dmem := by rw [hd1]; exact hs.task hf t
    have hrdi1 : reg st1.data .rdi = BitVec.ofNat 64 t := (hk1 .rdi (by simp)).trans hrdi
    have hrsp1 : reg st1.data .rsp = R := (hk1 .rsp (by simp)).trans hrsp
    let env : Env := renv R st1.data [] []
    have hwf : env.WFRo := frame_wf hs1.fm hf.fnw _
    have hm : Match env scanFr st1.data :=
      match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp1, trivial⟩ trivial trivial trivial
    have hnTv : (Sym.load 0 88 8).eval env = BitVec.ofNat 64 ((C.P + 4096 - 1) / 4096) :=
      renv_word (o := 80) hs1.nT
    have hnT64 : (C.P + 4096 - 1) / 4096 < 2 ^ 64 := by
      have := hs1.nT.2; have := GPowers.wordOf_lt st1.data.dmem (R + 80#64) 8; omega
    have c_last : cLast.eval env = decide (n = 0) := by
      show CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (reg st1.data .rdi) (BitVec.ofNat 64 1))
        ((Sym.load 0 88 8).eval env) = _
      rw [hrdi1, hnTv, ProverX64V3Clmul.Trace.add_ofNat_apply,
        ProverX64V3Clmul.Trace.eq_apply (by omega) hnT64]
      simp only [decide_eq_decide]
      omega
    obtain ⟨hs0, hax0, hm0, hs1', hdi1, hm1', hk1'⟩ := sN_S
    refine walk_then hp sN_eq hwf ⟨trivial, trivial, trivial⟩ hpc1 hm ⟨?_, ?_, trivial⟩
    · rintro st2 ⟨hm2, ⟨hc, -⟩, hpc2⟩
      rw [c_last] at hc
      obtain rfl : n = 0 := of_decide_eq_true hc
      refine .done _ ⟨hpc2, ?_, (hm2.regs .rsp _ hs0).trans ((renv_rsp hrsp1).symm.trans hrsp1),
        (hm2.regs .rax _ hax0).trans ?_, hm2.df.trans hdf1⟩
      · rw [hm2.dmem_eq_ro hwf hm0]
        show st1.data.dmem = _
        rw [hmem1, show t + 1 = (C.P + 4096 - 1) / 4096 by omega]
        rfl
      · rw [renv_word (o := 64) hs1.itW, ProverX64V3Clmul.Trace.ofNat_toNat']
    · rintro st2 ⟨hm2, ⟨hc, -⟩, hpc2⟩
      rw [c_last] at hc
      have hn0 : n ≠ 0 := of_decide_eq_false hc
      have hd2 : st2.data.dmem = st1.data.dmem := hm2.dmem_eq_ro hwf hm1'
      refine (scan_tasks hp hf h0 n (t + 1) st2 (by omega) (by omega) hpc2 (hd2.trans hmem1) ?_ ?_
        ((hm2.regs .rsp _ hs1').trans ((renv_rsp hrsp1).symm.trans hrsp1))).mono
        fun st' ⟨g1, g2, g3, g4, g5⟩ ↦ ⟨g1, g2, g3, g4, g5.trans (hm2.df.trans hdf1)⟩
      · refine (hm2.regs .rdi _ hdi1).trans ?_
        show BinOp.apply .add .W64 (reg st1.data .rdi) (BitVec.ofNat 64 1) = _
        rw [hrdi1, ProverX64V3Clmul.Trace.add_ofNat_apply]
      · exact (reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hk1' (by simp)).trans
          ((hk1 .rsi (by simp)).trans hrsi)

/-- **The inline scan** (`L662` to `L731`): from `L662`, R14 the count `P`, every task of the
count pass run in order; at `L731`, RAX `IN_TASK`'s address. -/
theorem scan_spec (hp : Placed code k) (hf : ScanFix R cell C) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 4070)) (h : ScanHyp R it C st.data.dmem)
    (hr14 : reg st.data .r14 = BitVec.ofNat 64 C.P) (hrsp : reg st.data .rsp = R) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 4567) ∧
      st'.data.dmem = tasksRun (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096)
        st.data.dmem ∧
      reg st'.data .rsp = R ∧ reg st'.data .rax = it ∧ st'.data.df = st.data.df) st := by
  have hP64 : C.P < 2 ^ 64 := by
    have := h.inv.env.count.2; have := GPowers.wordOf_lt st.data.dmem (C.v + 16#64) 8; omega
  let env : Env := renv R st.data [] []
  have hwf : env.WFRo := frame_wf h.fm hf.fnw _
  have hm : Match env scanFr st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨renv_rsp hrsp, trivial⟩ trivial trivial trivial
  have c_p : cP0.eval env = decide (C.P = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data .r14) (reg st.data .r14))
      (BitVec.ofNat 64 0) = _
    rw [hr14, show BinOp.apply .and .W64 (BitVec.ofNat 64 C.P) (BitVec.ofNat 64 C.P) =
      BitVec.ofNat 64 C.P by simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]]
    exact ProverX64V3Clmul.Trace.eq_apply hP64 (by decide)
  obtain ⟨hs0, hax0, hm0, hs1, hsi1, hdi1, hm1⟩ := sI_S
  refine walk_then hp sI_eq hwf ⟨trivial, trivial, trivial⟩ hpc hm ⟨?_, ?_, trivial⟩
  · rintro st2 ⟨hm2, ⟨hc, -⟩, hpc2⟩
    rw [c_p] at hc
    have hP0 : C.P = 0 := of_decide_eq_true hc
    refine .done _ ⟨hpc2, ?_, (hm2.regs .rsp _ hs0).trans ((renv_rsp hrsp).symm.trans hrsp),
      (hm2.regs .rax _ hax0).trans ?_, hm2.df⟩
    · rw [hm2.dmem_eq_ro hwf hm0, hP0]
      rfl
    · rw [renv_word (o := 64) h.itW, ProverX64V3Clmul.Trace.ofNat_toNat']
  · rintro st2 ⟨hm2, ⟨hc, -⟩, hpc2⟩
    rw [c_p] at hc
    have hP0 : C.P ≠ 0 := of_decide_eq_false hc
    have hd2 : st2.data.dmem = st.data.dmem := hm2.dmem_eq_ro hwf hm1
    have hdata : WordAt st.data.dmem (R + 704#64) 8 (R + 448#64).toNat := by
      have := h.inv.env.data
      rw [hf.data, hf.e] at this
      exact this
    refine (scan_tasks hp hf h ((C.P + 4096 - 1) / 4096) 0 st2 (by omega) (by omega) hpc2
      (by rw [hd2]; rfl) ((hm2.regs .rdi _ hdi1).trans rfl) ?_
      ((hm2.regs .rsp _ hs1).trans ((renv_rsp hrsp).symm.trans hrsp))).mono
      fun st' ⟨g1, g2, g3, g4, g5⟩ ↦ ⟨g1, g2, g3, g4, g5.trans hm2.df⟩
    refine (hm2.regs .rsi _ hsi1).trans ?_
    rw [renv_word (o := 704) hdata, ProverX64V3Clmul.Trace.ofNat_toNat']

end

end

end ProverX64V3Clmul.Pool.FinishCall.Cnt

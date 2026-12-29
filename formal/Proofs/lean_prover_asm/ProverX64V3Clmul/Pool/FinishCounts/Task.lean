module

public import ProverX64V3Clmul.Pool.FinishCounts.Head

/-!
# A task of the count pass (x86-64)

`task_spec`: from the task loop's head (`L2`, `b4`) at task `t` below `⌈P / 4096⌉`, with the job's
invariant `CountsInv`, the trampoline makes the counts of the pcs of task `t`'s chunk serial
(`countsTask`) and reaches the task loop's end (`L21`, `b3`), RSI, RSP, R8 and the direction flag
unchanged.

The head (`head_spec`) ends the task at once when there is no segment (`K = 0`; then each pc's
pass rewrites its total with its own bytes, `slotScan_zero`), else it reaches the pc loop (`pcs`):
each pc's pass (`pc_spec`), then the next pc (`L11`, `b24`, and `b25`) or the end of the chunk.
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.FinishClosure2Closure0
open ProverAsm.Runtime (EnvIn exec_atIn roIn rwIn bytes_words inRange_add_ofNat)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll add_ofNat_eq_iff)
open ProverAsm.Runtime (WordAt wordOf u32Byte countAddr slotNew slotScan slotReg CountsApart
  CountsLayout CountsNoWrap CountsInv FinishCountsEnvAt get?_slotScan slots_taskRegions taskAt
  countsTask rangeTask chunkLo chunkHi)

public section

/-! ## Memory -/

/-- A byte of a `u32` read from memory is the byte there. -/
theorem u32Byte_wordOf (d : DataMem) (a : BitVec 64) {i : Nat} (hi : i < 4) :
    u32Byte (wordOf d a 4) i = (d.get? (a + BitVec.ofNat 64 i)).getD 0 := by
  apply UInt8.toNat_inj.mp
  have h0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  have h1 := ((d.get? (a + BitVec.ofNat 64 1)).getD 0).toNat_lt
  have h2 := ((d.get? (a + BitVec.ofNat 64 2)).getD 0).toNat_lt
  have h3 := ((d.get? (a + BitVec.ofNat 64 3)).getD 0).toNat_lt
  simp only [u32Byte, UInt8.toNat_ofNat', wordOf, List.range_succ, List.range_zero,
    List.nil_append, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil] at h0 h1 h2 h3 ⊢
  interval_cases i <;> simp only [Nat.pow_zero, Nat.reducePow, Nat.div_one] <;> omega

section
variable {tot : BitVec 64} {seg : Nat → BitVec 64} {K P : Nat} {cell : BitVec 64}

/-- A pc's pass writes only its words, and mapped memory stays mapped. -/
theorem kept_slotScan (hc : CountsApart tot seg K P cell) {j : Nat} (hj : j < P) (d : DataMem) :
    Kept d (slotScan tot seg K j d) := fun p hp ↦ by
  by_cases hr : slotReg tot seg K j p
  · obtain ⟨q, _, hq, _, hpq⟩ := hr
    rw [get?_slotScan hc hj d (by omega) hpq]
    rfl
  · rw [(slots_taskRegions hc).writes j hj d p hr]
    exact hp

/-- **Without segments**, a pc's pass rewrites its total with its own bytes. -/
theorem slotScan_zero (hc : CountsApart tot seg 0 P cell) {j : Nat} (hj : j < P) {d : DataMem}
    (hm : Mapped d (countAddr tot seg j 0) 4) : slotScan tot seg 0 j d = d := by
  refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
  rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
  by_cases hr : slotReg tot seg 0 j p
  · obtain ⟨q, _, hq, _, hpq⟩ := hr
    obtain rfl : q = 0 := by omega
    have hi : (p - countAddr tot seg j 0).toNat < 4 := hpq
    have hpa : countAddr tot seg j 0 + BitVec.ofNat 64 (p - countAddr tot seg j 0).toNat = p := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [get?_slotScan hc hj d (by omega) hpq, slotNew_zero, pre,
      show csum (fun q ↦ wordOf d (countAddr tot seg j (q + 1)) 4) 0 = 0 from rfl, Nat.add_zero,
      u32Byte_wordOf d _ hi, hpa]
    have := hm _ hi
    rw [hpa] at this
    revert this
    cases d.get? p <;> simp
  · exact (slots_taskRegions hc).writes j hj d p hr

/-- Passes that each leave memory as it is leave it as it is. -/
theorem foldl_taskAt_id {f : Nat → DataMem → DataMem} {n : Nat} {d : DataMem} :
    ∀ l : List Nat, (∀ j ∈ l, j < n → f j d = d) →
      l.foldl (fun d j ↦ taskAt f n j d) d = d
  | [], _ => rfl
  | j :: l, h => by
    rw [List.foldl_cons, show taskAt f n j d = d by
      unfold taskAt
      split
      · exact h j List.mem_cons_self (by assumption)
      · rfl]
    exact foldl_taskAt_id l fun j' hj' ↦ h j' (List.mem_cons_of_mem _ hj')

end

/-- A pc's pass keeps the job's invariant. -/
theorem inv_slotScan {C : CountsLayout} {cell : BitVec 64}
    (hc : CountsApart C.tot C.seg C.K C.P cell) {d : DataMem} (h : CountsInv C d) {j : Nat}
    (hj : j < C.P) : CountsInv C (slotScan C.tot C.seg C.K j d) :=
  h.of_reads (kept_slotScan hc hj d) fun p hp ↦
    (slots_taskRegions hc).writes j hj d p (h.apart p hp j hj)

/-- What a pc's pass needs, from the job's invariant. -/
theorem pcAt_of_inv {C : CountsLayout} {cell : BitVec 64}
    (hc : CountsApart C.tot C.seg C.K C.P cell) (hnw : CountsNoWrap C) {d : DataMem}
    (h : CountsInv C d) {j : Nat} (hj : j < C.P) : PcAt C.tot C.seg C.K C.P j cell C.sp d where
  apart := hc
  lt := hj
  spNW := hnw.sp
  segw := h.env.seg
  cntM := h.mapped j hj
  cntNW := hnw.count j hj
  segApart q hq s hs p hp hs' :=
    h.apart p ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs, rfl⟩)))))), hs'⟩ j hj
      ⟨q, Nat.zero_le _, by omega, hq, hp⟩

theorem countAddr_zero (tot : BitVec 64) (seg : Nat → BitVec 64) (j : Nat) :
    countAddr tot seg j 0 = tot + BitVec.ofNat 64 (4 * j) := by
  simp [countAddr]

theorem countAddr_succ (tot : BitVec 64) (seg : Nat → BitVec 64) (j s : Nat) :
    countAddr tot seg j (s + 1) = seg s + BitVec.ofNat 64 (4 * j) := by
  simp [countAddr]

/-! ## The pc loop -/

variable [Host] {k : Nat} {Rd Wr : BitVec 64 → Prop}

section
variable {C : CountsLayout} {cell : BitVec 64}

/-- **The pc loop**: from pc `i` of task `t`'s chunk of `len` pcs at `L14`, the passes of the pcs
to the chunk's end, then `L21`. -/
theorem pcs (hp : Placed code k) (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hnw : CountsNoWrap C) (hK : C.K ≠ 0) {t len : Nat} (hlen : 4096 * t + len ≤ C.P)
    (hrd : ∀ p, C.Reads p → Rd p)
    (hwr : ∀ j, 4096 * t ≤ j → j < 4096 * t + len → ∀ p, slotReg C.tot C.seg C.K j p → Rd p ∧ Wr p)
    {d0 : DataMem} :
    ∀ n i (st : MachineState), i + n = len → 0 < n →
      st.pc = Host.addrOf (k + b14Offset) → CountsInv C st.data.dmem →
      st.data.dmem = (List.range' (4096 * t) i).foldl
        (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) d0 →
      reg st.data .rax = countAddr C.tot C.seg (4096 * t + i) 0 → reg st.data .rdx = C.vp →
      reg st.data .rdi = C.tot + BitVec.ofNat 64 (4 * (4096 * t + len)) →
      reg st.data .r9 = BitVec.ofNat 64 (16384 * t) → reg st.data .r10 = BitVec.ofNat 64 i →
      reg st.data .r11 = BitVec.ofNat 64 C.K →
      Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
        st'.data.dmem = (List.range' (4096 * t) len).foldl
          (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) d0 ∧
        (∀ r ∈ headKept, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df) st
  | 0, _, _, _, h, _, _, _, _, _, _, _, _, _ => absurd h (Nat.lt_irrefl 0)
  | n + 1, i, st, hin, _, hpc, hinv, hmem, hrax, hrdx, hrdi, hr9, hr10, hr11 => by
    have hj : 4096 * t + i < C.P := by omega
    have htot := hnw.tot
    refine Eventually.bindR (pc_spec hp hpc (pcAt_of_inv hc hnw hinv hj) (by omega) hrax hrdx hr9 hr10 hr11
      (fun s hs ↦ by
        rw [countAddr_succ]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
        omega)
      hinv.env.buf hinv.env.len hnw.vec (reads_vec hrd)
      (fun s hs i hi ↦ hrd _ ⟨_, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨s, hs, rfl⟩)))))),
        inRange_add_ofNat _ hi (by decide)⟩)
      fun q hq b hb ↦ hwr (4096 * t + i) (by omega) (by omega) _
        ⟨q, Nat.zero_le _, by omega, hq, inRange_add_ofNat _ (n := 4) hb (by decide)⟩) fun st1 ⟨hpc1, hk1, hdf1, hmem1⟩ ↦ ?_
    have hmem1' : st1.data.dmem = slotScan C.tot C.seg C.K (4096 * t + i) st.data.dmem := by
      refine Std.ExtHashMap.ext_getElem? fun p ↦ ?_
      rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
      exact hmem1 p
    have hinv1 : CountsInv C st1.data.dmem := hmem1' ▸ inv_slotScan hc hinv hj
    have hmem1'' : st1.data.dmem = (List.range' (4096 * t) (i + 1)).foldl
        (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) d0 := by
      rw [hmem1', List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ← hmem, Nat.one_mul]
      unfold taskAt
      rw [ite_eq_left hj]
    -- `L11` (`b24`): the next pc's total, or the chunk's end.
    refine run_free (at_code hp b24_in_code (by decide)) p24.run
      (fun _ h ↦ by rw [p24_out.1] at h; cases h) p24_out.2.2.2 hpc1 fun st2 hr2 hd2 hdf2 hp2 ↦ ?_
    obtain ⟨hx24, hrax24, hk24, -⟩ := p24_out
    rw [hx24] at hp2
    have hk2 : ∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r10, .r11, .r12,
        .r13, .r14, .r15], reg st2.data r = reg st1.data r := fun r hr ↦ reg_of_keepsAll hr2 hk24 hr
    have hrax1 : reg st1.data .rax = C.tot + BitVec.ofNat 64 (4 * (4096 * t + i)) :=
      (hk1 .rax (by simp [pcKept])).trans (hrax.trans (countAddr_zero _ _ _))
    have hnext : (Sym.bin .add .W64 (.lit 4) (.reg .rax)).eval (Env.ofMachine st1.data []) =
        C.tot + BitVec.ofNat 64 (4 * (4096 * t + i + 1)) := by
      simp only [Sym.eval, Env.ofMachine_regs, BinOp.apply, low_W64, ext_W64]
      rw [show st1.data.regs.get64 .rax = _ from hrax1, BitVec.add_comm, BitVec.add_assoc,
        ← BitVec.ofNat_add, Nat.mul_succ]
    have hrdi1 : reg st1.data .rdi = C.tot + BitVec.ofNat 64 (4 * (4096 * t + len)) :=
      (hk1 .rdi (by simp [pcKept])).trans hrdi
    have hcond : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.reg .rax)) (.reg .rdi)).eval
        (Env.ofMachine st1.data []) = decide (n = 0) := by
      show CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.lit 4) (.reg .rax)).eval
        (Env.ofMachine st1.data [])) (st1.data.regs.get64 .rdi) = _
      rw [hnext, show st1.data.regs.get64 .rdi = _ from hrdi1]
      simp only [CmpOp.apply, low_W64]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, add_ofNat_eq_iff (by omega) (by omega)]
      omega
    have hk21 : ∀ r ∈ headKept, reg st2.data r = reg st.data r := fun r hr ↦
      (hk2 r (by revert hr; cases r <;> simp [headKept])).trans
        (hk1 r (by revert hr; cases r <;> simp [headKept, pcKept]))
    by_cases hn0 : n = 0
    · subst hn0
      have hp2' := pc_cond_true hp2 (by rw [hcond]; rfl)
      refine .done _ ⟨hp2'.trans (hp.label label_21_at), ?_, hk21, hdf2.trans hdf1⟩
      rw [hd2, hmem1'', show i + 1 = len by omega]
    have hp2' := pc_cond_false hp2 (by rw [hcond]; exact decide_eq_false hn0)
    rw [Nat.add_assoc, b24_next] at hp2'
    -- `b25`: the next pc, at `L14`.
    let env : Env := { Env.ofMachine st2.data [(C.vp + 8#64, 16)] with roRegions := [0] }
    have hinv2 : CountsInv C st2.data.dmem := hd2 ▸ hinv1
    have hwf : env.WFRo := by
      refine Env.wf_of_ro (env := env) ⟨⟨mapped16 hinv2.env.buf.1
        (by rw [BitVec.add_assoc]; exact hinv2.env.len.1), hnw.vec⟩, trivial⟩ ?_
      intro r r' b b' n n' hr _ h1 _
      have : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show r ∈ [0] by simp; omega) hr
    have hrdx2 : reg st2.data .rdx = C.vp :=
      (hk2 .rdx (by simp)).trans ((hk1 .rdx (by simp [pcKept])).trans hrdx)
    have hm : Match env kS0 st2.data := by
      refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
      show reg st2.data .rdx = C.vp + 8#64 + BitVec.ofInt 64 (-8)
      rw [hrdx2, BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide,
        BitVec.add_zero]
    obtain ⟨hx25, hr1025, hr1125, hrdx25, hk25, hm25⟩ := p25_out
    refine exec_atIn (at_code hp b25_in_code (by decide)) p25.run hwf
      (EnvIn.of ⟨roIn (ro := [0]) (by decide) (reads_vec hrd), trivial⟩)
      (fun _ h ↦ by rw [hx25] at h; cases h) hp2' hm fun st3 hm3 hp3 ↦ ?_
    rw [hx25] at hp3
    have hK3 : (Sym.load 0 8 8).eval env = BitVec.ofNat 64 C.K := by
      simp only [Sym.eval]
      rw [load_eq_wordOf, show env.base 0 + BitVec.ofNat 64 8 = C.vp + 16#64 by
        show C.vp + 8#64 + 8#64 = _
        rw [BitVec.add_assoc]
        rfl]
      exact congrArg (BitVec.ofNat 64) hinv2.env.len.2
    have hp3' := pc_cond_true hp3 (by
      show (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 8 8).eval env)
        ((Sym.load 0 8 8).eval env)) (BitVec.ofNat 64 0))) = true
      rw [hK3]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, CmpOp.apply, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      have := hinv2.env.len.2
      have := GPowers.wordOf_lt st2.data.dmem (C.vp + 16#64) 8
      omega)
    rw [show Kraken.label! label_14 = Host.addrOf (k + b14Offset) from hp.label label_14_at]
      at hp3'
    have hk3 : ∀ r ∈ [Reg64.rax, .rbx, .rcx, .rsi, .rdi, .rsp, .rbp, .r8, .r9, .r12, .r13, .r14,
        .r15], reg st3.data r = reg st2.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm3.regs r v h) hk25 hr
    refine (pcs hp hc hnw hK hlen hrd hwr n (i + 1) st3 (by omega) (by omega) hp3'
      (hm3.dmem_eq_ro hwf hm25 ▸ hinv2) ((hm3.dmem_eq_ro hwf hm25).trans (hd2.trans hmem1''))
      ?_ ?_ ?_ ?_ ?_ ?_).monoR fun st' ⟨h1, h2, h3, h4⟩ ↦
        ⟨h1, h2, fun r hr ↦ (h3 r hr).trans ((hk3 r (by revert hr; cases r <;> simp [headKept])).trans
          (hk21 r hr)), h4.trans (hm3.df.trans (hdf2.trans hdf1))⟩
    · refine (hk3 .rax (by simp)).trans ?_
      refine (hr2 _ _ hrax24).trans ?_
      rw [hnext, countAddr_zero, Nat.add_assoc]
    · refine (hm3.regs .rdx _ hrdx25).trans ?_
      show C.vp + 8#64 + BitVec.ofInt 64 (-8) = C.vp
      rw [BitVec.add_assoc, show 8#64 + BitVec.ofInt 64 (-8) = 0#64 by decide, BitVec.add_zero]
    · exact (hk3 .rdi (by simp)).trans ((hk2 .rdi (by simp)).trans hrdi1)
    · exact (hk3 .r9 (by simp)).trans ((hk2 .r9 (by simp)).trans
        ((hk1 .r9 (by simp [pcKept])).trans hr9))
    · refine (hm3.regs .r10 _ hr1025).trans ?_
      show BinOp.apply .add .W64 (reg st2.data .r10) (BitVec.ofNat 64 1) = _
      rw [(hk2 .r10 (by simp)).trans ((hk1 .r10 (by simp [pcKept])).trans hr10)]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · exact (hm3.regs .r11 _ hr1125).trans hK3

end

/-! ## A task -/

/-- **A task**: task `t`'s chunk's pcs' counts made serial. -/
theorem task_spec (hp : Placed code k) {C : CountsLayout} {cell : BitVec 64}
    (hc : CountsApart C.tot C.seg C.K C.P cell) (hnw : CountsNoWrap C) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b4Offset)) (hinv : CountsInv C st.data.dmem)
    (hr8 : reg st.data .r8 = C.e) {t : Nat} (hrsi : reg st.data .rsi = BitVec.ofNat 64 t)
    (ht : t < (C.P + 4096 - 1) / 4096) (hrd : ∀ p, C.Reads p → Rd p)
    (hwr : ∀ j, 4096 * t ≤ j → j < 4096 * t + min (C.P - 4096 * t) 4096 →
      ∀ p, slotReg C.tot C.seg C.K j p → Rd p ∧ Wr p) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b3Offset) ∧
      st'.data.dmem = countsTask C.tot C.seg C.K C.P t st.data.dmem ∧
      (∀ r ∈ headKept, reg st'.data r = reg st.data r) ∧ st'.data.df = st.data.df) st := by
  have hchunk : countsTask C.tot C.seg C.K C.P t st.data.dmem =
      (List.range' (4096 * t) (min (C.P - 4096 * t) 4096)).foldl
        (fun d j ↦ taskAt (slotScan C.tot C.seg C.K) C.P j d) st.data.dmem := by
    simp only [countsTask, rangeTask, chunkLo, chunkHi]
    rw [Nat.mul_comm t 4096, show min ((t + 1) * 4096) C.P - 4096 * t = min (C.P - 4096 * t) 4096
      by omega]
  refine Eventually.bindR (head_spec hp hrd hnw hpc hinv.env hr8 hrsi ht)
    fun st1 ⟨hd1, hdf1, hk1, hout⟩ ↦ ?_
  rcases hout with ⟨hK0, hpc1⟩ | ⟨hK0, hpc1, hrax, hrdx, hrdi, hr9, hr10, hr11⟩
  · refine .done _ ⟨hpc1, ?_, hk1, hdf1⟩
    rw [hd1, hchunk]
    refine (foldl_taskAt_id _ fun j _ hj ↦ ?_).symm
    have hc0 : CountsApart C.tot C.seg 0 C.P cell := hK0 ▸ hc
    have hm := hinv.mapped j hj 0 (by omega)
    rw [hK0]
    exact slotScan_zero hc0 hj hm
  · refine (pcs hp hc hnw hK0 (len := min (C.P - 4096 * t) 4096) (by omega) hrd hwr
      (d0 := st.data.dmem) (min (C.P - 4096 * t) 4096) 0 st1 (by omega) (by omega) hpc1
      (hd1 ▸ hinv) hd1 (by rw [hrax, Nat.add_zero]) hrdx hrdi hr9 hr10 hr11).monoR
      fun st' ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2.trans hchunk.symm, fun r hr ↦ (h3 r hr).trans (hk1 r hr),
        h4.trans hdf1⟩

end

end ProverX64V3Clmul.Pool.FinishCounts

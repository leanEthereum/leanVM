module

public import ProverX64V3Clmul.Mle.FillTab.Claims
public meta import ProverX64V3Clmul.Mle.FillTab.Exec

/-!
# `fill_eq_table`'s pool path: the dispatch lock and the job's words (x86-64)

From `POOL`'s test (directive 159, `AtDisp`) with two tasks and two threads: `POOL` initialized,
the dispatch lock taken, no panic, the lock not poisoned, the job's words written (the environment
`F + 64`, the vtable, the task count), the counters `0`, the generation incremented, and in the
frame the "was panicking" flag, `IN_TASK`'s and the lock's addresses; to the wake loop's setup
(directive 298, `AtLock`).

`PubMem` is what the pool's path keeps of memory from the lock to `drain`'s call: memory is `dz`
off `IN_TASK`, the frame's low words and the pool's own bytes (`PB`); the `Pool` is `dz`'s off the
publication's offsets; the job's words; the frame's words for the join.
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
  ProverX64V3Clmul.Field.MultilinearFillEqTable
open ProverX64V3Clmul.Mle.EqTabSer (eq_add_of_inRange)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_apply shl_apply eq_apply
  wordAt_of_bytesAt apart_of_not_inRange apart_symm writesIn)

@[expose] public section

section
variable [Kraken.Labels]

/-- The bytes the pool's path writes before the claims: the frame's low words (the return slot,
the futex wake's stack, the lock's flag and addresses) and the pool's own bytes. -/
def PB (S : Nat) (m0 : MachineData) (X : Disp) (dz : DataMem) (q : BitVec 64) : Prop :=
  (scratch m0 S q ∧ q.toNat < (fb m0).toNat + 32) ∨ PoolOwn X dz q

/-- **What the pool's path keeps of memory** `d`, from the lock to `drain`'s call: `dz` off
`IN_TASK` and `PB`; the `Pool` `dz`'s off the publication's offsets; the job's words (the
environment `data`, the vtable, `n` tasks), the counters `0`, the lock taken; `IN_TASK` set; in the
frame `IN_TASK`'s address and the dispatch lock's. -/
structure PubMem (S : Nat) (m0 : MachineData) (X : Disp) (dz : DataMem) (data : BitVec 64) (n : Nat)
    (d : DataMem) : Prop where
  kept : Kept dz d
  agree : ∀ q, q ≠ X.it → ¬ PB S m0 X dz q → d.get? q = dz.get? q
  pool : ∀ j < poolBytes, ¬ PubOff j → d.get? (X.p + BitVec.ofNat 64 j) = dz.get? (X.p + BitVec.ofNat 64 j)
  it : d.get? X.it = some 1
  data : WordAt d (X.p + BitVec.ofNat 64 poolJob) 8 data.toNat
  vt : WordAt d (X.p + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf vtLabel).toNat
  tasks : WordAt d (X.p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  counter : WordAt d (X.p + BitVec.ofNat 64 poolCounter) 8 0
  entry : WordAt d (X.p + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt d (X.p + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (X.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  itW : WordAt d (fb m0 + BitVec.ofNat 64 16) 8 X.it.toNat
  lockW : WordAt d (fb m0 + BitVec.ofNat 64 24) 8 (X.p + BitVec.ofNat 64 poolDispatchLock).toNat

end

section
variable [Host]

/-- **At the wake loop's setup** (directive 298): RSP `F`, R14 the `Pool`, R12 `CLOSED`, R15
`24 T`; memory `PubMem`. -/
structure AtLock (k : Nat) (S : Nat) (m0 : MachineData) (X : Disp) (dz : DataMem) (data : BitVec 64)
    (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 298)
  rsp : rspOf st.data = fb m0 + 8#64
  df : st.data.df = false
  r14 : reg st.data .r14 = X.p
  r12 : reg st.data .r12 = BitVec.ofNat 64 (2 ^ 63)
  r15 : reg st.data .r15 = BitVec.ofNat 64 (24 * X.T)
  mem : PubMem S m0 X dz data n st.data.dmem

end

end

/-! ## A walk's bytes -/

/-- A byte of a walk's region that no write covers is as before. -/
public theorem region_byte [Kraken.Labels] {env : Env} {S' : SState} {d' : MachineData} (hm : Match env S' d')
    {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {i : Nat} (hi : i < sz)
    (hn : findWrite r i S'.mem = none) : d'.dmem.get? (b + BitVec.ofNat 64 i) = env.mem0.get? (b + BitVec.ofNat 64 i) := by
  have := hm.mem r b sz hb i hi
  unfold memByte at this
  rw [hn] at this
  exact this

/-- A write of `n` bytes of a value below `256 ^ n` leaves the word. -/
public theorem wordAt_of_bytesAt_n {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt d a n x.toNat := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

public theorem and64_self (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]

/-! ## The lock -/

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ : RtState} {X : Disp}
  {lines : Nat → BitVec 64 × Nat} {r : List E} {m0 : MachineData}

/-- **The dispatch lock and the job's words**: from `POOL`'s test with two tasks and two threads,
to the wake loop's setup. -/
theorem pool_lock (hp : Placed code k) (hpre : FillTabPre rt S Sc σ X lines r m0) {σc : RtState}
    {linesc : Nat → BitVec 64 × Nat} {lo hi : BitVec 64} {R : Nat} {dz : DataMem}
    {st : MachineState} (hT : 2 ≤ X.T)
    (h : AtDisp 159 k rt S σ X lines r m0 σc linesc lo hi R dz st) :
    Eventually (step1 Host.exe) (AtLock k S m0 X dz (layout m0 lo hi R r).data
      (layout m0 lo hi R r).tasks) st := by
  obtain ⟨hS, hSc, hR, hR8, hfb, hsb⟩ := hpre.geo
  unfold levelBytes at hS
  have h240 : 240 ≤ 240 * (r.length / 10 + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFnw : NoWrap (fb m0) 248 := by unfold NoWrap; rw [hfb]; omega
  have hmid := h.mid
  have hdisp := hmid.disp
  set y := layout m0 lo hi R r with hy
  set d := st.data.dmem with hd
  have hitS : ∀ {ls : Nat → BitVec 64 × Nat} {d : DataMem}, X.Shared ls d X.it :=
    .inr (.inl (.inr (.inl (inRange_self _))))
  have hfr_ns : ∀ q, InRange (fb m0) 248 q → ¬ X.Shared linesc dz q := fun q hq ↦
    (hmid.stack hpre (hpre.fb_scratch hq)).2.2.1
  -- The pool's facts in the machine's memory (`dz` but at `IN_TASK`).
  have PP : PoolPre X.p X.wp X.T X.it X.cell σc d :=
    (hdisp.pool hT).of_agree (fun q hq ↦ h.agree q fun he ↦ by
      subst he
      exact hq.elim (hdisp.pool hT).itApart hdisp.pub.itStatics) (hdisp.pool hT).own
  have hpa := PP.pool
  have hPS : ∀ i < poolStaticBytes, Statics (addrOf poolLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (Runtime.inRange_add (by decide) hi))
  have hGS : ∀ i < 8, Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inr (Runtime.inRange_add (by decide) hi))
  have hSS : ∀ {q : BitVec 64}, Statics q → X.Shared linesc dz q := fun hq ↦ .inr (.inl (.inl hq))
  have hPm : ∀ i < poolBytes, InRange X.p poolBytes (X.p + BitVec.ofNat 64 i) := fun i hi ↦
    Runtime.inRange_add (by decide) hi
  have hPsh : ∀ {q : BitVec 64}, InRange X.p poolBytes q → X.Shared linesc dz q := fun hq ↦
    .inl (.inl ⟨hT, .inl hq⟩)
  let env : Env := { Env.ofMachine st.data [(fb m0, 248), (addrOf poolLabel, poolStaticBytes),
    (addrOf globalPanicCountLabel, 8), (X.p, poolBytes)] with roRegions := [1, 2] }
  have hfm : Mapped d (fb m0) 248 := fun i hi ↦ by
    rw [h.agree _ fun he ↦ hfr_ns _ (Runtime.inRange_add (by decide) hi) (by rw [he]; exact hitS)]
    exact hmid.fb_mapped hpre i hi
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hFnw⟩,
      ⟨PoolAt.staticMapped hpa, hdisp.pub.poolNw⟩,
      ⟨hpa.2.2.2.2.2.2.2.2.2.2.2.2.1, hdisp.pub.panicNw⟩,
      ⟨(PoolAt.bytes hpa).1, (PoolAt.bytes hpa).2⟩, trivial⟩ ?_
    intro r r' b b' m m' hr hne h1 h2
    have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr4' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr03 : r = 0 ∨ r = 3 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have h01 : Apart (fb m0) 248 (addrOf poolLabel) poolStaticBytes :=
      EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦ hfr_ns _ hin (hSS (hPS j hj))
    have h02 : Apart (fb m0) 248 (addrOf globalPanicCountLabel) 8 :=
      EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦ hfr_ns _ hin (hSS (hGS j hj))
    have h03 : Apart (fb m0) 248 X.p poolBytes :=
      EqTabSer.apart_of_out (by decide) (by decide) hFnw fun j hj hin ↦ hfr_ns _ hin (hPsh (hPm j hj))
    have h31 : Apart X.p poolBytes (addrOf poolLabel) poolStaticBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ PP.not_statics (.inl hin) (hPS i hi)
    have h32 : Apart X.p poolBytes (addrOf globalPanicCountLabel) 8 :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ PP.not_statics (.inl hin) (hGS i hi)
    rcases hr03 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with rfl | rfl | rfl <;> cases h2
      · exact apart_symm h03
      · exact h31
      · exact h32
  have hLp : env.load 1 0 8 = X.p := by
    rw [eval_load (v := X.p.toNat) (by
      show WordAt d (addrOf poolLabel + BitVec.ofNat 64 0) 8 X.p.toNat
      rw [BitVec.add_zero]; exact hpa.1), Trace.ofNat_toNat']
  have hm0 : Match env lockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show reg st.data .rsp = fb m0 + BitVec.ofInt 64 8
      exact h.rsp
    · show env.load 1 0 8 = X.p + BitVec.ofInt 64 0
      rw [hLp, Trace.add_ofInt_zero]
  have hwP : ∀ {o m v : Nat}, o + m ≤ poolBytes → WordAt d (X.p + BitVec.ofNat 64 o) m v →
      WordAt env.mem0 (X.p + BitVec.ofNat 64 o) m v := fun _ hw ↦ hw
  have hLonce : env.load 1 8 4 = BitVec.ofNat 64 0 := eval_load hpa.2.1
  have hLpanic : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt d (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
      rw [BitVec.add_zero]; exact PoolAt.noPanic hpa)
  have hLlock : env.load 3 536 4 = BitVec.ofNat 64 0 := eval_load (PoolAt.lock hpa)
  have hLpoison : env.load 3 540 1 = BitVec.ofNat 64 0 := eval_load (PoolAt.poison hpa)
  have hLlen : env.load 3 584 8 = BitVec.ofNat 64 X.T := eval_load (PoolAt.workers hpa).2
  have h24 : 24 * X.T < 2 ^ 64 :=
    mul24_lt (by have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have hTlt : X.T < 2 ^ 64 := by omega
  have c_once : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0)).not).eval env =
      false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 1 8 4) (env.load 1 8 4))
      (BitVec.ofNat 64 0)) = false
    rw [hLonce]; decide
  have c_lock : (SBool.cmp .eq .W32 (.lit 0) (.load 3 536 4)).eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 3 536 4) = true
    rw [hLlock]; decide
  have c_panic : ((SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
      (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 2 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpanic]; decide
  have c_poison : ((SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 3 540 1))
      (.un (.zext .W8) .W32 (.load 3 540 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 3 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hLpoison]; decide
  have c_len : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 3 584 8) (.load 3 584 8)) (.lit 0)).eval env =
      decide (X.T = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 3 584 8) (env.load 3 584 8))
      (BitVec.ofNat 64 0) = _
    rw [hLlen, and64_self, eq_apply hTlt (by decide)]
  have e24 : wBytesS.eval env = BitVec.ofNat 64 (24 * X.T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 3 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, shl_apply _ _ (by decide), ProverX64V3Clmul.Trace.mul_apply, add_ofNat_apply]
    congr 1
    omega
  have c_24 : ((SBool.cmp .eq .W64 wBytesS (.lit 24)).not).eval env = !decide (X.T = 1) := by
    show (!CmpOp.apply .eq .W64 (wBytesS.eval env) (BitVec.ofNat 64 24)) = _
    rw [e24, eq_apply h24 (by decide)]
    simp only [Bool.not_inj_iff, decide_eq_decide]
    omega
  refine walk_then hp wLock hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    h.pc hm0 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_once] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_panic] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poison] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_len] at hc1
    have := of_decide_eq_true hc1; omega
  · rintro ⟨d', pc⟩ ⟨hm', -, hpc'⟩
    obtain ⟨hsp, h14, h12, h15, hmem, hwi⟩ := lockFacts
    have hb0 : env.regions[0]? = some (fb m0, 248) := rfl
    have hb3 : env.regions[3]? = some (X.p, poolBytes) := rfl
    obtain ⟨hfw, hpw, w512, w520, w528, w128, w256, w384, w536, w16, w24⟩ := lockWrites
    have hb0' : env.regions[0]? = some (fb m0 + 8#64 - 8#64, 248) := by rw [BitVec.add_sub_cancel]; rfl
    have hag : ∀ q, ¬ PB S m0 X dz q → d'.dmem.get? q = d.get? q := fun q hq ↦ by
      refine frame_same hm' hwf hb0' (rs := [3]) hwi (P := fun i ↦ 12 ≤ i ∧ i < 32)
        (fun i hi hP ↦ keepsOff_none hfw hi (by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro ab rfl; simp only at *; omega))
        (fun hin hP ↦ hq (.inl ?_)) (fun r hr b sz hb hin ↦ ?_)
      · rw [BitVec.add_sub_cancel] at hin hP
        have hq0 := hpre.fb_scratch hin
        rw [hpre.scratchRet_iff] at hq0
        rw [Runtime.inRange_iff hFnw] at hin
        have e : (q - fb m0).toNat = q.toNat - (fb m0).toNat := by
          rw [BitVec.toNat_sub]; have := q.isLt; omega
        rw [e] at hP
        refine ⟨?_, by omega⟩
        rw [ProverX64V3Clmul.KeccakGkr.scratch_iff (by omega)]
        rw [hfb] at hin
        omega
      · rw [List.mem_singleton] at hr; subst hr; rw [hb3] at hb; cases hb
        exact hq (.inr ⟨hT, .inl hin⟩)
    have hpool : ∀ j < poolBytes, ¬ PubOff j →
        d'.dmem.get? (X.p + BitVec.ofNat 64 j) = dz.get? (X.p + BitVec.ofNat 64 j) := fun j hj hn ↦ by
      rw [region_byte hm' hb3 hj (keepsOff_none hpw hj (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        unfold PubOff at hn
        rintro ab (rfl | rfl | rfl | rfl | rfl) <;> simp only <;> omega))]
      exact h.agree _ fun he ↦ PP.itApart (.inl (he ▸ hPm j hj))
    have hsr : ∀ {q : BitVec 64}, scratch m0 S q → scratchRet m0 S q := fun hq ↦
      Trace.scratchRet_of_scratch hq
    have hitB : ¬ PB S m0 X dz X.it := fun hq ↦ hq.elim
      (fun ⟨hsc, _⟩ ↦ (hmid.stack hpre (hsr hsc)).2.2.1 hitS)
      fun hpo ↦ (hdisp.pool hT).itApart hpo.poolMem.2
    have hw8 : ∀ {o : Nat} {v : Sym} {rr : Nat} {b : BitVec 64} {sz : Nat},
        env.regions[rr]? = some (b, sz) → o + 8 ≤ sz → wroteAt rr o 8 v wLock.S4.mem = true →
        WordAt d'.dmem (b + BitVec.ofNat 64 o) 8 (v.eval env).toNat :=
      fun hb ho hw ↦ wordAt_of_bytesAt (hm'.bytesAt_write hb ho (wroteAt_get hw))
    have htn : y.tasks < 2 ^ 64 := by
      have : y.tasks ≤ 2 ^ r.length := layout_tasks_le (m0 := m0) (lo := lo) (hi := hi) (r := r) h.rows.1
      have : 2 ^ r.length < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := hpre.len_lt; omega)
      omega
    refine .done _ ⟨hpc', (hm'.regs .rsp _ hsp).trans (by
        show fb m0 + BitVec.ofInt 64 8 = fb m0 + 8#64; rfl), hm'.df.trans h.df,
      (hm'.regs .r14 _ h14).trans hLp, (hm'.regs .r12 _ h12).trans rfl,
      (hm'.regs .r15 _ h15).trans e24, ?_⟩
    have hkd : Kept dz d := fun q hq ↦ by
      by_cases hqi : q = X.it
      · subst hqi; rw [h.itSet]; rfl
      · rw [h.agree q hqi]; exact hq
    refine ⟨fun q hq ↦ hm'.kept_ro hwf q (hkd q hq), fun q hqi hq ↦ (hag q hq).trans (h.agree q hqi),
      hpool, (hag _ hitB).trans h.itSet, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := hw8 (o := 512) (v := .ptr 0 72) hb3 (by decide) w512
      exact this
    · exact hw8 (o := 520) (v := .label vtLabel) hb3 (by decide) w520
    · have := hw8 (o := 528) (v := .reg .r15) hb3 (by decide) w528
      rwa [show (Sym.reg .r15).eval env = BitVec.ofNat 64 y.tasks from h.r15, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt htn] at this
    · exact hw8 (o := 128) (v := .lit 0) hb3 (by decide) w128
    · exact hw8 (o := 256) (v := .lit 0) hb3 (by decide) w256
    · exact hw8 (o := 384) (v := .lit 0) hb3 (by decide) w384
    · exact wordAt_of_bytesAt_n (x := BitVec.ofNat 64 1) (n := 4)
        (hm'.bytesAt_write hb3 (o := 536) (v := .lit 1) (by decide) (wroteAt_get w536)) (by decide)
    · have := hw8 (o := 16) (v := .reg .rbx) hb0 (by decide) w16
      rwa [show (Sym.reg .rbx).eval env = X.it from h.rbx] at this
    · have := hw8 (o := 24) (v := .bin .add .W64 (.load 1 0 8) (.lit 536)) hb0 (by decide)
        w24
      rwa [show (Sym.bin .add .W64 (.load 1 0 8) (.lit 536)).eval env =
        X.p + BitVec.ofNat 64 poolDispatchLock by
          show BinOp.apply .add .W64 (env.load 1 0 8) (BitVec.ofNat 64 536) = _
          rw [ProverX64V3Clmul.Trace.add_apply, hLp]; rfl] at this
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_24] at hc1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hc1
    omega
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1; cases hc1

end

end ProverX64V3Clmul.Mle.FillTab

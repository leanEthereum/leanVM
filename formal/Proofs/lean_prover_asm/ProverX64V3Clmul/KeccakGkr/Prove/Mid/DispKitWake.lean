module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitLock

/-!
# `Witness::prove`'s inline dispatches: the wake loop (x86-64)

From the wake loop's setup (`AtLockK`): the workers' array in `R.wp` (the `Pool`'s word at `576`),
the counter `R.ctr` `0`, the limit `R.lim` `24 (T - 1)` (`wake0S`'s walk, its leaf checked by
`setupOk`), then the rtkit's loop: through `syscall`'s GOT slot (`wake_loopG`, `map_collect`'s and
`chunks_mut`'s dispatches) or through a register that holds `syscall`'s address (`wake_loop`,
`fold_reduce`'s), to `drain`'s call (`AtWokenK`). The futex wake's stack is the frame's lowest
`16` bytes and the callees' stack below it (`wakeSt_facts`); the parker words the loop writes are
the pool's memory (`parkers_pool`), so `PubMemK` holds on (`PubMemK.of_woken`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (PubOff Woken WakeOk Parkers once_congr parkerOf_congr addr_of_sub')
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode WakeCodeG WCtx GotCtx WHead WHeadG WDone
  WDoneG wakeSt wakeSt_toNat wake_loop wake_loopG)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- At the wake loop's setup: region `0` the `Pool` (`pR`), region `1` `syscall`'s GOT slot
(read-only), holding `syscall`'s address. -/
def wake0S (pR : Reg64) : SState :=
  (initRo [1] [640, 8] [(pR, .ptr 0 0)] (aliases := [(.label "syscall@GOTPCREL", 1, 0)])).withKnownBytes
    1 0 8 (.label "syscall")

/-- **The setup's one leaf**, at the loop's head: `R.ctr` `0`, `R.wp` the `Pool`'s word at `576`,
`R.lim` the workers' bytes (`lim`) less `24`, no write, RSP, the `Pool` `pR` and `kr` kept; with `sysR`, `R.sys`
`syscall`'s address. -/
def setupOk (R : WakeRegs) (pR lim : Reg64) (kr : List Reg64) (sysR : Bool) (head : Nat) :
    List Leaf → Bool
  | [lf] => decide (lf.conds = []) && decide (lf.stop = .at head) &&
      decide (lf.S.reg R.ctr = some (.lit 0)) && decide (lf.S.reg R.wp = some (.load 0 576 8)) &&
      decide (lf.S.reg R.lim = some (.bin .add .W64 (.lit 18446744073709551592) (.reg lim))) &&
      decide (lf.S.mem = []) && decide (lf.S.reg pR = some (.ptr 0 0)) &&
      keepsAll lf.S (.rsp :: kr) &&
      (!sysR || decide (lf.S.reg R.sys = some (.label "syscall")))
  | _ => false

/-- The `Pool` `pR` and the registers `kr` are among those the loop keeps. -/
def krOk (R : WakeRegs) (pR : Reg64) (kr : List Reg64) : Bool :=
  (pR :: kr).all fun r ↦ R.keep.any fun x ↦ decide (x = r)

section
variable [Host]

/-- **At `drain`'s call** (`call`): RSP region `0`'s `16`, the direction flag clear, `pR` the
`Pool`, the registers `kr` at `v`; memory `PubMemK`. -/
structure AtWokenK (K : DispSite) (k : Nat) (c : Call) (pR : Reg64) (kr : List Reg64) (call n : Nat)
    (d0 : MachineData) (v : Reg64 → BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + call)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  pool : reg st.data pR = c.X.p
  kept : ∀ r ∈ kr, reg st.data r = v r
  mem : PubMemK K c n d0 st.data.dmem

end

end

/-! ## The loop's context -/

public section

variable [Host] {c : Call} {K : DispSite} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {σc : RtState} {d0 : MachineData} {n : Nat}

/-- **The futex wake's stack** below the loop's RSP (region `0`'s `16`): on the call's stack, in the
frame's lowest `16` bytes or the callees' stack below the frame. -/
theorem wakeSt_facts (he : Entry c) {Sw : Nat} (hSw : Sw + 8 ≤ c.S) {q : BitVec 64}
    (h : wakeSt (c.base + 16#64) Sw q) :
    scratchRet c.m0 c.n q ∧ (InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q) := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hF : (c.base + 16#64).toNat = c.base.toNat + 16 := toNat_add_ofNat _ _ (by omega)
  have e := wakeSt_toNat (F := c.base + 16#64) (Sw := Sw) (by omega)
  unfold wakeSt at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e, hF] at h
  refine ⟨by rw [he.stack_iff]; omega, ?_⟩
  by_cases hq : c.base.toNat ≤ q.toNat
  · exact .inl (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
  · exact .inr (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)

/-- **A parker word the loop writes** (`Parkers` of memory whose workers' array is the head's) is the
pool's memory at the head, apart from the `Pool` and the array. -/
theorem parkers_pool (hrun : RunAt c lines bl (sp1 c) σc d0) (hT : 2 ≤ c.X.T) {d1 : DataMem}
    (harr : ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → d1.get? q = d0.dmem.get? q)
    {q : BitVec 64} (h : Parkers c.X.wp c.X.T d1 q) :
    PoolMem c.X.p c.X.wp c.X.T d0.dmem q ∧ ¬ InRange c.X.p poolBytes q ∧
      ¬ InRange c.X.wp (workerBytes * c.X.T) q := by
  obtain ⟨i, hi, ho, hin⟩ := h
  have ho0 := once_congr hi (fun q hq ↦ (harr q hq).symm) ho
  rw [parkerOf_congr hi harr] at hin
  have hpk := ((hrun.disp.pool hT).parker i hi ho0).2 (q - parkerOf d0.dmem c.X.wp i).toNat hin
  rw [addr_of_sub'] at hpk
  exact ⟨.inr (.inr ⟨i, hi, ho0, hin⟩), hpk⟩

/-- **`PubMemK` holds on** across the wake loop. -/
theorem PubMemK.of_woken (he : Entry c) (hrun : RunAt c lines bl (sp1 c) σc d0)
    (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true) {Sw : Nat} (hSw : Sw + 8 ≤ c.S) {d1 d : DataMem}
    (hM : PubMemK K c n d0 d1) (hw : Woken c.X.wp c.X.T (wakeSt (c.base + 16#64) Sw) d1 d) :
    PubMemK K c n d0 d := by
  have hS0 : ∀ q, scratchRet c.m0 c.n q → ¬ c.X.Shared lines d0.dmem q := fun q hq ↦
    hrun.stackX q (.inl hq)
  have hPS : ∀ q, PoolMem c.X.p c.X.wp c.X.T d0.dmem q → c.X.Shared lines d0.dmem q :=
    fun q hq ↦ .inl (.inl ⟨hT, hq⟩)
  -- A byte off the parker words and the futex wake's stack is as before.
  have hu : ∀ q, (PoolMem c.X.p c.X.wp c.X.T d0.dmem q → ¬ Parkers c.X.wp c.X.T d1 q) →
      (scratchRet c.m0 c.n q → InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q → False) →
      d.get? q = d1.get? q := fun q hp hs ↦ hw.2 q fun hx ↦ hx.elim
    (fun hpk ↦ hp (parkers_pool hrun hT hM.arr hpk).1 hpk)
    (fun hst ↦ hs (wakeSt_facts he hSw hst).1 (wakeSt_facts he hSw hst).2)
  -- A shared byte off the pool's memory or in the `Pool` or the array.
  have huS : ∀ q, c.X.Shared lines d0.dmem q →
      (PoolMem c.X.p c.X.wp c.X.T d0.dmem q → ¬ InRange c.X.p poolBytes q ∧
        ¬ InRange c.X.wp (workerBytes * c.X.T) q → False) →
      d.get? q = d1.get? q := fun q hs hp ↦
    hu q (fun hpm hpk ↦ hp hpm ((parkers_pool hrun hT hM.arr hpk).2)) fun hst _ ↦ hS0 q hst hs
  have hPool : ∀ q, InRange c.X.p poolBytes q → d.get? q = d1.get? q := fun q hq ↦
    huS q (hPS q (.inl hq)) fun _ h' ↦ h'.1 hq
  have hP : ∀ {o m v : Nat}, o + m ≤ poolBytes → WordAt d1 (c.X.p + BitVec.ofNat 64 o) m v →
      WordAt d (c.X.p + BitVec.ofNat 64 o) m v := fun hom hw' ↦ hw'.of_agree fun i hi ↦
    hPool _ (by
      rw [add_add_ofNat]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))
  -- A frame byte from offset `16`.
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hFr : ∀ q, InRange c.base 2016 q → ¬ InRange c.base 16 q → d.get? q = d1.get? q :=
    fun q hq h16 ↦ hu q (fun hpm _ ↦ hrun.stackX q (.inl (frame_scratch he hq)) (hPS q hpm))
      fun _ hx ↦ hx.elim h16 fun hl ↦ by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq hl
        omega
  refine ⟨⟨fun q hq ↦ hw.1 q (hM.keep.kept q hq), fun q hq ↦ ?_, ?_, fun q hq hin ↦ ?_,
    fun s hs ↦ ?_⟩, fun i hi hn' ↦ (hPool _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)).trans
      (hM.pool i hi hn'), fun q hq ↦ ?_, hP (by decide) hM.data, hP (by decide) hM.vt,
    hP (by decide) hM.tasks, hP (by decide) hM.counter, hP (by decide) hM.entry,
    hP (by decide) hM.exited, hP (by decide) hM.lock⟩
  · refine (hu q (fun hpm _ ↦ hq (.inr (.inr (.inl ⟨hT, hpm⟩)))) fun _ hx ↦ ?_).trans (hM.keep.same q hq)
    rcases hx with hx | hx
    · exact hq (.inr (.inl (by
        rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hx ⊢; omega)))
    · exact hq (.inr (.inr (.inr hx)))
  · exact (huS _ (shared_it rfl) fun hpm _ ↦ (hrun.disp.pool hT).itApart hpm).trans hM.keep.it
  · exact (hFr q hin fun h16 ↦ hq (.inr (.inl h16))).trans (hM.keep.frame q hq hin)
  · have hsl' := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at hsl'
    refine (hM.keep.slots s hs).of_agree fun i hi ↦ ?_
    rw [add_add_ofNat]
    have hb : (c.base + BitVec.ofNat 64 (s.1 + i)).toNat = c.base.toNat + (s.1 + i) :=
      toNat_add_ofNat _ _ (by omega)
    exact hFr _ (inRange_of_lt _ (by omega)) fun h16 ↦ by
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at h16
      omega
  · exact (huS q (.inl (.inl ⟨hT, .inr (.inl hq)⟩)) fun _ h' ↦ h'.2 hq).trans (hM.arr q hq)

/-- **The loop's context** from memory `d1` where `PubMemK` holds: `WCtx` and `GotCtx` with the
futex wake's stack below region `0`'s `16`. -/
theorem wake_ctx {k : Nat} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st0 : MachineState} {W : BitVec 64 → Prop} {sh : MachineState}
    (he : Entry c) (hh : AtHead K k c A P g st0 W lines bl σc n sh) (hT : 2 ≤ c.X.T) {Sw : Nat}
    (hSw : Sw + 8 ≤ c.S) {d1 : DataMem} (hM : PubMemK K c n sh.data d1) :
    WCtx Sw (c.base + 16#64) c.X.p c.X.wp c.X.T d1 ∧ GotCtx Sw (c.base + 16#64) c.X.wp c.X.T d1 ∧
      WordAt d1 (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat ∧
      NoWrap (gotAddr "syscall") 8 := by
  have hrun := hh.away.run
  have PP := hrun.disp.pool hT
  have hpa := PP.pool
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hkd : ∀ q, (sh.data.dmem.get? q).isSome → (d1.get? q).isSome := hM.keep.kept
  have hS0 : ∀ q, scratchRet c.m0 c.n q → ¬ c.X.Shared lines sh.data.dmem q := fun q hq ↦
    hrun.stackX q (.inl hq)
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := (hrun.frame.2.2.2.2.2.1 _ hsys)
  have hgot : WordAt d1 (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hgs.1.of_agree fun i hi ↦ hM.keep.same _ fun hx ↦ by
      have hoff := he.rt.2.2.2.2.2 _ hsys i hi
      rcases hx with hx | hx | hx | hx
      · exact hrun.disp.pub.itGot _ hsys i hi (by rw [← hx]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)
      · exact hoff (frame_scratch he hx)
      · exact PP.got _ hsys i hi hx.2
      · exact hoff (he.out_stack hx).1
  have hFt : 8 + Sw ≤ (c.base + 16#64).toNat := by
    rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hpk : ∀ {q : BitVec 64}, Parkers c.X.wp c.X.T d1 q → PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q :=
    fun hq ↦ (parkers_pool hrun hT hM.arr hq).1
  refine ⟨⟨hFt, PP.wakeOk.of_agree hM.arr,
    fun i hi ↦ hkd _ ((ProverX64V3Clmul.Runtime.PoolAt.array hpa).1 i hi),
    fun q hq ↦ hkd _ (hh.away.kept _ (hh.away.at0.kept _ (he.stack_mapped (wakeSt_facts he hSw hq).1))),
    fun q hq hst ↦ hS0 q (wakeSt_facts he hSw hst).1 (.inl (.inl ⟨hT, .inr (.inl hq)⟩)),
    fun i hi ho j hj hst ↦ hS0 _ (wakeSt_facts he hSw hst).1
      (.inl (.inl ⟨hT, hpk ⟨i, hi, ho, ProverX64V3Clmul.Runtime.inRange_add (by decide) hj⟩⟩)),
    fun i hi ho ↦ ?_, ProverX64V3Clmul.Runtime.mul24_lt (by
      have := (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)⟩,
    ⟨hgot, hgs.2.1, fun j hj hst ↦ he.rt.2.2.2.2.2 _ hsys j hj (wakeSt_facts he hSw hst).1,
      fun i hi ho j hj hin ↦ PP.got _ hsys j hj (hpk ⟨i, hi, ho, hin⟩)⟩, hgot, hgs.2.1⟩
  have ho0 := once_congr hi (fun q hq ↦ (hM.arr q hq).symm) ho
  rw [parkerOf_congr hi hM.arr]
  exact fun j hj ↦ hkd _ (ProverX64V3Clmul.Runtime.PoolAt.parkerMapped hpa hi ho0 j hj)

end

/-! ## The setup and the loop -/

public section

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : Call} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st0 : MachineState}
  {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState}
  {n : Nat} {sh : MachineState} {R : WakeRegs} {pR lim : Reg64} {kr : List Reg64} {wake0 : Nat}

/-- **The setup**: from `AtLockK`, the loop's head with the counter `0`, the limit `24 (T - 1)`,
the workers' array, memory unchanged. -/
theorem setup_step (hp : Placed code k) (he : Entry c) (hh : AtHead K k c A P g st0 W lines bl σc n sh)
    (hT : 2 ≤ c.X.T) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} {sysR : Bool}
    {head : Nat} (hw : run code jt cuts wake0 (wake0S pR) = some lv)
    (hok : setupOk R pR lim kr sysR head lv = true) {v : Reg64 → BitVec 64} {st : MachineState}
    (h : AtLockK K k c pR lim kr wake0 n sh.data v st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + head) ∧
      reg st'.data .rsp = c.base + 16#64 ∧ st'.data.df = false ∧ reg st'.data pR = c.X.p ∧
      reg st'.data R.ctr = BitVec.ofNat 64 (24 * 0) ∧
      reg st'.data R.lim = BitVec.ofNat 64 (24 * (c.X.T - 1)) ∧ reg st'.data R.wp = c.X.wp ∧
      (sysR = true → reg st'.data R.sys = (Kraken.label! "syscall").toBitVec) ∧
      (∀ r ∈ kr, reg st'.data r = v r) ∧ st'.data.dmem = st.data.dmem) st := by
  have hrun := hh.away.run
  have PP := hrun.disp.pool hT
  have hpa := PP.pool
  have hM := h.mem
  obtain ⟨-, -, hgot, hgnw⟩ := wake_ctx (Sw := 0) he hh hT (by have := he.big; omega) hM
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  let env : Env := { Env.ofMachine st.data [(c.X.p, poolBytes), (gotAddr "syscall", 8)] with
    roRegions := [1] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ hM.keep.kept _
      ((ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).1 i hi),
      (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2⟩, ⟨hgot.1, hgnw⟩, trivial⟩
      fun q q' b b' m m' hq hne h1 h2 ↦ ?_
    have hq2 := (List.getElem?_eq_some_iff.mp h1).1
    have hq2' := (List.getElem?_eq_some_iff.mp h2).1
    simp only [env, Env.ofMachine, List.length_cons, List.length_nil] at hq2 hq2'
    have hq0 : q = 0 := by simp only [env, List.mem_singleton] at hq; omega
    subst hq0
    obtain rfl : q' = 1 := by omega
    simp only [env, Env.ofMachine, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.some.injEq, Prod.mk.injEq] at h1 h2
    obtain ⟨rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl⟩ := h2
    exact ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      PP.got _ hsys i hi (.inl hin)
  have hm0 : Match env (wake0S pR) st.data := by
    have h0 := match_ofMachine_ro (m := st.data)
      (regions := [(c.X.p, poolBytes), (gotAddr "syscall", 8)]) (vars := fun _ ↦ 0) (ret := 0)
      (ro := [1]) (sregions := [640, 8]) (known := [(pR, .ptr 0 0)]) (labels := []) (bounds := [])
      (aliases := [(.label "syscall@GOTPCREL", 1, 0)]) ⟨rfl, rfl, trivial⟩
      ⟨by show reg st.data pR = c.X.p + BitVec.ofInt 64 0
          rw [h.pool, ProverX64V3Clmul.Trace.add_ofInt_zero], trivial⟩
      trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    refine h0.withKnownBytes (r := 1) (off := 0) (n := 8) (v := .label "syscall") fun i hi ↦ ?_
    rw [show env.mem0 = st.data.dmem from rfl, show env.base 1 = gotAddr "syscall" from rfl,
      Nat.zero_add, hgot.byte hi]
    rw [Sym.eval, Sym.byteOf, Nat.pow_mul]
  obtain ⟨lf, rfl⟩ : ∃ lf, lv = [lf] := by
    match lv, hok with
    | [lf], _ => exact ⟨lf, rfl⟩
    | [], h' => simp [setupOk] at h'
    | _ :: _ :: _, h' => simp [setupOk] at h'
  simp only [setupOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hstop⟩, hctr⟩, hwp⟩, hlim⟩, hmem⟩, hpS⟩, hkeep⟩, hsys'⟩ := hok
  refine walk_cases hp hw hwf (fun lf' hlf ↦ by
      rw [List.mem_singleton] at hlf; subst hlf; rw [hstop]; trivial) h.pc hm0
    fun lf' hlf st' h' ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm', -, hpc'⟩ := h'
  rw [hstop] at hpc'
  have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq_ro hwf hmem
  have kp : ∀ r ∈ Reg64.rsp :: kr, reg st'.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
  have hpR' : reg st'.data pR = c.X.p := (hm'.regs _ _ hpS).trans (by
    show c.X.p + BitVec.ofInt 64 0 = c.X.p; rw [ProverX64V3Clmul.Trace.add_ofInt_zero])
  have h24 : 24 * c.X.T < 2 ^ 64 := ProverX64V3Clmul.Runtime.mul24_lt (by
    have := (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  refine .done _ ⟨hpc', (kp .rsp (by simp)).trans h.rsp, hm'.df.trans h.df,
    hpR', hm'.regs _ _ hctr, ?_, ?_, fun hs ↦ ?_,
    fun r hr ↦ (kp r (List.mem_cons_of_mem _ hr)).trans (h.kept r hr), hd⟩
  · refine (hm'.regs _ _ hlim).trans ?_
    show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551592) (reg st.data lim) = _
    rw [h.lim, ProverX64V3Clmul.Trace.add_apply]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · refine (hm'.regs _ _ hwp).trans ?_
    show env.load 0 576 8 = c.X.wp
    have hw : WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 576) 8 c.X.wp.toNat :=
      (ProverX64V3Clmul.Runtime.PoolAt.workers hpa).1.of_agree fun i hi ↦ by
        rw [add_add_ofNat]
        exact hM.pool (576 + i) (by unfold poolBytes; omega) (by unfold PubOff; omega)
    rw [ProverX64V3Clmul.Trace.eval_load (v := c.X.wp.toNat) hw, ProverX64V3Clmul.Trace.ofNat_toNat']
  · rcases hsys' with h0 | h1
    · rw [hs] at h0; cases h0
    · exact (hm'.regs _ _ h1).trans rfl

/-- **The wake loop through `syscall`'s GOT slot**: from `AtLockK` to `drain`'s call. -/
theorem wake_stepG (hp : Placed code k) (he : Entry c)
    (hh : AtHead K k c A P g st0 W lines bl σc n sh) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true)
    (Wc : WakeCodeG code R) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts wake0 (wake0S pR) = some lv)
    (hok : setupOk R pR lim kr false Wc.head lv = true) (hkr : krOk R pR kr = true) {Sw : Nat}
    (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw) {v : Reg64 → BitVec 64} {st : MachineState}
    (h : AtLockK K k c pR lim kr wake0 n sh.data v st) :
    Eventually (step1 Host.exe) (AtWokenK K k c pR kr Wc.done n sh.data v) st := by
  obtain ⟨hc, hg, -, -⟩ := wake_ctx he hh hT hSw h.mem
  refine Eventually.bind (setup_step hp he hh hT hw hok h) fun st1 h1 ↦ ?_
  obtain ⟨hpc, hrsp, hdf, hpR, hctr, hlim, hwp, -, hkr1, hd1⟩ := h1
  rw [← hd1] at hc hg
  have hhead : WHeadG k Wc (c.base + 16#64) c.X.wp (fun r ↦ reg st1.data r) c.X.T Sw 0
      st1.data.dmem st1 :=
    ⟨hpc, by omega, hrsp, hdf, hctr, hlim, hwp, fun _ _ ↦ rfl, Woken.refl _ _ _ _⟩
  refine Eventually.bind (wake_loopG hp Wc hc hg hwake _ 0 rfl _ hhead) fun st2 h2 ↦ .done _ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hkeep2, hwk⟩ := h2
  have hk : ∀ r ∈ pR :: kr, reg st2.data r = reg st1.data r := fun r hr ↦ by
    obtain ⟨x, hx, hxr⟩ := List.any_eq_true.mp (List.all_eq_true.mp hkr r hr)
    rw [decide_eq_true_eq] at hxr
    subst hxr
    exact hkeep2 x (List.mem_cons_of_mem _ hx)
  refine ⟨hpc2, hrsp2, hdf2, (hk pR (by simp)).trans hpR,
    fun r hr ↦ (hk r (List.mem_cons_of_mem _ hr)).trans (hkr1 r hr), ?_⟩
  rw [hd1] at hwk
  exact h.mem.of_woken he hh.away.run hT hsl hSw hwk

/-- **The wake loop through a register that holds `syscall`'s address**: from `AtLockK` to
`drain`'s call. -/
theorem wake_stepR (hp : Placed code k) (he : Entry c)
    (hh : AtHead K k c A P g st0 W lines bl σc n sh) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true)
    (Wc : WakeCode code R) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts wake0 (wake0S pR) = some lv)
    (hok : setupOk R pR lim kr true Wc.head lv = true) (hkr : krOk R pR kr = true) {Sw : Nat}
    (hSw : Sw + 8 ≤ c.S) (hwake : FutexWakeSpec Sw) {v : Reg64 → BitVec 64} {st : MachineState}
    (h : AtLockK K k c pR lim kr wake0 n sh.data v st) :
    Eventually (step1 Host.exe) (AtWokenK K k c pR kr Wc.done n sh.data v) st := by
  obtain ⟨hc, -, -, -⟩ := wake_ctx he hh hT hSw h.mem
  refine Eventually.bind (setup_step hp he hh hT hw hok h) fun st1 h1 ↦ ?_
  obtain ⟨hpc, hrsp, hdf, hpR, hctr, hlim, hwp, hsys, hkr1, hd1⟩ := h1
  rw [← hd1] at hc
  have hhead : WHead k Wc (c.base + 16#64) c.X.wp (fun r ↦ reg st1.data r) c.X.T Sw 0
      st1.data.dmem st1 :=
    ⟨hpc, by omega, hrsp, hdf, hctr, hlim, hwp, hsys rfl, fun _ _ ↦ rfl, Woken.refl _ _ _ _⟩
  refine Eventually.bind (wake_loop hp Wc hc hwake _ 0 rfl _ hhead) fun st2 h2 ↦ .done _ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hkeep2, hwk⟩ := h2
  have hk : ∀ r ∈ pR :: kr, reg st2.data r = reg st1.data r := fun r hr ↦ by
    obtain ⟨x, hx, hxr⟩ := List.any_eq_true.mp (List.all_eq_true.mp hkr r hr)
    rw [decide_eq_true_eq] at hxr
    subst hxr
    exact hkeep2 x hx
  refine ⟨hpc2, hrsp2, hdf2, (hk pR (by simp)).trans hpR,
    fun r hr ↦ (hk r (List.mem_cons_of_mem _ hr)).trans (hkr1 r hr), ?_⟩
  rw [hd1] at hwk
  exact h.mem.of_woken he hh.away.run hT hsl hSw hwk

end

end ProverX64V3Clmul.KeccakGkr.Prove

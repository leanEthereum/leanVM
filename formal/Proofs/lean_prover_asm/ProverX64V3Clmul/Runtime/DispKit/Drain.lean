module

public import ProverX64V3Clmul.Runtime.DispKit.Wake

/-!
# Inline pool dispatches: `drain`'s call (x86-64)

From `drain`'s call (`AtWokenK`): RDI the `Pool`, the return address pushed in the frame's lowest
`16` bytes (`callS`'s walk, its leaf checked by `callOk`), to `drain`'s entry (`AtDrain`): `drain`'s
precondition on the published job (`DispSite.job`, its vtable's `call` slot the trampoline,
the vtable in `HeadInv`), the `Pool` as the join reads it (`JoinAt`), `PubKeep` and the site's `callRegs`
(`callRegsOk`: kept by the lock, the wake loop and the call, named by the head's walk).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubOff JoinAt wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)

@[expose] public section

/-- At `drain`'s call: region `0` the frame, RSP its `16`. -/
def callS (fsz : Nat) : SState := init [fsz] [(.rsp, .ptr 0 16)]

/-- **The call's one leaf**: `drain` called with RDI `pR`, returning to `back`; the return address
pushed at region `0`'s `8`, nothing else written; `pR` and `kr` kept. -/
def callOk (pR : Reg64) (kr : List Reg64) (back : Nat) : List Leaf → Bool
  | [lf] => decide (lf.conds = []) && decide (lf.stop = .call drainLabel back) &&
      decide (lf.S.reg .rdi = some (.reg pR)) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      decide (lf.S.mem = [⟨0, 8, 8, .retAddr⟩]) && writesIn [0] lf.S && keepsAll lf.S (pR :: kr)
  | _ => false

/-- **The site's `callRegs`**: each kept (`kr`) and named by the head's walk (`rs`), or one of the
registers that hold the lock (`DispSite.lockRegs`, with `.lock`). -/
def callRegsOk (K : DispSite) (rs : List (Reg64 × Sym)) (kr : List Reg64) : Bool :=
  K.callRegs.all fun r ↦ kr.any (fun x ↦ decide (x = r.1)) &&
    match r.2.headSym K with
    | some s => rs.any fun q ↦ decide (q = (r.1, s))
    | none => decide (r.2 = .lock) && regIn K.lockRegs r.1

/-- The job's environment word lies in the frame above the calls' slot. -/
def dataOk (K : DispSite) : Bool := decide (16 ≤ K.data ∧ K.data + 8 ≤ (K.fsz - 8))

end

/-- The site's `callRegs` are among the registers `krW` keeps. -/
public theorem callRegsOk_krW {K : DispSite} {rs : List (Reg64 × Sym)} {kr : List Reg64}
    {cR : Reg64} {cSet : Bool} (h : callRegsOk K rs kr = true) :
    callRegsOk K rs (krW kr cR cSet) = true := by
  unfold callRegsOk at h ⊢
  refine List.all_eq_true.mpr fun r hr ↦ ?_
  have h1 := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h1 ⊢
  refine ⟨?_, h1.2⟩
  obtain ⟨x, hx, hxr⟩ := h1.1
  refine ⟨x, ?_, hxr⟩
  unfold krW
  split
  · exact List.mem_cons_of_mem _ hx
  · exact hx

public section

variable [Host] {c : DispCtx} {K : DispSite} {lines : Nat → BitVec 64 × Nat}
  {σc : RtState} {d0 : MachineData} {n : Nat}

/-- **`PubMemK` holds on** across a write of the frame's lowest `16` bytes (a call's return
address). -/
theorem PubMemK.of_low (hI : HeadInv K c σc lines d0) (hT : 2 ≤ c.X.T)
    (hsl : slotsOk K = true) {d1 d : DataMem} (hM : PubMemK K c n d0 d1) (hk : Kept d1 d)
    (hs : SameOutside d1 d (InRange c.base 16)) : PubMemK K c n d0 d := by
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f16
  have hfr : ∀ q, InRange c.base 16 q → InRange c.base K.fsz q := fun q hq ↦ by
    unfold InRange at hq ⊢; omega
  have hsh : ∀ q, c.X.Shared lines d0.dmem q → d.get? q = d1.get? q := fun q hq ↦
    hs q fun h16 ↦ hI.stackX q ((hI.fr.frame_stk (hfr q h16))) hq
  have hPool : ∀ q, InRange c.X.p poolBytes q → d.get? q = d1.get? q := fun q hq ↦
    hsh q (.inl (.inl ⟨hT, hT, .inl hq⟩))
  have hP : ∀ {o m v : Nat}, o + m ≤ poolBytes → WordAt d1 (c.X.p + BitVec.ofNat 64 o) m v →
      WordAt d (c.X.p + BitVec.ofNat 64 o) m v := fun hom hw' ↦ hw'.of_agree fun i hi ↦
    hPool _ (by
      rw [add_add_ofNat]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))
  refine ⟨⟨fun q hq ↦ hk q (hM.keep.kept q hq), fun q hq ↦ ?_, (hsh _ (shared_it rfl)).trans hM.keep.it,
    fun q hq hin ↦ (hs q fun h16 ↦ hq (.inr (.inl h16))).trans (hM.keep.frame q hq hin),
    fun s hs' ↦ ?_⟩, fun i hi hn' ↦ (hPool _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)).trans
      (hM.pool i hi hn'), fun q hq ↦ (hsh q (.inl (.inl ⟨hT, hT, .inr (.inl hq)⟩))).trans (hM.arr q hq),
    hP (by decide) hM.data, hP (by decide) hM.vt, hP (by decide) hM.tasks, hP (by decide) hM.counter,
    hP (by decide) hM.entry, hP (by decide) hM.exited, hP (by decide) hM.lock⟩
  · exact (hs q fun h16 ↦ hq (.inr (.inl (hfr q h16)))).trans (hM.keep.same q hq)
  · have hsl' := List.all_eq_true.mp hsl s hs'
    simp only [decide_eq_true_eq] at hsl'
    refine (hM.keep.slots s hs').of_agree fun i hi ↦ hs _ fun h16 ↦ ?_
    rw [add_add_ofNat] at h16
    have hb : (c.base + BitVec.ofNat 64 (s.1 + i)).toNat = c.base.toNat + (s.1 + i) :=
      hf.base_add (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at h16
    omega

/-- **A byte off the call's stack and the shared bytes** keeps its value under `PubKeep`. -/
theorem PubKeep.keepOff (hI : HeadInv K c σc lines d0)
    {sl : List (Nat × Nat × DVal)} {d : DataMem} (hk : PubKeep K c sl d0 d) {p : BitVec 64}
    (hst : ¬ K.Stk c p) (hnS : ¬ c.X.Shared lines d0.dmem p) : d.get? p = d0.dmem.get? p :=
  hk.same p fun hx ↦ by
    rcases hx with hx | hx | hx | hx
    · exact hnS (shared_it hx)
    · exact hst (hI.fr.frame_stk hx)
    · exact hnS (.inl (.inl hx))
    · exact hst (hI.fr.out_stack hx).1

end

/-! ## The call -/

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : DispCtx} {lines : Nat → BitVec 64 × Nat}
  {σc : RtState} {n : Nat} {sh : MachineState} {pR : Reg64} {kr : List Reg64}

/-- **`drain`'s call**: from `AtWokenK` to `drain`'s entry. -/
theorem call_step (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true)
    (hdata : dataOk K = true)
    {call : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts call (callS K.fsz) = some lv) (hok : callOk pR kr K.back lv = true)
    (hcr : callRegsOk K rs kr = true) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    {v : Reg64 → BitVec 64} (hv : ∀ r ∈ rs, v r.1 = r.2.eval (K.headEnv c sh.data))
    (hvL : ∀ r ∈ K.lockRegs, v r = c.X.p + BitVec.ofNat 64 poolDispatchLock)
    {st : MachineState} (h : AtWokenK K k c pR kr call n sh.data v st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtDrain K k c n Sd sh.data st' ∧
      reg st'.data pR = c.X.p ∧ ∀ r ∈ kr, reg st'.data r = v r) st := by
  have hI := hh.inv
  have PP := hI.pool hT
  have hpa := PP.pool
  have hM := h.mem
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8; have := hf.al
  have hvt := hI.vt
  have hkd : ∀ q, K.Stk c q → (st.data.dmem.get? q).isSome := fun q hq ↦
    hM.keep.kept _ (hI.stkMapped q hq)
  let env : Env := Env.ofMachine st.data [(c.base, K.fsz)] (fun _ ↦ 0)
    (Host.addrOf (k + K.back)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ hkd _ (hf.frame_stack hi), hf.frame_nw⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env (callS K.fsz) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = c.base + BitVec.ofInt 64 16
    exact h.rsp, trivial⟩ trivial trivial trivial
  obtain ⟨lf, rfl⟩ : ∃ lf, lv = [lf] := by
    match lv, hok with
    | [lf], _ => exact ⟨lf, rfl⟩
    | [], h' => simp [callOk] at h'
    | _ :: _ :: _, h' => simp [callOk] at h'
  simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨-, hstop⟩, hrdi⟩, hrsp⟩, hmem⟩, hwi⟩, hkeep⟩ := hok
  refine walk_cases hp hw hwf (fun lf' hlf ↦ by
      rw [List.mem_singleton] at hlf; subst hlf; rw [hstop]; rfl) h.pc hm0
    fun lf' hlf st' h' ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm', -, hpc'⟩ := h'
  rw [hstop] at hpc'
  obtain ⟨hpc1, hret1⟩ := hpc'
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  -- Memory: the return address at region `0`'s `8`, else as before.
  have hs : SameOutside st.data.dmem st'.data.dmem (InRange c.base 16) := fun q hq ↦ by
    by_cases hin : InRange c.base K.fsz q
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hm'.mem 0 c.base K.fsz hb0 j hj
      unfold memByte at this
      rw [hmem] at this
      have hj16 : ¬ (8 ≤ j ∧ j < 8 + 8) := fun h' ↦ hq (inRange_of_lt _ (by omega))
      simp only [findWrite, true_and, hj16, ite_false] at this
      exact this
    · exact get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hin hin'
  have hM' := hM.of_low hI hT hsl (hm'.kept_ro hwf) hs
  have hret := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm'.bytesAt_write hb0 (o := 8) (n := 8) (v := .retAddr) (by have := hf.f16; omega)
      (wroteAt_get (by rw [hmem]; decide)))
  have hrspm : rspOf st'.data = c.base + 8#64 := (hm'.regs .rsp _ hrsp).trans (by
    show c.base + BitVec.ofInt 64 8 = c.base + 8#64
    rfl)
  have hrdim : reg st'.data .rdi = c.X.p := (hm'.regs .rdi _ hrdi).trans h.pool
  have kp0 : ∀ r ∈ pR :: kr, reg st'.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
  have kp : ∀ r ∈ kr, reg st'.data r = reg st.data r := fun r hr ↦ kp0 r (List.mem_cons_of_mem _ hr)
  have hsh : ∀ q, c.X.Shared lines sh.data.dmem q →
      ¬ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T sh.data.dmem q) → q ≠ c.X.it →
      st'.data.dmem.get? q = sh.data.dmem.get? q := fun q a b e ↦ hM'.keep.shared hI a b e
  have hstat : ∀ q, ProverX64V3Clmul.Runtime.Statics q →
      st'.data.dmem.get? q = sh.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨a, b, e⟩ := statics_shared hI hT hq
    exact hsh q a b e
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hdf' : st'.data.df = false := hm'.df.trans h.df
  -- `drain`'s precondition.
  have hstk : StackOk st'.data (Sd + drainFrame) := by
    refine ⟨by rw [hrspm, hbase]; unfold drainFrame at hSd ⊢; omega,
      by rw [hrspm, hbase]; omega, fun i hi ↦ ?_⟩
    refine hm'.kept_ro hwf _ (hkd _ ?_)
    rw [hf.stk_iff, hrspm]
    have e1 : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat =
        c.base.toNat + 8 - (Sd + drainFrame) := by
      rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold drainFrame at hSd ⊢; omega)]
          unfold drainFrame at hSd ⊢; omega),
        hbase, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold drainFrame at hSd ⊢; omega)]
    have e2 : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame) + BitVec.ofNat 64 i).toNat =
        c.base.toNat + 8 - (Sd + drainFrame) + i := by
      rw [toNat_add_ofNat _ _ (by rw [e1]; unfold drainFrame at hSd hi ⊢; omega), e1]
    rw [e2]
    unfold drainFrame at hSd hi ⊢
    omega
  have hvtw : VtableSlotAt st'.data.dmem (addrOf K.vt) vtableCall (Kraken.label! K.tramp) := by
    refine ⟨hvt.1.1.of_agree fun i hi ↦ ?_, hvt.1.2⟩
    have hrd := hvt.2 i hi
    exact hM'.keep.keepOff hI hrd.1 hrd.2
  have hjob : JobAt c.X.p (K.job c n) st'.data.dmem := by
    refine ⟨fun h0 ↦ ?_, hM'.data, hM'.vt, hM'.tasks, hvtw⟩
    simp only [dataOk, decide_eq_true_eq] at hdata
    have := congrArg BitVec.toNat h0
    rw [show (K.job c n).data = c.base + BitVec.ofNat 64 K.data from rfl,
      toNat_add_ofNat _ _ (by omega)] at this
    simp at this
    omega
  have hcell : WordAt st'.data.dmem c.X.cell 8 c.X.w0 :=
    hI.pub.cellW.of_agree fun i hi ↦ by
      have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) :=
        ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
      exact hsh _ (.inr (.inr (.inr hin))) (fun hm ↦ PP.cellApart i hi hm.2)
        fun he' ↦ hI.pub.itCell (he' ▸ hin)
  have hpre : DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 st'.data := by
    refine ⟨hstk, ?_, ProverX64V3Clmul.Runtime.TopologyAt.of_agree hI.pub.topo fun i hi ↦
        hstat _ (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)), ?_, ?_, ?_, hcell,
      hI.pub.w0, hdf'⟩
    · rw [hrspm, hbase]
      omega
    · show NoWrap (reg st'.data .rdi) poolBytes
      rw [hrdim]; exact (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
    · show WordAt st'.data.dmem (reg st'.data .rdi + BitVec.ofNat 64 poolCounter) 8 0
      rw [hrdim]; exact hM'.counter
    · show JobAt (reg st'.data .rdi) (K.job c n) st'.data.dmem
      rw [hrdim]; exact hjob
  have hjoin : JoinAt c.X.p st'.data.dmem :=
    JoinAt.of_lock hpa hM'.keep.kept hM'.pool
      (fun i hi ↦ hstat _ (.inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))))
      hI.pub.panicNw hM'.entry hM'.exited hM'.lock
  have hpR : reg st'.data pR = c.X.p := (kp0 pR (by simp)).trans h.pool
  refine .done _ ⟨⟨hpc1, hrspm, hret, hret1, hT, hpre, hrdim, hjoin, hM'.pool, hM'.arr, hM'.keep,
    fun r hr ↦ ?_⟩, hpR, fun r hr ↦ (kp r hr).trans (h.kept r hr)⟩
  have hc := List.all_eq_true.mp hcr r hr
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨x, hx, rfl⟩, hs'⟩ := hc
  cases hsym : r.2.headSym K with
  | none =>
    have hl : (decide (r.2 = .lock) && regIn K.lockRegs r.1) = true := by
      rw [hsym] at hs'; exact hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    rw [kp _ hx, h.kept _ hx, hvL _ (regIn_iff.mp hl.2), hl.1]
    rfl
  | some s =>
    rw [hsym] at hs'
    simp only [List.any_eq_true, decide_eq_true_eq] at hs'
    obtain ⟨q, hq, rfl⟩ := hs'
    rw [kp _ hx, h.kept _ hx, hv _ hq]
    exact DVal.headSym_eval hh.it hsym

end

end ProverX64V3Clmul.DispKit

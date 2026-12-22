module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitWake

/-!
# `Witness::prove`'s inline dispatches: `drain`'s call (x86-64)

From `drain`'s call (`AtWokenK`): RDI the `Pool`, the return address pushed in the frame's lowest
`16` bytes (`callS`'s walk, its leaf checked by `callOk`), to `drain`'s entry (`AtDrain`): `drain`'s
precondition on the published job (`DispSite.job`, its vtable's `call` slot the trampoline,
`ProveVt`), the `Pool` as the join reads it (`JoinAt`), `PubKeep` and the site's `callRegs`
(`callRegsOk`: kept by the lock, the wake loop and the call, named by the head's walk).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (PubOff JoinAt wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- At `drain`'s call: region `0` the frame, RSP its `16`. -/
def callS : SState := init [2016] [(.rsp, .ptr 0 16)]

/-- **The call's one leaf**: `drain` called with RDI `pR`, returning to `back`; the return address
pushed at region `0`'s `8`, nothing else written; `pR` and `kr` kept. -/
def callOk (pR : Reg64) (kr : List Reg64) (back : Nat) : List Leaf → Bool
  | [lf] => decide (lf.conds = []) && decide (lf.stop = .call drainLabel back) &&
      decide (lf.S.reg .rdi = some (.reg pR)) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      decide (lf.S.mem = [⟨0, 8, 8, .retAddr⟩]) && writesIn [0] lf.S && keepsAll lf.S (pR :: kr)
  | _ => false

/-- **The site's `callRegs`**: each kept (`kr`) and named by the head's walk (`rs`). -/
def callRegsOk (K : DispSite) (rs : List (Reg64 × Sym)) (kr : List Reg64) : Bool :=
  K.callRegs.all fun r ↦ kr.any (fun x ↦ decide (x = r.1)) &&
    match r.2.sym K with
    | some s => rs.any fun q ↦ decide (q = (r.1, s))
    | none => false

/-- The job's environment word lies in the frame above the calls' slot. -/
def dataOk (K : DispSite) : Bool := decide (16 ≤ K.data ∧ K.data + 8 ≤ 2008)

end

public section

variable [Host] {c : Call} {K : DispSite} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {σc : RtState} {d0 : MachineData} {n : Nat}

/-- **`PubMemK` holds on** across a write of the frame's lowest `16` bytes (a call's return
address). -/
theorem PubMemK.of_low (he : Entry c) (hrun : RunAt c lines bl (sp1 c) σc d0) (hT : 2 ≤ c.X.T)
    (hsl : slotsOk K = true) {d1 d : DataMem} (hM : PubMemK K c n d0 d1) (hk : Kept d1 d)
    (hs : SameOutside d1 d (InRange c.base 16)) : PubMemK K c n d0 d := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hfr : ∀ q, InRange c.base 16 q → InRange c.base 2016 q := fun q hq ↦ by
    unfold InRange at hq ⊢; omega
  have hsh : ∀ q, c.X.Shared lines d0.dmem q → d.get? q = d1.get? q := fun q hq ↦
    hs q fun h16 ↦ hrun.stackX q (.inl (frame_scratch he (hfr q h16))) hq
  have hPool : ∀ q, InRange c.X.p poolBytes q → d.get? q = d1.get? q := fun q hq ↦
    hsh q (.inl (.inl ⟨hT, .inl hq⟩))
  have hP : ∀ {o m v : Nat}, o + m ≤ poolBytes → WordAt d1 (c.X.p + BitVec.ofNat 64 o) m v →
      WordAt d (c.X.p + BitVec.ofNat 64 o) m v := fun hom hw' ↦ hw'.of_agree fun i hi ↦
    hPool _ (by
      rw [add_add_ofNat]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))
  refine ⟨⟨fun q hq ↦ hk q (hM.keep.kept q hq), fun q hq ↦ ?_, (hsh _ (shared_it rfl)).trans hM.keep.it,
    fun q hq hin ↦ (hs q fun h16 ↦ hq (.inr (.inl h16))).trans (hM.keep.frame q hq hin),
    fun s hs' ↦ ?_⟩, fun i hi hn' ↦ (hPool _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)).trans
      (hM.pool i hi hn'), fun q hq ↦ (hsh q (.inl (.inl ⟨hT, .inr (.inl hq)⟩))).trans (hM.arr q hq),
    hP (by decide) hM.data, hP (by decide) hM.vt, hP (by decide) hM.tasks, hP (by decide) hM.counter,
    hP (by decide) hM.entry, hP (by decide) hM.exited, hP (by decide) hM.lock⟩
  · exact (hs q fun h16 ↦ hq (.inr (.inl (hfr q h16)))).trans (hM.keep.same q hq)
  · have hsl' := List.all_eq_true.mp hsl s hs'
    simp only [decide_eq_true_eq] at hsl'
    refine (hM.keep.slots s hs').of_agree fun i hi ↦ hs _ fun h16 ↦ ?_
    rw [add_add_ofNat] at h16
    have hb : (c.base + BitVec.ofNat 64 (s.1 + i)).toNat = c.base.toNat + (s.1 + i) :=
      toNat_add_ofNat _ _ (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at h16
    omega

/-- **A read byte** keeps its value from the entry under `PubKeep`. -/
theorem PubKeep.rd (he : Entry c) (hrun : RunAt c lines bl (sp1 c) σc d0)
    {sl : List (Nat × Nat × DVal)} {d : DataMem} (hk : PubKeep K c sl d0 d) {p : BitVec 64}
    (hp : c.Rd p) (hm : (c.m0.dmem.get? p).isSome) : d.get? p = c.m0.dmem.get? p :=
  (hk.same p fun hx ↦ by
    have hnS := hrun.rd_notShared he hp hm
    rcases hx with hx | hx | hx | hx
    · exact hnS (shared_it hx)
    · exact (he.rd _ hp).2.1 (frame_scratch he hx)
    · exact hnS (.inl (.inl hx))
    · exact (he.rd _ hp).2.1 (he.out_stack hx).1).trans (hrun.rd_get he hp hm)

end

/-! ## The call -/

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st0 : MachineState} {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {σc : RtState} {n : Nat} {sh : MachineState} {pR : Reg64} {kr : List Reg64}

/-- **`drain`'s call**: from `AtWokenK` to `drain`'s entry. -/
theorem call_step (hp : Placed code k) (he : Entry c)
    (hh : AtHead K k c A P g st0 W lines bl σc n sh) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true)
    (hdata : dataOk K = true) (hvt : ProveVt c.Rd c.m0.dmem K.vt K.tramp)
    {call : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts call callS = some lv) (hok : callOk pR kr K.back lv = true)
    (hcr : callRegsOk K rs kr = true) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ c.S)
    {v : Reg64 → BitVec 64} (hv : ∀ r ∈ rs, v r.1 = r.2.eval (DispSite.headEnv c sh.data))
    {st : MachineState} (h : AtWokenK K k c pR kr call n sh.data v st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtDrain K k c n Sd sh.data st' ∧
      reg st'.data pR = c.X.p ∧ ∀ r ∈ kr, reg st'.data r = v r) st := by
  have hrun := hh.away.run
  have hdisp := hrun.disp
  have PP := hdisp.pool hT
  have hpa := PP.pool
  have hM := h.mem
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hfc := he.frame_clean
  have hkd : ∀ q, (c.m0.dmem.get? q).isSome → (st.data.dmem.get? q).isSome := fun q hq ↦
    hM.keep.kept _ (hh.away.kept _ (hh.away.at0.kept _ hq))
  let env : Env := Env.ofMachine st.data [(c.base, 2016)] (fun _ ↦ 0)
    (Host.addrOf (k + K.back)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ hkd _ (hfc.2.1 i hi), hfc.1⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env callS st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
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
  have hb0 : env.regions[0]? = some (c.base, 2016) := rfl
  -- Memory: the return address at region `0`'s `8`, else as before.
  have hs : SameOutside st.data.dmem st'.data.dmem (InRange c.base 16) := fun q hq ↦ by
    by_cases hin : InRange c.base 2016 q
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hm'.mem 0 c.base 2016 hb0 j hj
      unfold memByte at this
      rw [hmem] at this
      have hj16 : ¬ (8 ≤ j ∧ j < 8 + 8) := fun h' ↦ hq (inRange_of_lt _ (by omega))
      simp only [findWrite, true_and, hj16, ite_false] at this
      exact this
    · exact get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ by
        rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hin hin'
  have hM' := hM.of_low he hrun hT hsl (hm'.kept_ro hwf) hs
  have hret := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm'.bytesAt_write hb0 (o := 8) (n := 8) (v := .retAddr) (by decide)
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
      st'.data.dmem.get? q = sh.data.dmem.get? q := fun q a b e ↦ hM'.keep.shared he hrun a b e
  have hstat : ∀ q, ProverX64V3Clmul.Runtime.Statics q →
      st'.data.dmem.get? q = sh.data.dmem.get? q := fun q hq ↦ by
    obtain ⟨a, b, e⟩ := statics_shared hrun hT hq
    exact hsh q a b e
  have hbase : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hdf' : st'.data.df = false := hm'.df.trans h.df
  -- `drain`'s precondition.
  have hstk : StackOk st'.data (Sd + drainFrame) := by
    refine ⟨by rw [hrspm, hbase]; unfold drainFrame at hSd ⊢; omega,
      by rw [hrspm, hbase]; omega, fun i hi ↦ ?_⟩
    refine hm'.kept_ro hwf _ (hkd _ (he.stack_mapped ?_))
    rw [he.stack_iff, hrspm]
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
    refine ⟨hvt.1.1.of_agree fun i hi ↦ ?_, hvt.2.1⟩
    have hrd := hvt.2.2 (40 + i) (by omega)
    rw [← add_add_ofNat] at hrd
    exact hM'.keep.rd he hrun hrd (hvt.1.1.1 i hi)
  have hjob : JobAt c.X.p (K.job c n) st'.data.dmem := by
    refine ⟨fun h0 ↦ ?_, hM'.data, hM'.vt, hM'.tasks, hvtw⟩
    simp only [dataOk, decide_eq_true_eq] at hdata
    have := congrArg BitVec.toNat h0
    rw [show (K.job c n).data = c.base + BitVec.ofNat 64 K.data from rfl,
      toNat_add_ofNat _ _ (by omega)] at this
    simp at this
    omega
  have hcell : WordAt st'.data.dmem c.X.cell 8 c.X.w0 :=
    hdisp.pub.cellW.of_agree fun i hi ↦ by
      have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) :=
        ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
      exact hsh _ (.inr (.inl (.inr (.inr hin)))) (fun hm ↦ PP.cellApart i hi hm.2)
        fun he' ↦ hdisp.pub.itCell (he' ▸ hin)
  have hpre : DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 st'.data := by
    refine ⟨hstk, ?_, ProverX64V3Clmul.Runtime.TopologyAt.of_agree hdisp.pub.topo fun i hi ↦
        hstat _ (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)), ?_, ?_, ?_, hcell,
      hdisp.pub.w0, hdf'⟩
    · rw [hrspm, hbase]
      have := he.rsp16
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
      hdisp.pub.panicNw hM'.entry hM'.exited hM'.lock
  have hpR : reg st'.data pR = c.X.p := (kp0 pR (by simp)).trans h.pool
  refine .done _ ⟨⟨hpc1, hrspm, hret, hret1, hT, hpre, hrdim, hjoin, hM'.pool, hM'.arr, hM'.keep,
    fun r hr ↦ ?_⟩, hpR, fun r hr ↦ (kp r hr).trans (h.kept r hr)⟩
  have hc := List.all_eq_true.mp hcr r hr
  simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨x, hx, rfl⟩, hs'⟩ := hc
  cases hsym : r.2.sym K with
  | none => rw [hsym] at hs'; cases hs'
  | some s =>
    rw [hsym] at hs'
    simp only [List.any_eq_true, decide_eq_true_eq] at hs'
    obtain ⟨q, hq, rfl⟩ := hs'
    rw [kp _ hx, h.kept _ hx, hv _ hq]
    exact DVal.sym_eval hh.it hsym

end

end ProverX64V3Clmul.KeccakGkr.Prove

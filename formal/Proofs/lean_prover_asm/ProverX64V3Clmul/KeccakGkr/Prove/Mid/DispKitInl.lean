module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitDone

/-!
# `Witness::prove`'s inline dispatches: the inline path and the clear (x86-64)

From the inline path's head (`AtInl`): with no task to the clear (`DispSite.clear`), else the
trampoline's call on `[0, n)` (`inlS`'s walk, its leaves checked by `inlOk`): `inl_step`. From
the trampoline's return or the clear, the clear's walk (`clrS`, `clrOk`) clears `IN_TASK` and
ends at the dispatch's end with `outRegs`: `clear_step`.

- `callee_low`: a callee's stack from region `0`'s `8` is the frame's lowest `16` bytes or the
  callees' stack below the frame;
- `PubKeep.of_low`: `PubKeep` across a write of the frame's lowest `16` bytes;
- `nS_eval`: the task count, as the head's walk named it, along the publication.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load apart_of_not_inRange)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- At the inline path's head: region `0` the frame, RSP its `16`. -/
def inlS : SState := init [2016] [(.rsp, .ptr 0 16)]

/-- No task: the task count `0`. -/
def cZ (K : DispSite) : SBool := .cmp .eq .W64 (.bin .and .W64 K.nS K.nS) (.lit 0)

/-- **The inline path's leaves**: with no task at the clear, memory and RSP and the registers `tr`
kept; else the trampoline called on `[0, n)` (RDI the environment, RSI `0`, RDX the count),
returning to `tback`, the return address pushed at region `0`'s `8`, `callRegs` and `tr` kept. -/
def inlOk (K : DispSite) (tr : List (Reg64 × DVal)) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦
    (decide (lf.stop = .at K.clear) && decide ((cZ K, true) ∈ lf.conds) && decide (lf.S.mem = []) &&
      decide (lf.S.reg .rsp = some (.ptr 0 16)) && keepsAll lf.S (tr.map Prod.fst)) ||
    (decide (lf.stop = .call K.tramp K.tback) && decide ((cZ K, false) ∈ lf.conds) &&
      decide (lf.S.reg .rdi = some (.ptr 0 K.data)) && decide (lf.S.reg .rsi = some (.lit 0)) &&
      decide (lf.S.reg .rdx = some K.nS) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
      decide (lf.S.mem = [⟨0, 8, 8, .retAddr⟩]) && writesIn [0] lf.S &&
      keepsAll lf.S (K.callRegs.map Prod.fst ++ tr.map Prod.fst))

/-- At the trampoline's return or the clear: the frame, `IN_TASK` (aliased by the frame word at
`itO` and the registers `itR`). -/
def clrS (K : DispSite) (itR : List Reg64) : SState := endS K.itO itR [] [] [] [] []

/-- The registers the clear knows, those `tr` the inline path keeps: by their value, or kept
from the head (`.kept x`) where the head's `headRegs` name them. -/
def knTr (K : DispSite) (tr : List (Reg64 × DVal)) (x : Reg64) (v : DVal) : Bool :=
  (tr.any fun q ↦ decide (q.1 = x) && decide (q.2 = v)) ||
    ((tr.any fun q ↦ decide (q.1 = x) && decide (q.2 = .kept x)) &&
      K.headRegs.any fun q ↦ decide (q.1 = x) && decide (q.2 = v))

/-- **The clear's leaves**: each at the dispatch's end (`endOk` with the head's slots, writing only
`IN_TASK`). -/
def clrOk (K : DispSite) (tr : List (Reg64 × DVal)) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ endOk K (knTr K tr) K.hslots [] lf.S lf.stop

/-- The registers `itR` hold `IN_TASK`'s address: registers of `tr` that say so. -/
def itROk (K : DispSite) (tr : List (Reg64 × DVal)) (itR : List Reg64) : Bool :=
  itR.all fun r ↦ knTr K tr r .it

/-- The registers `l` are callee-saved, so the trampoline keeps them. -/
def savedOk (l : List (Reg64 × DVal)) : Bool := l.all fun r ↦ calleeSaved r.1

/-- The registers `l` are named by the head's walk (`rs`). -/
def rsOk (K : DispSite) (l : List (Reg64 × DVal)) (rs : List (Reg64 × Sym)) : Bool :=
  l.all fun r ↦ match r.2.sym K with
    | some s => rs.any fun q ↦ decide (q = (r.1, s))
    | none => false

end

/-! ## Facts along the publication -/

public section

variable [Host] {c : Call} {K : DispSite} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {σc : RtState} {d0 : MachineData}

/-- **A callee's stack** from region `0`'s `8`, `S + 8 ≤ c.S` bytes: the frame's lowest `16` bytes
or the callees' stack below the frame. -/
theorem callee_low (he : Entry c) {m : MachineData} (hr : rspOf m = c.base + 8#64) {S : Nat}
    (hS : S + 8 ≤ c.S) {q : BitVec 64} (h : scratch m S q) :
    InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q := by
  obtain ⟨h1, h2, h3, h4, hn, hS0⟩ := he.rsp_toNat
  have hb8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  unfold scratch at h
  rw [hr] at h
  have e : (c.base + 8#64 - BitVec.ofNat 64 S).toNat = c.base.toNat + 8 - S := by
    rw [BitVec.toNat_sub_of_le (by
        rw [BitVec.le_def, hb8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      hb8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; omega), e] at h
  by_cases hq : c.base.toNat ≤ q.toNat
  · exact .inl (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)
  · exact .inr (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega)

/-- **`PubKeep` holds on** across a write of the frame's lowest `16` bytes. -/
theorem PubKeep.of_low (he : Entry c) (hrun : RunAt c lines bl (sp1 c) σc d0)
    (hsl : slotsOk K = true) {sl : List (Nat × Nat × DVal)} (hsub : ∀ s ∈ sl, s ∈ K.slots)
    {d1 d : DataMem} (hk : PubKeep K c sl d0 d1) (hk' : Kept d1 d)
    (hs : SameOutside d1 d (InRange c.base 16)) : PubKeep K c sl d0 d := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hfr : ∀ q, InRange c.base 16 q → InRange c.base 2016 q := fun q hq ↦ low_frame he hq
  refine ⟨fun q hq ↦ hk' q (hk.kept q hq), fun q hq ↦ ?_, ?_, fun q hq hin ↦ ?_, fun s hs' ↦ ?_⟩
  · exact (hs q fun h16 ↦ hq (.inr (.inl (hfr q h16)))).trans (hk.same q hq)
  · exact (hs _ fun h16 ↦ hrun.stackX _ (.inl (frame_scratch he (hfr _ h16))) (shared_it rfl)).trans hk.it
  · exact (hs q fun h16 ↦ hq (.inr (.inl h16))).trans (hk.frame q hq hin)
  · have hsl' := List.all_eq_true.mp hsl s (hsub s hs')
    simp only [decide_eq_true_eq] at hsl'
    refine (hk.slots s hs').of_agree fun i hi ↦ hs _ fun h16 ↦ ?_
    rw [add_add_ofNat] at h16
    have hb : (c.base + BitVec.ofNat 64 (s.1 + i)).toNat = c.base.toNat + (s.1 + i) :=
      toNat_add_ofNat _ _ (by omega)
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at h16
    omega

/-- **The task count** along the publication: as the head's walk names it (a register `rs` says
the head's walk keeps, or a frame word off the slots). -/
theorem nS_eval (he : Entry c) (hrun : RunAt c lines bl (sp1 c) σc d0) (hsl : slotsOk K = true)
    {rs : List (Reg64 × Sym)} (hn : nOk K rs = true) {sl : List (Nat × Nat × DVal)} {d : MachineData}
    (hk : PubKeep K c sl d0 d.dmem)
    (hregs : ∀ r ∈ rs, reg d r.1 = r.2.eval (DispSite.headEnv c d0)) {env : Env}
    (hr : ∀ x, env.regs x = reg d x) (hb0 : env.base 0 = c.base) (hm : env.mem0 = d.dmem) :
    K.nS.eval env = K.nS.eval (DispSite.headEnv c d0) := by
  revert hn
  cases hK : K.nS <;> intro hn <;> simp only [nOk, hK, Bool.false_eq_true] at hn
  case reg r =>
    obtain ⟨q, hq, hqr⟩ := List.any_eq_true.mp hn
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hqr
    have := hregs q hq
    rw [hqr.1, hqr.2] at this
    exact (hr r).trans this
  case load r o w =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    obtain ⟨⟨rfl, rfl⟩, hf⟩ := hn
    have hf' := hf
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    have hwo : wordOf d.dmem (c.base + BitVec.ofNat 64 o) 8 =
        wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8 := wordOf_congr fun i hi ↦ by
      rw [add_add_ofNat]
      exact frame_same he hrun hk (by omega) (by omega) (offSlots_of_free he hsl hf hi)
    show env.load 0 o 8 = (DispSite.headEnv c d0).load 0 o 8
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf', ProverX64V3Clmul.Trace.load_eq_wordOf', hb0, hm]
    exact congrArg (BitVec.ofNat 64) hwo

/-- **The registers' values**: from registers that hold the head's walk's values (`rs`). -/
theorem rs_val {l : List (Reg64 × DVal)} {rs : List (Reg64 × Sym)} (hcr : rsOk K l rs = true)
    (hit : K.itS.eval (DispSite.headEnv c d0) = c.X.it) {v : Reg64 → BitVec 64}
    (hv : ∀ r ∈ rs, v r.1 = r.2.eval (DispSite.headEnv c d0)) :
    ∀ r ∈ l, v r.1 = r.2.eval c d0 := fun r hr ↦ by
  have hc := List.all_eq_true.mp hcr r hr
  cases hsym : r.2.sym K with
  | none => simp only [hsym] at hc; cases hc
  | some s =>
    simp only [hsym, List.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨q, hq, rfl⟩ := hc
    rw [hv _ hq]
    exact DVal.sym_eval hit hsym

omit [Host] in
theorem allOf_of_forall {α : Type} {P : α → Prop} : ∀ {l : List α}, (∀ x ∈ l, P x) → AllOf P l
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, allOf_of_forall fun x hx ↦ h x (List.mem_cons_of_mem _ hx)⟩

omit [Host] in
theorem and64_self' (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by
  apply BitVec.eq_of_toNat_eq
  simp [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]

end

/-! ## The inline path's walk and the clear -/

public section

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st0 : MachineState} {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {σc : RtState} {n : Nat} {sh : MachineState}

/-- **The inline path**: from its head, with no task to the clear, memory and `tr` kept;
else to the trampoline's entry on `[0, n)`, `tr` kept. -/
theorem inl_step (hp : Placed code k) (he : Entry c) (hh : AtHead K k c A P g st0 W lines bl σc n sh)
    (hsl : slotsOk K = true) (hhs : hslotsOk K = true) (hn : nOk K rs = true)
    (hcr : rsOk K K.callRegs rs = true) {tr : List (Reg64 × DVal)} (htr : rsOk K tr rs = true)
    {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts K.inl inlS = some lv) (hok : inlOk K tr lv = true) {st : MachineState}
    (h : AtInl K k c rs sh.data st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (AtTramp K k c n sh.data st' ∧ ∀ r ∈ tr, reg st'.data r.1 = r.2.eval c sh.data) ∨
      (n = 0 ∧ st'.pc = Host.addrOf (k + K.clear) ∧ rspOf st'.data = c.base + 16#64 ∧
        st'.data.df = false ∧ st'.data.dmem = st.data.dmem ∧
        ∀ r ∈ tr, reg st'.data r.1 = r.2.eval c sh.data)) st := by
  have hrun := hh.away.run
  obtain ⟨h1, h2, h3, h4, hn', hS⟩ := he.rsp_toNat
  have hfc := he.frame_clean
  have hkd : ∀ q, (c.m0.dmem.get? q).isSome → (st.data.dmem.get? q).isSome := fun q hq ↦
    h.keep.kept _ (hh.away.kept _ (hh.away.at0.kept _ hq))
  let env : Env := Env.ofMachine st.data [(c.base, 2016)] (fun _ ↦ 0)
    (Host.addrOf (k + K.tback)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨fun i hi ↦ hkd _ (hfc.2.1 i hi), hfc.1⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env inlS st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = c.base + BitVec.ofInt 64 16
    exact h.rsp, trivial⟩ trivial trivial trivial
  have hb0 : env.regions[0]? = some (c.base, 2016) := rfl
  have hnS : K.nS.eval env = BitVec.ofNat 64 n :=
    (nS_eval he hrun hsl hn h.keep h.regs (fun _ ↦ rfl) (Env.base_eq hb0) rfl).trans hh.cnt
  have hcZ : (cZ K).eval env = decide (n = 0) := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (K.nS.eval env) (K.nS.eval env))
      (BitVec.ofNat 64 0) = _
    rw [hnS, and64_self', ProverX64V3Clmul.Trace.eq_apply hh.nLt (by decide)]
  have hcv := rs_val hcr hh.it h.regs
  have htv := rs_val htr hh.it h.regs
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) h.pc hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩ | h''
    · rw [hs]; trivial
    · rw [h''.1.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hl := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨hst, hc⟩, hmem⟩, hsp⟩, hkeep⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨hst, hc⟩, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hmem⟩, hwi⟩, hkeep⟩
  · have hz := mem_of_allOf hcs hc
    rw [hcZ] at hz
    rw [hst] at hpc'
    have kp : ∀ r ∈ tr.map Prod.fst, reg st'.data r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
    exact .done _ (.inr ⟨of_decide_eq_true hz, hpc', (hm'.regs .rsp _ hsp).trans (by
        show c.base + BitVec.ofInt 64 16 = c.base + 16#64; rfl),
      hm'.df.trans h.df, hm'.dmem_eq_ro hwf hmem,
      fun r hr ↦ (kp r.1 (List.mem_map.mpr ⟨r, hr, rfl⟩)).trans (htv r hr)⟩)
  · have hz := mem_of_allOf hcs hc
    rw [hcZ] at hz
    rw [hst] at hpc'
    obtain ⟨hpc1, hret1⟩ := hpc'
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
    have hret := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
      (hm'.bytesAt_write hb0 (o := 8) (n := 8) (v := .retAddr) (by decide)
        (wroteAt_get (by rw [hmem]; decide)))
    have kp : ∀ r ∈ K.callRegs.map Prod.fst ++ tr.map Prod.fst, reg st'.data r = reg st.data r :=
      fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr
    refine .done _ (.inl ⟨⟨hpc1, (hm'.regs .rsp _ hsp).trans (by
        show c.base + BitVec.ofInt 64 8 = c.base + 8#64; rfl),
      hret, hret1, (hm'.regs .rdi _ hdi).trans (by
        show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
        rw [BitVec.ofInt_natCast]), (hm'.regs .rsi _ hsi).trans rfl,
      (hm'.regs .rdx _ hdx).trans hnS, Nat.pos_of_ne_zero (of_decide_eq_false hz),
      hm'.df.trans h.df,
      h.keep.of_low he hrun hsl (fun s hs' ↦ of_decide_eq_true (List.all_eq_true.mp hhs s hs'))
        (hm'.kept_ro hwf) hs,
      fun q hT hq ↦ (hs q fun h16 ↦ hrun.stackX q (.inl (frame_scratch he (low_frame he h16)))
        (.inl (.inl ⟨hT, hq⟩))).trans (h.pool q hT hq),
      fun r hr ↦ (kp r.1 (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (hcv r hr)⟩,
      fun r hr ↦ (kp r.1 (List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩))).trans (htv r hr)⟩)

/-- **The clear**: from the trampoline's return or the clear (`a`), `IN_TASK` cleared, to the
dispatch's end with `outRegs`. -/
theorem clear_step (hp : Placed code k) (he : Entry c)
    (hh : AtHead K k c A P g st0 W lines bl σc n sh) {tr : List (Reg64 × DVal)} {itR : List Reg64}
    (hitR : itROk K tr itR = true) {a : Nat} {jt : List (Nat × Nat)} {cuts : List Nat}
    {lv : List Leaf} (hw : run code jt cuts a (clrS K itR) = some lv) (hok : clrOk K tr lv = true)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + a)) (hrsp : rspOf st.data = c.base + 16#64)
    (hkd : Kept sh.data.dmem st.data.dmem)
    (hitW : WordAt st.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat)
    (hregs : ∀ r ∈ tr, reg st.data r.1 = r.2.eval c sh.data)
    (hsl' : ∀ s ∈ K.hslots, s.2.1 = 8 →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c sh.data).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      st.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
        sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i))) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + K.done) ∧
      rspOf st'.data = c.base + 16#64 ∧ st'.data.df = st.data.df ∧
      (∀ r ∈ K.outRegs, reg st'.data r.1 = r.2.eval c sh.data) ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (· = c.X.it) ∧
      st'.data.dmem.get? c.X.it = some 0) st := by
  have hrun := hh.away.run
  have hdisp := hrun.disp
  obtain ⟨h1, h2, h3, h4, hn', hS⟩ := he.rsp_toNat
  have hfc := he.frame_clean
  have hkd0 : ∀ q, (c.m0.dmem.get? q).isSome → (st.data.dmem.get? q).isSome := fun q hq ↦
    hkd _ (hh.away.kept _ (hh.away.at0.kept _ hq))
  have hS0 : ∀ q, InRange c.base 2016 q → ¬ c.X.Shared lines sh.data.dmem q := fun q hq ↦
    hrun.stackX q (.inl (frame_scratch he hq))
  let env : Env := { Env.ofMachine st.data [(c.base, 2016), (c.X.it, 1)] with roRegions := [] }
  have h01 : Apart c.base 2016 c.X.it 1 := apart_of_not_inRange (by decide) (by decide)
    fun i hi hin ↦ by
      obtain rfl : i = 0 := by omega
      rw [ProverX64V3Clmul.Trace.add_ofNat_zero] at hin
      exact hS0 _ hin (shared_it rfl)
  have hwf : env.WFRo :=
    (Env.wf_of (env := env) ⟨⟨fun i hi ↦ hkd0 _ (hfc.2.1 i hi), hfc.1⟩,
      ⟨fun i hi ↦ hkd _ (hdisp.pub.inTask.1 i hi), by unfold NoWrap; have := c.X.it.isLt; omega⟩,
      trivial⟩ (List.pairwise_pair.mpr h01)).toWFRo
  have hb0 : env.regions[0]? = some (c.base, 2016) := rfl
  have hb1 : env.regions[1]? = some (c.X.it, 1) := rfl
  have hLit : env.load 0 K.itO 8 = c.X.it := by
    rw [eval_load (v := c.X.it.toNat) hitW, ProverX64V3Clmul.Trace.ofNat_toNat']
  have hkn : ∀ x v, knTr K tr x v = true → env.regs x = v.eval c sh.data := fun x v hx ↦ by
    simp only [knTr, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
    rcases hx with ⟨q, hq, rfl, rfl⟩ | ⟨⟨q, hq, rfl, hq2⟩, q', hq', hx, rfl⟩
    · exact hregs q hq
    · show reg st.data q.1 = _
      rw [hregs q hq, hq2, ← hx]
      exact hh.regs q' hq'
  have hm0 : Match env (clrS K itR) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, ?_⟩
    · show reg st.data .rsp = c.base + BitVec.ofInt 64 16
      exact hrsp
    · show env.load 0 K.itO 8 = c.X.it + BitVec.ofInt 64 0
      rw [hLit, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · refine allOf_of_forall fun x hx ↦ ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (by simpa using hx)
      show env.regs r = c.X.it + BitVec.ofInt 64 0
      rw [hkn r .it (List.all_eq_true.mp hitR r hr), ProverX64V3Clmul.Trace.add_ofInt_zero]
      rfl
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [endOk, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1]; trivial
  obtain ⟨hm', -, hpc'⟩ := h'
  obtain ⟨e1, e2, e3, e4, e5⟩ := end_leaf hwf hb0 hb1 hkn hsl' hfr (List.all_eq_true.mp hok lf hlf)
    hm' hpc'
  exact .done _ ⟨e1, e2, hm'.df, e5, hm'.kept_ro hwf,
    fun q hq ↦ e4 q hq fun r hr ↦ absurd hr (List.not_mem_nil), e3⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove

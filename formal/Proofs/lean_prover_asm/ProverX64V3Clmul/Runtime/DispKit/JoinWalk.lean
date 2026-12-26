module

public import ProverX64V3Clmul.Runtime.DispKit.End

/-!
# Inline pool dispatches: the join after `drain` (x86-64)

From `drain`'s return (`DispSite.back`): `entry`'s read (`joinS`, its leaf checked by `j0Ok`), the
`CLOSED` loop (`closeGood`; the `Pool` as `JoinAt` gives it, so the `cmpxchg` succeeds and `exited`
is the joined count `0`), both locks taken and released without a wake and no payload, `IN_TASK`
cleared, to the dispatch's end (`unlockGood`, `unS`: region `0` the frame, `1` `IN_TASK`, `2` the
`Pool`, `3` `GLOBAL_PANIC_COUNT`): `join_step`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubOff JoinOff JoinAt keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load apart_of_not_inRange apart_symm)

@[expose] public section

/-- After `drain`: region `0` the `Pool` (`pR`). -/
def joinS (pR : Reg64) : SState := init [640] [(pR, .ptr 0 0)]

/-- **`entry`'s read**: one leaf at the loop `cl`, RAX `entry`, `cR` `CLOSED` (set here, or with
`cSet` set before `drain`'s call and kept here: `DispCode.cSet`), no write, RSP, `pR` and `kr`
kept. -/
def j0Ok (pR : Reg64) (kr : List Reg64) (cl : Nat) (cR : Reg64) (cSet : Bool) : List Leaf → Bool
  | [lf] => decide (lf.conds = []) && decide (lf.stop = .at cl) &&
      decide (lf.S.reg .rax = some (.load 0 256 8)) &&
      (if cSet then keepsAll lf.S [cR] else decide (lf.S.reg cR = some (.lit 9223372036854775808))) &&
      decide (lf.S.mem = []) &&
      decide (lf.S.reg pR = some (.ptr 0 0)) && keepsAll lf.S (.rsp :: kr)
  | _ => false

/-- **The `CLOSED` loop's way out**, at `un`: `entry` written with `CLOSED` (`entry | cR`, or the
literal), nothing else; RSP, `pR` and `kr` kept. -/
def closeGood (pR : Reg64) (kr : List Reg64) (un : Nat) (cR : Reg64) (lf : Leaf) : Bool :=
  decide (lf.stop = .at un) &&
    decide (lf.S.mem = [⟨0, 256, 8, .bin .or .W64 (.reg .rax) (.reg cR)⟩] ∨
      lf.S.mem = [⟨0, 256, 8, .bin .or .W64 (.reg .rax) (.lit 9223372036854775808)⟩]) &&
    writesIn [0] lf.S && decide (lf.S.reg pR = some (.ptr 0 0)) && keepsAll lf.S (.rsp :: kr)

/-- `IN_TASK`'s aliases at the locks' release: the frame word at `itO`, or the registers `itR`
where there are some (`DispSite.itRegs`). -/
def unAl (itO : Nat) : List Reg64 → List (Sym × Nat × Int)
  | [] => [(.load 0 itO 8, 1, 0)]
  | x :: l => (x :: l).map fun y ↦ (.reg y, 1, 0)

/-- The locks' release's state: the frame, `IN_TASK` (aliased by `unAl`), the `Pool` (`pR`, and
with `lk` the frame word at `lockO` its dispatch lock; without, the release computes the lock's
address from `pR`; the registers `lkR` its dispatch lock, `DispSite.lockRegs`),
`GLOBAL_PANIC_COUNT`. -/
def unS (fsz itO lockO : Nat) (pR : Reg64) (itR : List Reg64 := []) (lk : Bool := true)
    (lkR : List Reg64 := []) : SState :=
  initRo [3] [fsz, 1, 640, 8] [(.rsp, .ptr 0 16), (pR, .ptr 2 0)] [(globalPanicCountLabel, 3)] []
    (unAl itO itR ++ (if lk then [(.load 0 lockO 8, 2, 536)] else []) ++
      lkR.map fun y ↦ (.reg y, 2, 536))

/-- The release writes in the `Pool` only the two locks' futex words and the payload's first
word, `0`. -/
def poolW (S : SState) : Bool :=
  keepsOff 2 640 [(536, 540), (544, 548), (552, 560)] S.mem && wroteAt 2 536 4 (.lit 0) S.mem &&
    wroteAt 2 544 4 (.lit 0) S.mem && wroteAt 2 552 8 (.lit 0) S.mem

/-- **The release's way out**: at the dispatch's end (`endOk` with every slot), the `Pool`'s writes
`poolW`. -/
def unlockGood (K : DispSite) (kr : List Reg64) (lf : Leaf) : Bool :=
  endOk K (knDrain K kr) K.slots [2] lf.S lf.stop && poolW lf.S

end

public section

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : DispCtx}
  {lines : Nat → BitVec 64 × Nat} {σc : RtState}
  {n : Nat} {sh : MachineState}

/-- **What a dispatch may release is none of the call's stack and none of the dispatch's fixed bytes**: both
stay data memory across it. -/
theorem call_mapped (hh : AtHeadK K k c σc lines n sh) {m m' : MachineData}
    (hkm : Kept sh.data.dmem m.dmem) (hk2 : KeptOff (RtMem σc c.X.T lines m.dmem) m.dmem m'.dmem)
    {q : BitVec 64} (hq : K.Stk c q ∨ c.X.Fixed sh.data.dmem q) : (m'.dmem.get? q).isSome := by
  have hI := hh.inv
  have hm : (sh.data.dmem.get? q).isSome :=
    hq.elim (hI.stkMapped q) fun h ↦ hI.mapped q (DispPool.shared_of_fixed h)
  refine hk2 q (fun h ↦ ?_) (hkm q hm)
  rcases h with h | h | ⟨i, hi, hin⟩
  · exact hq.elim (fun hs ↦ hI.stkOwn q hs h) fun hf ↦ (hI.own q (DispPool.shared_of_fixed hf)).1 h
  · exact not_isNone_of_isSome (hkm q hm) h
  · exact hq.elim (fun hs ↦ hI.stackX q hs (.inl (.inr (.inr ⟨i, hi, hin⟩)))) (hI.linesApart i hi q hin)

/-- **What `drain` keeps**: a fixed byte of the dispatch but the counter, and a byte of the call's
stack from region `0`'s `8`. -/
theorem drain_keeps (hh : AtHeadK K k c σc lines n sh)
    (hT : 2 ≤ c.X.T) {Sd : Nat}
    (hSd : Sd + drainFrame + 8 ≤ c.S) {md : MachineData} (hrsp : rspOf md = c.base + 8#64)
    (hkm : Kept sh.data.dmem md.dmem) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q) {d : DataMem}
    (hso : SameOutside md.dmem d (fun q ↦ scratch md (Sd + drainFrame) q ∨
      InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Bf q ∨ RtMem σc c.X.T lines md.dmem q))
    {q : BitVec 64}
    (hq : (c.X.Fixed sh.data.dmem q ∧ ¬ InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q) ∨
      (K.Stk c q ∧ c.base.toNat + 8 ≤ q.toNat)) :
    d.get? q = md.dmem.get? q := by
  have hI := hh.inv
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hb8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine hso q fun hx ↦ ?_
  rcases hq with ⟨hf, hc⟩ | ⟨hst, hle⟩
  · have hs : c.X.Shared lines sh.data.dmem q := DispPool.shared_of_fixed hf
    rcases hx with hx | hx | hx | hx
    · refine hI.stackX q (?_) hs
      unfold scratch at hx
      rw [hI.fr.stk_iff]
      rw [hrsp] at hx
      have e : (c.base + 8#64 - BitVec.ofNat 64 (Sd + drainFrame)).toNat =
          c.base.toNat + 8 - (Sd + drainFrame) := by
        rw [BitVec.toNat_sub_of_le (by
            rw [BitVec.le_def, hb8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold drainFrame at *; omega)]
            unfold drainFrame at *; omega), hb8, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold drainFrame at *; omega)]
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold drainFrame at *; omega), e] at hx
      unfold drainFrame at *
      omega
    · exact hc hx
    · exact (hBf q hx).2 hs
    · rcases hx with hx | hx | ⟨i, hi, hin⟩
      · exact (hI.own q hs).1 hx
      · exact not_isNone_of_isSome (hkm q (hI.mapped q hs)) hx
      · exact hI.linesApart i hi q hin hf
  · rcases hx with hx | hx | hx | hx
    · unfold scratch at hx
      rw [hrsp] at hx
      unfold InRange at hx
      have := hx
      rw [BitVec.toNat_sub, BitVec.toNat_sub] at this
      have hq := q.isLt
      simp only [BitVec.toNat_ofNat] at this
      rw [hb8] at this
      unfold drainFrame at *
      rw [Nat.mod_eq_of_lt (show Sd + 128 < 2 ^ 64 by omega)] at this
      omega
    · refine hI.stackX q (hst) (.inl (.inl ⟨hT, hT, .inl ?_⟩))
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
      rw [add_add_ofNat]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolCounter poolBytes; omega)
    · exact (hBf q hx).1 hst
    · rcases hx with hx | hx | ⟨i, hi, hin⟩
      · exact hI.stkOwn q hst hx
      · exact not_isNone_of_isSome (hkm q (hI.stkMapped q hst)) hx
      · exact hI.stackX q (hst) (.inl (.inr (.inr ⟨i, hi, hin⟩)))

omit [Host] in
/-- A pool byte off the counter. -/
theorem not_counter {p : BitVec 64} (hnw : NoWrap p poolBytes) {i : Nat} (hi : i < poolBytes)
    (h : i < 128 ∨ 136 ≤ i) :
    ¬ InRange (p + BitVec.ofNat 64 poolCounter) 8 (p + BitVec.ofNat 64 i) := fun hin ↦ by
  unfold NoWrap poolBytes at hnw
  unfold poolBytes at hi
  have e1 : (p + BitVec.ofNat 64 i).toNat = p.toNat + i := toNat_add_ofNat _ _ (by omega)
  have e2 : (p + BitVec.ofNat 64 poolCounter).toNat = p.toNat + 128 := toNat_add_ofNat _ _ (by
    unfold poolCounter; omega)
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e2]; omega), e1, e2] at hin
  omega

omit [Host] in
/-- The counter's bytes are the `Pool`'s. -/
theorem counter_pool {p q : BitVec 64} (h : InRange (p + BitVec.ofNat 64 poolCounter) 8 q) :
    InRange p poolBytes q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange h
  rw [add_add_ofNat]
  exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolCounter poolBytes; omega)

omit [Host] in
/-- `entry`'s `cmpxchg` succeeds when RAX and `entry` are `0`. -/
theorem cCas_eval [Kraken.Labels] {env : Env} (h1 : env.regs .rax = BitVec.ofNat 64 0)
    (h2 : env.load 0 256 8 = BitVec.ofNat 64 0) : cCas.eval env = true := by
  show CmpOp.apply .eq .W64 (env.regs .rax) (env.load 0 256 8) = true
  rw [h1, h2]; decide

omit [Host] in
/-- `exited` is the joined count `0` when RAX and `exited` are `0`, `cR` `CLOSED`. -/
theorem cExitJ_eval [Kraken.Labels] {env : Env} {cR : Reg64} (h1 : env.regs .rax = BitVec.ofNat 64 0)
    (h2 : env.regs cR = BitVec.ofNat 64 9223372036854775808)
    (h3 : env.load 0 384 8 = BitVec.ofNat 64 0) : (cExitJ cR).eval env = true := by
  show CmpOp.apply .eq .W64 (env.load 0 384 8) (BinOp.apply .bzhi .W64 (env.regs .rax)
    (BinOp.apply .merge .W8 (BinOp.apply .or .W64 (env.regs .rax) (env.regs cR))
      (BitVec.ofNat 64 63))) = true
  rw [h1, h2, h3]; decide

omit [Host] in
/-- `exited` is the joined count `0` when RAX and `exited` are `0`, `cR` `CLOSED` (`cExitR`'s form). -/
theorem cExitR_eval [Kraken.Labels] {env : Env} {cR : Reg64} (h1 : env.regs .rax = BitVec.ofNat 64 0)
    (h2 : env.regs cR = BitVec.ofNat 64 9223372036854775808)
    (h3 : env.load 0 384 8 = BitVec.ofNat 64 0) : (cExitR cR).eval env = true := by
  show CmpOp.apply .eq .W64 (env.load 0 384 8) (BinOp.apply .bzhi .W64 (env.regs .rax)
    (BinOp.apply .merge .W8 (env.regs cR) (BitVec.ofNat 64 63))) = true
  rw [h1, h2, h3]; decide

/-- **`entry`'s read and the `CLOSED` loop**: from `drain`'s return with the `Pool` at `p` as `JoinAt`
gives it (with `cSet`, `CLOSED` in the kept `cR`), to the locks' release (`un`): `entry` closed, written in
the `Pool` only, RSP, `pR` and `kr` kept. -/
theorem close_step (hp : Placed code k) {p : BitVec 64} {jt : List (Nat × Nat)} {cuts : List Nat}
    {pR cR : Reg64} {cSet : Bool} {kr : List Reg64} {back cl un : Nat}
    {lvJ : List Leaf} (hJ : run code jt cuts back (joinS pR) = some lvJ)
    (okJ : j0Ok pR kr cl cR cSet lvJ = true) {lvC : List Leaf}
    (hC : run code jt cuts cl (joinS pR) = some lvC)
    (okC : leavesOk (closeGood pR kr un cR) (closeBad cR) lvC = true) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + back)) (hpR : reg st.data pR = p)
    (hcR : cSet = true → reg st.data cR = BitVec.ofNat 64 9223372036854775808)
    (hJ2 : JoinAt p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + un) ∧
      (∀ r ∈ Reg64.rsp :: pR :: kr, reg st'.data r = reg st.data r) ∧
      st'.data.df = st.data.df ∧ Kept st.data.dmem st'.data.dmem ∧
      (∀ q, ¬ InRange p poolBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ i < poolBytes, (i < 256 ∨ 264 ≤ i) →
        st'.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolEntry) 8 entryClosed) st := by
  have hwfP : ∀ (d : MachineData), d.dmem = st.data.dmem → (Env.ofMachine d [(p, poolBytes)]).WFRo :=
    fun d hd' ↦ (Env.wf_of (env := Env.ofMachine d [(p, poolBytes)])
      ⟨⟨by show Mapped d.dmem _ _; rw [hd']; exact hJ2.mapped, hJ2.nw⟩, trivial⟩
      (List.pairwise_singleton _ _)).toWFRo
  have hmP : ∀ (d : MachineData), reg d pR = p → Match (Env.ofMachine d [(p, poolBytes)]) (joinS pR) d :=
    fun d h14 ↦ match_ofMachine ⟨rfl, trivial⟩
      ⟨by show reg d pR = p + BitVec.ofInt 64 0; rw [h14, ProverX64V3Clmul.Trace.add_ofInt_zero],
        trivial⟩ trivial trivial trivial
  obtain ⟨lf, rfl⟩ : ∃ lf, lvJ = [lf] := by
    match lvJ, okJ with
    | [lf], _ => exact ⟨lf, rfl⟩
    | [], h' => simp [j0Ok] at h'
    | _ :: _ :: _, h' => simp [j0Ok] at h'
  simp only [j0Ok, Bool.and_eq_true, decide_eq_true_eq] at okJ
  obtain ⟨⟨⟨⟨⟨⟨-, hstJ⟩, hraxJ⟩, hcJ⟩, hmemJ⟩, hpJ⟩, hkJ⟩ := okJ
  refine walk_cases hp hJ (hwfP st.data rfl) (fun lf' hlf ↦ by
      rw [List.mem_singleton] at hlf; subst hlf; rw [hstJ]; trivial) hpc
    (hmP st.data hpR) fun lf' hlf st4 h4 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm4, -, hpc4⟩ := h4
  rw [hstJ] at hpc4
  have hd4 : st4.data.dmem = st.data.dmem := hm4.dmem_eq_ro (hwfP st.data rfl) hmemJ
  have hpR4 : reg st4.data pR = p := (hm4.regs _ _ hpJ).trans (by
    show p + BitVec.ofInt 64 0 = p; rw [ProverX64V3Clmul.Trace.add_ofInt_zero])
  have kp4 : ∀ r ∈ Reg64.rsp :: pR :: kr, reg st4.data r = reg st.data r := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hkJ (by simp)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hpR4.trans hpR.symm
    · exact reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hkJ (List.mem_cons_of_mem _ hr)
  set env4 := Env.ofMachine st4.data [(p, poolBytes)] with henv4
  have hL : ∀ {o v : Nat}, WordAt st.data.dmem (p + BitVec.ofNat 64 o) 8 v →
      env4.load 0 o 8 = BitVec.ofNat 64 v := fun hw ↦
    eval_load (by show WordAt st4.data.dmem _ _ _; rw [hd4]; exact hw)
  have hrax4 : env4.regs .rax = BitVec.ofNat 64 0 :=
    (hm4.regs _ _ hraxJ).trans (eval_load (by
      show WordAt st.data.dmem (p + BitVec.ofNat 64 256) 8 0; exact hJ2.entry))
  have hcR4 : env4.regs cR = BitVec.ofNat 64 9223372036854775808 := by
    rcases Bool.eq_false_or_eq_true cSet with hs | hs
    · simp only [hs, ↓reduceIte] at hcJ
      exact (reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hcJ (List.mem_singleton_self _)).trans
        (hcR hs)
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hcJ
      exact hm4.regs _ _ hcJ
  have hbadC : ∀ cc ∈ closeBad cR, cc.1.eval env4 = !cc.2 := by
    intro cc hcc
    simp only [closeBad, List.mem_cons, List.not_mem_nil, or_false] at hcc
    rcases hcc with rfl | rfl | rfl
    · exact cCas_eval hrax4 (hL hJ2.entry)
    · exact cExitJ_eval hrax4 hcR4 (hL hJ2.exited)
    · exact cExitR_eval hrax4 hcR4 (hL hJ2.exited)
  have hwf4 := hwfP st4.data hd4
  refine walk_cases hp hC hwf4 (leavesOk_retOk okC) hpc4 (hmP st4.data hpR4) fun lf hlf st5 h5 ↦ ?_
  obtain ⟨hm5, hcs5, hpc5⟩ := h5
  have hg := leaf_good okC hbadC hlf hcs5
  simp only [closeGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hst5, hmem5⟩, hwi5⟩, hp5⟩, hk5⟩ := hg
  obtain ⟨v5, hmem5, hv5⟩ : ∃ v, lf.S.mem = [⟨0, 256, 8, v⟩] ∧ v.eval env4 = BitVec.ofNat 64 entryClosed := by
    rcases hmem5 with h | h
    · refine ⟨_, h, ?_⟩
      show BinOp.apply .or .W64 (env4.regs .rax) (env4.regs cR) = _
      rw [hrax4, hcR4]; decide
    · refine ⟨_, h, ?_⟩
      show BinOp.apply .or .W64 (env4.regs .rax) (BitVec.ofNat 64 9223372036854775808) = _
      rw [hrax4]; decide
  rw [hst5] at hpc5
  have kp5 : ∀ r ∈ Reg64.rsp :: pR :: kr, reg st5.data r = reg st4.data r := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hk5 (by simp)
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ((hm5.regs _ _ hp5).trans (by
        show p + BitVec.ofInt 64 0 = p; rw [ProverX64V3Clmul.Trace.add_ofInt_zero])).trans hpR4.symm
    · exact reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hk5 (List.mem_cons_of_mem _ hr)
  refine .done _ ⟨hpc5, fun r hr ↦ (kp5 r hr).trans (kp4 r hr),
    (hm5.df.trans hm4.df), fun q hq ↦ hm5.kept_ro hwf4 q (by
      show (st4.data.dmem.get? q).isSome; rw [hd4]; exact hq), fun q hq ↦ ?_, fun i hi hi' ↦ ?_, ?_⟩
  · rw [get?_of_unwritten hm5 hwf4 hwi5 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq hin]
    show st4.data.dmem.get? q = _
    rw [hd4]
  · have := hm5.mem 0 p poolBytes rfl i hi
    unfold memByte at this
    rw [hmem5] at this
    simp only [findWrite, true_and, show ¬ (256 ≤ i ∧ i < 256 + 8) by omega, ite_false] at this
    rw [this]
    show st4.data.dmem.get? _ = _
    rw [hd4]
  · have hb := hm5.bytesAt_write (r := 0) (b := p) (sz := poolBytes) rfl (o := 256) (n := 8) (v := v5) (by decide)
      (fun i hi ↦ by rw [hmem5]; simp [findWrite]; omega)
    rw [hv5] at hb
    have h := wordAt_of_bytesAt' hb (by decide)
    rwa [show (BitVec.ofNat 64 entryClosed).toNat = entryClosed by decide] at h

/-- The locks' release's environment: the frame, `IN_TASK`, the `Pool`, `GLOBAL_PANIC_COUNT`. -/
def unEnv [Kraken.Labels] (K : DispSite) (c : DispCtx) (p : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(c.base, K.fsz), (c.X.it, 1), (p, poolBytes), (addrOf globalPanicCountLabel, 8)]
    with roRegions := [3] }

/-- **The locks' release**: from the release's head (`un`) with the `Pool` at `p` (the dispatch
lock taken, the panic lock free and not poisoned, no payload, no panic), `IN_TASK`'s address in
the frame word `itO` (no `itRegs`) or in the registers `itRegs`, with `lk` the lock's in the frame
word `lockO`, and in the registers `lockRegs`, to the dispatch's end: `IN_TASK` cleared, the locks
released, the payload's word `0`, `outRegs` the named values. -/
theorem unlock_step (hp : Placed code k) {p : BitVec 64} {jt : List (Nat × Nat)}
    {cuts : List Nat} {pR : Reg64} {kr : List Reg64} {un lockO : Nat} {lk : Bool} {lvU : List Leaf}
    (hU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU)
    (okU : leavesOk (unlockGood K kr) unlockBad lvU = true) {d0 : MachineData} {st : MachineState}
    (hwf : (unEnv K c p st.data).WFRo) (hpc : st.pc = Host.addrOf (k + un))
    (hrsp : reg st.data .rsp = c.base + 16#64) (hpR : reg st.data pR = p)
    (hitW : K.itRegs = [] → WordAt st.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat)
    (hitR : ∀ r ∈ K.itRegs, reg st.data r = c.X.it)
    (hlockW : lk = true → WordAt st.data.dmem (c.base + BitVec.ofNat 64 lockO) 8
      (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (hlockR : ∀ r ∈ K.lockRegs, reg st.data r = p + BitVec.ofNat 64 poolDispatchLock)
    (hl : WordAt st.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 1)
    (hpl : WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0)
    (hpp : WordAt st.data.dmem (p + BitVec.ofNat 64 (poolPanicLock + 4)) 1 0)
    (hpay : WordAt st.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0)
    (hnp : NoPanic st.data.dmem)
    (hkn : ∀ x v, knDrain K kr x v = true → reg st.data x = v.eval c d0)
    (hsl : ∀ s ∈ K.slots, s.2.1 = 8 →
      WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c d0).toNat)
    (hfr : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      st.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
        d0.dmem.get? (c.base + BitVec.ofNat 64 (o + i))) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + K.done) ∧
      rspOf st'.data = c.base + 16#64 ∧ st'.data.df = st.data.df ∧
      (∀ r ∈ K.outRegs, reg st'.data r.1 = r.2.eval c d0) ∧
      Kept st.data.dmem st'.data.dmem ∧ st'.data.dmem.get? c.X.it = some 0 ∧
      (∀ q, q ≠ c.X.it → ¬ InRange p poolBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      (∀ i < poolBytes, ¬ ((536 ≤ i ∧ i < 540) ∨ (544 ≤ i ∧ i < 548) ∨ (552 ≤ i ∧ i < 560)) →
        st'.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolDispatchLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicLock) 4 0 ∧
      WordAt st'.data.dmem (p + BitVec.ofNat 64 poolPanicPayload) 8 0) st := by
  set env := unEnv K c p st.data with henv
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb1 : env.regions[1]? = some (c.X.it, 1) := rfl
  have hb2 : env.regions[2]? = some (p, poolBytes) := rfl
  have hLlk (h : lk = true) : env.load 0 lockO 8 = p + BitVec.ofNat 64 poolDispatchLock := by
    rw [eval_load (v := (p + BitVec.ofNat 64 poolDispatchLock).toNat) (hlockW h),
      ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match env (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      (allOf_of_forall fun x hx ↦ ?_)
    · show reg st.data .rsp = c.base + BitVec.ofInt 64 16
      exact hrsp
    · show reg st.data pR = p + BitVec.ofInt 64 0
      rw [hpR, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · rcases List.mem_append.mp hx with hx | hx
      swap
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        show reg st.data r = p + BitVec.ofInt 64 536
        rw [hlockR r hr]; rfl
      rcases List.mem_append.mp hx with hx | hx
      · revert hx hitW hitR
        cases K.itRegs with
        | nil =>
          intro hitW _ hx
          obtain rfl := List.mem_singleton.mp hx
          show env.load 0 K.itO 8 = c.X.it + BitVec.ofInt 64 0
          rw [eval_load (v := c.X.it.toNat) (hitW rfl), ProverX64V3Clmul.Trace.ofNat_toNat',
            ProverX64V3Clmul.Trace.add_ofInt_zero]
        | cons y l =>
          intro _ hitR hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          show reg st.data r = c.X.it + BitVec.ofInt 64 0
          rw [hitR r hr, ProverX64V3Clmul.Trace.add_ofInt_zero]
      · split at hx
        · next h =>
          obtain rfl := List.mem_singleton.mp hx
          show env.load 0 lockO 8 = p + BitVec.ofInt 64 536
          rw [hLlk h]; rfl
        · exact absurd hx List.not_mem_nil
  have hbad : ∀ cc ∈ unlockBad, cc.1.eval env = !cc.2 := by
    intro cc hcc
    simp only [unlockBad, List.mem_cons, List.not_mem_nil, or_false] at hcc
    rcases hcc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (BinOp.apply .shl .W64 (env.load 3 0 8) (BitVec.ofNat 64 1))
        (BinOp.apply .shl .W64 (env.load 3 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
      rw [eval_load (v := 0) (by
        show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
        rw [BitVec.add_zero]; exact hnp)]
      decide
    · show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 548 1))
        (UnOp.apply (.zext .W8) .W32 (env.load 2 548 1))) (BitVec.ofNat 64 0)) = false
      rw [eval_load (v := 0) hpp]; decide
    · show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 2 544 4) = true
      rw [eval_load (v := 0) hpl]; decide
    · show CmpOp.apply .eq .W32 (env.load 2 536 4) (BitVec.ofNat 64 2) = false
      rw [eval_load (v := 1) hl]; decide
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 2 552 8) (env.load 2 552 8))
        (BitVec.ofNat 64 0) = true
      rw [eval_load (v := 0) hpay]; decide
    · show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 2 552 8) (env.load 2 552 8))
        (BitVec.ofNat 64 0)) = false
      rw [eval_load (v := 0) hpay]; decide
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64
        (BinOp.apply .shl .W64 (env.load 3 0 8) (BitVec.ofNat 64 1))
        (BinOp.apply .shl .W64 (env.load 3 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0) = true
      rw [eval_load (v := 0) (by
        show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
        rw [BitVec.add_zero]; exact hnp)]
      decide
  refine walk_cases hp hU hwf (leavesOk_retOk okU) hpc hm0 fun lf hlf st' h' ↦ ?_
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hg := leaf_good okU hbad hlf hcs
  simp only [unlockGood, Bool.and_eq_true] at hg
  obtain ⟨hend, hpw⟩ := hg
  simp only [poolW, Bool.and_eq_true] at hpw
  obtain ⟨⟨⟨hko, w536⟩, w544⟩, w552⟩ := hpw
  have hbase0 : env.base 0 = c.base := Env.base_eq hb0
  obtain ⟨e1, e2, e3, e4, e5⟩ := end_leaf (K := K) (d0 := d0) hwf hb0 hb1 (kn := knDrain K kr)
    hkn hsl hfr hend hm' hpc'
  have hw0 : ∀ {o m : Nat}, o + m ≤ poolBytes → m ≤ 8 → wroteAt 2 o m (.lit 0) lf.S.mem = true →
      WordAt st'.data.dmem (p + BitVec.ofNat 64 o) m 0 := fun ho hm hw ↦
    wordAt_of_bytesAt' (x := BitVec.ofNat 64 0) (hm'.bytesAt_write hb2 ho (wroteAt_get hw))
      (Nat.pow_pos (by decide))
  refine .done _ ⟨e1, e2, hm'.df, e5, hm'.kept_ro hwf, e3, fun q hq hnp' ↦ e4 q hq fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb2] at hb; cases hb; exact hnp' hin,
    fun i hi hj ↦ ?_, hw0 (by decide) (by decide) w536, hw0 (by decide) (by decide) w544,
    hw0 (by decide) (by decide) w552⟩
  have := hm'.mem 2 p poolBytes hb2 i hi
  unfold memByte at this
  rw [keepsOff_none hko hi (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro ab (rfl | rfl | rfl) <;> simp only <;> omega)] at this
  exact this

/-- **The join**: from `drain`'s return (`st`, after `AtDrain`'s `md` under `drain`'s frame), through
`entry`'s read, the `CLOSED` loop and the locks' release, to the dispatch's end: `IN_TASK` cleared,
the pool between two dispatches, `entry` closed, `outRegs` the named values. -/
theorem join_step (hp : Placed code k)
    (hh : AtHeadK K k c σc lines n sh) (hT : 2 ≤ c.X.T) (hsl : slotsOk K = true)
    {kr : List Reg64} (hit : itOk K kr = true) {jt : List (Nat × Nat)} {cuts : List Nat} {pR : Reg64}
    {cl un lockO : Nat} {lk : Bool} (hlo : lk = true → (lockO, 8, DVal.lock) ∈ K.slots)
    (hlr : ∀ r ∈ K.lockRegs, knDrain K kr r .lock = true)
    (hcs : (pR :: kr).all (fun r ↦ calleeSaved r) = true) {cR : Reg64} {cSet : Bool}
    {lvJ : List Leaf} (hJ : run code jt cuts K.back (joinS pR) = some lvJ)
    (okJ : j0Ok pR kr cl cR cSet lvJ = true) {lvC : List Leaf}
    (hC : run code jt cuts cl (joinS pR) = some lvC)
    (okC : leavesOk (closeGood pR kr un cR) (closeBad cR) lvC = true) {lvU : List Leaf}
    (hU : run code jt cuts un (unS K.fsz K.itO lockO pR K.itRegs lk K.lockRegs) = some lvU)
    (okU : leavesOk (unlockGood K kr) unlockBad lvU = true) {Sd : Nat}
    (hSd : Sd + drainFrame + 8 ≤ c.S) {md : MachineState} (hd : AtDrain K k c n Sd sh.data md)
    (hpR : reg md.data pR = c.X.p)
    (hcR : cSet = true → reg md.data cR = BitVec.ofNat 64 9223372036854775808)
    (hcRs : cSet = true → calleeSaved cR = true) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines sh.data.dmem q) {st : MachineState}
    (hpc : st.pc = retOf md.data) (hrsp : rspOf st.data = rspOf md.data + 8#64)
    (hsv : SavedOff (RtMem σc c.X.T lines md.data.dmem) md.data st.data) (hdf : st.data.df = false)
    (hso : SameOutside md.data.dmem st.data.dmem (fun q ↦ scratch md.data (Sd + drainFrame) q ∨
      InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Bf q ∨
        RtMem σc c.X.T lines md.data.dmem q)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + K.done) ∧
      rspOf st'.data = c.base + 16#64 ∧ st'.data.df = false ∧
      (∀ r ∈ K.outRegs, reg st'.data r.1 = r.2.eval c sh.data) ∧
      Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (fun q ↦ q = c.X.it ∨ InRange c.X.p poolBytes q) ∧
      st'.data.dmem.get? c.X.it = some 0 ∧
      PoolAt c.X.p c.X.wp c.X.T st'.data.dmem ∧
      ∃ v, entryClosed ≤ v ∧ WordAt st'.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) st := by
  have hI := hh.inv
  have PP := hI.pool hT
  have hpa := PP.pool
  have hf := hI.fr
  have := hf.lo; have := hf.top; have := hf.f16; have := hf.S8
  have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.bytes hpa).2
  have hkm : Kept sh.data.dmem md.data.dmem := hd.keep.kept
  have hcs' : ∀ r ∈ pR :: kr, calleeSaved r = true := fun r hr ↦ List.all_eq_true.mp hcs r hr
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines sh.data.dmem q := fun q hq ↦
    hI.stackX q ((hI.fr.frame_stk hq))
  have keep2 : ∀ {q : BitVec 64},
      (c.X.Fixed sh.data.dmem q ∧ ¬ InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q) ∨
        (K.Stk c q ∧ c.base.toNat + 8 ≤ q.toNat) →
        st.data.dmem.get? q = md.data.dmem.get? q :=
    fun hq ↦ drain_keeps hh hT hSd hd.rsp hkm hBf hso hq
  have hPm : ∀ i < poolBytes, InRange c.X.p poolBytes (c.X.p + BitVec.ofNat 64 i) := fun i hi ↦
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have hGS : ∀ i < 8, ProverX64V3Clmul.Runtime.Statics (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi ↦ .inr (.inr (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
  have hncS : ∀ {q : BitVec 64}, ProverX64V3Clmul.Runtime.Statics q →
      ¬ InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q := fun hq hc ↦
    PP.not_statics ⟨hT, .inl (counter_pool hc)⟩ hq
  have hstat2 : ∀ {q : BitVec 64}, ProverX64V3Clmul.Runtime.Statics q →
      st.data.dmem.get? q = md.data.dmem.get? q := fun hq ↦
    keep2 (.inl ⟨.inr (.inr (.inl hq)), hncS hq⟩)
  have hJ2 : JoinAt c.X.p st.data.dmem := hd.join.of_agree
    (fun i hi ↦ call_mapped hh hkm hsv.2 (.inr (.inl ⟨hT, hT, .inl (hPm i hi)⟩)))
    (fun i hi1 hi2 ↦ keep2 (.inl ⟨.inl ⟨hT, hT, .inl (hPm i hi2)⟩, not_counter hpnw hi2 (.inr (by
      unfold ProverAsm.Runtime.poolEntry at hi1; omega))⟩))
    fun i hi ↦ hstat2 (hGS i hi)
  have hpRst : reg st.data pR = c.X.p := (hsv.1 pR (hcs' pR (by simp))).trans hpR
  have hback : st.pc = Host.addrOf (k + K.back) := hpc.trans hd.retA
  have hcRst : cSet = true → reg st.data cR = BitVec.ofNat 64 9223372036854775808 :=
    fun h ↦ (hsv.1 cR (hcRs h)).trans (hcR h)
  refine Eventually.bind (close_step hp hJ okJ hC okC hback hpRst hcRst hJ2) fun st5 h5 ↦ ?_
  obtain ⟨hpc5, kp5, hdf5, hk25, hoff5, hpool5, hen5⟩ := h5
  -- Frame bytes from region `0`'s `16`: as at `md`.
  have hfr5 : ∀ {o : Nat}, 16 ≤ o → o < K.fsz →
      st5.data.dmem.get? (c.base + BitVec.ofNat 64 o) = md.data.dmem.get? (c.base + BitVec.ofNat 64 o) :=
    fun h16 ho ↦ (hoff5 _ fun hin ↦ hS0 _ (inRange_of_lt _ ho) (.inl (.inl ⟨hT, hT, .inl hin⟩))).trans
      (keep2 (.inr ⟨hI.fr.frame_stack ho, by rw [toNat_add_ofNat _ _ (by omega)]; omega⟩))
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ (K.fsz - 8) := fun s hs ↦ by
    have := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at this
    omega
  have hslot5 : ∀ s ∈ K.slots, s.2.1 = 8 →
      WordAt st5.data.dmem (c.base + BitVec.ofNat 64 s.1) 8 (s.2.2.eval c sh.data).toNat :=
    fun s hs h8 ↦ by
      have hw := hd.keep.slots s hs
      rw [h8] at hw
      refine hw.of_agree fun i hi ↦ ?_
      rw [add_add_ofNat]
      exact hfr5 (by have := hsl8 s hs; omega) (by have := hsl8 s hs; omega)
  have hfrF : ∀ o, frameFree K o 8 = true → ∀ i < 8,
      st5.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) =
        sh.data.dmem.get? (c.base + BitVec.ofNat 64 (o + i)) := fun o hf i hi ↦ by
    have hf' := hf
    simp only [frameFree, Bool.and_eq_true, decide_eq_true_eq] at hf'
    rw [hfr5 (by omega) (by omega)]
    exact frame_same hI hd.keep (by omega) (by omega) (offSlots_of_free hI.fr hsl hf hi)
  have hit5 : K.itRegs = [] →
      WordAt st5.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat := fun hR ↦ by
    simp only [itOk, hR, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with hs | ⟨hf, hnh⟩
    · have h' := hslot5 _ hs rfl
      simp only [DVal.eval] at h'
      exact h'
    · refine (((hh.itW.resolve_left hnh).resolve_left (not_mem_slots_of_free hf)).resolve_right
        (· hR)).of_agree fun i hi ↦ ?_
      rw [add_add_ofNat]
      exact hfrF _ hf i hi
  have hPW : ∀ {o m v : Nat}, 264 ≤ o → o + m ≤ poolBytes →
      WordAt st.data.dmem (c.X.p + BitVec.ofNat 64 o) m v →
      WordAt st5.data.dmem (c.X.p + BitVec.ofNat 64 o) m v := fun h1' h2' hw ↦ hw.of_agree fun j hj ↦ by
    rw [add_add_ofNat]
    exact hpool5 _ (by omega) (.inr (by omega))
  have hnp5 : NoPanic st5.data.dmem := hJ2.noPanic.of_agree fun i hi ↦
    hoff5 _ fun hp' ↦ PP.not_statics ⟨hT, .inl hp'⟩ (hGS i hi)
  have hkd5 : ∀ {q}, K.Stk c q ∨ c.X.Fixed sh.data.dmem q → (st5.data.dmem.get? q).isSome := fun hq ↦
    hk25 _ (call_mapped hh hkm hsv.2 hq)
  have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by omega) (by decide)
    fun i hi hin ↦ by
      obtain rfl : i = 0 := by omega
      rw [ProverX64V3Clmul.Trace.add_ofNat_zero] at hin
      exact hS0 _ hin (shared_it rfl)
  have h02 : Apart c.base K.fsz c.X.p poolBytes := apart_of_not_inRange (by omega) (by decide)
    fun i hi hin ↦ hS0 _ hin (.inl (.inl ⟨hT, hT, .inl (hPm i hi)⟩))
  have h03 : Apart c.base K.fsz (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by omega)
    (by decide) fun i hi hin ↦ hS0 _ hin (.inr (.inl (hGS i hi)))
  have h12 : Apart c.X.it 1 c.X.p poolBytes := apart_of_not_inRange (by decide) (by decide)
    fun i hi hin ↦ PP.itApart (by
      rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact ⟨hT, .inl (hPm i hi)⟩)
  have h13 : Apart c.X.it 1 (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange (by decide)
    (by decide) fun i hi hin ↦ hI.pub.itStatics (by
      rw [← ProverX64V3Clmul.Runtime.eq_of_inRange_one hin]; exact hGS i hi)
  have h23 : Apart c.X.p poolBytes (addrOf globalPanicCountLabel) 8 := apart_of_not_inRange
    (by decide) (by decide) fun i hi hin ↦ PP.not_statics ⟨hT, .inl hin⟩ (hGS i hi)
  have hwf5 : (unEnv K c c.X.p st5.data).WFRo :=
    (Env.wf_of (env := unEnv K c c.X.p st5.data)
      ⟨⟨fun i hi ↦ hkd5 (.inl (hf.frame_stack hi)), hf.frame_nw⟩,
        ⟨fun i hi ↦ hkd5 (.inr (.inr (.inl (inRange_lt hi)))), by unfold NoWrap; have := c.X.it.isLt; omega⟩,
        ⟨fun i hi ↦ hk25 _ (hJ2.mapped i hi), hJ2.nw⟩, ⟨hnp5.1, hJ2.panicNw⟩, trivial⟩
      (by
        refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
          List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
        · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl | rfl
          · exact h01
          · exact h02
          · exact h03
        · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          rcases he' with rfl | rfl
          · exact h12
          · exact h13
        · intro e he'; simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
          subst he'; exact h23)).toWFRo
  have hrsp5 : reg st5.data .rsp = c.base + 16#64 := by
    refine (kp5 .rsp (by simp)).trans ?_
    show rspOf st.data = _
    rw [hrsp, hd.rsp, BitVec.add_assoc]
    congr 1
  have hlk5 : lk = true → WordAt st5.data.dmem (c.base + BitVec.ofNat 64 lockO) 8
      (c.X.p + BitVec.ofNat 64 poolDispatchLock).toNat := fun hl ↦ by
    have h' := hslot5 _ (hlo hl) rfl
    simp only [DVal.eval] at h'
    exact h'
  have hkn : ∀ x v, knDrain K kr x v = true → reg st5.data x = v.eval c sh.data := fun x v hx ↦ by
    simp only [knDrain, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨q, hq, hq1, hq2⟩, y, hy, hyx⟩ := hx
    subst hyx
    have e1 := kp5 y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    have e2 : reg st.data y = reg md.data y := hsv.1 y (hcs' y (List.mem_cons_of_mem _ hy))
    have e3 := hd.regs q hq
    rw [hq1, hq2] at e3
    exact e1.trans (e2.trans e3)
  have hitR5 : ∀ r ∈ K.itRegs, reg st5.data r = c.X.it := fun r hr ↦ by
    have hall : (K.itRegs.all fun x ↦ knDrain K kr x .it) = true := by
      unfold itOk at hit
      revert hit hr
      cases K.itRegs with
      | nil => intro _ hr; exact absurd hr List.not_mem_nil
      | cons y l => intro hit _; exact hit
    exact hkn r .it (List.all_eq_true.mp hall r hr)
  refine Eventually.bind (unlock_step (K := K) (d0 := sh.data) hp hU okU hwf5 hpc5 hrsp5
    ((kp5 pR (by simp)).trans hpRst) hit5 hitR5 hlk5 (fun r hr ↦ hkn r .lock (hlr r hr))
    (hPW (by decide) (by decide) hJ2.lock)
    (hPW (by decide) (by decide) hJ2.panicFutex) (hPW (by decide) (by decide) hJ2.panicPoison)
    (hPW (by decide) (by decide) hJ2.payload) hnp5 hkn hslot5 hfrF) fun st6 h6 ↦ .done _ ?_
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h6
  refine ⟨e1, e2, e3.trans (hdf5.trans hdf), e4, fun q hq ↦ e5 q (hk25 q hq), fun q hq ↦ ?_, e6,
    ProverX64V3Clmul.Runtime.PoolAt.of_join hpa (fun q hq _ ↦ e5 q (hkd5 (.inr (.inl ⟨hT, hq.elim (fun h ↦ ⟨hT, .inl h⟩)
      fun h ↦ h.elim (fun h ↦ ⟨hT, .inr (.inl h)⟩) id⟩)))) (fun i hi hpo hjo ↦ ?_) (fun q hq ↦ ?_)
      (fun q hq ↦ ?_) e9 e10 e11, entryClosed, Nat.le_refl _, hen5.of_agree fun j hj ↦ ?_⟩
  · have hn1 : q ≠ c.X.it := fun h' ↦ hq (.inl h')
    have hn2 : ¬ InRange c.X.p poolBytes q := fun h' ↦ hq (.inr h')
    exact (e7 q hn1 hn2).trans (hoff5 q hn2)
  · unfold PubOff at hpo
    unfold JoinOff at hjo
    rw [e8 i hi (by omega), hpool5 i hi (by omega),
      keep2 (.inl ⟨.inl ⟨hT, hT, .inl (hPm i hi)⟩, not_counter hpnw hi (by omega)⟩)]
    exact hd.pool i hi (by unfold PubOff; omega)
  · have hnp : ¬ InRange c.X.p poolBytes q := fun hin ↦
      ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers hpnw
        (ProverX64V3Clmul.Runtime.PoolAt.array hpa).2 hq hin
    have hni : q ≠ c.X.it := fun he' ↦ PP.itApart ⟨hT, .inr (.inl (he' ▸ hq))⟩
    rw [e7 q hni hnp, hoff5 q hnp, keep2 (.inl ⟨.inl ⟨hT, hT, .inr (.inl hq)⟩, fun hc ↦ hnp (counter_pool hc)⟩)]
    exact hd.arr q hq
  · have hnp : ¬ InRange c.X.p poolBytes q := fun hin ↦ PP.not_statics ⟨hT, .inl hin⟩ hq
    have hni : q ≠ c.X.it := fun he' ↦ hI.pub.itStatics (he' ▸ hq)
    rw [e7 q hni hnp, hoff5 q hnp, hstat2 hq]
    obtain ⟨a, b, e⟩ := statics_shared hI hT hq
    exact hd.keep.shared hI a b e
  · rw [add_add_ofNat]
    exact e8 _ (by unfold poolEntry poolBytes; omega) (by unfold poolEntry; omega)

end

end ProverX64V3Clmul.DispKit

module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitEnd

/-!
# `Witness::prove`'s inline dispatches: the join after `drain` (x86-64)

From `drain`'s return (`DispSite.back`): `entry`'s read (`joinS`, its leaf checked by `j0Ok`), the
`CLOSED` loop (`closeGood`; the `Pool` as `JoinAt` gives it, so the `cmpxchg` succeeds and `exited`
is the joined count `0`), both locks taken and released without a wake and no payload, `IN_TASK`
cleared, to the dispatch's end (`unlockGood`, `unS`: region `0` the frame, `1` `IN_TASK`, `2` the
`Pool`, `3` `GLOBAL_PANIC_COUNT`): `join_step`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (PubOff JoinOff JoinAt keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load apart_of_not_inRange apart_symm)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- After `drain`: region `0` the `Pool` (`pR`). -/
def joinS (pR : Reg64) : SState := init [640] [(pR, .ptr 0 0)]

/-- **`entry`'s read**: one leaf at the loop `cl`, RAX `entry`, RDX `CLOSED`, no write, RSP, `pR`
and `kr` kept. -/
def j0Ok (pR : Reg64) (kr : List Reg64) (cl : Nat) : List Leaf → Bool
  | [lf] => decide (lf.conds = []) && decide (lf.stop = .at cl) &&
      decide (lf.S.reg .rax = some (.load 0 256 8)) &&
      decide (lf.S.reg .rdx = some (.lit 9223372036854775808)) && decide (lf.S.mem = []) &&
      keepsAll lf.S (.rsp :: pR :: kr)
  | _ => false

/-- **The `CLOSED` loop's way out**, at `un`: `entry` written with `CLOSED`, nothing else; RSP,
`pR` and `kr` kept. -/
def closeGood (pR : Reg64) (kr : List Reg64) (un : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .at un) &&
    decide (lf.S.mem = [⟨0, 256, 8, .bin .or .W64 (.reg .rax) (.reg .rdx)⟩]) && writesIn [0] lf.S &&
    keepsAll lf.S (.rsp :: pR :: kr)

/-- The locks' release's state: the frame, `IN_TASK` (aliased by the frame word at `itO`), the
`Pool` (`pR`, and the frame word at `lockO` its dispatch lock), `GLOBAL_PANIC_COUNT`. -/
def unS (itO lockO : Nat) (pR : Reg64) : SState :=
  endS itO [] [640, 8] [3] [(pR, .ptr 2 0)] [(globalPanicCountLabel, 3)] [(.load 0 lockO 8, 2, 536)]

/-- The registers `drain`'s return knows: the site's `callRegs` among the kept `kr`. -/
def knDrain (K : DispSite) (kr : List Reg64) (x : Reg64) (v : DVal) : Bool :=
  K.callRegs.any (fun q ↦ decide (q.1 = x) && decide (q.2 = v)) && kr.any fun y ↦ decide (y = x)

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

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : Call} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st0 : MachineState}
  {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState}
  {n : Nat} {sh : MachineState}

/-- **What `drain` keeps**: a fixed byte of the dispatch but the counter, and a byte of the call's
stack from region `0`'s `8`. -/
theorem drain_keeps (he : Entry c) (hh : AtHead K k c A P g st0 W lines bl σc n sh)
    (hT : 2 ≤ c.X.T) {Sd : Nat}
    (hSd : Sd + drainFrame + 8 ≤ c.S) {md : MachineData} (hrsp : rspOf md = c.base + 8#64)
    (hkm : Kept sh.data.dmem md.dmem) {Bf : BitVec 64 → Prop}
    (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) {d : DataMem}
    (hso : SameOutside md.dmem d (fun q ↦ scratch md (Sd + drainFrame) q ∨
      InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q ∨ Bf q ∨ RtMem σc c.X.T lines md.dmem q))
    {q : BitVec 64}
    (hq : (c.X.Fixed sh.data.dmem q ∧ ¬ InRange (c.X.p + BitVec.ofNat 64 poolCounter) 8 q) ∨
      (scratchRet c.m0 c.n q ∧ c.base.toNat + 8 ≤ q.toNat)) :
    d.get? q = md.dmem.get? q := by
  have hrun := hh.away.run
  have hdisp := hrun.disp
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have hb8 : (c.base + 8#64).toNat = c.base.toNat + 8 := toNat_add_ofNat _ _ (by omega)
  refine hso q fun hx ↦ ?_
  rcases hq with ⟨hf, hc⟩ | ⟨hst, hle⟩
  · have hs : c.X.Shared lines sh.data.dmem q := Disp.shared_iff.mpr (.inl hf)
    rcases hx with hx | hx | hx | hx
    · refine hrun.stackX q (.inl ?_) hs
      unfold scratch at hx
      rw [he.stack_iff]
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
    · obtain ⟨b, hb, hin⟩ := hBf q hx
      exact (hrun.blOff b hb q hin).1 hs
    · rcases hx with hx | hx | ⟨i, hi, hin⟩
      · exact (hdisp.own q hs).1 hx
      · exact KeccakGkr.not_isNone_of_isSome (hkm q (hdisp.mapped q hs)) hx
      · exact hdisp.linesApart i hi q hin hf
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
    · refine hrun.stackX q (.inl hst) (.inl (.inl ⟨hT, .inl ?_⟩))
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hx
      rw [add_add_ofNat]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolCounter poolBytes; omega)
    · obtain ⟨b, hb, hin⟩ := hBf q hx
      exact he.block_not_stack hrun hb hin hst
    · rcases hx with hx | hx | ⟨i, hi, hin⟩
      · exact KeccakGkr.Frame.not_own he.rt hrun.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst hx
      · exact KeccakGkr.not_isNone_of_isSome (hkm q (hh.away.kept _ (hh.away.at0.kept _
          (he.stack_mapped hst)))) hx
      · exact hrun.stackX q (.inl hst) (.inl (.inr (.inr ⟨i, hi, hin⟩)))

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
/-- `exited` is the joined count `0` when RAX and `exited` are `0`, RDX `CLOSED`. -/
theorem cExitJ_eval [Kraken.Labels] {env : Env} (h1 : env.regs .rax = BitVec.ofNat 64 0)
    (h2 : env.regs .rdx = BitVec.ofNat 64 9223372036854775808)
    (h3 : env.load 0 384 8 = BitVec.ofNat 64 0) : cExitJ.eval env = true := by
  show CmpOp.apply .eq .W64 (env.load 0 384 8) (BinOp.apply .bzhi .W64 (env.regs .rax)
    (BinOp.apply .merge .W8 (BinOp.apply .or .W64 (env.regs .rax) (env.regs .rdx))
      (BitVec.ofNat 64 63))) = true
  rw [h1, h2, h3]; decide

/-- **`entry`'s read and the `CLOSED` loop**: from `drain`'s return with the `Pool` at `p` as `JoinAt`
gives it, to the locks' release (`un`): `entry` written in the `Pool` only, RSP, `pR` and `kr`
kept. -/
theorem close_step (hp : Placed code k) {p : BitVec 64} {jt : List (Nat × Nat)} {cuts : List Nat}
    {pR : Reg64} {kr : List Reg64} {back cl un : Nat}
    {lvJ : List Leaf} (hJ : run code jt cuts back (joinS pR) = some lvJ)
    (okJ : j0Ok pR kr cl lvJ = true) {lvC : List Leaf}
    (hC : run code jt cuts cl (joinS pR) = some lvC)
    (okC : leavesOk (closeGood pR kr un) closeBad lvC = true) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + back)) (hpR : reg st.data pR = p)
    (hJ2 : JoinAt p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + un) ∧
      (∀ r ∈ Reg64.rsp :: pR :: kr, reg st'.data r = reg st.data r) ∧
      st'.data.df = st.data.df ∧ Kept st.data.dmem st'.data.dmem ∧
      (∀ q, ¬ InRange p poolBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) ∧
      ∀ i < poolBytes, (i < 256 ∨ 264 ≤ i) →
        st'.data.dmem.get? (p + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) st := by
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
  obtain ⟨⟨⟨⟨⟨-, hstJ⟩, hraxJ⟩, hrdxJ⟩, hmemJ⟩, hkJ⟩ := okJ
  refine walk_cases hp hJ (hwfP st.data rfl) (fun lf' hlf ↦ by
      rw [List.mem_singleton] at hlf; subst hlf; rw [hstJ]; trivial) hpc
    (hmP st.data hpR) fun lf' hlf st4 h4 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm4, -, hpc4⟩ := h4
  rw [hstJ] at hpc4
  have hd4 : st4.data.dmem = st.data.dmem := hm4.dmem_eq_ro (hwfP st.data rfl) hmemJ
  have kp4 : ∀ r ∈ Reg64.rsp :: pR :: kr, reg st4.data r = reg st.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hm4.regs r v h) hkJ hr
  set env4 := Env.ofMachine st4.data [(p, poolBytes)] with henv4
  have hL : ∀ {o v : Nat}, WordAt st.data.dmem (p + BitVec.ofNat 64 o) 8 v →
      env4.load 0 o 8 = BitVec.ofNat 64 v := fun hw ↦
    eval_load (by show WordAt st4.data.dmem _ _ _; rw [hd4]; exact hw)
  have hrax4 : env4.regs .rax = BitVec.ofNat 64 0 :=
    (hm4.regs _ _ hraxJ).trans (eval_load (by
      show WordAt st.data.dmem (p + BitVec.ofNat 64 256) 8 0; exact hJ2.entry))
  have hrdx4 : env4.regs .rdx = BitVec.ofNat 64 9223372036854775808 := hm4.regs _ _ hrdxJ
  have hbadC : ∀ cc ∈ closeBad, cc.1.eval env4 = !cc.2 := by
    intro cc hcc
    simp only [closeBad, List.mem_cons, List.not_mem_nil, or_false] at hcc
    rcases hcc with rfl | rfl
    · exact cCas_eval hrax4 (hL hJ2.entry)
    · exact cExitJ_eval hrax4 hrdx4 (hL hJ2.exited)
  have hpR4 : reg st4.data pR = p := (kp4 pR (by simp)).trans hpR
  have hwf4 := hwfP st4.data hd4
  refine walk_cases hp hC hwf4 (leavesOk_retOk okC) hpc4 (hmP st4.data hpR4) fun lf hlf st5 h5 ↦ ?_
  obtain ⟨hm5, hcs5, hpc5⟩ := h5
  have hg := leaf_good okC hbadC hlf hcs5
  simp only [closeGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hst5, hmem5⟩, hwi5⟩, hk5⟩ := hg
  rw [hst5] at hpc5
  refine .done _ ⟨hpc5, fun r hr ↦ (reg_of_keepsAll (fun r v h ↦ hm5.regs r v h) hk5 hr).trans (kp4 r hr),
    (hm5.df.trans hm4.df), fun q hq ↦ hm5.kept_ro hwf4 q (by
      show (st4.data.dmem.get? q).isSome; rw [hd4]; exact hq), fun q hq ↦ ?_, fun i hi hi' ↦ ?_⟩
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

end

end ProverX64V3Clmul.KeccakGkr.Prove

module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitJoin
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `Witness::prove`'s inline dispatches: the kit's instance (x86-64)

`prove` inlines three pool dispatches (`map_collect`'s `BitFold`s, `chunks_mut`'s sums,
`fold_reduce`'s accumulators; the seams' segments `702 → 883`, `883 → 1239`, `1239 → 1590`). Each is
an instance of the dispatch kit (`ProverX64V3Clmul.Runtime.DispKit`): the site's frame is `prove`'s
(`2016` bytes from `Call.base`, RSP at its `16`), its context the call's (`Call.ctx`).

- `DispSite`: a site's numbers; `DispSite.kit` the kit's record with `prove`'s frame;
- `AtHead`: the head, away from the cuts (`Away`); `headInv_of` gives the kit's `HeadInv` there from
  `ProvePre`, the run so far and the vtable (`ProveVt`);
- `AtDone`: the dispatch's end, away from the cuts again (`atDone_of`, from the kit's `AtDoneK` and
  `RunAt.of_disp`);
- `pub_spec`, `disp_spec`, `disp_spec_pool`: the kit's theorems, stated with `prove`'s call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)

export ProverX64V3Clmul.DispKit (DVal DispPost DispWake lockS wake0S callS joinS unS inlS clrS)

@[expose] public section

/-! ## The site and the call -/

/-- **The kit's context of a call of `prove`**: its runtime, its dispatch's parameters, the frame's
base, the callees' stack. -/
@[coe, reducible] def Call.ctx [Kraken.Labels] (c : Call) : ProverX64V3Clmul.DispKit.DispCtx :=
  ⟨c.rt, ⟨c.X.T, c.X.p, c.X.wp, c.X.it, c.X.cell, c.X.w0, c.X.tbs, c.X.off⟩, c.base, c.lo, c.S⟩

instance [Kraken.Labels] : Coe Call ProverX64V3Clmul.DispKit.DispCtx := ⟨Call.ctx⟩

/-- **A dispatch site of `prove`**: the kit's numbers (`ProverX64V3Clmul.DispKit.DispSite`) but the
frame's size, `prove`'s `2016`. -/
structure DispSite where
  head : Nat
  inl : Nat
  back : Nat
  tback : Nat
  clear : Nat
  done : Nat
  itS : Sym
  nS : Sym
  data : Nat
  vt : Label
  tramp : Label
  slots : List (Nat × Nat × DVal)
  hslots : List (Nat × Nat × DVal)
  callRegs : List (Reg64 × DVal)
  outRegs : List (Reg64 × DVal)
  headRegs : List (Reg64 × DVal)
  itO : Nat

namespace DispSite

/-- The kit's record: `prove`'s frame, `2016` bytes. -/
@[reducible] def kit (K : DispSite) : ProverX64V3Clmul.DispKit.DispSite where
  head := K.head
  inl := K.inl
  back := K.back
  tback := K.tback
  clear := K.clear
  done := K.done
  fsz := 2016
  itS := K.itS
  nS := K.nS
  data := K.data
  vt := K.vt
  tramp := K.tramp
  slots := K.slots
  hslots := K.hslots
  callRegs := K.callRegs
  outRegs := K.outRegs
  headRegs := K.headRegs
  itO := K.itO

variable [Kraken.Labels]

/-- The head's symbolic state. -/
@[reducible] def headS (K : DispSite) : SState := K.kit.headS

/-- The head's environment over a machine's data: the frame (`2016` bytes from `c.base`), the
`IN_TASK` byte, `TOPOLOGY`'s `20` bytes (read-only). -/
def headEnv (c : Call) (d : MachineData) : Env :=
  { Env.ofMachine d [(c.base, 2016), (c.X.it, 1), (addrOf topologyLabel, topoBytes)] with
    roRegions := [2] }

/-- The job's environment: the frame's word at region offset `data`. -/
@[reducible] def e (K : DispSite) (c : Call) : BitVec 64 := K.kit.e c

/-- **The job** of `n` tasks. -/
@[reducible] def job (K : DispSite) (c : Call) (n : Nat) : Job := K.kit.job c n

end DispSite

/-- A site's head walk (the kit's `HeadCode`). -/
abbrev HeadCode [Kraken.Labels] (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) :=
  ProverX64V3Clmul.DispKit.HeadCode code K.kit rs

/-- A site's walks on the pool's path (the kit's `DispCode`). -/
abbrev DispCode [Kraken.Labels] (code : List Directive) (K : DispSite) :=
  ProverX64V3Clmul.DispKit.DispCode code K.kit

/-- A site's inline path and clear (the kit's `InlCode`). -/
abbrev InlCode [Kraken.Labels] (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) :=
  ProverX64V3Clmul.DispKit.InlCode code K.kit rs

section
variable [Host]

/-- The bytes a dispatch itself writes (the kit's `DispW`). -/
abbrev DispW (K : DispSite) (c : Call) (d0 : MachineData) (q : BitVec 64) : Prop :=
  ProverX64V3Clmul.DispKit.DispW K.kit c d0 q

/-- What the publication did to memory (the kit's `PubKeep`). -/
abbrev PubKeep (K : DispSite) (c : Call) (sl : List (Nat × Nat × DVal)) (d0 : MachineData)
    (d : DataMem) : Prop :=
  ProverX64V3Clmul.DispKit.PubKeep K.kit c sl d0 d

/-- At `drain`'s entry (the kit's `AtDrain`). -/
abbrev AtDrain (K : DispSite) (k : Nat) (c : Call) (n Sd : Nat) (d0 : MachineData)
    (st : MachineState) : Prop :=
  ProverX64V3Clmul.DispKit.AtDrain K.kit k c n Sd d0 st

/-- At the trampoline's entry (the kit's `AtTramp`). -/
abbrev AtTramp (K : DispSite) (k : Nat) (c : Call) (n : Nat) (d0 : MachineData)
    (st : MachineState) : Prop :=
  ProverX64V3Clmul.DispKit.AtTramp K.kit k c n d0 st

/-- At the inline path's head (the kit's `AtInl`). -/
abbrev AtInl (K : DispSite) (k : Nat) (c : Call) (rs : List (Reg64 × Sym)) (d0 : MachineData)
    (st : MachineState) : Prop :=
  ProverX64V3Clmul.DispKit.AtInl K.kit k c rs d0 st

/-- **At the head** (`K.head`), `n` tasks: RSP region `0`'s `16`, `itS` `IN_TASK`'s address and
`nS` the count `n`, away from the cuts since `A` at `st0` with the run's blocks `bl`, the lines
`lines`, the runtime at `σc` (`Away`: the direction flag clear). -/
structure AtHead (K : DispSite) (k : Nat) (c : Call) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st0 : MachineState)
    (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (σc : RtState)
    (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.head)
  rsp : rspOf st.data = c.base + 16#64
  it : K.itS.eval (DispSite.headEnv c st.data) = c.X.it
  cnt : K.nS.eval (DispSite.headEnv c st.data) = BitVec.ofNat 64 n
  nLt : n < 2 ^ 64
  away : Away k c A P g st0 W lines bl σc st.data
  regs : ∀ r ∈ K.headRegs, reg st.data r.1 = r.2.eval c st.data
  itW : (K.itO, 8, ProverX64V3Clmul.DispKit.DVal.it) ∈ K.hslots ∨
    WordAt st.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat

/-- **The dispatch's end** (`K.done`), from the head's data `d0`, with the runtime `σ'` and lines
`lines'` the call left: RSP region `0`'s `16`, the direction flag clear, `K.outRegs`; the call's
states `m`, `m'` with the site's facts `Val`, memory since the call's return changed only in
`DispW`; memory since the head changed only in `DispW`, the output's bytes `Bf` and the memory the
runtime could change at the head (`RtMem`); away from the cuts since
`A` at `st0` with the frame's bytes written, for any new blocks of the run. -/
structure AtDone (K : DispSite) (k : Nat) (c : Call) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st0 : MachineState)
    (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (σc : RtState)
    (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + K.done)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0
  val : ∃ m m', Val σc lines σ' lines' m m' ∧
    ∀ q, ¬ DispW K c d0 q → st.data.dmem.get? q = m'.dmem.get? q
  slots : ∀ s ∈ K.hslots, WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c d0).toNat
  same : Kept d0.dmem st.data.dmem ∧ SameOutside d0.dmem st.data.dmem (fun q ↦ DispW K c d0 q ∨
    Bf q ∨ RtMem σc c.X.T lines d0.dmem q)
  away : ∀ nb, NewBlocks c σc lines d0 σ' lines' nb →
    Away k c A P g st0 (fun q ↦ W q ∨ InRange c.base 2008 q) lines' (nb ++ bl) σ' st.data

end

/-! ## The statements -/

variable [Host]

/-- **The publication**: from the head, to `drain`'s entry (two tasks and two threads at least)
or the inline path's head. `Sd`: the claims' stack below `drain`'s frame; `Sw`: the futex wake's. -/
def PubSpec {code : List Directive} {K : DispSite} (D : DispCode code K) (k : Nat) (c : Call)
    (n Sd Sw : Nat) : Prop :=
  Placed code k → Entry c → Sd + drainFrame + 8 ≤ c.S → Sw + 8 ≤ c.S → FutexWakeSpec Sw →
  ProveVt c.Rd c.m0.dmem K.vt K.tramp →
  ∀ (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st0 : MachineState) (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (σc : RtState) (st : MachineState), AtHead K k c A P g st0 W lines bl σc n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtDrain K k c n Sd st.data st' ∨
      AtInl K k c D.rs st.data st') st

/-- **A dispatch**: from the head, under `drain`'s contract on the published job (`Sd` bytes of
stack for the claims, the site's precondition `PreD` from `AtDrain`) and the trampoline's (`Si`
bytes, `PreI` from `AtTramp`), each in `DispPost`'s shape with the output's bytes `Bf` (bytes of
the run's blocks `bl`, of positive sizes) and the site's facts `Val`, the machine reaches a stop
entry or the dispatch's end. With no task the call does not run: `Val` must then hold of the
head's memory. -/
def DispSpec {code : List Directive} {K : DispSite} (D : DispCode code K) (_I : InlCode code K D.rs)
    (k : Nat) (c : Call) (n Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  Placed code k → Entry c → Sd + drainFrame + 8 ≤ c.S → Si + 8 ≤ c.S → Sw + 8 ≤ c.S →
  FutexWakeSpec Sw → ProveVt c.Rd c.m0.dmem K.vt K.tramp →
  ∀ (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st0 : MachineState) (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (σc : RtState) (st : MachineState),
    (∀ b ∈ bl, 0 < b.2) → (∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) →
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m') →
    (∀ st', AtDrain K k c n Sd st.data st' → PreD σc lines st'.data) →
    SpecOrStop (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val) →
    (∀ st', AtTramp K k c n st.data st' → PreI σc lines st'.data) →
    (n = 0 → Val σc lines σc lines st.data st.data) →
    AtHead K k c A P g st0 W lines bl σc n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ σ' lines', AtDone K k c A P g st0 W lines bl σc Bf Val st.data σ' lines' st') st

/-- **A dispatch's pool path** (`fold_reduce`'s, whose inline path is the site's own): as
`DispSpec` without the trampoline, the machine reaches a stop entry, the dispatch's end after the
join, or the inline path's head (`AtInl`), which the site goes on from. -/
def DispSpecPool {code : List Directive} {K : DispSite} (D : DispCode code K) (k : Nat) (c : Call)
    (n Sd Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  Placed code k → Entry c → Sd + drainFrame + 8 ≤ c.S → Sw + 8 ≤ c.S → FutexWakeSpec Sw →
  ProveVt c.Rd c.m0.dmem K.vt K.tramp →
  ∀ (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st0 : MachineState) (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (σc : RtState) (st : MachineState),
    (∀ b ∈ bl, 0 < b.2) → (∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) →
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m') →
    (∀ st', AtDrain K k c n Sd st.data st' → PreD σc lines st'.data) →
    AtHead K k c A P g st0 W lines bl σc n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      (∃ σ' lines', AtDone K k c A P g st0 W lines bl σc Bf Val st.data σ' lines' st') ∨
      AtInl K k c D.rs st.data st') st

end

/-! ## The kit's context at the head -/

public section

variable [Host] {code : List Directive} {K : DispSite} {k : Nat} {c : Call} {A : Cut2}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st0 : MachineState}
  {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState}
  {n : Nat} {d : MachineData}

/-- A frame byte is the call's stack. -/
theorem frame_scratch (he : Entry c) {q : BitVec 64} (hq : InRange c.base 2016 q) :
    scratchRet c.m0 c.n q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  exact he.frame_stack hj

/-- The kit's shared bytes are the dispatch's. -/
theorem shared_kit {q : BitVec 64} (h : (c : ProverX64V3Clmul.DispKit.DispCtx).X.Shared lines d.dmem q) :
    c.X.Shared lines d.dmem q := by
  rcases h with (h | h | h) | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inl (.inr (.inr h))
  · exact .inr (.inl h)

/-- The kit's fixed bytes are the dispatch's. -/
theorem fixed_kit {q : BitVec 64} (h : (c : ProverX64V3Clmul.DispKit.DispCtx).X.Fixed d.dmem q) :
    c.X.Fixed d.dmem q := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- **`prove`'s frame** is the kit's: the callees' stack below it, `16`-aligned. -/
theorem frameOk_of (he : Entry c) : ProverX64V3Clmul.DispKit.FrameOk K.kit c := by
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  have := he.rsp16
  refine ⟨hS, ?_, ?_, show 16 < 2016 by decide, ?_⟩
  · show c.lo.toNat + (c.S - 8) = c.base.toNat
    omega
  · show c.base.toNat + 2016 ≤ 2 ^ 64
    omega
  · show c.base.toNat % 16 = 0
    omega

/-- The kit's call's stack is `prove`'s. -/
theorem stk_iff (he : Entry c) {q : BitVec 64} :
    K.kit.Stk c q ↔ scratchRet c.m0 c.n q := by
  rw [(frameOk_of (K := K) he).stk_iff, he.stack_iff]
  obtain ⟨h1, h2, h3, h4, hn, hS⟩ := he.rsp_toNat
  show c.lo.toNat ≤ q.toNat ∧ q.toNat < c.base.toNat + 2016 ↔
    c.lo.toNat ≤ q.toNat ∧ q.toNat < c.lo.toNat + (c.n + 8)
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, by omega⟩

/-- **The kit's context at the head**, from `prove`'s entry, the run there (away from the cuts) and
the vtable. -/
theorem headInv_of (he : Entry c) (ha : Away k c A P g st0 W lines bl σc d)
    (hvt : ProveVt c.Rd c.m0.dmem K.vt K.tramp) :
    ProverX64V3Clmul.DispKit.HeadInv K.kit c σc lines d := by
  have hrun := ha.run
  have hdisp := hrun.disp
  have hst : ∀ {q}, K.kit.Stk c q → scratchRet c.m0 c.n q := (stk_iff he).mp
  have hkd : ∀ q, (c.m0.dmem.get? q).isSome → (d.dmem.get? q).isSome := fun q hq ↦
    ha.kept _ (ha.at0.kept _ hq)
  refine ⟨frameOk_of he, fun q hq ↦ hkd _ (he.stack_mapped (hst hq)),
    fun q hq hs ↦ hrun.stackX q (.inl (hst hq)) (shared_kit hs),
    fun q hq ↦ KeccakGkr.Frame.not_own he.rt hrun.frame (fun _ hp ↦ (he.oldLine_off hp).1) (hst hq),
    fun l hl i hi hq ↦ he.rt.2.2.2.2.2 l hl i hi (hst hq),
    ⟨hrun.frame.2.1, hrun.frame.2.2.1, hrun.frame.2.2.2.2.2⟩, hdisp.pub, hdisp.pool, hdisp.tls,
    fun q hs ↦ hdisp.own q (shared_kit hs), fun q hs ↦ hdisp.mapped q (shared_kit hs),
    fun i hi q hq hf ↦ hdisp.linesApart i hi q hq (fixed_kit hf), ⟨?_, fun i hi ↦ ?_⟩⟩
  · -- the vtable's `call` slot, read bytes the run keeps
    refine ⟨hvt.1.1.of_agree fun i hi ↦ ?_, hvt.1.2⟩
    have hrd := hvt.2.2 (40 + i) (by omega)
    rw [← add_add_ofNat] at hrd
    exact hrun.rd_get he hrd (hvt.1.1.1 i hi)
  · have hrd := hvt.2.2 (40 + i) (by omega)
    rw [← add_add_ofNat] at hrd
    have hm := hvt.1.1.1 i hi
    exact ⟨fun h ↦ (he.rd _ hrd).2.1 (hst h),
      fun h ↦ hrun.rd_notShared he hrd hm (shared_kit h)⟩

/-- The kit's head from `prove`'s. -/
theorem AtHead.kit (he : Entry c) (hvt : ProveVt c.Rd c.m0.dmem K.vt K.tramp) {st : MachineState}
    (hh : AtHead K k c A P g st0 W lines bl σc n st) :
    ProverX64V3Clmul.DispKit.AtHeadK K.kit k c σc lines n st :=
  ⟨hh.pc, hh.rsp, hh.it, hh.cnt, hh.nLt, headInv_of he hh.away hvt, hh.away.df, hh.regs,
    hh.itW.imp_right fun h ↦ .inr (.inl h), .inl rfl, fun _ h ↦ by cases h⟩

/-- **The output's bytes**, bytes of the run's blocks, are none of the call's stack and none of the
dispatch's shared bytes. -/
theorem bf_kit (he : Entry c) {st : MachineState} (hh : AtHead K k c A P g st0 W lines bl σc n st)
    {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) :
    ∀ q, Bf q → ¬ K.kit.Stk c q ∧
      ¬ (c : ProverX64V3Clmul.DispKit.DispCtx).X.Shared lines st.data.dmem q := fun q hq ↦ by
  obtain ⟨b, hb, hin⟩ := hBf q hq
  exact ⟨fun h ↦ he.block_not_stack hh.away.run hb hin ((stk_iff he).mp h),
    fun h ↦ (hh.away.run.blOff b hb q hin).1 (shared_kit h)⟩

/-- **The dispatch's end**, away from the cuts again: from the kit's end (`AtDoneK`), with
`RunAt.of_disp`. -/
theorem atDone_of (he : Entry c) {st : MachineState}
    (hh : AtHead K k c A P g st0 W lines bl σc n st) (hsl : ProverX64V3Clmul.DispKit.slotsOk K.kit = true)
    (hpos : ∀ b ∈ bl, 0 < b.2) {Bf : BitVec 64 → Prop} (hBf : ∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q)
    {Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    {st' : MachineState}
    (h : ProverX64V3Clmul.DispKit.AtDoneK K.kit k c σc lines Bf Val st.data σ' lines' st') :
    AtDone K k c A P g st0 W lines bl σc Bf Val st.data σ' lines' st' := by
  set d0 := st.data with hd0
  have hrun := hh.away.run
  have hdisp := hrun.disp
  obtain ⟨h1, h2, h3, h4, hn, hS0⟩ := he.rsp_toNat
  obtain ⟨m, m', hval, hm', E⟩ := h.eff
  have hsl8 : ∀ s ∈ K.slots, 16 ≤ s.1 ∧ s.1 + s.2.1 ≤ 2008 ∧ 0 < s.2.1 := fun s hs ↦ by
    have := List.all_eq_true.mp hsl s hs
    simp only [decide_eq_true_eq] at this
    omega
  -- The bytes a dispatch writes are outer memory or the frame's.
  have hDW : ∀ q, DispW K c d0 q → InRange c.base 2008 q ∨ Out c q ∨ Unm c.m0 q := fun q hq ↦ by
    rcases hq with hq | hq | ⟨s, hs, hin⟩ | ⟨hT, hq⟩ | hq
    · exact .inr (.inl (.inr (.inr (.inr (.inl (by
        rw [hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))))))
    · change InRange c.base 16 q at hq
      exact .inl (by unfold InRange at hq ⊢; omega)
    · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
      have := hsl8 s hs
      have hb := toNat_add_ofNat c.base s.1 (by omega)
      have hb' := toNat_add_ofNat (c.base + BitVec.ofNat 64 s.1) j (by rw [hb]; omega)
      refine .inl ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb', hb]
      omega
    · exact .inr (.inl (.inr (.inr (.inl ⟨hT, (ProverX64V3Clmul.Runtime.poolMem_congr (hrun.arr hT) q).mp hq⟩))))
    · exact .inr (.inl (.inr (.inl hq)))
  have hW1 : ∀ q, ProverX64V3Clmul.DispKit.PubSet K.kit c d0 q → PubW c d0 q := fun q hq ↦ by
    rcases hq with hq | hq | hq | hq
    · exact .inr (.inr (by rw [hq]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _))
    · exact .inl (frame_scratch he hq)
    · exact .inr (.inl hq)
    · exact .inl (he.out_stack hq).1
  have hit0 : d0.dmem.get? c.X.it = some 0 := by
    have := (ProverX64V3Clmul.Runtime.wordAt_zero_iff.mp hdisp.pub.inTask) 0 (by decide)
    rwa [BitVec.add_zero] at this
  refine ⟨h.pc, h.rsp, h.df, h.regs, ⟨m, m', hval, hm'⟩, h.slots, h.same, fun nb hnb ↦ ?_⟩
  have hs2 : SameOutside m.dmem m'.dmem
      (fun q ↦ scratch m 0 q ∨ ((InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q) ∨
        (2 ≤ c.X.T ∧ InRange c.X.p poolBytes q)) ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q) :=
    fun q hq ↦ E.s2 q fun hx ↦ by
      rcases hx with hx | hx | hx | hx | hx
      · exact hq (.inr (.inl (.inl (.inl hx))))
      · exact hq (.inr (.inl (.inl (.inr hx))))
      · exact hq (.inr (.inl (.inr hx)))
      · exact hq (.inr (.inr (.inl hx)))
      · exact hq (.inr (.inr (.inr hx)))
  have hrun' := RunAt.of_disp he hrun E.k1 E.s1 hW1 E.step E.k2 hs2
    (fun q hq ↦ absurd (show _ < 0 from hq) (Nat.not_lt_zero _))
    (fun q hq ↦ by
      rcases hq with (hq | hq) | ⟨hT, hq⟩
      · change InRange c.base 16 q at hq
        exact .inl (frame_scratch he (by unfold InRange at hq ⊢; omega))
      · exact .inl (he.out_stack hq).1
      · exact .inr ⟨hT, .inl hq⟩) hBf E.k3 E.s3 (fun q hq ↦ hW1 q hq)
    E.pool (E.it.trans hit0.symm) E.arr hpos hnb
  refine hh.away.step h.same.1 h.same.2 (W' := InRange c.base 2008) (fun q hq ↦ ?_)
    (fun q hq ↦ .inl hq) hrun' h.df
  rcases hq with hq | hq | hq
  · exact hDW q hq
  · obtain ⟨b, hb, hin⟩ := hBf q hq
    exact .inr (hrun.block_out hb hin)
  · rcases hq with hq | hq | ⟨i, hi, hin⟩
    · exact .inr (hrun.born_out (.inl hq))
    · exact .inr (hrun.born_out (.inr hq))
    · rcases hrun.linesFrom i hi q hin with h' | h' | h'
      · exact .inr (.inl (.inl h'))
      · exact .inr (.inr h')
      · exact .inr (.inl (.inr (.inr (.inr (.inr h')))))

end

/-! ## The kit's theorems for `prove` -/

public section

variable [Host] {code : List Directive} {K : DispSite}

/-- **The publication.** -/
theorem pub_spec (D : DispCode code K) (k : Nat) (c : Call) (n Sd Sw : Nat) :
    PubSpec D k c n Sd Sw := by
  intro hp he hSd hSw hwake hvt A P g st0 W lines bl σc st hh
  exact ProverX64V3Clmul.DispKit.pub_specK D k c n Sd Sw hp hSd hSw hwake lines σc st
    (hh.kit he hvt)

/-- **A dispatch.** -/
theorem disp_spec (D : DispCode code K) (I : InlCode code K D.rs) (k : Nat) (c : Call)
    (n Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) :
    DispSpec D I k c n Sd Si Sw Bf Val PreD PreI := by
  intro hp he hSd hSi hSw hwake hvt A P g st0 W lines bl σc st hpos hBf hdrain hpreD htr hpreI
    hempty hh
  exact (ProverX64V3Clmul.DispKit.disp_specK D I k c n Sd Si Sw Bf Val PreD PreI hp hSd hSi hSw
    hwake lines σc st (bf_kit he hh hBf) hdrain hpreD htr hpreI hempty (hh.kit he hvt)).mono
    fun _ h ↦ h.imp_right fun ⟨σ', lines', h'⟩ ↦ ⟨σ', lines', atDone_of he hh D.okSl hpos hBf h'⟩

/-- **A dispatch's pool path.** -/
theorem disp_spec_pool (D : DispCode code K) (k : Nat) (c : Call) (n Sd Sw : Nat)
    (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) :
    DispSpecPool D k c n Sd Sw Bf Val PreD := by
  intro hp he hSd hSw hwake hvt A P g st0 W lines bl σc st hpos hBf hdrain hpreD hh
  exact (ProverX64V3Clmul.DispKit.disp_spec_poolK D k c n Sd Sw Bf Val PreD hp hSd hSw hwake lines
    σc st (bf_kit he hh hBf) hdrain hpreD (hh.kit he hvt)).mono
    fun _ h ↦ h.imp_right fun h' ↦ h'.imp_left fun ⟨σ', lines', h''⟩ ↦
      ⟨σ', lines', atDone_of he hh D.okSl hpos hBf h''⟩

end

#guard_axioms pub_spec
#guard_axioms disp_spec
#guard_axioms disp_spec_pool

end ProverX64V3Clmul.KeccakGkr.Prove

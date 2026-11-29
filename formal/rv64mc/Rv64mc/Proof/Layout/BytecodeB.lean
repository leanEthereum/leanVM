/-
  Rv64mc.Proof.Layout.BytecodeB

  `Flushes::bytecode` (195) never aborts where the heap at entry holds `bcBudget`: its functional contract
  (`BytecodeF.SpecF`) with no stopping set, under `Fits`. The budget is the block's `alloc` (`24 + 7`),
  `constant(g^opcode)`'s `47`, the buffer's `alloc` (`24 (len + 1) + 7`), both `spec_extend`s' charges (`rsvC` of the
  buffer's capacity, `ConcatFormB.rsvB_le`) and their sources' clones, and `tailB`: the prefix's `constant` and two
  `col`s and `counted`'s `cntBudget` at its call, `self`'s capacities read at entry (`pair_keep`).

  The proof is `BytecodeF`'s, segment by segment (`at68B`, `at52B`, `total`), each carrying the heap left for the
  calls after it. `alloc` is taken by `AllocW`, `gpow` and the drop glue keeping `NEXT` (`GpowN`, `DropN`),
  `constant` by `ConstBF`, `col` by `ColAB`, `spec_extend` by `SpecExtendFormB` through the source chosen by the
  vector's length (`SEPreSB`, `SEPostSB`), and `counted` by `CountedB` with `CountedFootT`'s `Grows` (`KPostB`,
  built at a lower heap end by `cntGB_lower`). The size check's failure is refuted (`len_ok`: `24 (len + 1)` lies
  in the heap), as is `alloc`'s null result (its result is at least `NEXT`).

  ## Main definitions

  * `ColAB`, `GpowN`, `KPreB`, `KPostB`, `SEPreSB`, `SEPostSB`, `pre0`, `tailB`, `bcBudget`, `PreB`, `SpecB`,
    `FitsS`

  ## Main results

  * `colAB_of`, `se_specSB`, `pair_keep`, `cnt_fits`, `hdr_next`, `se_fits`, `se_next`, `len_ok`, `at68B`, `at52B`,
    `total`, `cntGB_lower`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.BytecodeF
import Rv64mc.Proof.Layout.CountedB
import Rv64mc.Proof.Layout.SumChainB
import Rv64mc.Proof.Layout.ColB
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.RaiseB

namespace Rv64mc.Proof.Layout.BytecodeB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FormReprT (FormT FormsT vecT_lt)
open Rv64mc.Proof.Layout.PairT (FlushesT OutT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.ConcatFormT (Acc Slots Saved SliceFT buf_live out_cases keepM)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV AccV formIn_lo srcEx_of)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.BytecodeT (PreT PostT cnt_pre postF post7 blk out_of thru)
open Rv64mc.Proof.Layout.BytecodeF (PreF PostF sfx bytecode_eq accV_stepT kvals ops_at sePre_elim cnt_eq)
open Rv64mc.Proof.Layout.LayoutLimbB (ColBF ConstBF)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget rsvC rsvB_le)
open Rv64mc.Proof.Layout.SpecExtendFormB (formsB seBudget)
open Rv64mc.Proof.Layout.SumChainB (DropN)
open Rv64mc.Proof.Layout.TermAlT (FormAl)
open Rv64mc.Gen.Verifier.Layout.Flushes.Bytecode (Link tmpl d_c8_d6dfd6bc_words)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The callees -/

/-- `col` with no abort, its aligned contract's postcondition, and its heap use. -/
def ColAB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ColB.ColPreB env)
    (fun regs m r' m' => (Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs m r' m' ∧
      FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + 62) Term.Out

theorem colAB_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : ColBF env p i need) : ColAB env p i need :=
  h.mono (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨hc, _⟩, hb⟩⟩, hco⟩ => ⟨⟨ha, hf, hs, ⟨hc, hb⟩⟩, hco⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `gpow` keeping `NEXT`. -/
def GpowN (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun _ _ => True)
    (fun regs m r' m' => Gpow.Post regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)

/-- `counted`'s precondition with no abort, sealed so that the executor leaves it as one goal. -/
@[irreducible] def KPreB (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  CountedB.PreB env fl pre counter suffix regs m

/-- `counted`'s functional postcondition, its heap use and its footprint, sealed so that the executor keeps it as
    one hypothesis. -/
@[irreducible] def KPostB (env : Env) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form)
    (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  (CountedF.PostF env fl pre counter suffix regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + CountedB.cntBudget pre counter suffix regs m) ∧
    PairFootT.Grows env m m' (regs .x10)

theorem kPostB_foot {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPostB env fl pre counter suffix regs m r' m') :
    BytecodeT.KPostF env regs m r' m' := by
  unfold KPostB at h; unfold BytecodeT.KPostF CountedFootT.PostF; exact ⟨h.1.1.1, h.2⟩

theorem kPostB_flushes {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPostB env fl pre counter suffix regs m r' m') {a : Word} (ha : regs .x10 = a)
    {k : Nat} (hk : (regs .x13).toNat = k) :
    FlushesIn env m' a (Model.FlushesRust.counted fl pre counter k suffix) := by
  unfold KPostB at h; rw [← ha, ← hk]; exact h.1.1.2

theorem kPostB_next {fl : Flushes} {pre suffix : List Form} {counter : Form} {regs r' : Reg → Word}
    {m m' : MachineState} (h : KPostB env fl pre counter suffix regs m r' m') :
    (env.next m').toNat ≤ (env.next m).toNat + CountedB.cntBudget pre counter suffix regs m := by
  unfold KPostB at h; exact h.1.2

/-- `spec_extend`'s precondition with no abort, its source `f1` on an empty vector and `f2` otherwise, sealed. -/
@[irreducible] def SEPreSB (env : Env) (f1 f2 : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  SpecExtendFormB.PreB env (if (vecLen m (regs .x10)).toNat = 0 then f1 else f2) regs m

/-- `spec_extend`'s functional postcondition and its heap use, its source chosen as in `SEPreSB`, sealed. -/
@[irreducible] def SEPostSB (env : Env) (f1 f2 : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  SpecExtendFormF.PostF env (if (vecLen m (regs .x10)).toNat = 0 then f1 else f2) regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat +
      seBudget (if (vecLen m (regs .x10)).toNat = 0 then f1 else f2) regs m

theorem se_specSB {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : ∀ fs, HoldsT env p i need (SpecExtendFormB.PreB env fs)
      (fun regs m r' m' => SpecExtendFormF.PostF env fs regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + seBudget fs regs m) SpecExtendFormT.OutT)
    (f1 f2 : List Form) :
    HoldsT env p i need (SEPreSB env f1 f2) (SEPostSB env f1 f2) SpecExtendFormT.OutT := by
  unfold SEPreSB SEPostSB
  exact fun Q ret top rest regs m hpre hstop hk => h _ Q ret top rest regs m hpre hstop hk

/-! ## The budget -/

/-- The prefix `[constant(SEP_BYTECODE), col(0, 0)]`. -/
def pre0 : List Form := [Model.constantRust Model.sepBytecodeRust, Model.colRust 0 0]

/-- **The heap from the second `spec_extend` on**: `constant`'s `47`, two `col`s' `62`, and `counted`'s at its call
    (`self`'s capacities read at entry). -/
def tailB (ops : List Form) (regs : Reg → Word) (m : MachineState) : Nat :=
  47 + 62 + 62 + ccBudget pre0 [Model.colRust (regs .x11).toNat 1] (sfx (regs .x12) ops) + 62 +
    ccBudget pre0 [Model.colRust (regs .x11).toNat 0] (sfx (regs .x12) ops) + PairB.pairBudget regs m

/-- **The heap `bytecode` may use**: the block's `alloc` (`24 + 7`), `constant`'s `47`, the buffer's `alloc`, both
    `spec_extend`s' charges and clones, and `tailB`. -/
def bcBudget (ops : List Form) (regs : Reg → Word) (m : MachineState) : Nat :=
  31 + 47 + (24 * (ops.length + 1) + 7) + 2 * rsvC (ops.length + 1) +
    formsB [Model.constantRust (Model.gpowRust (regs .x12))] + formsB ops + tailB ops regs m

/-- **The precondition with no abort**: `PreF`, and the heap at entry holding `bcBudget`. -/
def PreB (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreF env fl ops regs m ∧ Fits env (bcBudget ops) regs m

/-- **`Flushes::bytecode` with no abort**, returning `Model.FlushesRust.bytecode`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ fl ops, HoldsT env p i need (PreB env fl ops) (PostF env fl ops) OutT

/-- The precondition with no abort, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  PreB env fl ops regs m

theorem preBS_eq {fl : Flushes} {ops : List Form} : PreBS env fl ops = PreB env fl ops := by unfold PreBS; rfl

/-- **`self`'s capacities kept** by a frame above the stack top. -/
theorem pair_keep {m M : MachineState} {top : Word} {regs R : Reg → Word} (hP : PreT env regs m)
    (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat) (hF : env.Frame top Tactic.F m M)
    (r10 : R .x10 = regs .x10) : PairB.pairBudget R M = PairB.pairBudget regs m := by
  obtain ⟨⟨hV1, -, ⟨ha1, -⟩, -⟩, -⟩ := hP
  rw [h2] at ha1
  have hlt := vecT_lt hV1
  have kM := keepM hlim hF
  have w0 := kM (regs .x10) (.inr (by omega))
  have w24 := kM (regs .x10 + 24#64) (.inr (by rw [toNat_add_ofNat (by omega)]; omega))
  unfold PairB.pairBudget; rw [r10, w24, w0]

/-- **`counted`'s `Fits` at its call**, from `tailB` at instruction 136: `NEXT` at most `constant`'s and two
    `col`s' higher, `self`'s capacities kept. -/
theorem cnt_fits {m M M5 : MachineState} {top : Word} {regs R : Reg → Word} {ops : List Form}
    (hP : PreT env regs m) (h2 : regs .x2 = top) (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hF : env.Frame top Tactic.F m M5) (hfit : (env.next M).toNat + tailB ops regs m ≤ env.heapEnd.toNat)
    (hn : (env.next M5).toNat ≤ (env.next M).toNat + 171) (r10 : R .x10 = regs .x10) (r13 : R .x13 = regs .x11) :
    Fits env (CountedB.cntBudget pre0 (Model.colRust (regs .x11).toNat 1) (sfx (regs .x12) ops)) R M5 := by
  have e := pair_keep hP h2 hlim hF r10
  unfold tailB at hfit
  unfold Fits CountedB.cntBudget
  rw [r13, e]
  omega


/-- **The header's stores keep `NEXT`.** -/
theorem hdr_next {M : MachineState} {top c B : Word} (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) :
    env.next (ConcatFormT.hdr M top c B) = env.next M := by
  have t88 := top_sub (top := top) (c := 18446744073709551528#64) (k := 88) rfl (by omega)
  have t80 := top_sub (top := top) (c := 18446744073709551536#64) (k := 80) rfl (by omega)
  have t72 := top_sub (top := top) (c := 18446744073709551544#64) (k := 72) rfl (by omega)
  unfold ConcatFormT.hdr
  rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega)]

/-- **`spec_extend`'s `Fits` at a call** into the vector at `H` of capacity `c`: `rsvC c` and the source's clones. -/
theorem se_fits {M0 M : MachineState} {H : Word} {n c l : Nat} {R : Reg → Word} {fs : List Form}
    (hA : Acc env M0 M H n c) (r10 : R .x10 = H) (hcnt : SpecExtendFormT.cnt R = l) (hroom : n + l ≤ c)
    (hfit : (env.next M).toNat + rsvC c + formsB fs ≤ env.heapEnd.toNat) : Fits env (seBudget fs) R M := by
  have := rsvB_le hA r10 hcnt hroom
  unfold Fits seBudget; omega

/-- **`spec_extend`'s heap use at a call** into the vector at `H` of capacity `c`. -/
theorem se_next {M0 M M' : MachineState} {H : Word} {n c l : Nat} {R : Reg → Word} {fs : List Form}
    (hA : Acc env M0 M H n c) (r10 : R .x10 = H) (hcnt : SpecExtendFormT.cnt R = l) (hroom : n + l ≤ c)
    (h : (env.next M').toNat ≤ (env.next M).toNat + seBudget fs R M) :
    (env.next M').toNat ≤ (env.next M).toNat + rsvC c + formsB fs := by
  have := rsvB_le hA r10 hcnt hroom
  unfold seBudget at h; omega

/-- **The size check passes**: `len + 1` is at most its bound where `24 (len + 1)` is within a heap below `2^32`. -/
theorem len_ok {x : Word} {n H : Nat} (hx : x.toNat = n) (hH : 24 * (n + 1) ≤ H ∧ H < 2 ^ 32) :
    ¬ 384307168202282325#64 < x + 1#64 := by
  rw [BitVec.lt_def, BitVec.toNat_add, hx]
  simp only [BitVec.toNat_ofNat]
  omega

section Tail

variable {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needK : Nat} (hnK : 160 + Constant.need ≤ need) (hnC : 160 + needC ≤ need)
    (hnN : 160 + needK ≤ need)
    (hdrop : DropN env p L.dropGlueVecForm.idx 0)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {fl : Flushes} {ops : List Form}
    (hcnt : HoldsT env p L.counted.idx needK
      (KPreB env fl pre0 (Model.colRust (regs .x11).toNat 1) (sfx (regs .x12) ops))
      (KPostB env fl pre0 (Model.colRust (regs .x11).toNat 1) (sfx (regs .x12) ops)) OutT)
    {needS : Nat} (hnS : 160 + needS ≤ need)
    (hse : HoldsT env p L.specExtend.idx needS (SEPreSB env [Model.constantRust (Model.gpowRust (regs .x12))] ops)
      (SEPostSB env [Model.constantRust (Model.gpowRust (regs .x12))] ops) SpecExtendFormT.OutT)
    (hk : ∀ r' m', HoldsT.post env (PostF env fl ops) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h2 : regs .x2 = top) (hpre : PreT env regs m) (hFl : FlushesIn env m (regs .x10) fl)
include hp hL hnK hnC hnN hdrop hconst hcol hcnt hnS hse hk hneed hW h16 h2 hpre hFl

omit hnS hse in
set_option rv_sym.heap true in
/-- **From the vector's second `spec_extend`** (instruction 136): `BytecodeF.at68F` with no abort, the heap holding
    `tailB`. -/
theorem at68B :
    ∀ R M M0 n c, (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x10 ∧
        Saved regs R) → Slots M top ret regs → env.Frame top Tactic.F m M → env.Static M → M.code = m.code →
      Acc env M0 M (top + 18446744073709551528#64) n c →
      AccV env M (top + 18446744073709551528#64) c (sfx (regs .x12) ops) → (sfx (regs .x12) ops).length = n →
      (env.next M).toNat + tailB ops regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩ := by
  intro R M M0 n c hR hsl hF hS hcd hA hV hn hfit
  have hP' : True → PreT env regs m := fun _ => hpre
  have hFl' : True → FlushesIn env m (regs .x10) fl := fun _ => hFl
  have hsl' : True → Slots M top ret regs := fun _ => hsl
  have hF' : True → env.Frame top Tactic.F m M := fun _ => hF
  have hA' : True → Acc env M0 M (top + 18446744073709551528#64) n c := fun _ => hA
  have hV' : True → AccV env M (top + 18446744073709551528#64) c (sfx (regs .x12) ops) := fun _ => hV
  have hnx : (env.next m).toNat ≤ (env.next M).toNat := hF.1
  have hnx' : (env.next M).toNat ≤ env.heapEnd.toNat := hF.2.1
  have hk' := hk
  have hfit0 := hfit
  unfold tailB at hfit
  clear hpre hsl hF hA hk hV hFl
  rv_introT hR
  rv_symT hp with [hL, hnK, hnC, hnN] using [hdrop, hconst (Model.ofLimbsW (4#64, 0#64)), hcol, hcnt]
  all_goals try (simp only [ColB.colBudget, TermB.termBudget]; omega)
  all_goals
    have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by omega
    obtain ⟨C5, F5, k5⟩ := cnt_pre (hP' trivial) h2 hW h16 hlim (hF' trivial) (hA' trivial) hret1_14 hret2_14
      hret3_14 hret3_16 ⟨hret3_17, hret3_18⟩ rfl hret4_14 hret4_16 ⟨hret4_17, hret4_18⟩ rfl hret5_14 hret5_16
      ⟨hret5_17, hret5_18⟩ rfl
    have V5 := kvals (hP' trivial) h2 hW hlim (hF' trivial) (hA' trivial) (hV' trivial) hn (hFl' trivial) hret1_14
      hret2_14 hret3_14 hret3_16 rfl hret4_14 hret4_16 rfl hret5_14 hret5_16 rfl
  · unfold KPreB CountedB.PreB CountedF.PreF
    refine ⟨⟨C5 _ ?_ ?_ ?_ ?_ ?_ ?_, V5 _ ?_ ?_ ?_ ?_ ?_⟩, ?_⟩
    any_goals rfl
    exact cnt_fits (hP' trivial) h2 (by omega) F5 hfit0 (by omega)
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
      (by simp only [Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte])
  all_goals
    obtain ⟨k6, F6, P6⟩ := postF (hP' trivial) h2 hW hlim F5 hret6_14 (kPostB_foot hret6_16) rfl
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8⟩ :=
      (hsl' trivial).keep (by omega) fun x l1 l2 => (k6 x l1 l2).trans (k5 x l1 l2)
  · exact t1
  · obtain ⟨F7, P7⟩ := post7 (hP' trivial) h2 hlim F6 (P6 _) hret7_14
    have Fl6 := kPostB_flushes hret6_16 rfl (k := (regs .x11).toNat) rfl
    have Fl7 : FlushesIn env m7 (regs .x10) (Model.FlushesRust.bytecode fl 0 (regs .x11).toNat (regs .x12).toNat ops)
        := by
      obtain ⟨⟨-, -, ⟨ha1, ha2⟩, -⟩, -, -, -, -⟩ := hP' trivial
      rw [h2] at ha1
      have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
      have hlay := env.layout
      have k7 := thru hret7_14 (by omega) fun _ h => h.elim
      have hFF := (P6 (fun _ => 0#64)).1.1
      rw [bytecode_eq]
      exact StateDerivedF.flushesIn_keep hFF.1 hFF.2.1 Fl6 hret7_14.1 (fun b hb => k7 b (.inl hb))
        fun b h1 h2 => k7 b (.inr (by omega))
    exact ⟨⟨rfl, t2, t3, t4, t5, t6, t7, t8, rfl, rfl, rfl, rfl, rfl⟩, F7, hret7_15, P7, Fl7⟩

set_option rv_sym.heap true in
/-- **From the join after the buffer's `alloc`** (instruction 52): `BytecodeF.at52F` with no abort, the heap holding
    both `spec_extend`s' charges (`rsvC` of the capacity each, and their sources' clones) and `tailB`. -/
theorem at52B :
    ∀ R M M3 (B q l : Word), (R .x2 = top + 18446744073709551456#64 ∧ R .x8 = regs .x11 ∧ R .x9 = regs .x10 ∧
        R .x18 = B ∧ R .x19 = l ∧ R .x20 = q ∧ Saved regs R) → Slots M top ret regs →
      env.Frame top Tactic.F m M3 → env.Frame top Tactic.F M3 M → env.Static M → M.code = m.code →
      M3.code = m.code → SliceFT env M3 top B 1#64 → SliceFT env M3 top q l →
      SliceV env M3 B 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] → SliceV env M3 q l ops →
      (R .x21).toNat = l.toNat + 1 → (R .x21).toNat * 24 < 2 ^ 63 →
      env.Fresh M3 M (R .x10) ((R .x21).toNat * 24) → (R .x10).toNat % 8 = 0 →
      (env.next M).toNat + 2 * rsvC (l.toNat + 1) + formsB [Model.constantRust (Model.gpowRust (regs .x12))] +
        formsB ops + tailB ops regs m ≤ env.heapEnd.toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 104, ret, top⟩ :: rest, R, M⟩ := by
  have h68 := at68B hp hL hnK hnC hnN hdrop hconst hcol hcnt hk hneed hW h16 h2 hpre hFl
  intro R M M3 B q l hR hsl hF3 hFM hS hcd hcd3 hB hq hBv hqv hc hc63 hfr hal hfit
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by simp only [Constant.need] at hnK; omega
  have hW3 : Windows env top M3 := hW.after hcd3 hF3.1
  have hlay := env.layout
  have hE := hW.heapEnd_le
  have htl := hW.top_le
  have hBw : B.toNat + 24 ≤ 0xc0000000 := by
    rcases hB with h | ⟨hw, -, -⟩
    · exact absurd h (by decide)
    · unfold InWin at hw; simp only [show (1#64).toNat = 1 from rfl] at hw; omega
  have hBr : (B + 24#64).toNat = B.toNat + 24 * (1#64).toNat := by
    rw [toNat_add_ofNat (by omega)]; rfl
  have hql := ConcatFormT.slice_lt hq hE
  obtain ⟨hA0, hF0, hS0, hk0⟩ := ConcatFormT.hdr_ok (by omega) h16 hW3 hFM hS hc63 (.inr ⟨hfr, hal⟩)
  have hsl0 := hsl.keep (by omega) hk0
  have hc0 : (ConcatFormT.hdr M top (R .x21) (R .x10)).code = m.code := by
    simp only [ConcatFormT.hdr, MachineState.code_setMem]; exact hcd
  have hk3 := keepM (by omega) hF0
  have hn0 : env.next (ConcatFormT.hdr M top (R .x21) (R .x10)) = env.next M := hdr_next (by omega)
  rw [hc] at hA0
  have e88 : (top + 18446744073709551528#64).toNat = top.toNat - 88 := top_sub (k := 88) rfl (by omega)
  have hV0 : AccV env (ConcatFormT.hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64) (l.toNat + 1) [] :=
    ⟨by simpa using BitVec.isLt _, fun k hk => absurd hk (by simp)⟩
  have hB' : True → SliceFT env M3 top B 1#64 := fun _ => hB
  have hq' : True → SliceFT env M3 top q l := fun _ => hq
  have hBv' : True → SliceV env M3 B 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] := fun _ => hBv
  have hqv' : True → SliceV env M3 q l ops := fun _ => hqv
  have hV0' : True → AccV env (ConcatFormT.hdr M top (R .x21) (R .x10)) (top + 18446744073709551528#64)
      (l.toNat + 1) [] := fun _ => hV0
  have hF3' : True → env.Frame top Tactic.F m M3 := fun _ => hF3
  have hnm : (env.next m).toNat ≤ (env.next M).toNat := Nat.le_trans hF3.1 hFM.1
  have hMx : (env.next M).toNat ≤ env.heapEnd.toNat := hFM.2.1
  have hfit' : True → (env.next M).toNat + 2 * rsvC (l.toNat + 1) +
      formsB [Model.constantRust (Model.gpowRust (regs .x12))] + formsB ops + tailB ops regs m ≤
      env.heapEnd.toNat := fun _ => hfit
  clear hk0 hsl hfr hc hc63 hB hq hF3 hFM hBv hqv hV0 hfit
  rv_introT hR
  rv_symT hp stop [136] with [hL] using [hse]
  · unfold SEPreSB
    rw [ite_eq_left (by exact hA0.2.1)]
    refine ⟨⟨sePre_elim (BytecodeT.se_pre hW3 hlim hA0 hk3 hF0.1 hF0.2.1 (hB' trivial)
      (by rw [show (1#64).toNat = 1 from rfl]; omega) ?_ ?_ ?_ ?_), srcEx_of hA0 (hB' trivial) (hBv' trivial) hk3
      hF0.1 (by rw [show (1#64).toNat = 1 from rfl]; omega) (by exact cnt_eq rfl hBr) rfl rfl⟩, ?_⟩
    rotate_right
    · refine se_fits hA0 rfl (cnt_eq rfl hBr) (by rw [show (1#64).toNat = 1 from rfl]; omega) ?_
      have := hfit' trivial
      rw [hn0]
      omega
    all_goals first | rfl | exact hBr
  · have P1 := hret1_16
    unfold SEPostSB at P1
    rw [ite_eq_left (by exact hA0.2.1)] at P1
    obtain ⟨hA1, hF1, hsl1⟩ := BytecodeT.call_post (l := 1) hW3 hlim hsl0 hF0 hA0 (by omega) hret1_14
      (by unfold ConcatFormT.SEPost; exact P1.1.1) rfl rfl hBr
    have l1 := hA1.2.1
    have N1 := se_next hA0 rfl (cnt_eq rfl hBr) (by rw [show (1#64).toNat = 1 from rfl]; omega) P1.2
    rw [hn0] at N1
    unfold SEPreSB
    rw [ite_eq_right (fun h => by have e : (vecLen m1 (top + 18446744073709551528#64)).toNat = 0 := h; omega)]
    refine ⟨⟨sePre_elim (BytecodeT.se_pre hW3 hlim hA1 (keepM (by omega) hF1) hF1.1 hF1.2.1 (hq' trivial)
      (by omega) ?_ ?_ ?_ ?_), srcEx_of hA1 (hq' trivial) (hqv' trivial) (keepM (by omega) hF1) hF1.1 (by omega)
      (by exact cnt_eq rfl (ConcatFormT.sh24 hql)) rfl rfl⟩, ?_⟩
    · rfl
    · rfl
    · rfl
    · exact ConcatFormT.sh24 hql
    · refine se_fits hA1 rfl (cnt_eq rfl (ConcatFormT.sh24 hql)) (by omega) ?_
      have := hfit' trivial
      omega
  · have P1 := hret1_16
    unfold SEPostSB at P1
    rw [ite_eq_left (by exact hA0.2.1)] at P1
    obtain ⟨hA1, hF1, hsl1⟩ := BytecodeT.call_post (l := 1) hW3 hlim hsl0 hF0 hA0 (by omega) hret1_14
      (by unfold ConcatFormT.SEPost; exact P1.1.1) rfl rfl hBr
    have hV1 := accV_stepT (fs := [Model.constantRust (Model.gpowRust (regs .x12))]) (hW := hW3) (hlim := by omega)
      (hA := hA0) (hV := hV0' trivial) (hacc := rfl) (hH := e88) (r10 := rfl) (hF := hF0) (hFs := hret1_14)
      (hP := P1.1) (hcnt := by rw [cnt_eq rfl hBr]; rfl)
      (hroom := by simp only [List.length_cons, List.length_nil]; omega)
    have l1 := hA1.2.1
    have N1 := se_next hA0 rfl (cnt_eq rfl hBr) (by rw [show (1#64).toNat = 1 from rfl]; omega) P1.2
    rw [hn0] at N1
    have P2 := hret2_16
    unfold SEPostSB at P2
    rw [ite_eq_right (fun h => by have e : (vecLen m1 (top + 18446744073709551528#64)).toNat = 0 := h; omega)] at P2
    obtain ⟨hA2, hF2, hsl2⟩ := BytecodeT.call_post (l := l.toNat) hW3 hlim hsl1 hF1 hA1 (by omega) hret2_14
      (by unfold ConcatFormT.SEPost; exact P2.1.1) rfl rfl (ConcatFormT.sh24 hql)
    have N2 := se_next hA1 rfl (cnt_eq rfl (ConcatFormT.sh24 hql)) (by omega) P2.2
    have hlo := (hqv' trivial).1
    have hV2 := accV_stepT (fs := ops) (hW := hW3) (hlim := by omega) (hA := hA1) (hV := hV1) (hacc := by simp)
      (hH := e88) (r10 := rfl) (hF := hF1) (hFs := hret2_14) (hP := P2.1)
      (hcnt := by rw [cnt_eq rfl (ConcatFormT.sh24 hql)]; omega) (hroom := by omega)
    refine h68 _ _ M3 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hsl2
      ((hF3' trivial).trans hF2 (by omega) fun _ h => h.elim) hret2_15 (hret2_17.trans (hret1_17.trans hc0)) hA2
      hV2 (by simp [sfx]; omega) ?_
    have := hfit' trivial
    omega

end Tail

/-- `Fits`, sealed so that the executor leaves it as one goal. -/
@[irreducible] def FitsS (env : Env) (B : (Reg → Word) → MachineState → Nat) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  Fits env B regs m

theorem fitsS_eq {B : (Reg → Word) → MachineState → Nat} : FitsS env B = Fits env B := by unfold FitsS; rfl

-- `BytecodeF.totalF`'s two executor runs, with the no-abort goals of both `alloc`s and `constant`, in one declaration.
set_option maxHeartbeats 300000 in
set_option rv_sym.heap true in
/-- **`Flushes::bytecode` never aborts** where the heap holds `bcBudget`, and returns `Model.FlushesRust.bytecode`,
    given its bound's word in the static data. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    (hd : DataRef.InData env [(L.d_c8_d6dfd6bc, d_c8_d6dfd6bc_words)])
    {need needA needG needH needC needS needK : Nat} (hnA : 160 + needA ≤ need) (hnG : 160 + needG ≤ need)
    (hnK : 160 + Constant.need ≤ need) (hnH : 160 + needH ≤ need) (hnC : 160 + needC ≤ need)
    (hnS : 160 + needS ≤ need) (hnN : 160 + needK ≤ need)
    (hal : StateDerivedB.AllocW env p L.alloc.idx needA) (hgpow : GpowN env p L.gpow.idx needG)
    (hconst : ConstBF env p L.constant.idx) (hhe : Aborts env p L.handleError.idx needH)
    (hse : ∀ fs, HoldsT env p L.specExtend.idx needS (SpecExtendFormB.PreB env fs)
      (fun regs m r' m' => SpecExtendFormF.PostF env fs regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + seBudget fs regs m) SpecExtendFormT.OutT)
    (hdrop : DropN env p L.dropGlueVecForm.idx 0) (hcol : ColAB env p L.col.idx needC)
    (hcnt : ∀ fl pre counter suffix, HoldsT env p L.counted.idx needK (CountedB.PreB env fl pre counter suffix)
      (fun regs m r' m' => (CountedF.PostF env fl pre counter suffix regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + CountedB.cntBudget pre counter suffix regs m) ∧
        PairFootT.Grows env m m' (regs .x10)) OutT)
    (hpanic : Aborts env p L.panicNounwindFmt.idx 0) : SpecB env p i need := by
  intro fl ops
  have hw1 := hd.words (List.mem_cons_self ..)
  have hal' : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m) := by
    rw [fitsS_eq]; exact hal
  have hconst' : ∀ value, HoldsT env p L.constant.idx Constant.need
      (fun regs m => (Constant.Pre env value regs m ∧ ConstantT.SretWin env regs m) ∧
        FitsS env TermB.termBudget regs m)
      (fun regs m r' m' => (Constant.Post env (Model.constantRust value) regs m r' m' ∧ FormAl m' (regs .x10)) ∧
        (env.next m').toNat ≤ (env.next m).toNat + 47) Term.Out := by
    rw [fitsS_eq]; exact hconst
  suffices h : HoldsT env p i need (PreBS env fl ops) (PostF env fl ops) OutT by rwa [preBS_eq] at h
  rv_autoT hp stop [54] with [hL, hw1] using [hal', hgpow, hpanic]
  all_goals
    have hPB : PreB env fl ops regs m := by rw [← preBS_eq]; exact hpre_6
    have hP0 := hPB.1
    have hP : PreT env regs m := hP0.1
    have hfit := hPB.2
    unfold Fits bcBudget at hfit
  · rw [fitsS_eq]; unfold Fits
    have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by simp only [Constant.need] at hnK; omega
    obtain ⟨-, -, -, -, hn0⟩ := ConcatFormT.saved_ok (top := top) (ret := ret) (regs := regs) (by omega) hpre_5 hpre_4
    simp only [ConcatFormT.saved] at hn0
    rw [hn0]
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    omega
  have hlim : env.stackLimit.toNat + 160 ≤ top.toNat := by simp only [Constant.need] at hnK; omega
  have hw13 := hP.2.2.2.2.1.1
  have ha13 : (regs .x13).toNat % 8 = 0 := hP.2.2.2.2.1.2.1.2.1
  unfold InWin at hw13
  simp only [Layouts.Vec.byteSize] at hw13
  have x8 : (regs .x13 + 8#64).toNat = (regs .x13).toNat + 8 := toNat_add_ofNat (by omega)
  have x16 : (regs .x13 + 16#64).toNat = (regs .x13).toNat + 16 := toNat_add_ofNat (by omega)
  have A14 := hret1_14
  have A16 := hret1_16
  have A17 := hret1_17
  have A18 := hret1_18
  have A19 : (env.next m1).toNat ≤ (env.next m).toNat + 31 := by
    have h := hret1_19
    simp only [Runtime.AllocB.allocBudget, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false,
      BitVec.toNat_ofNat] at h
    omega
  have A20 := hret1_20
  have G14 := hret3_14
  have G18 := hret3_18
  have G19 := hret3_19
  obtain ⟨rA, hrA⟩ : ∃ rA, rA = r1 := ⟨_, rfl⟩
  subst hrA
  clear hPB hfit
  rv_symT hp stop [104] with [hL, hw1] using [hconst' (Model.gpowRust (regs .x12)), hal', hhe]
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_8 hd (List.mem_cons_self ..) (by decide)).1
  all_goals try exact (Layout.CloneFormsT.data_ok hpre_8 hd (List.mem_cons_self ..) (by decide)).2
  all_goals
    have hfit : (env.next m).toNat + bcBudget ops regs m ≤ env.heapEnd.toNat := by
      have h := hpre_6; rw [preBS_eq] at h; exact h.2
    have hl : (MachineState.getMem m (regs .x13 + 16#64)).toNat = ops.length := hP0.2.2.1
    unfold bcBudget at hfit
  · rw [fitsS_eq]; unfold Fits; simp only [TermB.termBudget]; omega
  -- the size check's failure: not reached, `24 (len + 1)` is within the heap
  all_goals try exact absurd hc (len_ok (H := env.heapEnd.toNat) hl ⟨by omega, by have := hpre_8.heapEnd_le; omega⟩)
  all_goals
    obtain ⟨hsl0, hF0, hS0, hc0, hn0⟩ :=
      ConcatFormT.saved_ok (top := top) (ret := ret) (regs := regs) (by omega) hpre_5 hpre_4
    simp only [ConcatFormT.saved] at hsl0 hF0 hS0 hc0 hn0
    have hblk := blk (B := rA .x10) hP hpre_2 hpre_8 hlim hsl0 hF0 A14 A16 A17 A18 G14 hret1_14 ?rc hret1_16
      ⟨hret1_17, hret1_18⟩
    case rc => rfl
    obtain ⟨sl3, F3, hB, hq, hlen⟩ := hblk
    have k0 := keepM (by omega) F3
    have hso : top.toNat ≤ (regs .x13).toNat := hpre_2 ▸ hP.2.2.2.1.1
    have e8 : MachineState.getMem m1 (regs .x13 + 8#64) = MachineState.getMem m (regs .x13 + 8#64) :=
      k0 _ (.inr (by rw [x8]; omega))
    have e16 : MachineState.getMem m1 (regs .x13 + 16#64) = MachineState.getMem m (regs .x13 + 16#64) :=
      k0 _ (.inr (by rw [x16]; omega))
    rw [e8, e16] at hq
    rw [e16] at hlen
    obtain ⟨h24, h63⟩ := ConcatFormT.sz24 hc_2
    have hS1 : (MachineState.getMem m (regs .x13 + 16#64) + 1#64).toNat =
        (MachineState.getMem m (regs .x13 + 16#64)).toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl]; omega
  · exfalso
    have := congrArg BitVec.toNat hc
    rw [h24, hS1, show (0#64).toNat = 0 from rfl] at this
    omega
  · rw [h24]; omega
  · rw [fitsS_eq]; unfold Fits
    simp only [Runtime.AllocB.allocBudget, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    rw [h24, hS1]
    omega
  · have hN2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hN2
    rw [h24, hS1] at hN2
    rw [h24] at hret2_18
    have t160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
    have x2 := hret2_14.2.1
    have hlay := env.layout
    have htl := hpre_8.top_le
    have hna := hpre_8.nextAddr_ge
    have hcnt2 : HoldsT env p L.counted.idx needK
        (KPreB env fl pre0 (Model.colRust (regs .x11).toNat 1) (sfx (regs .x12) ops))
        (KPostB env fl pre0 (Model.colRust (regs .x11).toNat 1) (sfx (regs .x12) ops)) OutT := by
      unfold KPreB KPostB; exact hcnt _ _ _ _
    have hse2 := se_specSB hse [Model.constantRust (Model.gpowRust (regs .x12))] ops
    have hBv : SliceV env m1 (rA .x10) 1#64 [Model.constantRust (Model.gpowRust (regs .x12))] := by
      refine CountedF.sliceV_one ?_ (formIn_lo hret1_16 (by simp))
      rcases hB with h | ⟨hw, -, -⟩
      · exact absurd h (by decide)
      · unfold InWin at hw; simp only [show (1#64).toNat = 1 from rfl] at hw; omega
    have hqv := ops_at hP hpre_8 (by omega) F3 hP0.2.2
    refine at52B hp hL hnK hnC hnN hdrop hconst hcol hcnt2 hnS hse2 hk hpre_3 hpre_8 hpre_7 hpre_2 hP hP0.2.1
      _ _ m1 _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (sl3.keep (by omega) fun x l1 l2 => fkeep hret2_14 (.inr (by omega)) (.inr (by omega))
        (fun e => by rw [e] at l1; omega) id)
      F3 ((Tactic.frame_refl hret1_14.2.1).trans hret2_14 (by omega) fun _ h => h.elim) hret2_15
      (hret2_20.trans (hret1_20.trans (G19.trans (A20.trans hc0))))
      (hret1_20.trans (G19.trans (A20.trans hc0))) hB hq hBv hqv ?_ ?_ ⟨hret2_16, ?_⟩ hret2_17 ?_
    · exact hS1
    · rw [Tactic.rf_get_x21, hS1]; omega
    · simp only [Tactic.rf_get_x21, Tactic.rf_get_x10] at hret2_18 ⊢; simp only [hS1] at hret2_18 ⊢; omega
    · rw [Tactic.rf_get_x19, hl]; omega

/-! ## `counted` with its footprint at a lower heap end -/

section Raise

variable {H : Word}

theorem sliceFT_raise {m : MachineState} {top q n : Word} (h : SliceFT (env.lowerHeap H) m top q n) :
    SliceFT env m top q n :=
  h.imp id fun ⟨hw, hb, hf⟩ => ⟨hw.raise, hb, CountedB.formsT_raise hf⟩

theorem countedPreT_raise {regs : Reg → Word} {m : MachineState} (h : CountedT.PreT (env.lowerHeap H) regs m) :
    CountedT.PreT env regs m :=
  ⟨⟨AddScaledLowerB.vecT_raise h.1.1, AddScaledLowerB.vecT_raise h.1.2.1, h.1.2.2⟩, h.2.1,
    CountedB.flushesFormT_raise h.2.2.1, sliceFT_raise h.2.2.2.1, h.2.2.2.2.1,
    AddScaledLowerB.formT_raise h.2.2.2.2.2.1, sliceFT_raise h.2.2.2.2.2.2⟩

end Raise

/-- **`counted` with no abort, its heap use and its footprint at a lower heap end**: its no-abort contract there and
    its footprint contract at `e₀` (`HoldsT.of_holds_lower`); `Grows` reads only `NEXT`. -/
theorem cntGB_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : ∀ fl pre counter suffix, HoldsT (e₀.lowerHeap h) p i need
      (CountedB.PreB (e₀.lowerHeap h) fl pre counter suffix)
      (fun regs m r' m' => CountedF.PostF (e₀.lowerHeap h) fl pre counter suffix regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          CountedB.cntBudget pre counter suffix regs m) OutT)
    (hf : CountedFootT.SpecF e₀ p i need) (fl : Flushes) (pre : List Form) (counter : Form) (suffix : List Form) :
    HoldsT (e₀.lowerHeap h) p i need (CountedB.PreB (e₀.lowerHeap h) fl pre counter suffix)
      (fun regs m r' m' => (CountedF.PostF (e₀.lowerHeap h) fl pre counter suffix regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          CountedB.cntBudget pre counter suffix regs m) ∧
        PairFootT.Grows (e₀.lowerHeap h) m m' (regs .x10)) OutT :=
  (HoldsT.of_holds_lower (hw fl pre counter suffix) hf.holds_abort
      fun _ _ hP hW => ⟨countedPreT_raise hP.1.1, hW.raise he⟩).mono
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, hq, hq'⟩, hc⟩ => ⟨⟨ha, hf', hs, hq, hq'.2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-! ## The heap use -/

section Lower

/-- **`PreB` at the heap end `NEXT + bcBudget`**: `self`'s headers and `operands` on the stack, every buffer below
    `NEXT`. -/
theorem preB_lower {fl : Flushes} {ops : List Form} {need : Nat} {ret top : Word} {regs : Reg → Word}
    {m : MachineState} {hE : Word} (h : HoldsT.pre env need (PreB env fl ops) ret top regs m)
    (hle : (env.next m).toNat + bcBudget ops regs m = hE.toNat) :
    PreB (env.lowerHeap hE) fl ops regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨⟨hv1, hv2, hso, hba⟩, hal, hFF, hso13, hV13⟩, hrest⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hso1 := hso.1
  have hso2 := hso.2
  have h13 := hso13.1
  refine ⟨⟨⟨⟨Runtime.WinB.VecT.lower hv1 (.inr (by omega)) hn hge,
    Runtime.WinB.VecT.lower hv2 (.inr (by
      have := vecT_lt hv1; rw [toNat_add_ofNat (by omega)]; omega)) hn hge, hso, hba⟩, hal,
    StateDerivedB.flushesFormT_lower hFF (by omega) hso2 hn hge, hso13,
    StateDerivedB.vecFormT_lower hV13 (.inr (by omega)) hn hge⟩, hrest⟩, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`bytecode`'s heap use**: `NEXT` at most `bcBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) (fl : Flushes) (ops : List Form) :
    HoldsT env p i need (PreB env fl ops)
      (fun regs m r' m' => PostF env fl ops regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + bcBudget ops regs m)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e fl ops) (h fl ops) (fun hE => hl hE fl ops)
    fun _ _ _ _ _ h hE => preB_lower h hE

end Lower

end Rv64mc.Proof.Layout.BytecodeB

/-- info: 'Rv64mc.Proof.Layout.BytecodeB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BytecodeB.total

/-- info: 'Rv64mc.Proof.Layout.BytecodeB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BytecodeB.within

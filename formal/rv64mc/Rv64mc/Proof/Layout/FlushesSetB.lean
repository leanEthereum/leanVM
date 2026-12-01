/-
  Rv64mc.Proof.Layout.FlushesSetB

  `flushes_set` (189) never aborts where the heap at entry holds `setB bcR mcR`: its functional contract
  (`FlushesSetF.SpecF`) with no stopping set, under `Fits`. The budget is a constant: `state_step`'s, `alloc`'s
  (`120 + 7`), three `col`s' and two `constant`s', `bytecode`'s, `prod`'s and `memory_cols`' at their calls. It is
  stated over `bcR` and `mcR` (`setB`), never as one closed sum, since the kernel would evaluate such a sum.

  `state_step`, `bytecode` and `memory_cols` charge `pair`'s budget, which reads `self`'s capacities at the call. The
  `Flushes` is `flushes_set`'s own, built from `Flushes::default()`, and `FlushesBuildT.FInv` keeps its footprint
  (both buffers to their capacity) in what the call has allocated so far. So each capacity is at most a 24th of the
  heap used so far (`cap_le`), and `pair`'s budget at most `pb` of it (`pair_le`). The heap used is carried across
  the parts as a bound on `NEXT` (`1353` at label 44, `s5 bcR` at label 84).

  The proof is `FlushesSetF`'s parts (`p84B`, `p44B`, `p19B`, `totalB`), each with the callees' no-abort contracts:
  `state_step` with its value and footprint (`SSPreB`, `SSPostB`), `alloc` by `AllocW`, `constant` by `ConstBF`,
  `col` and `prod` without their `self` value (`BytecodeB.ColAB`, `ProdAB`), `bytecode` by its heap use
  (`BCPreB`, `BCPostB`), `memory_cols` by its heap use and footprint (`MCPreB`, `MCPostB`).

  ## Main definitions

  * `pb`, `bcR`, `mcR`, `s5`, `setB`, `PreB`, `SpecB`, `ProdAB`, `SSPreB`, `SSPostB`, `BCPreB`, `BCPostB`,
    `MCPreB`, `MCPostB`, `PreBS`

  ## Main results

  * `cap_le`, `pair_le`, `bc_eq`, `mc_eq`, `bcPreB_of`, `bc_post`, `ssPreB_of`, `ss_post`, `p84B`, `p44B`, `p19B`,
    `totalB`, `ssB_lower`, `mcB_lower`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Layout.FlushesSetF
import Rv64mc.Proof.Layout.BytecodeB
import Rv64mc.Proof.Layout.MemoryColsB
import Rv64mc.Proof.Layout.StateStepB

namespace Rv64mc.Proof.Layout.FlushesSetB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime Rv64mc.Spec.Layout
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.SavedT (MemOk Saved)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Layout.PlacementNextT (StackObj)
open Rv64mc.Proof.Layout.PairFormT (FlushesFormT lo hi vecT_bufCap)
open Rv64mc.Proof.Layout.FlushesMoveT (FFoot)
open Rv64mc.Proof.Layout.FlushesBuildT (FInv)
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_move)
open Rv64mc.Proof.Layout.LayoutLimbF (formIn_lo)
open Rv64mc.Proof.Layout.ConcatFormF (SliceV)
open Rv64mc.Proof.Layout.PairW (FlushesIn)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.FlushesInBuild (FlIn keep_call)
open Rv64mc.Proof.Layout.FlushesSetT (PreT PostT OutT cs Hi self_nat fstep cpo fin_ok cpb fnat cpb_keep cpb_ok
  pstep Above Above.mono ent ent_ok alloc_step)
open Rv64mc.Proof.Layout.FlushesSetF (PostF ops fl0 fl1 addr z SetVals fl_eq ent_flushes)
open Rv64mc.Gen.Verifier.Layout.FlushesSet (Link tmpl d_c16_fd223b85_words)
open Rv64mc.Proof.Layout.FlushesBuildF (fl_keepP fl_call fv_call cpb_vals mc_preF fin_flushes)
open Rv64mc.Proof.Layout.LayoutLimbB (ConstBF)
open Rv64mc.Proof.Layout.BytecodeB (ColAB FitsS fitsS_eq)
open Rv64mc.Proof.Layout.ConcatFormB (ccBudget rsvC)
open Rv64mc.Proof.Layout.SpecExtendFormB (formsB)
open Rv64mc.Proof.Layout.TermAlT (FormAl)
open LeanVM.Protocol.Verifier (Form Flushes)

variable {env : Env}

/-! ## The budget -/

/-- **`pair`'s budget bound** where both buffers of `self` lie in `d` bytes: `g24` of a capacity at most `d / 24`,
    twice. -/
def pb (d : Nat) : Nat := 6 * d + 446

/-- `bytecode`'s budget at its call (`count = 6`, `opcode = 2`, the five operands) but for `pair`'s. -/
def bcR : Nat :=
  31 + 47 + (24 * (ops.length + 1) + 7) + 2 * rsvC (ops.length + 1) +
    formsB [Model.constantRust (Model.gpowRust 2#64)] + formsB ops +
    (47 + 62 + 62 + ccBudget BytecodeB.pre0 [Model.colRust 6 1] (BytecodeF.sfx 2#64 ops) + 62 +
      ccBudget BytecodeB.pre0 [Model.colRust 6 0] (BytecodeF.sfx 2#64 ops))

/-- `memory_cols`' budget at its call (`count = 5`, the static columns) but for `pair`'s. -/
def mcR : Nat :=
  218 + (47 + 62 + ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] [Model.colRust 5 1]
      (MemoryColsF.valsM d_c16_fd223b85_words) + 62 +
    ccBudget [Model.constantRust LeanVM.Protocol.Verifier.gen, addr] [Model.colRust 5 0]
      (MemoryColsF.valsM d_c16_fd223b85_words))

/-- The heap used by label 84, `bc` `bytecode`'s at its call but for `pair`'s: by label 44, `state_step`'s
    (`500` and `pair`'s, `self` empty), `alloc`'s (`127`), three `col`s' and two `constant`s' (`280`); then
    `bytecode`'s and `prod`'s (`70`). -/
def s5 (bc : Nat) : Nat := 1353 + bc + pb 1353 + 70

/-- **The heap `flushes_set` may use**, `mc` `memory_cols`' at its call but for `pair`'s. Stated over `bc` and `mc`
    so that no proof compares closed sums. -/
def setB (bc mc : Nat) : Nat := s5 bc + mc + pb (s5 bc)

/-- **The precondition with no abort**: `PreT`, and the heap at entry holding `setB bcR mcR`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env (fun _ _ => setB bcR mcR) regs m

/-- **`flushes_set` with no abort**, returning `Model.flushesSetRust`. -/
def SpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostF env) OutT

/-- **A capacity in the footprint's range**: a vector whose buffer lies in `[NEXT m, N)` has at most
    `(N - NEXT m) / 24` elements of room. -/
theorem cap_le {m M : MachineState} {v : Word} {N : Nat} (hV : VecT env M v 24)
    (hf : ∀ x : Word, lo M v ≤ x.toNat → x.toNat < hi M v → (env.next m).toNat ≤ x.toNat ∧ x.toNat < N) :
    24 * (M.getMem v).toNat ≤ N - (env.next m).toNat := by
  rw [← vecCap_eq]
  rcases vecT_bufCap hV with h0 | ⟨-, h5, -⟩
  · rw [h0]; omega
  unfold Env.Live at h5
  unfold lo hi at hf
  have hlt := (env.next M).isLt
  rcases Nat.eq_zero_or_pos (vecCap M v).toNat with h0 | h0
  · rw [h0]; omega
  have a := hf (vecPtr M v) (Nat.le_refl _) (by omega)
  have e : (BitVec.ofNat 64 ((vecPtr M v).toNat + 24 * (vecCap M v).toNat - 1)).toNat =
      (vecPtr M v).toNat + 24 * (vecCap M v).toNat - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have b := hf (BitVec.ofNat 64 ((vecPtr M v).toNat + 24 * (vecCap M v).toNat - 1)) (by rw [e]; omega)
    (by rw [e]; omega)
  rw [e] at b
  omega

/-- **`pair`'s budget at a `Flushes` under `FInv`**: at most `pb` of the heap its footprint may lie in. -/
theorem pair_le {m M : MachineState} {a : Word} {N : Nat} {R : Reg → Word} (hF : FInv env m a N M)
    (r10 : R .x10 = a) : PairB.pairBudget R M + 6 * (env.next m).toNat ≤ 6 * N + 446 := by
  obtain ⟨⟨hV1, hV2, -⟩, hf, hN, -⟩ := hF
  have c1 := cap_le hV1 fun x l1 l2 => hf x (.inl ⟨l1, l2⟩)
  have c2 := cap_le hV2 fun x l1 l2 => hf x (.inr (.inl ⟨l1, l2⟩))
  unfold PairB.pairBudget PairB.g24
  rw [r10]
  omega

theorem bc_eq {R : Reg → Word} {M : MachineState} (h11 : R .x11 = 6#64) (h12 : R .x12 = 2#64) :
    BytecodeB.bcBudget ops R M = bcR + PairB.pairBudget R M := by
  unfold BytecodeB.bcBudget BytecodeB.tailB bcR
  rw [h11, h12]
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem mc_eq {R : Reg → Word} {M : MachineState} :
    MemoryColsB.mcBudget addr 5 d_c16_fd223b85_words R M = mcR + PairB.pairBudget R M := by
  unfold MemoryColsB.mcBudget MemoryB.memBudget mcR
  omega

/-! ## The callees -/

/-- `prod` with no abort, its aligned contract's postcondition, and its heap use. -/
def ProdAB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (ProdB.ProdPreB env)
    (fun regs m r' m' =>
      (Constant.Post env (Model.prodRust (regs .x11).toNat (regs .x12).toNat (regs .x13).toNat) regs m r' m' ∧
        FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + 70) Term.Out

theorem prodAB_of {p : Lprog (Op Reg) Reg} {i need : Nat} (h : LayoutLimbB.ProdSBF env p i need) :
    ProdAB env p i need :=
  h.mono (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, ⟨⟨hc, _⟩, hb⟩⟩, hco⟩ => ⟨⟨ha, hf, hs, ⟨hc, hb⟩⟩, hco⟩)
    fun _ _ _ _ _ _ _ h => h

/-- `state_step`'s no-abort precondition at `{}`, sealed so that the executor leaves it as one goal. -/
@[irreducible] def SSPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  StateStepB.PreB env regs m ∧ FlushesIn env m (regs .x10) {}

/-- `state_step`'s postcondition, heap use, value at `{}` and footprint, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def SSPostB (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  (StateDerivedT.PostT env regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + StateStepB.ssBudget regs m) ∧
    FlushesIn env m' (regs .x10) fl0 ∧ PairFootT.Grows env m m' (regs .x10)

/-- `bytecode`'s no-abort precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def BCPreB (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  BytecodeB.PreB env fl ops regs m

/-- `bytecode`'s functional postcondition and heap use, sealed so that the executor keeps them as one hypothesis. -/
@[irreducible] def BCPostB (env : Env) (fl : Flushes) (ops : List Form) (regs : Reg → Word) (m : MachineState)
    (r' : Reg → Word) (m' : MachineState) : Prop :=
  BytecodeF.PostF env fl ops regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + BytecodeB.bcBudget ops regs m

/-- `memory_cols`' no-abort precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def MCPreB (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  MemoryColsB.PreB env fl addr c cols regs m

/-- `memory_cols`' functional postcondition, heap use and footprint, sealed so that the executor keeps them as one
    hypothesis. -/
@[irreducible] def MCPostB (env : Env) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) (regs : Reg → Word)
    (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  (MemoryColsF.PostF env fl addr cols regs m r' m' ∧
    (env.next m').toNat ≤ (env.next m).toNat + MemoryColsB.mcBudget addr c cols regs m) ∧
    PairFootT.Grows env m m' (regs .x10)

theorem mcPostB_elim {fl : Flushes} {addr : Form} {c : Nat} {cols : List Word} {regs r' : Reg → Word}
    {m m' : MachineState} (h : MCPostB env fl addr c cols regs m r' m') :
    FlushesIn env m' (regs .x10) (Model.FlushesRust.memoryCols fl addr (regs .x12).toNat (cols.map BitVec.toNat)) ∧
      FlushesFormT env m' (regs .x10) ∧ PairFootT.Grows env m m' (regs .x10) := by
  unfold MCPostB MemoryColsF.PostF at h
  exact ⟨h.1.1.2, h.1.1.1.1, h.2⟩

theorem mc_fit {n0 n N E p bc mc : Nat} (hfit : n0 + setB bc mc ≤ E) (hN : n ≤ n0 + s5 bc) (hNN : N ≤ n)
    (hp : p + 6 * n0 ≤ 6 * N + 446) : n + (mc + p) ≤ E := by
  unfold setB pb at hfit
  generalize s5 bc = a at hfit hN
  omega

theorem mcPreB_of {fl : Flushes} {addr : Form} {c : Nat} {cols : List Word} {regs : Reg → Word} {m : MachineState}
    (h : FlushesBuildF.MCPreF env fl addr c cols regs m) (hf : Fits env (MemoryColsB.mcBudget addr c cols) regs m) :
    MCPreB env fl addr c cols regs m := by
  unfold FlushesBuildF.MCPreF at h; unfold MCPreB MemoryColsB.PreB; exact ⟨h.1, hf⟩

/-! ## `memory_cols` and the return -/

set_option rv_sym.heap true in
/-- **From label 84** (pc 169): `FlushesSetF.p84F` with no abort, `NEXT` at most `s5` above entry. -/
theorem p84B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needM : Nat} (hnM : 176 + needM ≤ need)
    (hmc : HoldsT env p L.memoryCols.idx needM (MCPreB env fl1 addr 5 d_c16_fd223b85_words)
      (MCPostB env fl1 addr 5 d_c16_fd223b85_words) PairT.OutT)
    (hcw : inWindow (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo) 16 = true)
    (hca : (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat % 8 = 0)
    (hdw : DataRef.Words env L.d_c16_fd223b85 d_c16_fd223b85_words)
    (hck : env.heapEnd.toNat ≤ (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat ∧
      (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostF env) OutT ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) (hfit : (env.next m).toNat + setB bcR mcR ≤ env.heapEnd.toNat) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      FormT env M (top + 18446744073709551568#64) → FlushesIn env M (top + 18446744073709551448#64) fl1 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr →
      (env.next M).toNat ≤ (env.next m).toNat + s5 bcR →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 169, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF hD hv hA hN
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hFN := hF.2.2.2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hD : True → FormT env M (top + 18446744073709551568#64) := fun _ => hD
  replace hv : True → FlushesIn env M (top + 18446744073709551448#64) fl1 := fun _ => hv
  replace hA : True → FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr := fun _ => hA
  rv_introT r2
  rv_symT hp with [hL, hnM] using [hmc]
  all_goals try exact (hM trivial).2.2.1
  · have hc := inWindow_iff.1 hcw
    refine mcPreB_of ?_ ?_
    · refine mc_preF ?_ hdw (by simp only [d_c16_fd223b85_words, List.length_cons, List.length_nil]; omega)
        (by simp only [d_c16_fd223b85_words, List.length_cons, List.length_nil]; omega) (hM trivial).2.2.1
        (hv trivial) (hA trivial) rfl rfl rfl rfl rfl
      rw [show MemoryColsT.PreT env = FlushesSetT.MCPre env from by unfold FlushesSetT.MCPre; rfl]
      exact FlushesSetT.mc_pre hW h16 hlim (hF trivial) (hD trivial) hcw hca rfl rfl rfl rfl rfl
    unfold Fits
    rw [mc_eq]
    exact mc_fit hfit hN hFN (pair_le (hF trivial) rfl)
  all_goals
    obtain ⟨hv1, hP1, hg1⟩ := mcPostB_elim hret1_16
    obtain ⟨M1, F1⟩ := fstep hW hlim (hM trivial) (hF trivial) hret1_14 rfl hret1_17 hret1_15 hP1 hg1
    obtain ⟨-, -, -, t1, t2, t3, -⟩ := id M1
  · exact t1
  · obtain ⟨hPo, hFr, hSt⟩ := fin_ok hW hlim hpre h2 M1 F1
    have hvo : FlushesIn env (cpo m1 (regs .x10) top) (regs .x10) Model.flushesSetRust := by
      rw [← fl_eq]; exact fin_flushes hW hlim hpre h2 M1 F1 hv1
    rw [r8]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hFr, hSt, hPo _, hvo⟩
    · rw [Tactic.rf_get_x2]
    · rw [Tactic.rf_get_x8]; exact t2
    · rw [Tactic.rf_get_x9]; exact t3
    · rw [Tactic.rf_get_x18]; exact k18
    · rw [Tactic.rf_get_x19]; exact k19
    · rw [Tactic.rf_get_x20]; exact k20
    · rw [Tactic.rf_get_x21]; exact k21
    · rw [Tactic.rf_get_x22]; exact k22
    · rw [Tactic.rf_get_x23]; exact k23
    · rw [Tactic.rf_get_x24]; exact k24
    · rw [Tactic.rf_get_x25]; exact k25
    · rw [Tactic.rf_get_x26]; exact k26
    · rw [Tactic.rf_get_x27]; exact k27
  · simp only [MachineState.code_setMem]; rw [hret1_17]; exact (hM trivial).2.1

/-! ## `bytecode` and `prod` -/

theorem cpb_next {M : MachineState} {B top : Word} (hB : B.toNat + 120 ≤ env.heapEnd.toNat)
    (ht : env.stackLimit.toNat + 176 ≤ top.toNat) (htl : top.toNat ≤ 0xc0000000) :
    env.next (cpb M B top) = env.next M := by
  have hlay := env.layout
  have hB120 : B.toNat + 120 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  exact cpb_keep hB120 (by omega) (by omega)

/-- **`bytecode`'s no-abort precondition at its call**: its functional one, and `Fits` from `setB` at entry,
    `NEXT` at most `1353` above entry and `pair`'s budget bounded by `FInv`. -/
theorem bcPreB_of {fl : Flushes} {R : Reg → Word} {M m : MachineState} {a : Word} {N : Nat}
    (h : FlushesBuildF.BCPreF env fl ops R M) (hF : FInv env m a N M) (r10 : R .x10 = a) (r11 : R .x11 = 6#64)
    (r12 : R .x12 = 2#64) (hfit : (env.next m).toNat + setB bcR mcR ≤ env.heapEnd.toNat)
    (hN : (env.next M).toNat ≤ (env.next m).toNat + 1353) : BCPreB env fl ops R M := by
  unfold FlushesBuildF.BCPreF at h
  unfold BCPreB BytecodeB.PreB Fits
  refine ⟨h, ?_⟩
  rw [bc_eq r11 r12]
  have := pair_le hF r10
  have := hF.2.2.2
  unfold setB s5 pb at hfit
  generalize bcR = a at *
  generalize mcR = b at *
  omega

/-- **`NEXT` after `bytecode`**: at most `s5` less `prod`'s `70` above entry. -/
theorem bc_post {fl : Flushes} {R r' : Reg → Word} {M M' m : MachineState} {a : Word} {N : Nat}
    (h : BCPostB env fl ops R M r' M') (hF : FInv env m a N M) (r10 : R .x10 = a) (r11 : R .x11 = 6#64)
    (r12 : R .x12 = 2#64) (hN : (env.next M).toNat ≤ (env.next m).toNat + 1353) :
    (env.next M').toNat + 70 ≤ (env.next m).toNat + s5 bcR := by
  unfold BCPostB at h
  have h2 := h.2
  rw [bc_eq r11 r12] at h2
  have := pair_le hF r10
  have := hF.2.2.2
  unfold s5 pb
  generalize bcR = a at *
  omega

theorem s5_le {n0 E bc mc : Nat} (hfit : n0 + setB bc mc ≤ E) : n0 + s5 bc ≤ E := by
  unfold setB at hfit; omega

theorem le_s5 {a b n0 s : Nat} (h1 : b + 70 ≤ n0 + s) (h2 : a ≤ b + 70) : a ≤ n0 + s := Nat.le_trans h2 h1

set_option rv_sym.heap true in
/-- **From label 44** (pc 89): `FlushesSetF.p44F` with no abort, `NEXT` at most `1353` above entry. -/
theorem p44B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needP : Nat} (hnB : 176 + needB ≤ need) (hnP : 176 + needP ≤ need)
    (hbc : HoldsT env p L.bytecode.idx needB (BCPreB env fl0 ops) (BCPostB env fl0 ops) PairT.OutT)
    (hprod : ProdAB env p L.prod.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + setB bcR mcR ≤ env.heapEnd.toNat)
    (h84 : ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      FormT env M (top + 18446744073709551568#64) → FlushesIn env M (top + 18446744073709551448#64) fl1 →
      FormIn 0#64 (env.next M) M (top + 18446744073709551568#64) addr →
      (env.next M).toNat ≤ (env.next m).toNat + s5 bcR →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 169, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlIn env N M (top + 18446744073709551448#64) fl0 → (R .x9).toNat + 120 ≤ lo.toNat → SetVals env M (R .x9) top lo →
      (env.next M).toNat ≤ (env.next m).toNat + 1353 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 89, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N lo r2 r8 hH hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4 hfl hlo hV hN
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  have hn : env.next (cpb M (R .x9) top) = env.next M :=
    cpb_next (by have := hM.1.2.1; omega) hlim htl
  rw [← hn] at hN
  obtain ⟨M1, F1, BC⟩ := cpb_ok hW h16 hlim hM hF b1 b2 b3 f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  have BCF := cpb_vals hW hlim hM hF b1 b3 hlo hfl hV BC
  clear BC hfl hV f0 f1 f2 f3 f4 a0 a1 a2 a3 a4
  replace M1 : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m (cpb M (R .x9) top) := fun _ => M1
  replace F1 : True → FInv env m (top + 18446744073709551448#64) N (cpb M (R .x9) top) := fun _ => F1
  replace BCF : True → ∀ R' : Reg → Word, R' .x2 = top + 18446744073709551440#64 →
      R' .x10 = top + 18446744073709551448#64 → R' .x13 = top + 18446744073709551544#64 →
      FlushesBuildF.BCPreF env fl0 ops R' (cpb M (R .x9) top) := fun _ => BCF
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hN : True → (env.next (cpb M (R .x9) top)).toNat ≤ (env.next m).toNat + 1353 := fun _ => hN
  have hx9 : 0x10000000 ≤ (R .x9).toNat ∧ (R .x9).toNat + 120 ≤ 0x78000000 := by
    have := hWM.next_ge; have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1
    have := hW.next_ge; omega
  obtain ⟨hx9a, hx9b⟩ := hx9
  clear hn
  rv_introT r2
  rv_symT hp stop [169] with [hL, hnB, hnP] using [hbc, hprod]
  all_goals try exact (M1 trivial).2.2.1
  all_goals try exact (hM trivial).1.2.1
  · exact bcPreB_of (BCF trivial _ rfl rfl rfl) (F1 trivial) rfl rfl rfl hfit (hN trivial)
  · unfold ProdB.prodBudget
    exact Nat.le_trans (bc_post hret1_16 (F1 trivial) rfl rfl rfl (hN trivial)) (s5_le hfit)
  · have hb := bc_post hret1_16 (F1 trivial) rfl rfl rfl (hN trivial)
    unfold BCPostB BytecodeF.PostF at hret1_16
    obtain ⟨⟨hPT, hv1⟩, -⟩ := hret1_16
    have hv1' : FlushesIn env m1 (top + 18446744073709551448#64) fl1 := hv1
    obtain ⟨M2, F2⟩ := fstep hW hlim (M1 trivial) (F1 trivial) hret1_14 rfl hret1_17 hret1_15 hPT.1.1 hPT.2
    have t48 := (fnat (top := top) (by omega)).2.2.2.2.2.2.2.2.2.1
    obtain ⟨M3, F3, D3, -, -⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M2 F2
      (.inl ⟨by rw [t48]; omega, by rw [t48]; omega⟩) (by rw [t48]; omega) hret2_14 rfl hret2_16
      ⟨hret2_17, hret2_18⟩ hret2_15 hret2_20
    have hv2 := fl_keepP (d := top + 18446744073709551568#64) hlim hret2_14 rfl (by rw [t48]; omega) F2.1 hv1'
    have hA : FormIn 0#64 (env.next m2) m2 (top + 18446744073709551568#64) addr := formIn_lo hret2_16 (by simp)
    obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
    exact h84 _ _ _ rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M3 F3 D3 hv2 hA (le_s5 hb hret2_19)

set_option rv_sym.heap true in
/-- **From label 19** (pc 39): `FlushesSetF.p19F` with no abort, `NEXT` at most
    `1353 - 280` above entry. -/
theorem p19B {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC : Nat} (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColAB env p L.col.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hfit : (env.next m).toNat + setB bcR mcR ≤ env.heapEnd.toNat)
    (h44 : ∀ R M N lo, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x9).toNat → (R .x9).toNat % 8 = 0 → (R .x9).toNat + 120 ≤ (env.next M).toNat →
      FormT env M (R .x9) → FormT env M (top + 18446744073709551496#64) →
      FormT env M (top + 18446744073709551520#64) → FormT env M (top + 18446744073709551544#64) →
      FormT env M (top + 18446744073709551568#64) →
      Above M (R .x9) ((R .x9).toNat + 120) → Above M (top + 18446744073709551496#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551520#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551544#64) ((R .x9).toNat + 120) →
      Above M (top + 18446744073709551568#64) ((R .x9).toNat + 120) →
      FlIn env N M (top + 18446744073709551448#64) fl0 → (R .x9).toNat + 120 ≤ lo.toNat → SetVals env M (R .x9) top lo →
      (env.next M).toNat ≤ (env.next m).toNat + 1353 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 89, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M N, R .x2 = top + 18446744073709551440#64 → R .x8 = regs .x10 → Hi regs R →
      MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M → FInv env m (top + 18446744073709551448#64) N M →
      N ≤ (R .x10).toNat → (R .x10).toNat % 8 = 0 → (R .x10).toNat + 120 = (env.next M).toNat →
      FlIn env N M (top + 18446744073709551448#64) fl0 → (env.next M).toNat + 280 ≤ (env.next m).toNat + 1353 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 39, ret, top⟩ :: rest, R, M⟩ := by
  intro R M N r2 r8 hH hM hF b1 b2 b3 hfl hN
  have hE := s5_le hfit
  unfold s5 pb at hE
  generalize bcR = A at hE
  have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by simp only [Constant.need, Term.need] at hnK; omega
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ := hH
  have hFN := hF.2.2.2
  replace hM : True → MemOk env top Tactic.F cs [ret, regs .x8, regs .x9] m M := fun _ => hM
  replace hF : True → FInv env m (top + 18446744073709551448#64) N M := fun _ => hF
  replace hfl : True → FlIn env N M (top + 18446744073709551448#64) fl0 := fun _ => hfl
  have hx10 : 0x10000000 ≤ (R .x10).toNat ∧ (R .x10).toNat + 120 ≤ 0x78000000 := by
    have := hWM.heapEnd_le; have := (hF trivial).2.2.1; have := (hM trivial).1.2.1; have := hW.next_ge; omega
  obtain ⟨hx10a, hx10b⟩ := hx10
  have hx10c : (R .x10).toNat + 120 ≤ env.heapEnd.toNat := by have := (hM trivial).1.2.1; omega
  replace b3 : True → (R .x10).toNat + 120 = (env.next M).toNat := fun _ => b3
  rv_introT r2
  rv_symT hp stop [89] with [hL, hnK, hnC] using [hconst (Model.ofLimbsW (0#64, 0#64)), hcol]
  · exact (hM trivial).2.2.1
  · have := b3 trivial; simp only [Layouts.Form.byteSize]; omega
  iterate 5
    · simp only [ColB.colBudget, TermB.termBudget]
      omega
  obtain ⟨t120, -, -, t96, -, -, t72, -, -, t48, -, -⟩ := fnat (top := top) (by omega)
  have b3 := b3 trivial
  have n1 := hret1_14.1
  have n2 := hret2_14.1
  have n3 := hret3_14.1
  have n4 := hret4_14.1
  have n5 := hret5_14.1
  obtain ⟨M1, F1, G0, A0, -⟩ := pstep (d := R .x10) hW h16 hlim (hM trivial) (hF trivial) (.inr ⟨b1, by omega⟩) b2
    hret1_14 rfl hret1_16 ⟨hret1_17, hret1_18⟩ hret1_15 hret1_20
  obtain ⟨M2, F2, G1, A1, K2⟩ := pstep (d := top + 18446744073709551496#64) hW h16 hlim M1 F1
    (.inl ⟨by omega, by omega⟩) (by omega) hret2_14 rfl hret2_16 ⟨hret2_17, hret2_18⟩ hret2_15 hret2_20
  obtain ⟨G0, A0⟩ := K2 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨M3, F3, G2, A2, K3⟩ := pstep (d := top + 18446744073709551520#64) hW h16 hlim M2 F2
    (.inl ⟨by omega, by omega⟩) (by omega) hret3_14 rfl hret3_16 ⟨hret3_17, hret3_18⟩ hret3_15 hret3_20
  obtain ⟨G0, A0⟩ := K3 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K3 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨M4, F4, G3, A3, K4⟩ := pstep (d := top + 18446744073709551544#64) hW h16 hlim M3 F3
    (.inl ⟨by omega, by omega⟩) (by omega) hret4_14 rfl hret4_16 ⟨hret4_17, hret4_18⟩ hret4_15 hret4_20
  obtain ⟨G0, A0⟩ := K4 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K4 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K4 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨M5, F5, G4, A4, K5⟩ := pstep (d := top + 18446744073709551568#64) hW h16 hlim M4 F4
    (.inl ⟨by omega, by omega⟩) (by omega) hret5_14 rfl hret5_16 ⟨hret5_17, hret5_18⟩ hret5_15 hret5_20
  obtain ⟨G0, A0⟩ := K5 _ _ (by omega) G0 A0 (by omega) (.inr (by omega))
  obtain ⟨G1, A1⟩ := K5 _ _ (by omega) G1 A1 (by omega) (.inl (by omega))
  obtain ⟨G2, A2⟩ := K5 _ _ (by omega) G2 A2 (by omega) (.inl (by omega))
  obtain ⟨G3, A3⟩ := K5 _ _ (by omega) G3 A3 (by omega) (.inl (by omega))
  have fl1' := fl_call (d := R .x10) hlim hret1_14 rfl (.inr ⟨b1, by omega⟩) hFN (hfl trivial)
  have fl2' := fl_call (d := top + 18446744073709551496#64) hlim hret2_14 rfl (.inl (by omega)) (by omega) fl1'
  have fl3' := fl_call (d := top + 18446744073709551520#64) hlim hret3_14 rfl (.inl (by omega)) (by omega) fl2'
  have fl4' := fl_call (d := top + 18446744073709551544#64) hlim hret4_14 rfl (.inl (by omega)) (by omega) fl3'
  have fl5' := fl_call (d := top + 18446744073709551568#64) hlim hret5_14 rfl (.inl (by omega)) (by omega) fl4'
  have V0 : FormIn (env.next M) (env.next m1) m1 (R .x10) (Model.colRust 2 0) := hret1_16
  have V1 : FormIn (env.next M) (env.next m2) m2 (top + 18446744073709551496#64) (Model.colRust 3 0) :=
    formIn_lo hret2_16 n1
  have V2 : FormIn (env.next M) (env.next m3) m3 (top + 18446744073709551520#64) (Model.colRust 4 0) :=
    formIn_lo hret3_16 (by omega)
  have V3 : FormIn (env.next M) (env.next m4) m4 (top + 18446744073709551544#64) (Model.constantRust z) :=
    formIn_lo hret4_16 (by omega)
  have V4 : FormIn (env.next M) (env.next m5) m5 (top + 18446744073709551568#64) (Model.constantRust z) :=
    formIn_lo hret5_16 (by omega)
  have V0 := fv_call (d := top + 18446744073709551496#64) hlim htl hret2_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551520#64) hlim htl hret3_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega) (.inr (by omega)) V0
  have V0 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega) (.inr (by omega)) V0
  have V1 := fv_call (d := top + 18446744073709551520#64) hlim htl hret3_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V1 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V1
  have V2 := fv_call (d := top + 18446744073709551544#64) hlim htl hret4_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V2 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V2
  have V3 := fv_call (d := top + 18446744073709551568#64) hlim htl hret5_14 rfl (by omega)
    (.inl ⟨by omega, by omega, by omega⟩) V3
  refine h44 _ _ _ (env.next M) rfl r8 ⟨k18, k19, k20, k21, k22, k23, k24, k25, k26, k27⟩ M5 F5 ?_ ?_ ?_ G0 G1 G2 G3
    G4 ?_ ?_ ?_ ?_ ?_ fl5' ?_ ?_ ?_
  all_goals try rw [Tactic.rf_get_x9]
  exacts [b1, b2, by omega, A0.mono (by omega), A1.mono (by omega), A2.mono (by omega), A3.mono (by omega),
    A4.mono (by omega), by omega, ⟨V0, V1, V2, V3, V4⟩, by omega]

/-! ## The entry and `state_step` -/

/-- The prologue writes only the stack: `NEXT` kept. -/
theorem ent_next {m : MachineState} {top ret : Word} {regs : Reg → Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 176 ≤ top.toNat) : env.next (ent m top ret regs) = env.next m := by
  have hlay := env.layout
  have htl := hW.top_le
  have q8 := top_sub (top := top) (c := 18446744073709551608#64) (k := 8) rfl (by omega)
  have q16 := top_sub (top := top) (c := 18446744073709551600#64) (k := 16) rfl (by omega)
  have q24 := top_sub (top := top) (c := 18446744073709551592#64) (k := 24) rfl (by omega)
  obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
  have q160 := top_sub (top := top) (c := 18446744073709551456#64) (k := 160) rfl (by omega)
  have q152 := top_sub (top := top) (c := 18446744073709551464#64) (k := 152) rfl (by omega)
  have q144 := top_sub (top := top) (c := 18446744073709551472#64) (k := 144) rfl (by omega)
  have q136 := top_sub (top := top) (c := 18446744073709551480#64) (k := 136) rfl (by omega)
  have q128 := top_sub (top := top) (c := 18446744073709551488#64) (k := 128) rfl (by omega)
  show (ent m top ret regs).getMem env.nextAddr = m.getMem env.nextAddr
  unfold ent; repeat rw [get_ne (by omega)]

/-- `state_step`'s no-abort precondition at the entry: its functional one, and `Fits` with `self` empty. -/
theorem ssPreB_of {R : Reg → Word} {M m : MachineState} {a : Word} (h : FlushesSetF.SSPreF env R M)
    (hF : FInv env m a (env.next m).toNat M) (r10 : R .x10 = a) (hn : env.next M = env.next m)
    (hfit : (env.next m).toNat + setB bcR mcR ≤ env.heapEnd.toNat) : SSPreB env R M := by
  unfold FlushesSetF.SSPreF StateStepF.PreF at h
  unfold SSPreB StateStepB.PreB Fits StateStepB.ssBudget StateDerivedB.sdBudget
  refine ⟨⟨h.2, ?_⟩, h.1.2⟩
  have := pair_le hF r10
  have := s5_le hfit
  rw [hn]
  unfold s5 pb at this
  generalize bcR = A at this
  omega

/-- **`NEXT` after `state_step`**: at most `946` above entry. -/
theorem ss_post {R r' : Reg → Word} {M M' m : MachineState} {a : Word} (h : SSPostB env R M r' M')
    (hF : FInv env m a (env.next m).toNat M) (r10 : R .x10 = a) (hn : env.next M = env.next m) :
    (env.next M').toNat ≤ (env.next m).toNat + 946 := by
  unfold SSPostB StateStepB.ssBudget StateDerivedB.sdBudget at h
  have := pair_le hF r10
  have := h.1.2
  rw [hn] at this
  omega

/-- The no-abort precondition, sealed so that the executor keeps it as one hypothesis. -/
@[irreducible] def PreBS (env : Env) (regs : Reg → Word) (m : MachineState) : Prop := PreB env regs m

theorem preBS_eq : PreBS env = PreB env := by unfold PreBS; rfl

set_option rv_sym.heap true in
/-- **`flushes_set` never aborts** where the heap holds `setB bcR mcR`, and returns `Model.flushesSetRust`, with
    176 bytes of stack beyond its callees'. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hd : DataRef.InData env [(L.d_c16_fd223b85, d_c16_fd223b85_words)])
    (hck : env.heapEnd.toNat ≤ (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat ∧
      (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 16 ≤ env.nextAddr.toNat)
    {need needS needA needC needB needP needM : Nat} (hnS : 176 + needS ≤ need) (hnA : 176 + needA ≤ need)
    (hnK : 176 + Constant.need ≤ need) (hnC : 176 + needC ≤ need) (hnB : 176 + needB ≤ need)
    (hnP : 176 + needP ≤ need) (hnM : 176 + needM ≤ need)
    (hss : HoldsT env p L.stateStep.idx needS (SSPreB env) (SSPostB env) PairT.OutT)
    (hal : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hconst : ConstBF env p L.constant.idx) (hcol : ColAB env p L.col.idx needC)
    (hbc : ∀ fl ops, HoldsT env p L.bytecode.idx needB (BytecodeB.PreB env fl ops)
      (fun regs m r' m' => BytecodeF.PostF env fl ops regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + BytecodeB.bcBudget ops regs m) PairT.OutT)
    (hprod : ProdAB env p L.prod.idx needP)
    (hmc : ∀ fl addr c cols, HoldsT env p L.memoryCols.idx needM (MemoryColsB.PreB env fl addr c cols)
      (fun regs m r' m' => (MemoryColsF.PostF env fl addr cols regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + MemoryColsB.mcBudget addr c cols regs m) ∧
        PairFootT.Grows env m m' (regs .x10)) PairT.OutT)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx 0) : SpecB env p i need := by
  have hbc' : HoldsT env p L.bytecode.idx needB (BCPreB env fl0 ops) (BCPostB env fl0 ops) PairT.OutT := by
    unfold BCPreB BCPostB; exact hbc fl0 ops
  have hmc' : HoldsT env p L.memoryCols.idx needM (MCPreB env fl1 addr 5 d_c16_fd223b85_words)
      (MCPostB env fl1 addr 5 d_c16_fd223b85_words) PairT.OutT := by
    unfold MCPreB MCPostB; exact hmc _ _ _ _
  have hal' : HoldsT env p L.alloc.idx needA
      (fun regs m => AllocPre regs m ∧ FitsS env Runtime.AllocB.allocBudget regs m)
      (fun regs m r' m' => AllocPost env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.AllocB.allocBudget regs m) := by
    rw [fitsS_eq]; exact hal
  have hdw := hd.words (List.mem_singleton_self _)
  suffices h : HoldsT env p i need (PreBS env) (PostF env) OutT by rwa [preBS_eq] at h
  rv_autoT hp stop [39] with [hL, hnS, hnA] using [hss, hal', hpanic]
  all_goals
    have hPB : PreB env regs m := by rw [← preBS_eq]; exact hpre_6
    have hfit : (env.next m).toNat + setB bcR mcR ≤ env.heapEnd.toNat := hPB.2
    have hlim : env.stackLimit.toNat + 176 ≤ top.toNat := by omega
    have hP : PreT env regs m := hPB.1
    obtain ⟨M0, F0, SS⟩ := ent_ok (ret := ret) (regs := regs) hpre_8 hpre_7 hlim hpre_4 hpre_5
    have hn0 := ent_next (ret := ret) (regs := regs) hpre_8 hlim
  · exact ssPreB_of (ent_flushes hpre_8 hlim SS _ rfl rfl) F0 rfl hn0 hfit
  · have N1 := ss_post hret1_16 F0 rfl hn0
    have := s5_le hfit
    unfold s5 pb at this
    generalize bcR = A at this
    rw [fitsS_eq]
    simp only [Fits, Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat]
    omega
  · have N1 := ss_post hret1_16 F0 rfl hn0
    unfold SSPostB at hret1_16
    obtain ⟨⟨⟨hS1, -⟩, -⟩, hv, hg⟩ := hret1_16
    obtain ⟨M1, F1⟩ := fstep hpre_8 hlim M0 F0 hret1_14 rfl hret1_17 hret1_15 hS1 hg
    have fl1' := FlushesInBuild.FlIn.of (env := env) (a := top + 18446744073709551448#64) hv F1.1.1 F1.1.2.1
    obtain ⟨M2, F2⟩ := alloc_step hpre_8 hpre_7 hlim M1 F1 hret2_14 hret2_20 hret2_15
    have fl2' : FlIn env (env.next m1).toNat m2 (top + 18446744073709551448#64) fl0 := by
      have hlay := env.layout
      obtain ⟨q168, q176⟩ := self_nat (top := top) (by omega)
      exact fl1'.keep (fun x hx => keep_call hret2_14 (by omega) (.inr hx) id)
        fun b l1 l2 => keep_call hret2_14 (by omega) (.inl (by omega)) id
    have hcw : inWindow (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo) 16 = true ∧
        (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat % 8 = 0 := by
      have d0 := hpre_8.data_ok _ (hd _ (List.mem_singleton_self _) 0 (by simp [d_c16_fd223b85_words]))
      have d1 := hpre_8.data_ok _ (hd _ (List.mem_singleton_self _) 1 (by simp [d_c16_fd223b85_words]))
      simp only [Nat.mul_zero, BitVec.add_zero] at d0
      have hlt := inWindow_iff.1 d1.1
      have hl0 := inWindow_iff.1 d0.1
      have e8 : (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo + BitVec.ofNat 64 (8 * 1)).toNat =
          (L.d_c16_fd223b85.hi + L.d_c16_fd223b85.lo).toNat + 8 := toNat_add_ofNat (by omega)
      rw [e8] at hlt
      exact ⟨inWindow_iff.2 (by omega), d0.2⟩
    have N2 := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat] at N2
    have h84 := p84B hp hL hnM hmc' hcw.1 hcw.2 hdw hck hk hpre_3 hpre_8 hpre_7 hP hpre_2 hfit
    have h44 := p44B hp hL hnB hnP hbc' hprod hpre_3 hpre_8 hpre_7 hfit h84
    refine p19B hp hL hnK hnC hconst hcol hpre_3 hpre_8 hpre_7 hfit h44 _ _ _ rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ M2 F2 hret2_16 hret2_17 ?_ fl2' (by omega)
    rw [Tactic.rf_get_x10, ← hret2_18]; rfl

/-! ## The callees at a lower heap end -/

section Raise

variable {H : Word}

theorem ssPreT_raise {regs : Reg → Word} {m : MachineState} (h : StateStepT.PreT (env.lowerHeap H) regs m) :
    StateStepT.PreT env regs m :=
  ⟨⟨AddScaledLowerB.vecT_raise h.1.1, AddScaledLowerB.vecT_raise h.1.2.1, h.1.2.2⟩, h.2.1,
    CountedB.flushesFormT_raise h.2.2⟩

theorem mcPreT_raise {regs : Reg → Word} {m : MachineState} (h : MemoryColsT.PreT (env.lowerHeap H) regs m) :
    MemoryColsT.PreT env regs m :=
  ⟨⟨AddScaledLowerB.vecT_raise h.1.1, AddScaledLowerB.vecT_raise h.1.2.1, h.1.2.2⟩, h.2.1,
    CountedB.flushesFormT_raise h.2.2.1, h.2.2.2.1, AddScaledLowerB.formT_raise h.2.2.2.2.1, h.2.2.2.2.2⟩

end Raise

/-- **`state_step` with no abort, its heap use, its value at `{}` and its footprint at a lower heap end**: its
    no-abort contract there and its functional and footprint contracts at `e₀` (`HoldsT.of_holds_lower`); `FlushesIn`
    and `Grows` read only `NEXT` besides the memory. -/
theorem ssB_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : HoldsT (e₀.lowerHeap h) p i need (StateStepB.PreB (e₀.lowerHeap h))
      (fun regs m r' m' => StateDerivedT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + StateStepB.ssBudget regs m)
      PairT.OutT)
    (hf : StateStepF.SpecF e₀ p i need) (hft : StateStepFootT.SpecF e₀ p i need) :
    HoldsT (e₀.lowerHeap h) p i need (SSPreB (e₀.lowerHeap h)) (SSPostB (e₀.lowerHeap h)) PairT.OutT := by
  have hw' : HoldsT (e₀.lowerHeap h) p i need (SSPreB (e₀.lowerHeap h))
      (fun regs m r' m' => StateDerivedT.PostT (e₀.lowerHeap h) regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat + StateStepB.ssBudget regs m)
      PairT.OutT :=
    hw.mono (fun _ _ _ _ ⟨⟨he', hs, hst, hn, hP, hal⟩, hW⟩ =>
      ⟨⟨he', hs, hst, hn, by unfold SSPreB at hP; exact hP.1, hal⟩, hW⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  refine (HoldsT.of_holds_lower hw' ((hf {}).and_both hft).holds_abort fun _ _ hP hW => ?_).mono
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, hq, hq'⟩, hc⟩ => ⟨⟨ha, hf', hs, ?_⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h
  · unfold SSPreB at hP
    exact ⟨⟨⟨ssPreT_raise hP.1.1, hP.2⟩, ssPreT_raise hP.1.1⟩, hW.raise he⟩
  · unfold SSPostB
    exact ⟨hq, hq'.1.2, hq'.2.2⟩

/-- **`memory_cols` with no abort, its heap use and its footprint at a lower heap end**, as
    `BytecodeB.cntGB_lower`. -/
theorem mcB_lower {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (he : e₀.heapEnd.toNat ≤ 0x78000000)
    (hw : ∀ fl addr c cols, HoldsT (e₀.lowerHeap h) p i need (MemoryColsB.PreB (e₀.lowerHeap h) fl addr c cols)
      (fun regs m r' m' => MemoryColsF.PostF (e₀.lowerHeap h) fl addr cols regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          MemoryColsB.mcBudget addr c cols regs m) PairT.OutT)
    (hf : MemoryColsFootT.SpecF e₀ p i need) (fl : Flushes) (addr : Form) (c : Nat) (cols : List Word) :
    HoldsT (e₀.lowerHeap h) p i need (MemoryColsB.PreB (e₀.lowerHeap h) fl addr c cols)
      (fun regs m r' m' => (MemoryColsF.PostF (e₀.lowerHeap h) fl addr cols regs m r' m' ∧
        ((e₀.lowerHeap h).next m').toNat ≤ ((e₀.lowerHeap h).next m).toNat +
          MemoryColsB.mcBudget addr c cols regs m) ∧
        PairFootT.Grows (e₀.lowerHeap h) m m' (regs .x10)) PairT.OutT :=
  (HoldsT.of_holds_lower (hw fl addr c cols) hf.holds_abort
      fun _ _ hP hW => ⟨mcPreT_raise hP.1.1, hW.raise he⟩).mono
    (fun _ _ _ _ h => h) (fun _ _ _ _ _ _ _ ⟨⟨ha, hf', hs, hq, hq'⟩, hc⟩ => ⟨⟨ha, hf', hs, hq, hq'.2⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-! ## The heap use -/

/-- **`PreB` at the heap end `NEXT + setB bcR mcR`**: `PreT` reads no heap. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + setB bcR mcR = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, -, ⟨hP, hf⟩, -⟩, -⟩ := h
  have hf' : (env.next m).toNat + setB bcR mcR ≤ env.heapEnd.toNat := hf
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by omega
  refine ⟨hP, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`flushes_set`'s heap use**: `NEXT` at most `setB bcR mcR` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecB env p i need)
    (hl : ∀ hE, SpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostF env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + setB bcR mcR)
      OutT :=
  HoldsT.within (Pre := fun e => PreB e) (B := fun _ _ => setB bcR mcR) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.FlushesSetB

/-- info: 'Rv64mc.Proof.Layout.FlushesSetB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesSetB.totalB

/-- info: 'Rv64mc.Proof.Layout.FlushesSetB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FlushesSetB.within

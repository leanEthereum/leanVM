/-
  LeanVM.Guest.EndExecFinal

  The executor's completeness on the guest: every proved part wired into `ExecGaps`.
-/

module

import LeanVM.Guest.EndExecHonest
import LeanVM.Guest.ProverGuest
public import LeanVM.Guest.CoreMode.Fam.Res
import LeanVM.Guest.EndExecCore
import LeanVM.Guest.CoreMode.Gen.Certs
import LeanVM.Guest.CoreMode.Gen.AnyLinkOk
import LeanVM.Guest.EndExecYShape
import LeanVM.Guest.EndExecAKeep
import LeanVM.Guest.EndExecAGaps
import LeanVM.Guest.EndExecAUsed
import LeanVM.Guest.EndExecAExtra
import LeanVM.Guest.EndExecCAlign
import LeanVM.Guest.Budget.MainExact
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.ResGaps
import LeanVM.Guest.Bridge.WitChk.All
public import LeanVM.Guest.CoreMode.Gen.Certs.List
public import LeanVM.Guest.EndExecA
public import LeanVM.Guest.EndExecYPtr
public import LeanVM.Guest.EndExecY
public import LeanVM.Guest.EndExec
import LeanVM.Guest.EndExecYWit
import LeanVM.Guest.CoreMode.Fam.RefRun
import LeanVM.Guest.EndExecYAl
import LeanVM.Guest.EndExecYKeep
public import LeanVM.Guest.EndExecFree
import LeanVM.Guest.EndExecJumpCells
import LeanVM.Guest.Bridge.ProgAl
import LeanVM.Guest.Bridge.WitSound
import LeanVM.Guest.Bridge.FrameMap
import LeanVM.Guest.Start
import LeanVM.Guest.CoreMode.KeccakOut

/-!
## The witness streams' track on the deployed alignment

`hintWitness_alignA`: `ExecGaps.hintWitness` for any `Y` implying `YCur alignA`, given the
witness atoms' destination cells (`WitCells`) and the honest pushes' independence of the bytecode
but its length (`PushShape`). `keepY_alignA`: each step keeps `YCur alignA`, given the `DEREF`
pointers (`DerefPow`). `InitY (YCur alignA)` is `initY_cur`.
-/

/-!
## The witness destinations on the reference

At a frame of the tree track (an honest instance, `RefOk.frames`), a witness atom of its path has
its stack values, and its heap pointer, at their certificate cells in the frame
(`Bridge.witChk_sound`, every function passing the check, `Bridge.WitChk.witJ_all`), or the pointer
at a hint-only cell (`Ref.Ok.extra`); the frame holds each value its path names at its cell
(`FrameHolds.val`), which the alignment's cell map reads (`pairOk_alignA`). The heap pointers are
powers below `maxCells` by `EndExecYPtr` (`ptr_pow`, and `WitPtrRes` for those no spine pins).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (alignA alignA_of)
open LeanVM.Prover.Exec

public section

/-- **The witness atoms' destinations in the reference**, on the deployed alignment, but for the heap
pointers no atom of their function's spine pins. -/
theorem witCells_alignA (hR : WitPtrRes) : WitCells alignA := by
  intro r hr pc fp done e st hT es vs hw S d ha
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨rd, hHon, hHX⟩ := hr.honest
  have hE := hT.track.ents e List.mem_cons_self
  obtain ⟨hI, j, bufs, kids, vs', hj, hIt, hfn, hw', hFH⟩ :=
    (hT.frames hr.name hHon hHX.covers) e List.mem_cons_self
  rw [hw] at hw'
  obtain ⟨rfl, rfl⟩ : es = e.pre ++ e.es ∧ vs = vs' := by cases hw'; exact ⟨rfl, rfl⟩
  have hevs : e.I.t.events coreProgram = e.pre ++ e.es := by rw [hIt]; exact events_node hE.find hw
  obtain ⟨i, rfl, -, -, -, -, hfs, -, h1, h2⟩ := B2C.fn_of_idx hj
  have hW : Bridge.WitJ (i + 1) := Bridge.WitChk.witJ_all _ h1 h2
  rw [Bridge.WitJ, hfn] at hW
  have hcells := Bridge.witChk_sound hW hw ha
  have hlocAt := (pairOk_alignA e.I.t.name e.fn (i + 1) hE.find hj).2
  have hA : alignA e.I.t.name = Bridge.fnAl (i + 1) := alignA_of hj
  have hwithin : e.I.fp + B2C.fs e.I.t.name ≤ r.T.total B2C.fs :=
    honest_within_node hI hIt (by have := hHon.cells.two_le e.I hI; omega)
  have h28 : r.T.total B2C.fs ≤ 2 ^ 28 :=
    le_trans (le_two_pow_logMem _) (Nat.pow_le_pow_right (by norm_num) hκ)
  have hnamed : ∀ v ∈ destUses d, v ∈ B2C.namedOf (coreOf (i + 1)).params (e.pre ++ e.es) vs := fun v hv ↦
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ha, hv⟩))
  have hX : (alignA e.I.t.name).X = Bridge.ctxOf (i + 1) := by rw [hA]; rfl
  rw [← hX] at hcells
  -- a value at its cell, or at a hint-only one
  have hcell' : ∀ v ∈ destUses d,
      e.I.fp + (alignA e.I.t.name).X.locAt v.idx < maxCells ∧
        refMem r.img (e.I.fp + (alignA e.I.t.name).X.locAt v.idx) = e.σ v := by
    intro v hv
    rcases hcells v hv with ⟨hx, hidx, hl2, hlt⟩ | ⟨p, off, len, rfl, rfl, hx⟩
    · have hl := hlocAt _ hx hidx
      rw [hl] at hl2 hlt ⊢
      have hrd := hFH.val v (hnamed v hv) hl2 hlt
      rw [hfs] at hwithin
      exact refRd_img hκ r.img (e.I.fp + (certOf (i + 1)).locs.getD v.idx 0) (e.σ v) (by omega) hrd
    · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hx
      have hlc : (alignA e.I.t.name).X.locAt v.idx = c := by
        unfold Bridge.AlignCtx.locAt; rw [hc]; rfl
      have hc' : (Bridge.extraOf (i + 1)).lookup v.idx = some c := by rw [hX] at hc; exact hc
      obtain ⟨hlt, hrd⟩ := hr.extra e.I hI _ _ bufs kids hIt v (by rw [hevs]; exact List.mem_flatMap.mpr ⟨_, ha, hv⟩)
        c (by simp only [refExtra, hj, Option.getD_some]; exact hc')
      rw [hlc]
      exact refRd_img hκ r.img (e.I.fp + c) (e.σ v) (by omega) hrd
  cases d with
  | stack ws => exact fun v hv ↦ hcell' v hv
  | heap p off len =>
    obtain ⟨b, hb, hσ⟩ : ∃ b < maxCells, e.σ p = ofK (Parameters.g ^ b) := by
      by_cases hpk : Bridge.ptrOk (Bridge.spine e.fn.body) (Bridge.armSpines e.fn.body) p = true
      · obtain ⟨hin, hwd⟩ := Bridge.ptrOk_sound hpk hw
        rw [← hevs] at hin hwd
        exact ptr_pow hr hI hIt hin hwd
      · exact hR r hr e.I hI _ _ bufs kids hIt e.fn hE.find S p off len (by rw [hevs]; exact ha)
          (by simpa using hpk)
    exact ⟨b, hb, hσ, hcell' p (by simp [destUses])⟩

end

end LeanVM.Guest.EndExec

namespace LeanVM.Guest.EndExec

open LeanVM.Guest
open LeanVM.Guest.Bridge hiding St
open LeanVM.Prover.Exec

public section

/-- **Each witness hint pops the next entry of its stream, the reference's words at its
destination**, on the deployed alignment. -/
theorem hintWitness_alignA (hW : WitCells alignA) (hSh : PushShape) {Y : Ref → St → Prop}
    (hY : ∀ r s, Y r s → YCur alignA r s) :
    ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s, OnRun (XOf Y) r s → ∀ pre h post,
      (C.hints[s.pc]?).getD [] = pre ++ h :: post → ∀ s1, pre.foldlM (runHint C) s = .ok s1 →
      Moves (refMem r.img) s s1 → isWitnessHint h = true → Mode.HintIn s1 h →
        HintOk C (refMem r.img) s1 h :=
  hintWitness_cur progAl advAl_alignA hW hSh hY

/-- **Each step keeps the witness streams' track**, on the deployed alignment. -/
theorem keepY_alignA {Y : Ref → St → Prop} (hY : ∀ r s, Y r s → YCur alignA r s) :
    ∀ r, r.Ok → ∀ C, Ctx.of guestProgram r.adv = .ok C → ∀ s op s1 s', OnRun (XOf Y) r s →
      C.ops[s.pc]? = some op → ((C.hints[s.pc]?).getD []).foldlM (runHint C) s = .ok s1 →
      Moves (refMem r.img) s s1 → OpModed (refMem r.img) s1 op → runOp C s1 op = .ok s' →
        YCur alignA r { s' with steps := s'.steps + 1 } :=
  keepY_cur progAl alignA_main jumpCells_at alLayout_alignA advAl_alignA hY

end

end LeanVM.Guest.EndExec

@[expose] public section

/-!
# The end theorem

`execGaps : ExecGaps …` is `ExecGaps.ofR` with every proved part: the core route's certificates (`allCerts`, every
function's `CoreMode.coreCerts`, closed by `assemble` from `CoreMode.coreFacts`: `assembled`, `CoreMode.mainOk_core`,
with their residuals and termination facts), `main`'s exactness (`Budget.mainExactHyp`), the deployed alignment
and its jumps (`Bridge.alignA`, `Bridge.progAl`, `Bridge.alignA_main`, `alLayout_alignA`, `jumpCells_at`), the
`KECCAK` output runs (`outLt_all`, every guest `KECCAK` writing one, `keccakOutWritten`), the hinted values' track
(`YFree`), the computed, witness and allocation hints (`hintComputed_alignA`,
`extraRef_alignA`, `hintWitness_alignA`, `witCells_alignA`, `pushShape`, `hintAlloc_alignA` on `allocGaps_guest`),
the cells the hints use (`hintsUsed_alignA`), the hint
tracks' invariant `YFin` (the witness streams' cursor `YCur`, the bump pointer `YAlloc` and the hinted values'
machine `YFree`, kept, `keepY_alignA`, `keepY_allocA_guest`, `keepY_free`, and started, `initY_cur`, `initY_alloc`,
`initY_free`, each given the others' premises by `KeepY.and`, `InitY.and`), and each frame an honest instance
(`coreHonAll_X`).
From it `honestAdvice_complete`, and `guestExecution_complete_holds` is `Statement/`'s
`GuestExecutionComplete`, the statement's witness generation (`guestExecution`) being `guestRun honestAdvice`
(`prover_guestExecution_eq`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Node
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Completeness
open LeanVM.Guest.Bridge (alignA)
open LeanVM.Prover.Exec

/-! ## Hint invariants in conjunction -/

theorem XOf.mono {Y Y' : Ref → St → Prop} (h : ∀ r s, Y r s → Y' r s) {r : Ref} {s : St}
    (hX : XOf Y r s) : XOf Y' r s :=
  ⟨hX.1, hX.2.1, h r s hX.2.2⟩

theorem OnRun.mono {Y Y' : Ref → St → Prop} (h : ∀ r s, Y r s → Y' r s) {r : Ref} {s : St}
    (hon : OnRun (XOf Y) r s) : OnRun (XOf Y') r s :=
  ⟨XOf.mono h hon.1, hon.2.1, hon.2.2⟩

/-- **Two hint invariants kept are kept together.** -/
theorem KeepY.and {Y₁ Y₂ : Ref → St → Prop} (h₁ : KeepY Y₁) (h₂ : KeepY Y₂) :
    KeepY fun r s ↦ Y₁ r s ∧ Y₂ r s := fun r hr C hC s op s1 s' hon hop e1 hm hmo e ↦
  ⟨h₁ r hr C hC s op s1 s' (hon.mono fun _ _ h ↦ h.1) hop e1 hm hmo e,
    h₂ r hr C hC s op s1 s' (hon.mono fun _ _ h ↦ h.2) hop e1 hm hmo e⟩

/-- **Two hint invariants holding initially hold together.** -/
theorem InitY.and {Y₁ Y₂ : Ref → St → Prop} (h₁ : InitY Y₁) (h₂ : InitY Y₂) :
    InitY fun r s ↦ Y₁ r s ∧ Y₂ r s := fun r hr C m hC hm ↦ ⟨h₁ r hr C m hC hm, h₂ r hr C m hC hm⟩

/-- **The hinted values' track holds initially.** -/
theorem initY_free : InitY YFree := fun _ _ C _ hC _ C' hC' ↦ by
  obtain rfl : C' = C := Except.ok.inj (hC'.symm.trans hC)
  exact FreeRef.init

/-- **Each step keeps the hinted values' track.** -/
theorem keepY_free : KeepY YFree := by
  intro r hr C hC s op s1 s' hon hop e1 hm hmo e C' hC'
  obtain rfl : C' = C := Except.ok.inj (hC'.symm.trans hC)
  have hκ : r.κ ≤ 28 := logMemorySize_le_28 (e := r.exec) hr.size
  obtain ⟨-, -, -, -, -, hd⟩ :=
    step_done hκ hC hm.fine (Mode.onRef_moves hm hon.2.2) (by rw [hm.pc]; exact hop) hmo e
  exact FreeRef.step hC hon.2.2.fromInitial hop (hon.1.2.2 C hC) e1 e (hd.steps.trans hm.steps)

/-- **Every guest `KECCAK` writes a cell of its output run** (`CoreMode.keccakOut_guest`, a kernel walk of the
code). -/
theorem keccakOutWritten : KeccakOutWritten := CoreMode.keccakOut_guest

/-- **The hint tracks' invariant on the deployed alignment**: the witness streams' cursor, the
bump pointer and the hinted values' machine. -/
abbrev YFin (r : Ref) (s : St) : Prop := YCur alignA r s ∧ YAlloc alignA r s ∧ YFree r s

/-! ## The assembly -/

/-- **The end theorem's certificates**: the core route's, every function's. -/
noncomputable abbrev allCerts : List Mode.Cert := CoreMode.coreCerts

/-- **The certificates closed**, with their residuals and termination facts. -/
theorem assembled :
    ModeCerts allCerts Fn.«main».modeCert Mode.guestE0 ∧ (∀ K ∈ allCerts, K.F.entry ≠ 0) ∧
      ResTop allCerts alignA ∧ TermNode allCerts :=
  assemble (A := alignA) CoreMode.coreFacts

/-- **`ExecGaps`**, every proved part wired in. -/
theorem execGaps :
    ExecGaps allCerts Fn.«main».modeCert Mode.guestE0 (XOf YFin) (fun _ ↦ ProAt) :=
  have h := assembled
  ExecGaps.ofR (A := alignA) h.1 CoreMode.mainOk_core Budget.mainExactHyp refRunExists
    (hintAlloc_alignA sizesAt_guest allocReady_guest fun _ _ h ↦ h.2.1)
    (hintWitness_alignA (witCells_alignA witPtrRes_guest) pushShape fun _ _ h ↦ h.1)
    (hintComputed_alignA extraRef_alignA)
    h.2.2.1 h.2.2.2 Bridge.progAl Bridge.alignA_main alLayout_alignA jumpCells_at h.2.1
    (outLt_all keccakOutWritten _) (fun _ _ h ↦ h.2.2)
    (hintsUsed_alignA sizesAt_guest allocReady_guest (witCells_alignA witPtrRes_guest) fun _ _ h ↦ h)
    (KeepY.and (keepY_alignA fun _ _ h ↦ h) (KeepY.and keepY_allocA_guest keepY_free))
    (InitY.and (initY_cur alignA) (InitY.and (initY_alloc alignA) initY_free))
    (coreHonAll_X h.1 h.2.1 Bridge.progAl Bridge.alignA_main
      jumpCells_at alLayout_alignA (fun _ _ h ↦ by rw [Bridge.alignA_of h]; rfl) anyLink_ok)

/-- **The executor runs the guest program to completion on the guest's advice.** -/
theorem honestAdvice_complete : AdviceComplete honestAdvice :=
  honestExecution_complete_on_accepted_children execGaps

/-! ## The statement's witness generation -/

/-- **The statement's advice is `honestAdvice`**, on a bytecode of the guest's length. -/
theorem prover_guestAdvice_eq {bytecode : List K} (h : bytecode.length = 2 ^ 23) (iv : Digest256)
    (s : NodeStatement) (w : NodeWitness) :
    guestAdvice bytecode iv s w = honestAdvice iv s w := by
  rw [guestAdvice, honestAdvice, guestStreams, ProverGuest.honestPushes_eq,
    Hints.honestStreams,
    honestPushes_len (b' := bytecodeShape) (by rw [h, bytecodeShape, List.length_replicate])]

/-- **The statement's execution of the guest is `guestRun honestAdvice`.** -/
theorem prover_guestExecution_eq (s : NodeStatement) (w : NodeWitness) :
    guestExecution guestProgram s w = guestRun honestAdvice s w := by
  simp only [guestExecution, guestRun]
  rw [prover_guestAdvice_eq (bytecode := bytecodeWords guestProgram) End.bytecode_length]

/-- **The executor runs the guest program to completion on the statement's advice**: `Statement/`'s
`GuestExecutionComplete`, the field `guestExecutionComplete` of `Statement.Theorems`. -/
theorem guestExecution_complete_holds : Completeness.GuestExecutionComplete :=
  fun s w hrel hlim ↦
    let ⟨t, he, hv, hsz⟩ := honestAdvice_complete s w hrel hlim
    ⟨t, (prover_guestExecution_eq s w).trans he, hv, hsz⟩

end LeanVM.Guest.EndExec

end

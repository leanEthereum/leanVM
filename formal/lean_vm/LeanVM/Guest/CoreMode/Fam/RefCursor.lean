/-
  LeanVM.Guest.CoreMode.Fam.RefCursor

  The reference run's cursors at a `KECCAK` taking a hinted value: its stream's entry the run pops last is the one
  the hint of the occurrence the step runs pops (`hcur_ref`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefMarks
public import LeanVM.Guest.CoreMode.Fam.RefFree
public import LeanVM.Guest.EndExecXTrace
public import LeanVM.Guest.EndExecY
import LeanVM.Guest.EndExecYAl
import LeanVM.Guest.EndExecJumpCells
import LeanVM.Guest.EndExecChain
import LeanVM.Guest.EndExecPro
import LeanVM.Guest.Bridge.JumpCellsDeployed
import LeanVM.Guest.Bridge.ProgAl
import LeanVM.Guest.Bridge.TrackHonest
import LeanVM.Guest.B2C.Table
import LeanVM.Guest.Mode.HintsCtx
import LeanVM.Guest.CoreMode.Fam.RefValid
import LeanVM.Guest.CoreMode.Fam.RefTypedTrace
import LeanVM.Prover.ExecuteSound
import LeanVM.Prover.ExecuteCompleteLog
import LeanVM.Semantics.Lemmas
import LeanVM.Guest.Bytecode
import LeanVM.Guest.JumpTable
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Forall2

/-!
# The cursors at a hinted value

Past the prologue, the reference run is followed by the tree track at the alignment of `ProgAl` (`refTraceF`),
which keeps the flagged entries done (`TrackF`) and whose entries done grow at each step by those the hints at its
pc pop, stream by stream and in all (`RF`): each stream's cursor of the run's pcs (`freeRun`) is its count among the
entries done (`cursor_trace`).

At a `KECCAK` taking a hinted value, the alignment pins its hint (`ProgAl.pin`): past the atoms the hints consume
the frame is at that hint's atom, then the `KECCAK`'s, so the last entry the step pops is flagged and the tree's
marks hold it followed at once by a `KECCAK` mark taking a hinted value (`pinned_at`). The `KECCAK` marks of those
entries come in the run's order; B2's trace (`Ref.trace`) has the run's `KECCAK`s taking hinted values as the
occurrences taking hinted values, in order, so a strictly increasing map of those occurrences to themselves is the
identity (`fix_of_strictMono`): the `KECCAK` mark after a step's last entry is its own occurrence's. Where the
decoration gives each occurrence the entry its hint pops (`KfAt`), the step's entry is the one at its stream's cursor
less one (`hcur_ref`), what `vTrace_of_cursor` asks.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Bridge
open LeanVM.Prover.Exec (Ctx Op OpOf)
open LeanVM.Guest.End (mainEntry)

public section

/-! ## Counting -/

/-- A hint that pops an entry of some stream. -/
@[expose] def popsAny : Prover.Exec.Hint → Bool
  | .witnessStack .. | .witnessHeap .. | .keccakFree .. => true
  | _ => false

theorem count_pair_len {loc : ℕ → ℕ} {hc : Core.Hint} {h : Prover.Exec.Hint} (hcp : compiles loc hc h = true)
    (rd : Reader) (σ : Val) : (hc.pops rd σ).length = if popsAny h then 1 else 0 := by
  cases hc with
  | witness s d =>
    cases d <;> cases h <;> simp_all [compiles, Core.Hint.pops, popsAny]
  | keccakFree s =>
    cases h <;> simp_all [compiles, Core.Hint.pops, popsAny]
  | _ => cases h <;> simp_all [compiles, popsAny, Core.Hint.pops]

/-- **Atoms paired with hints pop as many entries as the hints.** -/
theorem count_pairs_len {X : AlignCtx} (rd : Reader) (σ : Val) :
    ∀ {as : List Atom} {hs : List Prover.Exec.Hint}, List.Forall₂ (Pairs X) as hs →
      (as.flatMap (fun a ↦ a.pops rd σ)).length = (hs.filter popsAny).length
  | [], [], .nil => rfl
  | a :: as, h :: hs, .cons hp hr => by
    obtain ⟨hc, rfl, hcp⟩ := hp
    rw [List.flatMap_cons, List.length_append, count_pairs_len rd σ hr, Atom.pops, count_pair_len hcp,
      List.filter_cons]
    split <;> simp_all; omega

/-- The hints that are no flow hints pop no entry. -/
theorem filter_flow_any :
    ∀ {l : List Prover.Exec.Hint}, (l.filter popsAny).length = ((l.filter isaFlowHint).filter popsAny).length
  | [] => rfl
  | h :: l => by
    have ih := filter_flow_any (l := l)
    have key : isaFlowHint h = false → popsAny h = false := fun hf ↦ by
      cases h <;> simp_all [isaFlowHint, popsAny]
    by_cases hf : isaFlowHint h = true
    · rw [List.filter_cons_of_pos hf, List.filter_cons, List.filter_cons]
      split <;> simp [ih]
    · rw [List.filter_cons_of_neg hf, List.filter_cons_of_neg (by simp [key (by simpa using hf)]), ih]

/-! ## The cursors of the run's pcs -/

/-- **A pc moves each stream's cursor by the hints there that pop it.** -/
theorem freeHints_cursor (C : Ctx) (S : String) :
    ∀ (l : List Prover.Exec.Hint) (m : FreeM), (l.foldl (freeHint C) m).1 S = m.1 S + (l.filter (popsOn S)).length
  | [], _ => rfl
  | h :: l, m => by
    rw [List.foldl_cons, freeHints_cursor C S l, List.filter_cons]
    have hh : (freeHint C m h).1 S = m.1 S + if popsOn S h then 1 else 0 := by
      cases h <;> simp [freeHint, freeBump, popsOn]
    rw [hh]
    by_cases hp : popsOn S h = true
    · simp only [hp, ite_true, List.length_cons]; omega
    · simp [hp]

theorem freeStep_cursor (C : Ctx) (m : FreeM) (pc : ℕ) (S : String) :
    (freeStep C m pc).1 S = m.1 S + ((pcHints C pc).filter (popsOn S)).length := by
  have h : (freeStep C m pc).1 = (freeHintsAt C pc m).1 := by
    unfold freeStep
    split
    · split <;> rfl
    · rfl
  rw [h, freeHintsAt, freeHints_cursor]

theorem freeRun_snoc (C : Ctx) (m : FreeM) (pcs : List ℕ) (pc : ℕ) :
    freeRun C m (pcs ++ [pc]) = freeStep C (freeRun C m pcs) pc := by
  simp [freeRun, List.foldl_append]

/-! ## Lists -/

theorem forall₂_snoc {α β : Type} {R : α → β → Prop} {a : α} {b : β} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R (l ++ [a]) (m ++ [b]) → R a b
  | [], [], h => (List.forall₂_cons.mp h).1
  | [], _ :: _, h => by
    have := (List.forall₂_cons.mp h).2
    simp [List.forall₂_nil_left_iff] at this
  | _ :: _, [], h => by
    have := (List.forall₂_cons.mp h).2
    simp [List.forall₂_nil_right_iff] at this
  | _ :: _, _ :: _, h => forall₂_snoc (List.forall₂_cons.mp h).2

/-- **A strictly increasing map of a finite set of naturals to itself is the identity.** -/
theorem fix_of_strictMono {F : ℕ → Prop} {B : ℕ} (hF : ∀ j, F j → j < B) {g : ℕ → ℕ} (hg : ∀ j, F j → F (g j))
    (hmono : ∀ i j, F i → F j → i < j → g i < g j) : ∀ j, F j → g j = j := by
  classical
  intro j hj
  let S := (Finset.range B).filter F
  have hmem : ∀ i, i ∈ S ↔ F i := fun i ↦ by simp [S]; exact fun h ↦ hF i h
  have hinj : ∀ i ∈ S, ∀ i' ∈ S, g i = g i' → i = i' := fun i hi i' hi' he ↦ by
    rcases Nat.lt_trichotomy i i' with h | h | h
    · exact absurd he (Nat.ne_of_lt (hmono i i' ((hmem i).mp hi) ((hmem i').mp hi') h))
    · exact h
    · exact absurd he.symm (Nat.ne_of_lt (hmono i' i ((hmem i').mp hi') ((hmem i).mp hi) h))
  rcases Nat.lt_trichotomy (g j) j with h | h | h
  · -- the elements below `j` land below `g j`, one fewer of them
    have hsub : (S.filter (· < j)).card ≤ (S.filter (· < g j)).card :=
      Finset.card_le_card_of_injOn g (fun i hi ↦ by
        simp only [Finset.coe_filter] at hi ⊢
        exact ⟨(hmem _).mpr (hg i ((hmem i).mp hi.1)), hmono i j ((hmem i).mp hi.1) hj hi.2⟩)
        (fun i hi i' hi' he ↦ hinj i (Finset.mem_filter.mp hi).1 i' (Finset.mem_filter.mp hi').1 he)
    have hlt : (S.filter (· < g j)).card < (S.filter (· < j)).card := by
      apply Finset.card_lt_card
      refine ⟨fun i hi ↦ ?_, fun hs ↦ ?_⟩
      · simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
      · have : g j ∈ S.filter (· < j) := Finset.mem_filter.mpr ⟨(hmem _).mpr (hg j hj), h⟩
        have := hs this
        simp at this
    omega
  · exact h
  · -- the elements above `j` land above `g j`, one fewer of them
    have hsub : (S.filter (j < ·)).card ≤ (S.filter (g j < ·)).card :=
      Finset.card_le_card_of_injOn g (fun i hi ↦ by
        simp only [Finset.coe_filter] at hi ⊢
        exact ⟨(hmem _).mpr (hg i ((hmem i).mp hi.1)), hmono j i hj ((hmem i).mp hi.1) hi.2⟩)
        (fun i hi i' hi' he ↦ hinj i (Finset.mem_filter.mp hi).1 i' (Finset.mem_filter.mp hi').1 he)
    have hlt : (S.filter (g j < ·)).card < (S.filter (j < ·)).card := by
      apply Finset.card_lt_card
      refine ⟨fun i hi ↦ ?_, fun hs ↦ ?_⟩
      · simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
      · have : g j ∈ S.filter (j < ·) := Finset.mem_filter.mpr ⟨(hmem _).mpr (hg j hj), h⟩
        have := hs this
        simp at this
    omega

/-! ## The track along the reference run -/

/-- **A state of the tree track against the reference run, flagged**, its pc kept. -/
@[expose] def QF (r : Ref) (pc fp : ℕ) (x : ℕ × (List Pop × List Ent)) : Prop :=
  x.1 = pc ∧ RefTrack alignA r pc fp x.2 ∧ ∃ doneF, TrackF coreProgram r.img.read r.T x.2.1 doneF x.2.2

/-- **A step of the track**: moves, the entries done grown by those the hints at the pc pop, stream by stream and
in all. -/
@[expose] def RF (r : Ref) (C : Ctx) (x y : ℕ × (List Pop × List Ent)) : Prop :=
  Relation.ReflTransGen (Move coreProgram r.img.read (honestInsts coreProgram B2C.fs B2C.H r.hdr r.T)) x.2 y.2 ∧
    (∀ S, (y.2.1.filter (·.1 == S)).length =
      (x.2.1.filter (·.1 == S)).length + ((pcHints C x.1).filter (popsOn S)).length) ∧
    y.2.1.length = x.2.1.length + ((pcHints C x.1).filter popsAny).length

/-- **The track's pc**: a function's code there, the hints its alignment reads there the executor's. -/
theorem hints_track {r : Ref} {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C) {pc fp : ℕ} {done : List Pop}
    {e : Ent} {st : List Ent} (htr : RefTrack alignA r pc fp (done, e :: st)) :
    pc < 2 ^ guestProgram.logSize - 1 ∧ ∃ off ins, pc = entOf alignA e.I.t.name + off ∧
      (alignA e.I.t.name).code[off]? = some ins ∧ ((alignA e.I.t.name).d.2.2.lookup pc).getD [] = pcHints C pc := by
  obtain ⟨e', st', he, hE, -, hat⟩ := htr.top
  obtain ⟨rfl, rfl⟩ := List.cons.inj he
  have hlt := (entry_of_atPc progAl alLayout_alignA hE hat).1
  obtain ⟨off, hpc, p, hal, -⟩ := hat
  obtain ⟨ins, hins⟩ := progAl.code_at hE.find hal
  refine ⟨hlt, off, ins, hpc, hins, ?_⟩
  have hh : (C.hints[pc]?).getD [] = Mode.hintsAt Data.adviceHints pc :=
    Mode.ctx_hints hC Mode.adviceHints_incr (by omega)
  rw [pcHints, hh, hpc]
  exact advAl_alignA _ _ hE.find off ins hins

/-- **The step rule of the flagged track.** -/
theorem stepRule_QF {r : Ref} (hr : r.OkPre) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C) :
    StepRuleR guestProgram r.img (RF r C) (QF r) := by
  rintro pc fp ⟨pc0, done, st⟩ r' ⟨rfl, htr, doneF, hF⟩ - hstep hne'
  obtain ⟨rd, hH, hX⟩ := hr.honest
  obtain ⟨e, st', rfl, -, -, -⟩ := htr.top
  have hJ : JumpCells r.img alignA e pc0 :=
    jumpCells_deployed hr.name hH hX.covers (chainArm_of_one chainOneB_true) htr
  obtain ⟨as, hpair, pc', fp', s', hr', hm, hs', hd⟩ := stepD_of progAl honest_closed htr hJ hstep hne'
  obtain ⟨-, off, ins, -, -, hh⟩ := hints_track hC htr
  rw [hh] at hpair
  obtain ⟨D, hD⟩ := TrackF.moves htr.track hF hm
  refine ⟨pc', fp', (pc', s'), hr', ⟨hm, fun S ↦ ?_, ?_⟩, rfl, hs', _, hD⟩
  · rw [hd, List.filter_append, List.length_append, flatMap_flow, count_pairs _ _ S hpair, ← filter_flow]
  · rw [hd, List.length_append, flatMap_flow, count_pairs_len _ _ hpair, ← filter_flow_any]

/-- **The flagged track along the reference run**: its prologue's `m0` steps at its pcs, then a state of the track
at the registers after each of the `N` steps, nothing done at first, each from the one before by a step of the
track. -/
structure TraceF (r : Ref) (C : Ctx) (m0 N : ℕ) (tr : ℕ → ℕ × ℕ × (ℕ × (List Pop × List Ent))) : Prop where
  len : m0 + N = r.n
  main : run guestProgram r.img m0 Registers.initial = some (regs mainEntry 0)
  pro : ∀ k < m0, ∀ rg, run guestProgram r.img k Registers.initial = some rg → ∃ i < proLen, rg = regs i 0
  zero : (tr 0).2.2.2.1 = []
  state : ∀ k < N, run guestProgram r.img (m0 + k) Registers.initial = some (regs (tr k).1 (tr k).2.1) ∧
    QF r (tr k).1 (tr k).2.1 (tr k).2.2
  step : ∀ k, k + 1 < N → RF r C (tr k).2.2 (tr (k + 1)).2.2

/-- **The flagged track along the reference run.** -/
theorem refTraceF {r : Ref} (hr : r.OkPre) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) :
    ∃ m0 N tr, TraceF r C m0 N tr := by
  obtain ⟨rd, hH, hX⟩ := hr.honest
  have hpro := B2C.runT_jumpTables (B2C.jumpTables_cover hH.toHonest hX.covers hr.name)
  obtain ⟨m0, hm0, -, hP, -⟩ := hpro
  have hinit : (⟨addressOfIndex 0, 1⟩ : Registers K) = Registers.initial := by
    rw [show addressOfIndex 0 = (1 : K) by rw [addressOfIndex, pow_zero]]; rfl
  have h1 : addressOfIndex 0 = (1 : K) := by rw [addressOfIndex, pow_zero]
  have hreg : ∀ i, (⟨addressOfIndex i, 1⟩ : Registers K) = regs i 0 := fun i ↦ by
    rw [regs, h1]
  rw [hinit, hreg] at hm0
  have hle : m0 ≤ r.n := by
    by_contra hlt
    obtain ⟨d, hd⟩ : ∃ d, m0 = r.n + (d + 1) := ⟨m0 - r.n - 1, by omega⟩
    rw [hd, run_add, hrun, Option.bind_eq_bind, Option.bind_some, run_succ_of_eq rfl] at hm0
    cases hm0
  obtain ⟨N, hN⟩ : ∃ N, r.n = m0 + N := ⟨r.n - m0, by omega⟩
  have hmain : run guestProgram r.img N (regs mainEntry 0) = some (Registers.final guestProgram) := by
    rw [hN, run_add, hm0, Option.bind_eq_bind, Option.bind_some] at hrun
    exact hrun
  -- the track at `main`'s entry
  obtain ⟨I, hI, hIt, hfp, -⟩ := root_inst (P := coreProgram) (fs := B2C.fs) (H := B2C.H) (hdr := r.hdr) (T := r.T)
  have hv := hH.valid
  rw [← hIt] at hv
  obtain ⟨f, σ, bufs, kids, hnode⟩ : ∃ f σ bufs kids, I.t = .node f σ bufs kids := by
    rcases hIt' : I.t with ⟨f, σ, bufs, kids⟩ | ⟨f, σ⟩
    · exact ⟨f, σ, bufs, kids, rfl⟩
    · rw [hIt'] at hv; exact hv.elim
  obtain ⟨fn, hf⟩ : ∃ fn, coreProgram.find? I.t.name = some fn := by
    rw [hnode] at hv ⊢
    obtain ⟨fn, hf, -⟩ := hv
    exact ⟨fn, hf⟩
  have htr0 := trackOk_init (rd := r.img.read) hI hf hv
  rw [hIt] at htr0
  have hname : I.t.name = fn_idx% «main» := by rw [hIt]; exact hr.name
  have hal0 : alOf alignA fn_idx% «main» 0 = some fn.body := by
    rw [hname] at hf
    rw [(progAl.spec hf).zero, progAl.body _ _ hf]
  have h0 := refOk_init (M := memOf r.img) (ent := entOf alignA) (al := alOf alignA) htr0 hfp
    (by rw [hname]; exact hal0)
  rw [hname, alignA_main] at h0
  have hF0 : TrackF coreProgram r.img.read r.T [] [] [Ent.enter coreProgram I fn] := by
    rw [← hIt]; exact trackF_init ⟨f, σ, bufs, kids, hnode⟩
  obtain ⟨tr, htr0', htr, hstep⟩ := refTraceR (stepRule_QF hr hC) hmain
    (s0 := (mainEntry, ([], [Ent.enter coreProgram I fn]))) ⟨rfl, h0, [], hF0⟩
  refine ⟨m0, N, tr, hN.symm, hm0, fun k hk rg hrg ↦ ?_, by rw [htr0'], fun k hk ↦ ?_, hstep⟩
  · obtain ⟨i, hi, rfl⟩ := hP k hk rg (by rw [hinit]; exact hrg)
    exact ⟨i, hi, hreg i⟩
  · obtain ⟨h1, h2⟩ := htr k hk
    exact ⟨by rw [run_add, hm0, Option.bind_eq_bind, Option.bind_some]; exact h1, h2⟩

/-! ## The cursors along the trace -/

theorem pcIdx_regs (pc fp : ℕ) (h : pc < 2 ^ 63) : pcIdx (regs pc fp).pc = pc := pcIdx_gpow h

/-- **Each stream's cursor of the run's pcs is its count among the entries done.** -/
theorem cursor_trace {r : Ref} {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C) {m0 N : ℕ}
    {tr : ℕ → ℕ × ℕ × (ℕ × (List Pop × List Ent))} (hT : TraceF r C m0 N tr) :
    ∀ k < N, ∀ S, (freeRun C FreeM.init (refPcs guestProgram r.img (m0 + k))).1 S =
      ((tr k).2.2.2.1.filter (·.1 == S)).length := by
  -- the prologue's pcs carry no hint
  have hpro : ∀ m ≤ m0, ∀ S, (freeRun C FreeM.init (refPcs guestProgram r.img m)).1 S = 0 := by
    intro m
    induction m with
    | zero => intro _ S; rfl
    | succ m ih =>
      intro hm S
      obtain ⟨rg, hrg, -⟩ := run_intermediate hT.main (show m < m0 by omega)
      obtain ⟨i, hi, rfl⟩ := hT.pro m (by omega) rg hrg
      have hi63 : i < 2 ^ 63 := by have := End.f0_pc_lt hi; rw [guest_logSize] at this; omega
      rw [refPcs_succ, hrg, Option.map_some, Option.getD_some, pcIdx_regs i 0 hi63, freeRun_snoc, freeStep_cursor,
        ih (by omega), show pcHints C i = [] from hints_pro hC rfl hi]
      rfl
  intro k
  induction k with
  | zero =>
    intro hN S
    rw [Nat.add_zero, hpro m0 le_rfl, hT.zero]
    rfl
  | succ k ih =>
    intro hk S
    obtain ⟨hrun, hx1, htr, -⟩ := hT.state k (by omega)
    obtain ⟨e, st, hst, -, -, -⟩ := htr.top
    have htr' : RefTrack alignA r (tr k).1 (tr k).2.1 ((tr k).2.2.2.1, e :: st) := by rw [← hst]; exact htr
    have hlt := (hints_track hC htr').1
    rw [guest_logSize] at hlt
    obtain ⟨-, hS, -⟩ := hT.step k hk
    rw [show m0 + (k + 1) = (m0 + k) + 1 by omega, refPcs_succ, hrun, Option.map_some, Option.getD_some,
      pcIdx_regs _ _ (by omega), freeRun_snoc, freeStep_cursor, ih (by omega) S, hS S, hx1]

/-! ## The pinned entry at a hinted value -/

/-- The instruction an executor's `KECCAK` decodes is a `KECCAK`. -/
theorem isKeccak_of_opOf {ins0 : OffsetInstruction} {ins : Array ℕ} {tok out : ℕ} {imm : K} {fl : KeccakFlags}
    (h : OpOf ins0.toLeanIsaInstruction (.keccak ins tok out imm fl)) : isKeccak ins0 = true := by
  cases ins0 with
  | keccak => rfl
  | _ => simp [OpOf, OffsetInstruction.toLeanIsaInstruction] at h

/-- **The executor's operation at a fetched pc** decodes the instruction there. -/
theorem opOf_fetch {adv : Prover.Exec.Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C) {pc : ℕ}
    {ins : LeanIsaInstruction} (hpc : pc < 2 ^ 63) (hf : guestProgram.fetch (addressOfIndex pc) = some ins) :
    ∃ op, C.ops[pc]? = some op ∧ OpOf ins op := by
  obtain ⟨i, h1, h2⟩ := guestProgram.fetch_eq_some_iff.mp hf
  have h19 : 2 ^ guestProgram.logSize ≤ 2 ^ 63 := by rw [guest_logSize]; norm_num
  have hi : i.val < 2 ^ 63 := lt_of_lt_of_le i.isLt h19
  obtain rfl : pc = i.val := Prover.Exec.gpow_inj hpc hi h1
  obtain ⟨hsize, hdec⟩ := Prover.Exec.ctx_of_spec hC
  have hiC : i.val < C.ops.size := by rw [hsize]; exact i.isLt
  refine ⟨_, Array.getElem?_eq_getElem hiC, ?_⟩
  have := hdec i.val i.isLt hiC
  rwa [h2] at this

/-- Moves past atoms at the top frame: their entries done, the frame at what follows them. -/
theorem moves_atomsF {T : Tree} {Is : List Inst} {rd : Reader} : ∀ (bs : List Atom) {done : List Pop}
    {doneF : List (Pop × Bool)} {e : Ent} {st : List Ent} {ps : List Stmt},
    TrackOk coreProgram rd Is T done (e :: st) → TrackF coreProgram rd T done doneF (e :: st) →
    e.pos = bs.map Stmt.atom ++ ps → ∃ e' doneF', e'.I = e.I ∧ e'.pos = ps ∧
      TrackOk coreProgram rd Is T (done ++ bs.flatMap (·.pops rd e.σ)) (e' :: st) ∧
      TrackF coreProgram rd T (done ++ bs.flatMap (·.pops rd e.σ)) doneF' (e' :: st)
  | [], _, _, e, _, _, h, hF, hpos => ⟨e, _, rfl, by simpa using hpos, by simpa using h, by simpa using hF⟩
  | b :: bs, done, doneF, e, st, ps, h, hF, hpos => by
    have hm : Move coreProgram rd Is (done, e :: st) (done ++ b.pops rd e.σ, e.adv (bs.map Stmt.atom ++ ps) 1 :: st) :=
      .atom (by rw [hpos]; rfl)
    obtain ⟨D, hD⟩ := TrackF.move h hF hm
    obtain ⟨e', doneF', hI, hp, h', hF'⟩ := moves_atomsF bs (h.move hm) hD rfl
    have hσ : (e.adv (bs.map Stmt.atom ++ ps) 1).σ = e.σ := rfl
    rw [hσ] at h' hF'
    refine ⟨e', doneF', hI.trans rfl, hp, ?_, ?_⟩
    · simpa [List.append_assoc] using h'
    · simpa [List.append_assoc] using hF'

/-- **The pinned entry**: at a step of the trace at a `KECCAK` taking a hinted value, its pc's last hint pops an
entry of stream `S`, whose mark among the tree's is flagged, followed at once by a `KECCAK` mark taking a hinted
value, after the entries done and those of the hints at the pc but it, stream by stream and in all. -/
theorem pinned_at {r : Ref} {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C) {m0 N : ℕ}
    {tr : ℕ → ℕ × ℕ × (ℕ × (List Pop × List Ent))} (hT : TraceF r C m0 N tr) {k : ℕ} (hk : k < N)
    {ins : Array ℕ} {tok out : ℕ} {imm : K} {fl : KeccakFlags}
    (hop : C.ops[(tr k).1]? = some (.keccak ins tok out imm fl)) (hfr : fl.free = true) :
    ∃ S M1 M2, (pcHints C (tr k).1).getLast? = some (.keccakFree S) ∧
      r.T.marks coreProgram r.img.read = M1 ++ .pop (S, []) true :: .kec true :: M2 ∧
      (M1.filterMap Mark.popF).length + 1 =
        (tr k).2.2.2.1.length + ((pcHints C (tr k).1).filter popsAny).length ∧
      ∀ S', (((M1.filterMap Mark.popF).map Prod.fst).filter (·.1 == S')).length + (if S == S' then 1 else 0) =
        ((tr k).2.2.2.1.filter (·.1 == S')).length + ((pcHints C (tr k).1).filter (popsOn S')).length := by
  obtain ⟨-, -, htr0, doneF, hF0⟩ := hT.state k hk
  obtain ⟨e, st, hst, hE, -, hat⟩ := htr0.top
  have htr : RefTrack alignA r (tr k).1 (tr k).2.1 ((tr k).2.2.2.1, e :: st) := by rw [← hst]; exact htr0
  have hF : TrackF coreProgram r.img.read r.T (tr k).2.2.2.1 doneF (e :: st) := by rw [← hst]; exact hF0
  clear htr0 hF0 hst
  generalize (tr k).2.2.2.1 = done at htr hF ⊢
  generalize (tr k).1 = pc at hop htr hat ⊢
  have hlt := (hints_track hC htr).1
  rw [guest_logSize] at hlt
  obtain ⟨off, hpc, p0, hal, bs, hbs, hpos⟩ := hat
  obtain ⟨ins0, hins0⟩ := progAl.code_at hE.find hal
  have hfetch := progAl.fetch _ _ hE.find off ins0 hins0
  rw [← entOf, ← hpc] at hfetch
  -- the instruction takes a hinted value
  obtain ⟨op, hop', hO⟩ := opOf_fetch hC (by omega) hfetch
  rw [hop] at hop'
  obtain rfl := Option.some.inj hop'
  have hk0 : isKeccak ins0 = true := isKeccak_of_opOf hO
  -- its last hint, a hinted value's
  have hh : ((alignA e.I.t.name).d.2.2.lookup ((alignA e.I.t.name).X.entry + off)).getD [] = pcHints C pc := by
    have hh' : (C.hints[pc]?).getD [] = Mode.hintsAt Data.adviceHints pc :=
      Mode.ctx_hints hC Mode.adviceHints_incr (by rw [guest_logSize]; omega)
    rw [pcHints, hh', hpc]
    exact advAl_alignA _ _ hE.find off ins0 hins0
  obtain ⟨S, hlast, -⟩ := freeHintsAt_free hC hop hfr FreeM.init
  have hlast' : (pcHints C pc).getLast? = some (.keccakFree S) := hlast
  have hlk : lastKf (((alignA e.I.t.name).d.2.2.lookup ((alignA e.I.t.name).X.entry + off)).getD []) = true := by
    rw [hh, lastKf, hlast']
  -- the position pinned
  obtain ⟨asP, a, κ, q, hp0, ha, hκ, hpairs⟩ := progAl.pin hE.find hal hins0 hk0 hlk
  rw [hh] at hpairs
  have hpairs0 := hpairs
  obtain ⟨L', hL'⟩ : ∃ L', pcHints C pc = L' ++ [.keccakFree S] := by
    obtain ⟨L', h⟩ := List.getLast?_eq_some_iff.mp hlast'
    exact ⟨L', h⟩
  have hflow : (asP ++ [a]).filter flowAtom = asP.filter flowAtom ++ [a] := by
    rw [List.filter_append, List.filter_cons_of_pos ha, List.filter_nil]
  rw [hL', hflow, List.filter_append, List.filter_cons_of_pos rfl, List.filter_nil] at hpairs
  obtain ⟨hc, rfl, hcomp⟩ := forall₂_snoc hpairs
  obtain rfl : hc = .keccakFree S := by
    cases hc <;> simp_all [compiles]
  -- the moves to the hint's atom, then past it
  have hpos' : e.pos = (bs ++ asP).map Stmt.atom ++ (.atom (.hint (.keccakFree S)) :: .atom κ :: q) := by
    rw [hpos, hp0]; simp
  obtain ⟨e1, doneF1, hI1, hp1, htr1, hF1⟩ := moves_atomsF (bs ++ asP) htr.track hF hpos'
  have hE1 := htr1.ents e1 List.mem_cons_self
  obtain ⟨vs, -, hw⟩ := hE1.path
  rw [hp1, walk_atom_cons] at hw
  obtain ⟨es1, hw1, hes1⟩ := pre_eq_ret hw
  rw [walk_atom_cons] at hw1
  obtain ⟨rest, -, hrest⟩ := pre_eq_ret hw1
  have hes : e1.es = .atom (.hint (.keccakFree S)) :: (.atom κ :: rest) := by rw [hes1, hrest]; rfl
  have hF2 := TrackF.atom hF1 (.atom κ :: q) hes
  obtain ⟨msgs, tk, outs, im, flk, rfl, hflk⟩ :
      ∃ msgs tk outs im flk, κ = .keccak msgs tk outs im flk ∧ flk.free = true := by
    cases κ <;> simp_all [freeKAtom]
  have hσ : e1.σ = e.σ := by simp [Ent.σ, hI1]
  simp only [Atom.pops, Core.Hint.pops, nextFree, hflk, List.map_cons, List.map_nil] at hF2
  obtain ⟨hd2, hr2⟩ := hF2
  -- the flagged entry among the tree's
  have hget : (r.T.fpops coreProgram r.img.read)[doneF1.length]? = some ((S, []), true) := by
    rw [← hr2]; simp
  rw [← marks_popF] at hget
  obtain ⟨M1, M2', hM, hM1⟩ := split_popF hget
  obtain ⟨M2, rfl⟩ := marks_flagOk _ M1 _ M2' hM
  have hpre : M1.filterMap Mark.popF = doneF1 := by
    have h1 := congrArg (List.filterMap Mark.popF) hM
    rw [marks_popF, List.filterMap_append, ← hr2] at h1
    simp only [List.filterMap_cons, Mark.popF] at h1
    rw [List.append_assoc] at h1
    exact (List.append_inj h1 (by rw [hM1])).1.symm
  have hd1 : doneF1.map Prod.fst = done ++ (bs ++ asP).flatMap (·.pops r.img.read e.σ) := hF1.1
  have hbs0 : bs.flatMap (·.pops r.img.read e.σ) = [] := List.flatMap_eq_nil_iff.mpr fun b hb ↦ hbs b hb _ _
  have hpairs' := hpairs0
  refine ⟨S, M1, M2, hlast', hM, ?_, fun S' ↦ ?_⟩
  · rw [hM1, ← List.length_map (f := Prod.fst), hd1, List.length_append, List.flatMap_append, hbs0,
      List.nil_append]
    have hc := count_pairs_len r.img.read e.σ hpairs'
    rw [← flatMap_flow, ← filter_flow_any] at hc
    have hkf : ((asP ++ [Atom.hint (.keccakFree S)]).flatMap (·.pops r.img.read e.σ)).length =
        (asP.flatMap (·.pops r.img.read e.σ)).length + 1 := by
      simp [Atom.pops, Core.Hint.pops]
    omega
  · rw [hpre, hd1, List.flatMap_append, hbs0, List.nil_append, List.filter_append, List.length_append]
    have hc := count_pairs r.img.read e.σ S' hpairs'
    rw [← flatMap_flow, ← filter_flow] at hc
    have hkf : (((asP ++ [Atom.hint (.keccakFree S)]).flatMap (·.pops r.img.read e.σ)).filter (·.1 == S')).length =
        ((asP.flatMap (·.pops r.img.read e.σ)).filter (·.1 == S')).length + (if S == S' then 1 else 0) := by
      cases hSS : S == S' <;> simp [List.filter_append, Atom.pops, Core.Hint.pops, hSS]
    omega

/-! ## The order of the pinned entries -/

/-- The `KECCAK` marks before the `x`-th entry's mark. -/
@[expose] def kecBeforePop : List Mark → ℕ → ℕ
  | [], _ => 0
  | .kec _ :: M, x => kecBeforePop M x + 1
  | .pop _ _ :: _, 0 => 0
  | .pop _ _ :: M, x + 1 => kecBeforePop M x

theorem kecBeforePop_eq {p : Pop} {fl : Bool} {M2 : List Mark} : ∀ M1 : List Mark,
    kecBeforePop (M1 ++ .pop p fl :: M2) (M1.filterMap Mark.popF).length = (M1.filterMap Mark.kecF).length
  | [] => rfl
  | .kec b :: M1 => by
    show kecBeforePop (M1 ++ .pop p fl :: M2) (M1.filterMap Mark.popF).length + 1 = (M1.filterMap Mark.kecF).length + 1
    rw [kecBeforePop_eq M1]
  | .pop q fl' :: M1 => by
    show kecBeforePop (M1 ++ .pop p fl :: M2) (M1.filterMap Mark.popF).length = (M1.filterMap Mark.kecF).length
    exact kecBeforePop_eq M1

/-- **Each step of the reference run at a `KECCAK` taking a hinted value is past the prologue, a step of the
trace at its pc.** -/
theorem step_of_keccak {r : Ref} {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C) {m0 N : ℕ}
    {tr : ℕ → ℕ × ℕ × (ℕ × (List Pop × List Ent))} (hT : TraceF r C m0 N tr) {t0 pc fp : ℕ} (hK : t0 < r.n)
    (hrun : run guestProgram r.img t0 Registers.initial = some ⟨g ^ pc, g ^ fp⟩) {op : Op} (hop : C.ops[pc]? = some op)
    (hset : ∀ o k, op ≠ .set o k) : m0 ≤ t0 ∧ t0 - m0 < N ∧ (tr (t0 - m0)).1 = pc := by
  have hpc := pc_lt hC hop
  have hm0 : m0 ≤ t0 := by
    by_contra hlt
    obtain ⟨i, hi, he⟩ := hT.pro t0 (by omega) _ hrun
    have hi63 : i < 2 ^ 63 := by have := End.f0_pc_lt hi; rw [guest_logSize] at this; omega
    obtain rfl : pc = i := Prover.Exec.gpow_inj hpc hi63 (congrArg Registers.pc he)
    obtain ⟨k0, t, hset', -⟩ := op_pro hC hi
    rw [hop] at hset'
    exact hset _ _ (Option.some.inj hset')
  have hk : t0 - m0 < N := by have := hT.len; omega
  obtain ⟨h1, -, htr, -⟩ := hT.state _ hk
  rw [show m0 + (t0 - m0) = t0 by omega, hrun] at h1
  obtain ⟨e, st, hst, -, -, -⟩ := htr.top
  have htr' : RefTrack alignA r (tr (t0 - m0)).1 (tr (t0 - m0)).2.1 ((tr (t0 - m0)).2.2.2.1, e :: st) := by
    rw [← hst]; exact htr
  have hlt := (hints_track hC htr').1
  rw [guest_logSize] at hlt
  exact ⟨hm0, hk, Prover.Exec.gpow_inj (by omega) hpc (congrArg Registers.pc (Option.some.inj h1)).symm⟩

theorem op_keccak_flags {a a' : Array ℕ} {b b' c c' : ℕ} {d d' : K} {f f' : KeccakFlags}
    (h : Op.keccak a b c d f = Op.keccak a' b' c' d' f') : f = f' := by
  cases h; rfl

/-- An executor's `KECCAK` taking a hinted value is no `SET`. -/
theorem keccak_ne_set {ins : Array ℕ} {tok out : ℕ} {imm : K} {fl : KeccakFlags} :
    ∀ o k, (Op.keccak ins tok out imm fl) ≠ .set o k := fun _ _ h ↦ by cases h

/-- A fetched `KECCAK` decodes to an executor's `KECCAK` with its flags. -/
theorem op_of_opOf_keccak {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {fl : KeccakFlags} {op : Op}
    (h : OpOf (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm fl).toLeanIsaInstruction op) :
    ∃ ins tok' out' imm', op = .keccak ins tok' out' imm' fl := by
  cases op with
  | keccak ins tok' out' imm' fl' =>
    obtain ⟨-, rfl, -⟩ := h
    exact ⟨ins, tok', out', imm', rfl⟩
  | _ => simp [OpOf, OffsetInstruction.toLeanIsaInstruction] at h

/-- A run's `KECCAK` steps from a `KECCAK` begin with it. -/
theorem keccakStepsInRun_head {prog : LeanIsaProgram} {κ : ℕ} {L : MemoryImage κ} {rg rg' : Registers K}
    {i : LeanIsaInstruction} {d : ℕ} (hf : prog.fetch rg.pc = some i) (hs : step prog L rg = some rg')
    (hi : i.opcode = .keccak) : keccakStepsInRun prog L (d + 1) rg = rg :: keccakStepsInRun prog L d rg' := by
  simp only [keccakStepsInRun, hf, hs, hi, ite_true, List.singleton_append]

/-- The `KECCAK` steps before a step grow with it. -/
theorem kIdx_mono {r : Ref} {K K' : ℕ} (hKK : K ≤ K') (hK' : run guestProgram r.img K' Registers.initial ≠ none) :
    Mode.kIdx guestProgram r.img K ≤ Mode.kIdx guestProgram r.img K' := by
  obtain ⟨d, rfl⟩ : ∃ d, K' = K + d := ⟨K' - K, by omega⟩
  have hK : run guestProgram r.img K Registers.initial ≠ none := fun h ↦ by
    apply hK'; rw [run_add, h]; rfl
  obtain ⟨rg, hrg⟩ := Option.ne_none_iff_exists'.mp hK
  unfold Mode.kIdx
  rw [keccakStepsInRun_add hrg, List.length_append]
  omega

/-! ## The cursor at a hinted value -/

/-- **The entry a `KECCAK` taking a hinted value takes is its occurrence's hint's**: where the entries `ents` of the
occurrences taking a hinted value are those their hints pop (`KfAt`), the reference run's step at such a `KECCAK`,
whose pc's last hint pops stream `S`, takes the entry of `S` at the cursor its pcs through the step leave, less
one. -/
theorem hcur_ref {r : Ref} (hr : r.OkPre) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram))
    {ents : List (Option (List E))}
    (hent : ∀ j e, ents[j]? = some (some e) → ∃ S i, KfAt r.T r.img.read j S i ∧ e = streamEntry C S i) :
    ∀ k < r.n, ∀ pc fp ins tok out imm flags S,
      run guestProgram r.img k Registers.initial = some ⟨g ^ pc, g ^ fp⟩ →
      C.ops[pc]? = some (.keccak ins tok out imm flags) → flags.free = true →
      ((C.hints[pc]?).getD []).getLast? = some (.keccakFree S) → ∀ e,
      ents[Mode.kIdx guestProgram r.img k]? = some (some e) →
      e = streamEntry C S ((freeRun C FreeM.init (refPcs guestProgram r.img (k + 1))).1 S - 1) := by
  intro t0 hK pc fp ins tok out imm flags S hrunK hop hfr hlast e he
  obtain ⟨m0, N, tr, hT⟩ := refTraceF hr hC hrun
  have hkec := marks_kecF (rd := r.img.read) (0, r.T.block B2C.fs coreProgram.loop) r.T
  obtain ⟨ks, hks⟩ : ∃ ks, (r.T.marks coreProgram r.img.read).filterMap Mark.kecF = ks := ⟨_, rfl⟩
  rw [hks] at hkec
  have hOcc := (r.trace hr hrun).2
  -- the entry pinned at a step of the trace at a `KECCAK` taking a hinted value
  let x : ℕ → ℕ := fun k ↦ (tr k).2.2.2.1.length + ((pcHints C (tr k).1).filter popsAny).length - 1
  let φ : ℕ → ℕ := fun k ↦ kecBeforePop (r.T.marks coreProgram r.img.read) (x k)
  have hpin : ∀ k < N, ∀ {ins tok out imm fl}, C.ops[(tr k).1]? = some (.keccak ins tok out imm fl) → fl.free = true →
      ∃ S0 M1 M2, (pcHints C (tr k).1).getLast? = some (.keccakFree S0) ∧
        (r.T.marks coreProgram r.img.read) = M1 ++ .pop (S0, []) true :: .kec true :: M2 ∧
        (M1.filterMap Mark.popF).length = x k ∧
        φ k = (M1.filterMap Mark.kecF).length ∧
        ∀ S', (((M1.filterMap Mark.popF).map Prod.fst).filter (·.1 == S')).length + (if S0 == S' then 1 else 0) =
          ((tr k).2.2.2.1.filter (·.1 == S')).length + ((pcHints C (tr k).1).filter (popsOn S')).length := by
    intro k hk ins tok out imm fl hop hf
    obtain ⟨S0, M1, M2, hl, hM, hlen, hcnt⟩ := pinned_at hC hT hk hop hf
    have hx : (M1.filterMap Mark.popF).length = x k := by simp only [x]; omega
    refine ⟨S0, M1, M2, hl, hM, hx, ?_, hcnt⟩
    show kecBeforePop (r.T.marks coreProgram r.img.read) (x k) = _
    rw [← hx, hM]
    exact kecBeforePop_eq M1
  -- the entries done grow along the trace
  have hgrow : ∀ a b, a ≤ b → b < N → (tr a).2.2.2.1.length ≤ (tr b).2.2.2.1.length := by
    intro a b hab hb
    induction b with
    | zero => obtain rfl : a = 0 := by omega
              exact le_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have := (hT.step b hb).2.2
        have := ih (by omega) (by omega)
        omega
  -- a free step's pinned entries come in the run's order
  have hmono : ∀ k k', k < k' → k' < N → ∀ {ins tok out imm fl ins' tok' out' imm' fl'},
      C.ops[(tr k).1]? = some (.keccak ins tok out imm fl) → fl.free = true →
      C.ops[(tr k').1]? = some (.keccak ins' tok' out' imm' fl') → fl'.free = true → φ k < φ k' := by
    intro k k' hkk hk' ins tok out imm fl ins' tok' out' imm' fl' hop hf hop' hf'
    obtain ⟨S0, M1, M2, hl, hM, hx, hφ, -⟩ := hpin k (by omega) hop hf
    obtain ⟨S1, M1', M2', hl', hM', hx', hφ', -⟩ := hpin k' hk' hop' hf'
    have hpos : ∀ {k S0}, (pcHints C (tr k).1).getLast? = some (.keccakFree S0) →
        0 < ((pcHints C (tr k).1).filter popsAny).length := fun {k S0} h ↦ by
      obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.mp h
      rw [hL, List.filter_append]; simp [popsAny]
    have h1 := (hT.step k (by omega)).2.2
    rw [(hT.state k (by omega)).2.1] at h1
    have h2 := hgrow (k + 1) k' (by omega) hk'
    have h3 := hpos hl
    have h4 := hpos hl'
    have hxx : x k < x k' := by simp only [x] at hx hx' ⊢; omega
    rw [hφ, hφ']
    exact kec_lt_of_len_lt hM hM' (len_lt_of_pop_lt hM hM' (by rw [hx, hx']; exact hxx))
  -- the `KECCAK` steps and the occurrences taking hinted values
  have hlenK : ks.length = (keccakStepsInRun guestProgram r.img r.n Registers.initial).length := by
    rw [hkec, List.length_map, List.Forall₂.length_eq hOcc]
  have hstepj : ∀ j, ks[j]? = some true → ∃ K' < r.n, Mode.kIdx guestProgram r.img K' = j ∧
      ∃ ins tok out imm fl, C.ops[(tr (K' - m0)).1]? = some (.keccak ins tok out imm fl) ∧ fl.free = true ∧
        m0 ≤ K' ∧ K' - m0 < N := by
    intro j hj
    have hjl : j < (keccakStepsInRun guestProgram r.img r.n Registers.initial).length := by
      rw [← hlenK]; exact (List.getElem?_eq_some_iff.mp hj).1
    obtain ⟨K', hK', hrun', hidx, i, hfi, hopc⟩ := keccakStepsInRun_get r.n Registers.initial hrun j hjl
    obtain ⟨o, ho, hAt⟩ := forall₂_getElem? hOcc (List.getElem?_eq_getElem hjl)
    have hfree : o.flags.free = true := by
      rw [hkec, List.getElem?_map, ho] at hj
      simpa using hj
    -- past the prologue
    have hm0 : m0 ≤ K' := by
      by_contra hlt
      obtain ⟨i0, hi0, he0⟩ := hT.pro K' (by omega) _ hrun'
      rw [he0] at hfi
      obtain ⟨o', k0, k1, hset, -⟩ := End.f0_instr hi0
      change guestProgram.fetch (addressOfIndex i0) = some i at hfi
      rw [End.f0_fetch hi0, hset] at hfi
      obtain rfl := Option.some.inj hfi
      simp [OffsetInstruction.toLeanIsaInstruction, LeanIsaInstruction.opcode] at hopc
    have hk' : K' - m0 < N := by have := hT.len; omega
    obtain ⟨hst, -, htr, -⟩ := hT.state _ hk'
    rw [show m0 + (K' - m0) = K' by omega, hrun'] at hst
    obtain ⟨e', st', hs, -, -, -⟩ := htr.top
    have htr' : RefTrack alignA r (tr (K' - m0)).1 (tr (K' - m0)).2.1 ((tr (K' - m0)).2.2.2.1, e' :: st') := by
      rw [← hs]; exact htr
    have hlt := (hints_track hC htr').1
    rw [guest_logSize] at hlt
    obtain ⟨⟨p, ins0, -, hfetch, hKO, hreg⟩, -⟩ := hAt
    obtain ⟨m0', m1', m2', m3', m4', m5', run', b8', tok', out', rfl, -⟩ := hKO
    have hpcq : addressOfIndex ((fnOf o.j).entryPc + p) = addressOfIndex (tr (K' - m0)).1 := by
      have h1 := congrArg Registers.pc hreg
      have h2 := congrArg Registers.pc (Option.some.inj hst)
      exact h1.symm.trans h2
    rw [hpcq] at hfetch
    obtain ⟨op, hop', hO⟩ := opOf_fetch hC (by omega) hfetch
    obtain ⟨ins1, tok1, out1, imm1, rfl⟩ := op_of_opOf_keccak hO
    exact ⟨K', hK', hidx, ins1, tok1, out1, imm1, o.flags, hop', hfree, hm0, hk'⟩
  -- the strictly increasing map of the occurrences taking hinted values to themselves
  have hB : ∀ j, ks[j]? = some true → j < ks.length :=
    fun j h ↦ (List.getElem?_eq_some_iff.mp h).1
  classical
  let Kof : ℕ → ℕ := fun j ↦
    if h : ks[j]? = some true then Classical.choose (hstepj j h) else 0
  have hKof : ∀ j (h : ks[j]? = some true), Kof j = Classical.choose (hstepj j h) :=
    fun j h ↦ by simp [Kof, h]
  let gm : ℕ → ℕ := fun j ↦ φ (Kof j - m0)
  have hg : ∀ j, ks[j]? = some true → ks[gm j]? = some true := by
    intro j hj
    obtain ⟨-, -, ins1, tok1, out1, imm1, fl1, hop1, hf1, -, hk1⟩ := Classical.choose_spec (hstepj j hj)
    obtain ⟨S0, M1, M2, -, hM, -, hφ, -⟩ := hpin _ hk1 hop1 hf1
    show ks[φ (Kof j - m0)]? = some true
    rw [hKof j hj, hφ, ← hks, hM, List.filterMap_append, List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  have hgm : ∀ i j, ks[i]? = some true → ks[j]? = some true → i < j →
      gm i < gm j := by
    intro i j hi hj hij
    obtain ⟨hKi, hidxi, insi, toki, outi, immi, fli, hopi, hfi, hm0i, hki⟩ := Classical.choose_spec (hstepj i hi)
    obtain ⟨hKj, hidxj, insj, tokj, outj, immj, flj, hopj, hfj, hm0j, hkj⟩ := Classical.choose_spec (hstepj j hj)
    show φ (Kof i - m0) < φ (Kof j - m0)
    rw [hKof i hi, hKof j hj]
    refine hmono _ _ ?_ hkj hopi hfi hopj hfj
    by_contra hle
    have hrj : run guestProgram r.img (Classical.choose (hstepj i hi)) Registers.initial ≠ none := by
      obtain ⟨rg, hrg, -⟩ := run_intermediate hrun hKi
      rw [hrg]; simp
    have := kIdx_mono (r := r) (show Classical.choose (hstepj j hj) ≤ Classical.choose (hstepj i hi) by omega) hrj
    omega
  -- the step `t0` is the occurrence `kIdx t0` taking a hinted value
  have hpcl := pc_lt hC hop
  obtain ⟨hm0, hk, htrk⟩ := step_of_keccak hC hT hK hrunK hop keccak_ne_set
  obtain ⟨iK, hfK, hoK⟩ := fetch_keccak hC hop
  have hFK : ks[Mode.kIdx guestProgram r.img t0]? = some true := by
    have hsplit := keccakStepsInRun_add (prog := guestProgram) (L := r.img) (m := t0) (n := r.n - t0) hrunK
    rw [show t0 + (r.n - t0) = r.n by omega] at hsplit
    have hne : (⟨g ^ pc, g ^ fp⟩ : Registers K) ≠ Registers.final guestProgram := fun h ↦ by
      obtain ⟨rg, hrg, hne⟩ := run_intermediate hrun hK
      rw [hrunK] at hrg; exact hne (Option.some.inj hrg ▸ h)
    obtain ⟨rg', hs⟩ := step_some_of_run hrunK hrun hne
    have hfirst : (keccakStepsInRun guestProgram r.img (r.n - t0) ⟨g ^ pc, g ^ fp⟩)[0]? = some ⟨g ^ pc, g ^ fp⟩ := by
      obtain ⟨d, hd⟩ : ∃ d, r.n - t0 = d + 1 := ⟨r.n - t0 - 1, by omega⟩
      rw [hd, keccakStepsInRun_head (prog := guestProgram) (L := r.img) (rg := ⟨g ^ pc, g ^ fp⟩) (d := d) hfK hs
        hoK, List.getElem?_cons_zero]
    have hget : (keccakStepsInRun guestProgram r.img r.n Registers.initial)[Mode.kIdx guestProgram r.img t0]? =
        some ⟨g ^ pc, g ^ fp⟩ := by
      unfold Mode.kIdx
      rw [hsplit, List.getElem?_append_right le_rfl, Nat.sub_self]
      exact hfirst
    obtain ⟨o, ho, hAt⟩ := forall₂_getElem? hOcc hget
    obtain ⟨⟨p, ins0, -, hfetch, hKO, hreg⟩, -⟩ := hAt
    obtain ⟨m0', m1', m2', m3', m4', m5', run', b8', tok', out', rfl, -⟩ := hKO
    have hpcq : addressOfIndex ((fnOf o.j).entryPc + p) = addressOfIndex pc :=
      (congrArg Registers.pc hreg).symm
    rw [hpcq] at hfetch
    obtain ⟨op, hop', hO⟩ := opOf_fetch hC hpcl hfetch
    rw [hop] at hop'
    obtain rfl := Option.some.inj hop'
    obtain ⟨_, _, _, _, he'⟩ := op_of_opOf_keccak hO
    rw [hkec, List.getElem?_map, ho, Option.map_some, ← op_keccak_flags he', hfr]
  have hfix := fix_of_strictMono hB hg hgm _ hFK
  have hKofK : Kof (Mode.kIdx guestProgram r.img t0) = t0 := by
    rw [hKof _ hFK]
    obtain ⟨hK2, hidx2, ins2, tok2, out2, imm2, fl2, hop2, hf2, hm02, hk2⟩ := Classical.choose_spec (hstepj _ hFK)
    generalize Classical.choose (hstepj _ hFK) = K2 at hK2 hidx2 hop2 hm02 hk2 ⊢
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · -- `K2` before `t0`
      obtain ⟨rg2, hrg2, -⟩ := run_intermediate hrun hK2
      have htr2 := (hT.state _ hk2).1
      rw [show m0 + (K2 - m0) = K2 by omega, hrg2] at htr2
      obtain rfl := Option.some.inj htr2
      obtain ⟨i2, hf2', ho2⟩ := fetch_keccak hC hop2
      have := kIdx_lt hlt hrg2 ⟨i2, hf2', ho2⟩ hrunK
      omega
    · obtain ⟨rg', hrg', -⟩ := run_intermediate hrun hK2
      have := kIdx_lt hlt hrunK ⟨iK, hfK, hoK⟩ hrg'
      omega
  rw [show gm (Mode.kIdx guestProgram r.img t0) = φ (t0 - m0) by simp only [gm, hKofK]] at hfix
  -- the entry pinned at `t0`
  rw [← htrk] at hop
  obtain ⟨S0, M1, M2, hl, hM, hx, hφ, hcnt⟩ := hpin _ hk hop hfr
  rw [htrk] at hl
  have hS0 : S0 = S := by
    have h1 : (pcHints C pc).getLast? = some (.keccakFree S) := hlast
    rw [h1] at hl
    cases hl
    rfl
  subst hS0
  obtain ⟨S', i, ⟨M1', M2', fl', hM', hj', hi'⟩, rfl⟩ := hent _ e he
  obtain ⟨rfl, hpq, -⟩ := kfAt_unique hM hM' (by rw [hj', ← hφ, hfix])
  obtain rfl : S0 = S' := congrArg Prod.fst hpq
  -- the cursor through the step
  have hc := cursor_trace hC hT (t0 - m0) hk S0
  rw [show m0 + (t0 - m0) = t0 by omega] at hc
  have hcnt' := hcnt S0
  simp only [beq_self_eq_true, ite_true] at hcnt'
  have hcur : (freeRun C FreeM.init (refPcs guestProgram r.img (t0 + 1))).1 S0 =
      (((M1.filterMap Mark.popF).map Prod.fst).filter (·.1 == S0)).length + 1 := by
    rw [refPcs_succ, hrunK, Option.map_some, Option.getD_some, pcIdx_gpow hpcl, freeRun_snoc, freeStep_cursor, hc,
      ← htrk, ← hcnt']
  rw [hcur, Nat.add_sub_cancel, hi']

/-- **A free occurrence takes its entry's value**, the occurrences' entries those their hints pop (`KfAt`):
`vTrace_of_cursor` with `hcur_ref`. -/
theorem vTrace_of_kfAt {r : Ref} (hr : r.OkPre) {C : Ctx} (hC : Ctx.of guestProgram r.adv = .ok C)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram))
    {ents : List (Option (List E))}
    (hent : ∀ j e, ents[j]? = some (some e) → ∃ S i, KfAt r.T r.img.read j S i ∧ e = streamEntry C S i)
    {j : ℕ} {e : List E} {o : B2C.KOcc} (he : ents[j]? = some (some e))
    (ho : (B2C.treeOccs (0, r.T.block B2C.fs coreProgram.loop) r.T)[j]? = some o) (hf : o.flags.free = true)
    {v : Vector UInt8 18} (hv : entryValue (.keccak o.msgs o.tok o.outs o.imm o.flags) e = some v) :
    v = vTrace C (refPcs guestProgram r.img r.n) j :=
  vTrace_of_cursor hr hC hrun (hcur_ref hr hC hrun hent) he ho hf hv

end

end LeanVM.Guest.EndExec

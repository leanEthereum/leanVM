/-
  LeanVM.Guest.CoreMode.Fam.RefHintHeap

  The hints' heap runs on the re-tokened reference: words of the tree's heap hints, which hold no token, so the
  reference and its shadow agree there (`hintHeap_ref`).
-/

module

public import LeanVM.Guest.CoreMode.Fam.RefRetokExists
public import LeanVM.Prover.ExecuteCompleteHint
public import LeanVM.Guest.EndExecXTrace
public import LeanVM.Guest.Bridge.PairDefs
public import LeanVM.Guest.Bridge.Defs
public import LeanVM.Guest.Memory.Retok
public import LeanVM.Guest.Memory.HintsIn
public import LeanVM.Guest.Memory.HintsCheck
import LeanVM.Guest.EndExecJumpCells
import LeanVM.Guest.EndExecChain
import LeanVM.Guest.EndExecCAlign
import LeanVM.Guest.EndExecC
import LeanVM.Guest.EndExecCUsed
import LeanVM.Guest.EndExecPro
import LeanVM.Guest.EndExecDefs
import LeanVM.Guest.Bridge.JumpCellsDeployed
import LeanVM.Guest.Bridge.ProgAl
import LeanVM.Guest.Bridge.WitChk.All
import LeanVM.Guest.Bridge.WitSound
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.Bridge.PairEvery
import LeanVM.Guest.Bridge.FrameMap
import LeanVM.Guest.Bridge.TrackHonest
import LeanVM.Guest.B2C.B2
import LeanVM.Guest.B2C.Table
import LeanVM.Guest.B2C.Cells
import LeanVM.Guest.Mode.HintsCtx
import LeanVM.Guest.Mode.SoundOp
import LeanVM.Guest.Memory.RetokEvery
import LeanVM.Guest.Memory.GuestExtra
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Bytecode
import LeanVM.Guest.JumpTable
import LeanVM.Prover.ExecuteCompleteLog
import LeanVM.Semantics.Lemmas

/-!
# The hints' heap runs on the re-tokened reference

A hint with a heap run (`HeapRun`: a witness's heap destination, a decomposition's or windows' heap buffer) writes the
`len` cells from `lo` past the pointer its frame cell `ptr` holds. On a reference run (`Ref.OkPre`, halting), at a step
past the prologue (no hint runs in it, `hints_pro`), the tree track along the run (`traceRef_pre`) has its top frame
there: an honest instance, at an offset of its function whose hints compile hint atoms on its path (`Bridge.pair_flow`).
A heap run compiles a heap destination whose pointer's cell is the run's (`compiles_heapRun`), a certificate cell of
the frame or a hint-only cell, holding the pointer (`ptr_cell`). So each cell of the run is a heap hint word of the
tree (`hintWord_of_run`).

`TokHeapOk` keeps every heap hint word off the token cells (`hintWords_retok_none`); a re-tokened reference holds its
source memory's word there (`twoRef_hint`), and the reference and its shadow, re-tokened from one tree by two token
word maps, agree at each heap hint word of the reference (`shadow_hint`). Hence `hintHeap_ref`.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Bridge (alignA alignA_of regs)
open LeanVM.Guest.End (mainEntry)
open LeanVM.Prover.Exec

@[expose] public section

/-- **A hint's heap run**: the frame offset of its pointer, the run's offset from it and its length. -/
def HeapRun : Prover.Exec.Hint → Option (ℕ × ℕ × ℕ)
  | .witnessHeap _ ptr lo len => some (ptr, lo, len)
  | .bitDecompose _ (.heap ptr) nbits | .bitDecomposeExp _ (.heap ptr) nbits => some (ptr, 0, nbits)
  | .windowsExp _ (.heap ptr) pos _ _ count => some (ptr, pos, count)
  | .digitDecomposeExp _ (.heap ptr) _ ndigits _ _ _ => some (ptr, 0, ndigits)
  | _ => none

end

public section

/-! ## A heap run's atom -/

/-- A hint with a heap run is a flow hint. -/
theorem isaFlow_of_heapRun {hh : Prover.Exec.Hint} {q : ℕ × ℕ × ℕ} (h : HeapRun hh = some q) :
    Bridge.isaFlowHint hh = true := by
  cases hh <;> simp_all [HeapRun, Bridge.isaFlowHint]

/-- **A compiled heap run is its hint atom's heap destination**, its pointer at the cell of the atom's pointer. -/
theorem compiles_heapRun {loc : ℕ → ℕ} {hc : Core.Hint} {hh : Prover.Exec.Hint}
    (h : Bridge.compiles loc hc hh = true) {ptr lo len : ℕ} (hr : HeapRun hh = some (ptr, lo, len)) :
    ∃ p, (hintDest? hc).bind destHeap? = some (p, lo, len) ∧ ptr = loc p.idx := by
  cases hh with
  | witnessHeap S ptr' lo' len' =>
    simp only [HeapRun, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    cases hc with
    | witness s d =>
      cases d with
      | heap p off l => simp_all [Bridge.compiles, hintDest?, destHeap?]
      | stack => simp [Bridge.compiles] at h
    | _ => simp [Bridge.compiles] at h
  | bitDecompose x bd n =>
    cases bd with
    | stack => simp [HeapRun] at hr
    | heap ptr' =>
      simp only [HeapRun, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      cases hc with
      | bits v start nbits d =>
        cases d with
        | heap p off l => simp_all [Bridge.compiles, Bridge.destOk, hintDest?, destHeap?]
        | stack => simp [Bridge.compiles, Bridge.destOk] at h
      | _ => simp [Bridge.compiles] at h
  | bitDecomposeExp x bd n =>
    cases bd with
    | stack => simp [HeapRun] at hr
    | heap ptr' =>
      simp only [HeapRun, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      cases hc with
      | bitsExp v nbits d =>
        cases d with
        | heap p off l => simp_all [Bridge.compiles, Bridge.destOk, hintDest?, destHeap?]
        | stack => simp [Bridge.compiles, Bridge.destOk] at h
      | _ => simp [Bridge.compiles] at h
  | windowsExp x bd pos start width count =>
    cases bd with
    | stack => simp [HeapRun] at hr
    | heap ptr' =>
      simp only [HeapRun, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      cases hc with
      | windowsExp v st w c d =>
        cases d with
        | heap p off l => simp_all [Bridge.compiles, Bridge.destOk, hintDest?, destHeap?]
        | stack => simp [Bridge.compiles, Bridge.destOk] at h
      | _ => simp [Bridge.compiles] at h
  | digitDecomposeExp x bd nbits ndigits digitBits start sc =>
    cases bd with
    | stack => simp [HeapRun] at hr
    | heap ptr' =>
      simp only [HeapRun, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      cases hc with
      | digitsExp v nb nd db st sc' d =>
        cases d with
        | heap p off l => simp_all [Bridge.compiles, Bridge.destOk, hintDest?, destHeap?]
        | stack => simp [Bridge.compiles, Bridge.destOk] at h
      | _ => simp [Bridge.compiles] at h
  | _ => simp [HeapRun] at hr

/-- A heap destination of a hint atom is its buffer. -/
theorem hintBuf_of_dest {hc : Core.Hint} {q : V × ℕ × ℕ} (h : (hintDest? hc).bind destHeap? = some q) :
    Bridge.hintBuf hc = some q := by
  cases hc <;> simp_all [Bridge.hintBuf, hintDest?]

/-- A hint atom with a heap destination but a witness passes the data check. -/
theorem compHint_of_dest {hc : Core.Hint} {q : V × ℕ × ℕ} (h : (hintDest? hc).bind destHeap? = some q)
    (hw : ∀ S d, hc ≠ .witness S d) : Bridge.compHint hc = true := by
  cases hc <;> simp_all [Bridge.compHint, hintDest?]

/-! ## The track along the reference run -/

/-- **The trace along a reference run**, from `main`'s entry (`traceRef` on `Ref.OkPre`). -/
theorem traceRef_pre {r : Ref} (hr : r.OkPre) {N : ℕ}
    (hN : run guestProgram r.img N (regs mainEntry 0) = some (Registers.final guestProgram)) :
    ∃ tr : ℕ → ℕ × ℕ × (List Pop × List Bridge.Ent), ∀ k < N,
      run guestProgram r.img k (regs mainEntry 0) = some (regs (tr k).1 (tr k).2.1) ∧
        RefTrack alignA r (tr k).1 (tr k).2.1 (tr k).2.2 := by
  obtain ⟨rd, hH, hX⟩ := hr.honest
  obtain ⟨I, hI, hIt, hfp, -⟩ := root_inst (P := coreProgram) (fs := B2C.fs) (H := B2C.H) (hdr := r.hdr)
    (T := r.T)
  have hv := hH.valid
  rw [← hIt] at hv
  obtain ⟨fn, hf⟩ : ∃ fn, coreProgram.find? I.t.name = some fn := by
    rcases hIt' : I.t with ⟨f, σ, bufs, kids⟩ | ⟨f, σ⟩
    · rw [hIt'] at hv
      obtain ⟨fn, hf, -⟩ := hv
      exact ⟨fn, hf⟩
    · rw [hIt'] at hv; exact hv.elim
  have htr := Bridge.trackOk_init (rd := r.rd0) hI hf hv
  rw [hIt] at htr
  have hname : I.t.name = fn_idx% «main» := by rw [hIt]; exact hr.name
  have hal0 : Bridge.alOf alignA fn_idx% «main» 0 = some fn.body := by
    rw [hname] at hf
    rw [(Bridge.progAl.spec hf).zero, Bridge.progAl.body _ _ hf]
  have h0 := Bridge.refOk_init (M := Bridge.memOf r.img) (ent := Bridge.entOf alignA) (al := Bridge.alOf alignA) htr
    hfp (by rw [hname]; exact hal0)
  rw [hname, Bridge.alignA_main] at h0
  have hJ : ∀ pc fp done e st, RefTrack alignA r pc fp (done, e :: st) → Bridge.JumpCells r.img alignA e pc :=
    fun _ _ _ _ _ h ↦ Bridge.jumpCells_deployed hr.name hH hX.covers (chainArm_of_one chainOneB_true) h
  obtain ⟨tr, -, htr', -⟩ := Bridge.refTrace (Bridge.stepRule_of Bridge.progAl Bridge.honest_closed hJ) hN h0
  exact ⟨tr, htr'⟩

/-! ## The pointer's cell -/

/-- **A heap destination's pointer at its cell**: at a frame of the tree track, a hint atom of its path with a heap
destination has its pointer's word at its cell of the alignment's cell map, in the reference. -/
theorem ptr_cell {r : Ref} (hr : r.OkPre) (hκ : r.κ ≤ 28) {pc fp : ℕ} {S : List Pop × List Bridge.Ent}
    (hT : RefTrack alignA r pc fp S) {e : Bridge.Ent} (he : e ∈ S.2) {hc : Core.Hint}
    (hev : Ev.atom (.hint hc) ∈ e.pre ++ e.es) {p : V} {off len : ℕ}
    (hd : (hintDest? hc).bind destHeap? = some (p, off, len)) :
    refMem r.img (e.I.fp + (alignA e.I.t.name).X.locAt p.idx) = e.σ p := by
  obtain ⟨rd, hHon, hHX⟩ := hr.honest
  have hE := hT.track.ents e he
  obtain ⟨hI, j, bufs, kids, vs, hj, hIt, hfn, hw, hFH⟩ := (hT.frames hr.name hHon hHX.covers) e he
  have hevs : e.I.t.events coreProgram = e.pre ++ e.es := by rw [hIt]; exact events_node hE.find hw
  obtain ⟨i, rfl, -, -, -, -, hfs, -, h1, h2⟩ := B2C.fn_of_idx hj
  have hX : (alignA e.I.t.name).X = Bridge.ctxOf (i + 1) := by rw [alignA_of hj]; rfl
  have hlocAt := (pairOk_alignA e.I.t.name e.fn (i + 1) hE.find hj).2
  have hwithin : e.I.fp + B2C.fs e.I.t.name ≤ r.T.total B2C.fs :=
    honest_within_node hI hIt (by have := hHon.cells.two_le e.I hI; omega)
  have h28 : r.T.total B2C.fs ≤ 2 ^ 28 :=
    le_trans (le_two_pow_logMem _) (Nat.pow_le_pow_right (by norm_num) hκ)
  rw [hfs] at hwithin
  have hpu : p ∈ hintUses hc := hintBuf_uses (hintBuf_of_dest hd)
  -- the pointer's cell: a certificate cell of the frame, or a hint-only cell
  have hcell : ((alignA e.I.t.name).X.extra.lookup p.idx = none ∧ p.idx < 2 ^ 30 ∧
      2 ≤ (certOf (i + 1)).locs.getD p.idx 0 ∧ (certOf (i + 1)).locs.getD p.idx 0 < B2C.fsN (i + 1)) ∨
      ((alignA e.I.t.name).X.extra.lookup p.idx).isSome := by
    by_cases hwit : ∃ S d, hc = .witness S d
    · obtain ⟨S, d, rfl⟩ := hwit
      have hW : Bridge.WitJ (i + 1) := Bridge.WitChk.witJ_all _ h1 h2
      rw [Bridge.WitJ, hfn] at hW
      rcases Bridge.witChk_sound hW hw hev p hpu with ⟨hx, hidx, hl2, hlt⟩ | ⟨_, _, _, -, rfl, hx⟩
      · rw [← hX] at hx hl2 hlt
        rw [hlocAt _ hx hidx] at hl2 hlt
        exact Or.inl ⟨hx, hidx, hl2, hlt⟩
      · rw [← hX] at hx
        exact Or.inr hx
    · push Not at hwit
      obtain ⟨hchk, -⟩ := pairOk_alignA e.I.t.name e.fn (i + 1) hE.find hj
      obtain ⟨-, -, -, hc, -⟩ := (Bridge.pairChk_sound hchk hw hev (compHint_of_dest hd hwit)).2 p off len
        (hintBuf_of_dest hd)
      exact hc
  rcases hcell with ⟨hx, hidx, hl2, hlt⟩ | hx
  · have hnamed : p ∈ B2C.namedOf (coreOf (i + 1)).params (e.pre ++ e.es) vs :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hev, hpu⟩))
    have hrd := hFH.val p hnamed hl2 hlt
    rw [hlocAt _ hx hidx]
    exact (refRd_img hκ r.img _ _ (by unfold B2C.cellJ; omega) hrd).2
  · obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hx
    have hlc : (alignA e.I.t.name).X.locAt p.idx = c := by
      unfold Bridge.AlignCtx.locAt; rw [hc]; rfl
    have hc' : (Bridge.extraOf (i + 1)).lookup p.idx = some c := by rw [hX] at hc; exact hc
    obtain ⟨hlt, hrd⟩ := hr.extra e.I hI _ _ bufs kids hIt p
      (by rw [hevs]; exact List.mem_flatMap.mpr ⟨_, hev, hpu⟩) c
      (by simp only [refExtra, hj, Option.getD_some]; exact hc')
    rw [hlc]
    exact (refRd_img hκ r.img _ _ (by omega) hrd).2

/-! ## The run's heap runs are hint words -/

/-- **A heap run's cells are heap hint words of the tree**: at a step of a halting reference run, at a state agreeing
with the reference, each cell a heap run of a hint at its pc writes is a word a heap hint of the tree writes. -/
theorem hintWord_of_run {r : Ref} (hr : r.OkPre) (hκ : r.κ ≤ 28)
    (hrun : run guestProgram r.img r.n Registers.initial = some (Registers.final guestProgram)) {C : Ctx}
    (hC : Ctx.of guestProgram r.adv = .ok C) {s : St} (hag : ∀ c v, s.mem.get c = some v → refMem r.img c = v)
    (hon : ∃ k < r.n, run guestProgram r.img k Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩)
    {hh : Prover.Exec.Hint} (hmem : hh ∈ (C.hints[s.pc]?).getD []) {ptr lo len : ℕ}
    (hrn : HeapRun hh = some (ptr, lo, len)) {b : ℕ} (hb : PtrAt s (s.fp + ptr) b) {k : ℕ} (hk : k < len) :
    g ^ (b + lo + k) ∈ hintWords coreProgram B2C.fs B2C.H r.hdr r.T := by
  obtain ⟨n, hn, hrn'⟩ := hon
  obtain ⟨rd, hHon, hHX⟩ := hr.honest
  have hpc : s.pc < 2 ^ guestProgram.logSize := by
    rw [← ctx_hints_size hC]
    by_contra hc
    rw [Array.getElem?_eq_none (by omega)] at hmem
    cases hmem
  have hpro : proLen ≤ s.pc := by
    by_contra hlt
    rw [hints_pro hC rfl (show s.pc < proLen by omega)] at hmem
    cases hmem
  rw [guest_logSize] at hpc
  -- the prologue
  obtain ⟨m, hm, -, hP, -⟩ := B2C.runT_jumpTables (B2C.jumpTables_cover hHon.toHonest hHX.covers hr.name)
  have e0 : (⟨addressOfIndex 0, 1⟩ : Registers K) = Registers.initial := by rw [addressOfIndex, pow_zero]; rfl
  have er : (⟨addressOfIndex mainEntry, 1⟩ : Registers K) = regs mainEntry 0 := by
    simp [regs, addressOfIndex]
  rw [e0, er] at hm
  rw [e0] at hP
  have hmn : m ≤ n := by
    by_contra hlt
    obtain ⟨i, hi, he⟩ := hP n (by omega) _ hrn'
    have hi19 := guest_pc_lt End.f0_mem hi
    rw [End.f0_entry, Nat.zero_add, guest_logSize] at hi19
    have hpcE := congrArg Registers.pc he
    have : s.pc = i := gpow_inj (by omega) (by omega) hpcE
    have : i < proLen := hi
    omega
  have hsplit : ∀ d, run guestProgram r.img (m + d) Registers.initial =
      run guestProgram r.img d (regs mainEntry 0) := fun d ↦ by
    rw [run_add, hm]; rfl
  have hN : run guestProgram r.img (r.n - m) (regs mainEntry 0) = some (Registers.final guestProgram) := by
    rw [← hsplit, show m + (r.n - m) = r.n by omega]; exact hrun
  have hd : run guestProgram r.img (n - m) (regs mainEntry 0) = some ⟨g ^ s.pc, g ^ s.fp⟩ := by
    rw [← hsplit, show m + (n - m) = n by omega]; exact hrn'
  -- the track at the step
  obtain ⟨tr, htr⟩ := traceRef_pre hr hN
  obtain ⟨h1, hT⟩ := htr (n - m) (by omega)
  rw [hd, Option.some.injEq] at h1
  obtain ⟨e, st', hst, hE, hfp, hat⟩ := hT.top
  have he : e ∈ (tr (n - m)).2.2.2 := by rw [hst]; exact List.mem_cons_self
  have hlt := (entry_of_atPc Bridge.progAl alLayout_alignA hE hat).1
  rw [guest_logSize] at hlt
  have hpcE : s.pc = (tr (n - m)).1 := gpow_inj (by omega) (by omega) (congrArg Registers.pc h1)
  -- the pointer's cell holds a power, so the state's frame is the instance's
  obtain ⟨v, hv, rfl⟩ := get_of_ptrAt hb
  have hM := hag _ _ hv
  have hsmall : s.fp + ptr < 2 ^ r.κ := by
    by_contra hc
    unfold refMem at hM
    simp only [hc, ↓reduceDIte] at hM
    exact Mode.ofK_gpow_ne_zero b hM.symm
  have h2k : 2 ^ r.κ ≤ 2 ^ 28 := Nat.pow_le_pow_right (by norm_num) hκ
  have hIfp : e.I.fp + e.I.t.fsz B2C.fs ≤ r.T.total B2C.fs :=
    honest_within hE.mem (by have := hHon.cells.two_le e.I hE.mem; omega)
  have h28 : r.T.total B2C.fs ≤ 2 ^ 28 := le_trans (le_two_pow_logMem _) h2k
  have hfpE : s.fp = e.I.fp := by
    rw [hfp]
    exact gpow_inj (by omega) (by omega) (congrArg Registers.fp h1)
  -- the hint compiles a hint atom on the frame's path
  obtain ⟨off, hpce, hoff, hpair⟩ := Bridge.pair_flow Bridge.progAl hE hat
  have hmem' : hh ∈ (((alignA e.I.t.name).d.2.2.lookup (tr (n - m)).1).getD []) := by
    rw [Mode.ctx_hints (adv := r.adv) hC Mode.adviceHints_incr (by rw [guest_logSize]; exact hpc)] at hmem
    rw [hpce, ← hintsAl_alignA _ _ hE.find off hoff, ← hpce, ← hpcE]
    exact hmem
  obtain ⟨hc, hev, hcomp⟩ := hpair hh hmem' (isaFlow_of_heapRun hrn)
  obtain ⟨p, hdst, rfl⟩ := compiles_heapRun hcomp hrn
  have hσp : e.σ p = ofK (g ^ b) := by
    rw [← ptr_cell hr hκ hT he hev hdst, ← hfpE]
    exact hM
  -- a heap hint word of the instance
  refine List.mem_flatMap.mpr ⟨e.I, hE.mem, ?_⟩
  obtain ⟨f, bufs, kids, hIt⟩ := hE.node
  have hf : coreProgram.find? f = some e.fn := by have := hE.find; rwa [hIt] at this
  obtain ⟨vs, hwalk, -⟩ := hE.path
  simp only [Inst.hintAddrs, hIt, events_node hf hwalk, heapHintAddrs]
  refine List.mem_flatMap.mpr ⟨_, hev, ?_⟩
  simp only [Ev.hintAddrs, hdst, hσp, Parameters.limb_ofK]
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, by simp [addressOfIndex, ← pow_add, Nat.add_assoc]⟩

/-! ## No token at the heap hint words -/

/-- A hint atom's heap words are read by it but as a token load. -/
theorem hintAddrs_plain (tkf : V → Bool) (σ : Val) (e : Ev) :
    ∀ x ∈ Ev.hintAddrs σ e, x ∈ Ev.plainAddrs tkf σ e := by
  intro x hx
  cases e with
  | atom a =>
    cases a with
    | hint h =>
      cases h with
      | witness _ d | bits _ _ _ d | bitsExp _ _ d | digitsExp _ _ _ _ _ _ d | windowsExp _ _ _ _ d =>
        cases d <;> simp_all [Ev.hintAddrs, Ev.plainAddrs, Core.Hint.heapAddrs, Core.Dest.heapAddrs, hintDest?,
          destHeap?]
      | _ => simp [Ev.hintAddrs, hintDest?] at hx
    | _ => simp [Ev.hintAddrs] at hx
  | _ => simp [Ev.hintAddrs] at hx

/-- **A tree's nodes' heap hint words are among its reads but as token loads.** -/
theorem every_hint_plain {P : Core.Program} {tk : FnId → V → Bool} {R : K → Prop} :
    ∀ t : Memory.Tree, (∀ A ∈ t.plainAddrs P tk, R A) →
      t.Every (fun f σ => ∀ x ∈ heapHintAddrs σ ((Memory.Tree.node f σ [] []).events P), R x) := by
  refine Memory.Tree.rec_mem (fun f σ bufs kids ih h => ?_) (fun f σ _ => Memory.Tree.every_phantom)
  rw [Memory.Tree.every_node]
  refine ⟨fun x hx => h x ?_, ?_⟩
  · rw [Memory.Tree.plainAddrs]
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e, he, hintAddrs_plain _ _ e x hx⟩)
  · have hk : ∀ k ∈ kids, ∀ A ∈ k.plainAddrs P tk, R A := fun k hk A hA =>
      h A (by rw [Memory.Tree.plainAddrs]; exact List.mem_append_right _ (mem_plainAddrsKids hk hA))
    clear h
    induction kids with
    | nil => rw [Memory.Tree.EveryKids]; trivial
    | cons k ks ihk =>
      rw [Memory.Tree.EveryKids]
      exact ⟨ih k List.mem_cons_self (hk k List.mem_cons_self),
        ihk (fun k' h' => ih k' (List.mem_cons_of_mem _ h')) (fun k' h' => hk k' (List.mem_cons_of_mem _ h'))⟩

/-- **The heap hint words of a re-tokened tree hold no token**: `TokHeapOk` keeps the hints' words off the heap's
token cells, and re-tokening keeps the words. -/
theorem hintWords_retok_none {tk : FnId → V → Bool} {tr : FnId → ℕ → Bool} (hTT : TokTyped coreProgram tk tr)
    {t : Memory.Tree} (hok : t.TokHeapOk coreProgram tk) (W : ℕ → E) {hdr : E × E} {a : K}
    (ha : a ∈ hintWords coreProgram B2C.fs B2C.H hdr (t.retok coreProgram tk W)) :
    (t.retokOut coreProgram tk).H a = none := by
  have h1 : (t.retok coreProgram tk W).Every (fun f σ => ∀ x ∈ heapHintAddrs σ
      ((Memory.Tree.node f σ [] []).events coreProgram), (t.retokOut coreProgram tk).H x = none) := by
    refine every_retok (fun f σ ci hQ x hx => ?_) (every_hint_plain t hok.2)
    rw [events_tokVal hTT (bufs := []) (kids := [])] at hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.mp hx
    rw [hintAddrs_tokVal (events_typed (tr := tr) (bufs := []) (kids := []) hTT e he)] at hx
    exact hQ x (List.mem_flatMap.mpr ⟨e, he, hx⟩)
  obtain ⟨I, hI, haI⟩ := List.mem_flatMap.mp ha
  have hI' : I ∈ (t.retok coreProgram tk W).insts B2C.fs coreProgram.loop B2C.H
      (0, (t.retok coreProgram tk W).block B2C.fs coreProgram.loop) hdr := hI
  cases hIt : I.t with
  | node f σ bufs kids =>
    simp only [Inst.hintAddrs, hIt] at haI
    exact Bridge.every_insts _ _ hdr h1 I hI' f σ bufs kids hIt a haI
  | phantom f σ => simp [Inst.hintAddrs, hIt] at haI

section Two

variable {r0 : Ref} (hr0 : RefOut r0) (hok : r0.T.TokHeapOk coreProgram guestTk)
  (h01 : (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 0) = none ∧
    (r0.T.retokOut coreProgram guestTk).H (addressOfIndex 1) = none)
include hr0 hok h01

/-- **A re-tokened reference holds its source memory's word at each heap hint word of its source.** -/
theorem twoRef_hint (W : ℕ → E) {a : K}
    (ha : a ∈ hintWords coreProgram B2C.fs B2C.H r0.hdr (twoSrc guestTk r0 W)) :
    (twoRef guestTk r0 W).img.read a = r0.img.read a := by
  have hTT := coreProgram_tokTyped
  obtain ⟨hd, hhint⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 W)
  obtain ⟨-, hX, -, hrd, -⟩ := honestX_retempE_of hd (extraFresh_guest _ _) hhint
  obtain ⟨v, hv⟩ := hrd a ha
  have hread := hX.read_X (List.mem_append_left _
    (List.mem_map_of_mem (f := fun a => (a, ((twoMem guestTk r0 W).read a).getD 0)) ha))
  rw [hv, Option.getD_some] at hread
  have h64 : r0.κ < 64 := by
    show logMem (r0.T.total B2C.fs) < 64
    have := logMem_le_maxLogMem hr0.tsize; unfold maxLogMem at this; omega
  have hκ : logMem ((twoSrc guestTk r0 W).total B2C.fs) = r0.κ := by rw [twoSrc_total]
  have hm := (retokImg_read (W := W) (Hc := (r0.T.retokOut coreProgram guestTk).H) (hκ ▸ h64) hκ r0.img
    (twoSrc_hints hTT hr0 hok h01 W ha)).1
  -- the source's base tree keeps the pass's heap
  obtain ⟨hokT, hHT, -⟩ := retemp_retok (fs := B2C.fs)
    (ν := nuRead coreProgram (retokRd W (r0.T.retokOut coreProgram guestTk).H r0.rd0)) coreProgram_fresh hr0.valid
    (0, r0.T.block B2C.fs coreProgram.loop) hok
  have hnone := hintWords_retok_none hTT hokT W ha
  rw [hHT] at hnone
  rw [retokRd_none hnone] at hm
  exact hread.trans (hv.symm.trans hm)

/-- **The reference and its shadow agree at each heap hint word of the reference.** -/
theorem shadow_hint {a : K} (ha : a ∈ hintWords coreProgram B2C.fs B2C.H (refRetok r0).hdr (refRetok r0).T) :
    (shadowImg r0).read a = (refRetok r0).img.read a := by
  have hTT := coreProgram_tokTyped
  have hU := coreProgram_keccakUses
  obtain ⟨hd, hhint⟩ := refSrc_discharge (twoSrc_ok hTT hr0 hok h01 (retokW r0))
  have ha1 : a ∈ hintWords coreProgram B2C.fs B2C.H r0.hdr (twoSrc guestTk r0 (retokW r0)) :=
    (honestX_retempE_of hd (extraFresh_guest _ _) hhint).2.2.1 ha
  have ha2 := hintWords_twin hTT (twoSrc_twin hTT hU hr0 hok (retokW r0) fun j => retokW r0 j + 1) ha1
  exact (twoRef_hint hr0 hok h01 _ ha2).trans (twoRef_hint hr0 hok h01 _ ha1).symm

/-- **The hints' heap runs on the re-tokened reference**: at each state of its run agreeing with it, each cell a heap
run of a hint at its pc writes holds one word on the reference and on its shadow. -/
theorem hintHeap_ref : ∀ C, Ctx.of guestProgram r0.adv = .ok C →
    ∀ s : St, (∀ c v, s.mem.get c = some v → refMem (refRetok r0).img c = v) →
      (∃ k < (refRetok r0).n, run guestProgram (refRetok r0).img k Registers.initial = some ⟨g ^ s.pc, g ^ s.fp⟩) →
      ∀ hh ∈ (C.hints[s.pc]?).getD [], ∀ ptr lo len, HeapRun hh = some (ptr, lo, len) → ∀ b,
        PtrAt s (s.fp + ptr) b → ∀ k < len,
          (shadowImg r0).read (g ^ (b + lo + k)) = (refRetok r0).img.read (g ^ (b + lo + k)) := by
  intro C hC s hag hon hh hmem ptr lo len hrn b hb k hk
  have hout := twoRef_ok coreProgram_tokTyped hr0 hok h01 (retokW r0)
  have hκ : (refRetok r0).κ ≤ 28 := logMemorySize_le_28 (e := (refRetok r0).exec) hout.size
  exact shadow_hint hr0 hok h01 (hintWord_of_run hout.ok hκ hout.run hC hag hon hmem hrn hb hk)

end Two

end

end LeanVM.Guest.EndExec

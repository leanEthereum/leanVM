/-
  LeanVM.Guest.Compiled.Cpl.ExecW0

  The executor's hypotheses at the guest's world `W0`: every node's core run has a reference run,
  its temporaries re-chosen, honest at `W0`'s frame sizes and cells, whose families give its heap
  hint runs, its dynamic `HeapBuf` sizes and (with the heap certificates) its modedness, carried to
  every choice of the temporaries.
-/

module

public import LeanVM.Guest.Compiled.Cpl.RunW0
public import LeanVM.Guest.Compiled.Cpl.WholeChecked
public import LeanVM.Guest.Compiled.Cpl.Pipeline
public import LeanVM.Guest.ExecBackend
public import LeanVM.Guest.ExecExt
public import LeanVM.Guest.ExecExtCheck
public import LeanVM.Guest.ExecHeapCheck
public import LeanVM.Guest.EndExecADyn
public import LeanVM.Guest.CoreMode.Fam.Nodes
public import LeanVM.Guest.CoreMode.Fam.SlotPushes
public import LeanVM.Compiler.Complete.RetempSteps
public import LeanVM.Compiler.Complete.CoreHonest
public import LeanVM.Compiler.Sound.Pool
public import LeanVM.Guest.Compiled.Cpl.PlacedW0
import LeanVM.Guest.Bridge.Pair

/-!
# The executor's hypotheses at the guest's world

* `refHdr`: the reference run's callee headers, a loop helper's closing call its caller's header,
  another call its caller's frame as second word (`PRef.Ok.kidHdr`); re-choosing the temporaries
  keeps them (`refHdr_keeps`), so `honestAt_of_core` holds at them.
* `refOf hdr T ν`, `ref_of_run`: a core run with the executor's run hypotheses at `W0` has a
  reference run (`EndExec.PRef.Ok`): its temporaries re-chosen at some `ν`, `W0`'s frame sizes and
  cells, the reference headers, its honest memory.
* `ref_steps`: a property of every honest instance's path events holds at every step of the
  reference run (`EndExec.allAt_honest`, `steps_of_allAt`).
* `ref_dyn` (`EndExec.dynPow_guest`) and `ref_heap`: the reference run's dynamic `HeapBuf` sizes are
  powers of `g`, and its heap hint runs are within the memory: each hint pointer a power `g^b`
  (pinned by its function's spine and branches, `Bridge.ptrOk_sound`, or an unpinned witness pointer,
  `EndExec.witPtr_unpinned`), each written word a word of the run's data or header (`hints_insts`),
  the runs within `2^20` words (`heapRuns_core`).
* `execHyps_W0`: every choice of the temporaries has the same steps up to the temporaries' values
  (`steps_retemp2`), so moded, heap runs and dynamic sizes carry over (`moded_of_alike`,
  `heapRunsIn_of_alike`, `dynBufsPow_of_alike`); the budget is `steps_le_maxSteps_W0`, the words `X`
  `guest_ext`, the placed writes `ref_placed` on a run whose dead values are canonical (`Memory.DeadSlot`).
  `runOk_W0 : RunOk W0 keyedG` given that every reference run is moded (`ModedGuest`).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Compiler.Complete LeanVM.Parameters LeanVM.Semantics LeanVM.Core
  LeanVM.Core.Memory
open LeanVM.Guest.Memory (atomHeapDest? hintDest? destHeap? hints_insts heapHintAddrs ExactAt)
open LeanVM.Guest.EndExec (PRef)
open LeanVM.Node
open LeanVM.Guest.End (bytecode work hdrOf)

@[expose] public section

set_option linter.concreteInstances false

variable [GuestChecks]

/-! ## The reference run's headers -/

/-- Call `i` of a tree is a loop helper's closing call. -/
def ClosingT (P : Core.Program) (t : Tree) (i : ℕ) : Prop :=
  (∃ fn, P.find? t.name = some fn ∧ fn.loop = true) ∧ i + 1 = (calls (t.events P)).length

open Classical in
/-- **The reference run's callee headers**: a loop helper's closing call keeps its caller's header,
another call gets its caller's frame as second word. -/
noncomputable def refHdr (P : Core.Program) (I : Memory.Inst) (i : ℕ) : E × E :=
  if ClosingT P I.t i then I.hdr else (0, ofK (addressOfIndex I.fp))

omit [GuestChecks] in
theorem events_retempT {P : Core.Program} {fs : FnId → ℕ} {ν : ℕ → FnId → Val → V → E}
    (hF : P.Fresh) (pos : ℕ × ℕ) : ∀ t : Tree, (t.retemp P fs ν pos).events P = t.events P
  | .node .. => by rw [retemp_node]; exact events_retemp hF
  | .phantom .. => by rw [retemp_phantom]

omit [GuestChecks] in
theorem refHdr_keeps {κ₀ : ℕ} {W : World κ₀} (hF : W.core.Fresh) : HdrKeeps W (refHdr W.core) := by
  intro ν J J' ht hfp hh _ j
  have hc : ClosingT W.core J'.t j = ClosingT W.core J.t j := by
    rw [ht]; unfold ClosingT; rw [name_retemp, events_retempT hF]
  unfold refHdr
  rw [hh, hfp]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (cast hc h1) h2
  · exact absurd (cast hc.symm h2) h1
  · rfl

/-! ## The reference run -/

/-- **The reference run of a core run at `W0`**, its temporaries re-chosen at `ν`. -/
noncomputable def refOf (hdr : E × E) (T : Tree) (ν : ℕ → FnId → Val → V → E) : PRef :=
  ⟨W0.fsB, refHdr coreProgram, W0.cellsB, W0.cellB, hdr,
    T.retemp coreProgram W0.fsB ν (0, T.block W0.fsB coreProgram.loop),
    logMem ((T.retemp coreProgram W0.fsB ν (0, T.block W0.fsB coreProgram.loop)).total W0.fsB),
    honest coreProgram W0.fsB (refHdr coreProgram) W0.cellsB hdr
      (T.retemp coreProgram W0.fsB ν (0, T.block W0.fsB coreProgram.loop))⟩

/-- **A core run with the executor's run hypotheses at `W0`, its hinted slots whole ones, has a reference run.** -/
theorem ref_of_run {hdr : E × E} {T : Tree} {M : MemoryImage (logMem (T.total W0.fsB))}
    (hR : RunHyps W0 hdr T M) (hslots : T.Every EndExec.SlotQ) : ∃ ν, (refOf hdr T ν).Ok := by
  have hF := core_fresh W0_compiled guestConds
  obtain ⟨ν, rd, hH0⟩ := honestAt_of_core W0_compiled guestConds (refHdr_keeps hF) hR.valid hR.bufs
    hR.placed hR.loads hR.hdr0 hR.hdr1 hR.size hR.eqns
  have hH := hH0
  rw [W0_core] at hH
  refine ⟨ν, ?_⟩
  unfold refOf
  exact {
    log28 := by
      show logMem ((T.retemp coreProgram W0.fsB ν _).total W0.fsB) ≤ 28
      rw [total_retemp]; exact hR.log28
    name := by
      show (T.retemp coreProgram W0.fsB ν _).name = fn_idx% «main»
      rw [name_retemp]; exact hR.main
    honest := ⟨rd, by convert hH using 1⟩
    covers := by convert hH.toHonest.covers using 1
    fs2 := fun f fn hf => two_le_fsB W0_compiled (by rw [W0_core]; exact hf)
    total := le_two_pow_logMem _
    log23 := twentyThree_le_logMem _
    params := by
      intro I hI f σ bufs kids ht fn hf k hk
      have hI0 : I ∈ honestInsts W0.core W0.fsB (refHdr W0.core) hdr
          (T.retemp W0.core W0.fsB ν (0, T.block W0.fsB W0.core.loop)) := by
        rw [W0_core]; exact hI
      obtain ⟨tf, pf, es, vs, hfo, hw, -, hcl⟩ :=
        clauses_at W0_compiled guestConds hH0.valid hH0.placed hI0 ht
      obtain ⟨htf, -, hpa, -⟩ := fnOf_spec hfo
      have hf0 : W0.core.find? f = some fn := by rw [W0_core]; exact hf
      obtain rfl : fn = tf.core := Option.some.inj (hf0.symm.trans (find_of_fnOf hfo))
      have hmem : tf.core.params[k] ∈ readsP tf.core.params tf.core.body σ es vs := by
        simp only [readsP, List.mem_append, List.getElem_mem hk, true_or]
      obtain ⟨h2, hlt, hΨ⟩ := hcl.cell _ hmem _ (placed_params W0_compiled htf hpa k hk)
      have := own_mem W0_compiled ht hfo h2 hlt
      rwa [hΨ] at this
    kidHdr := by
      intro I _ f σ bufs kids ht fn hf es vs hw i c _
      have hev : I.t.events coreProgram = es := by rw [ht]; exact LeanVM.Core.Memory.events_node hf hw
      have hcl : ClosingT coreProgram I.t i ↔ (fn.loop = true ∧ i + 1 = (calls es).length) := by
        unfold ClosingT
        rw [hev, ht]
        simp [Tree.name, hf]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · show refHdr coreProgram I i = I.hdr
        unfold refHdr
        split_ifs with h'
        · rfl
        · exact absurd (hcl.mpr h) h'
      · show (refHdr coreProgram I i).2 = ofK (addressOfIndex I.fp)
        unfold refHdr
        split_ifs with h'
        · exact absurd (hcl.mp h') h
        · rfl
    slots := EndExec.every_slotQ_retemp coreProgram_fresh T _ hslots }

/-! ## From the instances to the steps -/

omit [GuestChecks] in
/-- **A property of every honest instance's path events holds at every step** of the run. -/
theorem ref_steps {r : PRef} (hr : r.Ok) {R : Val → Ev → Prop}
    (hR : ∀ I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
      ∀ fn, coreProgram.find? f = some fn → ∀ es vs, walk σ fn.body = .ret es vs → ∀ e ∈ es, R σ e) :
    ∀ s ∈ r.T.steps coreProgram [], R s.σ s.ev := by
  have hA : r.T.AllAt (fun (_ : Unit) _ _ => ()) (fun _ t => ∀ f σ bufs kids, t = .node f σ bufs kids →
      ∀ fn, coreProgram.find? f = some fn → ∀ e ∈ pathEvs σ fn.body, R σ e) () := by
    refine EndExec.allAt_honest hr (G := fun _ _ => True) (by unfold Res.KidCtx; intros; trivial) ?_ ?_
      (fun _ _ => trivial)
    · intro I hI _ _ f σ bufs kids ht fn hf e he
      rcases insts_good r.T _ r.hdr hr.valid I hI with ⟨_, _, hv⟩ | ⟨_, _, hph⟩
      · rw [ht] at hv
        obtain ⟨fn', hf', -, es, vs, hw, -⟩ := hv
        obtain rfl : fn' = fn := Option.some.inj (hf'.symm.trans hf)
        have hp : pathEvs σ fn'.body = es := by unfold pathEvs; rw [hw]
        exact hR I hI f σ bufs kids ht fn' hf es vs hw e (hp ▸ he)
      · rw [ht] at hph; cases hph
    · intro _ _ _ _ _ _ _ h; cases h
  exact steps_of_allAt (fun c f σ bufs kids fn h hf e he => h f σ bufs kids rfl fn hf e he) () r.T [] hA

omit [GuestChecks] in
/-- A path event of an honest instance holds on the reference memory. -/
theorem ref_holds {r : PRef} (hr : r.Ok) {I : Memory.Inst}
    (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) :
    ∀ e ∈ es, e.Holds r.img.read σ := by
  rcases insts_good r.T _ r.hdr hr.valid I hI with ⟨_, _, hv⟩ | ⟨_, _, hph⟩
  · rw [ht] at hv
    obtain ⟨fn', hf', -, es', vs', hw', -, hh, -⟩ := hv
    obtain rfl : fn' = fn := Option.some.inj (hf'.symm.trans hf)
    rw [hw] at hw'
    obtain ⟨rfl, -⟩ := Out.ret.inj hw'
    exact hh
  · rw [ht] at hph; cases hph

/-! ## Dynamic `HeapBuf` sizes -/

omit [GuestChecks] in
/-- A power of `g` by an exponent below its order. -/
theorem gpow_mod {w : E} {e : ℕ} (h : w = ofK (addressOfIndex e)) :
    ∃ e' < 2 ^ 64 - 1, w = ofK (g ^ e') := by
  refine ⟨e % (2 ^ 64 - 1), Nat.mod_lt _ (by norm_num), ?_⟩
  rw [h, ← orderOf_g, pow_mod_orderOf]

omit [GuestChecks] in
/-- **The reference run's dynamic `HeapBuf` sizes are powers of `g`.** -/
theorem ref_dyn {r : PRef} (hr : r.Ok) : DynBufsPow coreProgram r.T := by
  have key := ref_steps hr (R := fun σ e => ∀ d sz, e = .atom (.hint (.allocDyn d sz)) →
    ∃ e' < 2 ^ 64 - 1, σ sz = ofK (g ^ e')) (by
      intro I hI f σ bufs kids ht fn hf es vs hw e he d sz hed
      subst hed
      have h := EndExec.dynPow_guest r hr I hI f σ bufs kids ht d sz
        (by rw [ht, LeanVM.Core.Memory.events_node hf hw]; exact he)
      rw [ht] at h
      exact gpow_mod h)
  exact fun s hs d sz he => key s hs d sz he

/-! ## Heap hint runs -/

omit [GuestChecks] in
/-- A heap run other than a `log2Ceil`'s is the hint's heap destination run. -/
theorem heapDest_of_run {h : Core.Hint} {x : V × ℕ × ℕ} (hr : hintHeapRun h = some x)
    (hl : heapLog2 (.hint h) = false) : LeanVM.Core.Memory.Hint.heapDest h = some x := by
  unfold hintHeapRun at hr
  split at hr
  · simp [heapLog2] at hl
  · exact hr

omit [GuestChecks] in
/-- A hint's heap destination run starts at the atom's heap destination. -/
theorem atomHeapDest_of_heapDest {h : Core.Hint} {p : V} {off n : ℕ}
    (hd : LeanVM.Core.Memory.Hint.heapDest h = some (p, off, n)) :
    ∃ len, atomHeapDest? (.hint h) = some (p, off, len) := by
  unfold LeanVM.Core.Memory.Hint.heapDest at hd
  split at hd <;> simp_all [atomHeapDest?, hintDest?, destHeap?]

omit [GuestChecks] in
/-- A pointer the spine alone pins, the spine and its branches pin too. -/
theorem ptrOk_arms {sp : List Atom} {ag : List (List (List Atom))} {p : V} (h : Bridge.ptrOk sp [] p = true) :
    Bridge.ptrOk sp ag p = true := by
  simp only [Bridge.ptrOk, Bridge.pins, List.any_nil, Bool.or_false, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.imp_right Or.inl, h2.imp_left Or.inl⟩

section Heap

variable {hdr : E × E} {T : Tree} {M : MemoryImage (logMem (T.total W0.fsB))} {ν : ℕ → FnId → Val → V → E}

/-- **Each word a heap hint of the reference run writes is a word of the core run's data or
header**, below its words. -/
theorem ref_word (hR : RunHyps W0 hdr T M)
    (hhint : T.HintsIn coreProgram W0.fsB W0.cellB (fun i => i < 2) (0, T.block W0.fsB coreProgram.loop))
    {I : Memory.Inst} (hI : I ∈ honestInsts coreProgram W0.fsB (refHdr coreProgram) hdr (refOf hdr T ν).T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {a : Atom}
    (ha : Ev.atom a ∈ I.t.events coreProgram) {p : V} {off len : ℕ} (hd : atomHeapDest? a = some (p, off, len))
    {k : ℕ} (hk : k < len) :
    ∃ i < T.total W0.fsB, (σ p).limb 0 * addressOfIndex (off + k) = addressOfIndex i := by
  have hd0 := dischargeHyps_core W0_compiled guestConds (hdrB_keeps W0) hR.valid hR.bufs hR.placed hR.loads
    hR.hdr0 hR.hdr1 hR.size hR.eqns
  rw [W0_core] at hd0
  have hv : T.Valid coreProgram M.read [] [] := by rw [← W0_core]; exact hR.valid
  have hI' : I ∈ (T.retemp coreProgram W0.fsB ν (0, T.block W0.fsB coreProgram.loop)).insts W0.fsB
      coreProgram.loop (refHdr coreProgram) (0, T.block W0.fsB coreProgram.loop) hdr := by
    have := hI
    unfold honestInsts at this
    rwa [refOf, block_retemp] at this
  obtain ⟨I0, hI0, -, -, hIt⟩ := insts_retemp (H := W0.hdrB) T _ hdr hdr I hI'
  rw [ht] at hIt
  obtain ⟨σ0, kids0, hI0t, hσ⟩ := node_of_retemp hIt.symm
  have hev : I.t.events coreProgram = I0.t.events coreProgram := by
    rw [ht, hIt, events_retempT coreProgram_fresh]
  rcases insts_good T _ hdr hv I0 hI0 with ⟨_, _, hv0⟩ | ⟨_, _, hph⟩
  · rw [hI0t] at hv0
    obtain ⟨fn, hf, -, es, vs, hw, -⟩ := hv0
    have hes : I0.t.events coreProgram = es := by rw [hI0t]; exact LeanVM.Core.Memory.events_node hf hw
    rw [hev, hes] at ha
    cases a with
    | hint h =>
      have hpu : p ∈ (Ev.atom (.hint h)).uses := Memory.mem_hintUses hd
      have hpv : σ p = σ0 p := by
        rw [hσ]
        have hwi := walk_within (σ := σ0) fn.body
        rw [hw] at hwi
        exact retempVal_uses coreProgram_fresh hf (hwi.1 _ ha p hpu)
      have hA : (σ p).limb 0 * addressOfIndex (off + k) ∈ I0.hintAddrs coreProgram := by
        unfold Inst.hintAddrs
        rw [hI0t]
        simp only
        rw [← hI0t, hes]
        refine List.mem_flatMap.mpr ⟨.atom (.hint h), ha, ?_⟩
        simp only [atomHeapDest?] at hd
        simp only [Ev.hintAddrs, hd, hpv]
        exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
      obtain ⟨i, hi, hdi⟩ := hints_insts T _ _ hdr hhint I0 hI0 _ hA
      refine ⟨i, ?_, hi⟩
      rcases hdi with hdi | hdi
      · exact hd0.data_lt hdi
      · have := hd0.two_le_total; omega
    | _ => simp [atomHeapDest?] at hd
  · rw [hI0t] at hph; cases hph

/-- **The reference run's heap hint runs are within the memory.** -/
theorem ref_heap (hR : RunHyps W0 hdr T M)
    (hhint : T.HintsIn coreProgram W0.fsB W0.cellB (fun i => i < 2) (0, T.block W0.fsB coreProgram.loop))
    (hr : (refOf hdr T ν).Ok) : HeapRunsIn coreProgram (refOf hdr T ν).T (2 ^ logMem (T.total W0.fsB)) := by
  have hN : T.total W0.fsB ≤ 2 ^ logMem (T.total W0.fsB) := le_two_pow_logMem _
  have h30 : T.total W0.fsB ≤ 2 ^ 30 := hR.size
  have key := ref_steps hr (R := fun σ e => ∀ h, e = .atom (.hint h) → ∀ p off len,
    hintHeapRun h = some (p, off, len) → ∃ b, σ p = ofK (g ^ b) ∧ b + off + len ≤ 2 ^ logMem (T.total W0.fsB))
  refine fun s hs h he p off len hrun => key ?_ s hs h he p off len hrun
  intro I hI f σ bufs kids ht fn hf es vs hw e he' h heh p off n hrun
  subst heh
  have hev : I.t.events coreProgram = es := by rw [ht]; exact LeanVM.Core.Memory.events_node hf hw
  have hae : Ev.atom (.hint h) ∈ I.t.events coreProgram := by rw [hev]; exact he'
  have hdn := heapDest_of_run hrun (events_noHeapLog2 noHeapLog2_core I.t hae)
  obtain ⟨len, hd⟩ := atomHeapDest_of_heapDest hdn
  have hword := fun {a : Atom} (ha : Ev.atom a ∈ I.t.events coreProgram) {q : V} {o l : ℕ}
    (hq : atomHeapDest? a = some (q, o, l)) {k : ℕ} (hk : k < l) => ref_word hR hhint hI ht ha hq hk
  -- the check
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp heapRuns_core fn (List.mem_of_find?_eq_some hf))
    (.hint h) (walk_blockAtoms (σ := σ) fn.body (by rw [hw]; exact he'))
  simp only [heapRunB, hd, heapRunLe, hdn, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq,
    Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨hlen, hol⟩, hnl⟩, hpin⟩ := hchk
  -- the pointer: a power `g^b`, `b` below `2^30`
  have hholds := ref_holds hr hI ht hf hw
  obtain ⟨b, hb30, hlimb, hK⟩ : ∃ b, b < 2 ^ 30 ∧ (σ p).limb 0 = addressOfIndex b ∧ IsInK (σ p) := by
    by_cases hpk : Bridge.ptrOk (Bridge.spine fn.body) (Bridge.armSpines fn.body) p = true
    · obtain ⟨hin, hmem⟩ := Bridge.ptrOk_sound hpk hw
      have hK : IsInK (σ p) := by
        rcases hin with hal | ⟨d, o, hl⟩
        · have hp' := hr.honest
          obtain ⟨rd, hH⟩ := hp'
          have hTp := hH.placed
          have h1 := (Inst.nodeAt (insts_placedAt _ _ _ hTp I hI) (insts_placed _ _ _ (by omega) I hI) ht).1
          have h2 : σ p ∈ (allocDsts (I.t.events coreProgram)).map σ := List.mem_map.mpr ⟨p, hev ▸ hal, rfl⟩
          rw [h1] at h2
          obtain ⟨b', -, hb'⟩ := List.mem_map.mp h2
          rw [← hb']
          exact isInK_ofK _
        · exact (hholds _ hl).1
      rcases hmem with ⟨d, hl⟩ | ⟨a', len', ha', had⟩
      · have hrd := (hholds _ hl).2
        rw [show addressOfIndex 0 = 1 by simp [addressOfIndex], mul_one] at hrd
        obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff (by have := hr.log28; omega) _).mp hrd
        refine ⟨i, ?_, hi, hK⟩
        have : (i : ℕ) < 2 ^ 28 := lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hr.log28)
        omega
      · obtain ⟨i, hi, hie⟩ := hword (hev ▸ ha') had (Nat.succ_pos _)
        rw [Nat.add_zero, show addressOfIndex 0 = 1 by simp [addressOfIndex], mul_one] at hie
        exact ⟨i, by omega, hie, hK⟩
    · have hpk0 : Bridge.ptrOk (Bridge.spine fn.body) [] p = false := by
        cases h0 : Bridge.ptrOk (Bridge.spine fn.body) [] p
        · rfl
        · exact absurd (ptrOk_arms h0) hpk
      have hw' : isWitnessA (.hint h) = true := by simpa [hpk0] using hpin
      cases h with
      | witness S dst =>
        cases dst with
        | heap q o l =>
          simp only [atomHeapDest?, hintDest?, destHeap?, Option.bind_some, Option.some.injEq,
            Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl, rfl⟩ := hd
          obtain ⟨hK, S', len', hae'⟩ := EndExec.witPtr_unpinned hr hI ht hf hae (by simpa using hpk)
          obtain ⟨i, hi, hie⟩ := hword hae'
            (show atomHeapDest? (.hint (.witness S' (.heap q 0 (len' + 1)))) = some (q, 0, len' + 1) from rfl)
            (Nat.succ_pos len')
          rw [Nat.zero_add, show addressOfIndex 0 = 1 by simp [addressOfIndex], mul_one] at hie
          exact ⟨i, by omega, hie, hK⟩
        | stack _ => simp [atomHeapDest?, hintDest?, destHeap?] at hd
      | _ => simp [isWitnessA] at hw'
  -- the last word of the run
  obtain ⟨i, hi, hie⟩ := hword hae hd (show len - 1 < len by omega)
  rw [hlimb, ← addr_add] at hie
  have heq : b + (off + (len - 1)) = i :=
    gpow_injOn (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) hie
  refine ⟨b, ?_, by omega⟩
  rw [eq_ofK_limb hK, hlimb]

end Heap

/-! ## The executor's hypotheses -/

/-- **Every reference run of the guest is moded** (the heap certificates and the families). -/
def ModedGuest : Prop := ∀ r : PRef, r.Ok → r.T.Moded coreProgram

/-- **The executor's hypotheses at `W0`** for a core run with its run hypotheses, exact, popping the
honest pushes (of whole slots, `hpush`), its heap hints in its data, its dead values canonical, within a budget of committed size
at most `2^30`. -/
theorem execHyps_W0 (hM : ModedGuest) {seed : LeanVM.Protocol.Digest256} {s : NodeStatement} {w : NodeWitness}
    {T : Tree} {M : MemoryImage (logMem (T.total W0.fsB))} (hR : RunHyps W0 (hdrOf (statementDigest seed s)) T M)
    (hhint : T.HintsIn W0.core W0.fsB W0.cellB (fun i => i < 2) (0, T.block W0.fsB W0.core.loop))
    (hex : T.Every (ExactAt coreProgram M.read))
    (hss : Memory.SameStreams (T.pops coreProgram M.read) (Hints.honestPushes bytecode seed s w))
    (hpush : ∀ p ∈ Hints.honestPushes bytecode seed s w, EndExec.SlotPop p)
    (hdead : T.Every (Memory.DeadSlot Memory.deadList))
    {b : End.Budget} {u : End.Work} (hb : b.size u ≤ 2 ^ 30) (hc : ∀ op, Deployed.cnt T op ≤ (b.instrs op).eval u) :
    ExecHyps W0 keyedG (hdrOf (statementDigest seed s)) T M (guestStreams bytecode seed s w) := by
  obtain ⟨ν0, hr⟩ := ref_of_run hR
    (EndExec.every_slotQ T (by rw [← W0_core]; exact hR.valid) (EndExec.slotPop_of_same hss hpush))
  have hh : T.HintsIn coreProgram W0.fsB W0.cellB (fun i => i < 2) (0, T.block W0.fsB coreProgram.loop) := by
    rw [← W0_core]; exact hhint
  have halike := fun ν => steps_retemp2 (fs := W0.fsB) (ν := ν) coreProgram_fresh T
    (0, T.block W0.fsB coreProgram.loop) ν0
  exact {
    moded := fun ν => by
      rw [reT, W0_core]
      exact moded_of_alike (halike ν) (hM _ hr)
    heapRuns := fun ν => by
      rw [reT, W0_core]
      exact heapRunsIn_of_alike (halike ν) (ref_heap hR hh hr)
    dynBufs := fun ν => by
      rw [reT, W0_core]
      exact dynBufsPow_of_alike (halike ν) (ref_dyn hr)
    placed := fun ν => by
      rw [reT, W0_core]
      exact placedZero_of_alike (halike ν)
        (ref_placed hr (Memory.every_deadSlot_retemp Memory.deadOk_guest T _ hdead))
    budget := fun ν => steps_le_maxSteps_W0 hb hc ν
    ext := guest_ext W0_compiled guestConds W0_core hR hhint hex hss }

/-- **The core runs of the guest's nodes at `W0`**, given that every reference run is moded. -/
theorem runOk_W0 (hM : ModedGuest) : EndExec.RunOk W0 keyedG := by
  intro seed s w hrel hlim hok hbs
  obtain ⟨T, M, hR, hw, hc, hss, hex, hhint, hdead⟩ := guest_run_hyps_W0 seed s w hrel hlim hok hbs
  refine ⟨T, M, hR, execHyps_W0 hM hR hhint hex hss (EndExec.honestPushes_slotPop hlim) hdead hbs hc, hw, fun ν op => ?_⟩
  rw [progCost_reT_W0]
  exact hc op

/-! ## The guest through the back end -/

/-- **The guest through the back end at `W0`**: the world checked, the assembled program its code with hints, and its
advice the statement's. -/
theorem backendOk_W0 (hmf : guestAssembled.mainFrame = Data.adviceMainFrame)
    (hh : guestAssembled.hints.toList.map (fun q => (q.1, q.2.map Complete.execHint)) = Data.adviceHints) :
    EndExec.BackendOk W0 guestAssembled :=
  ⟨guest_checked, guest_hoists, guestAssembled_program W0.hl, hmf, hh⟩

end
end LeanVM.Guest.Compiled.Cpl

/-- info: 'LeanVM.Guest.Compiled.Cpl.runOk_W0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Compiled.Cpl.runOk_W0

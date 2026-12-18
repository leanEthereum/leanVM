/-
  LeanVM.Guest.Budget.RunHyps

  The guest's honest core run as the executor's completeness takes it (`RunHyps`), at any compiled
  world whose layout agrees with the deployed frame sizes: B1's tree of `main` within the deployed
  budget, with its pops and every node exact, its heap hints in its data; and the world's budget of
  the re-chosen run is the deployed count.
-/

module

public import LeanVM.Guest.Budget.MainExact
public import LeanVM.Guest.Budget.Fits
public import LeanVM.Guest.Budget.ClosedN
public import LeanVM.Guest.B1.Main.HintsX
public import LeanVM.Guest.Memory.GuestFresh
public import LeanVM.Compiler.Complete.ExecSpec
public import LeanVM.Compiler.Complete.CoreCongr
public import LeanVM.Guest.Complete
public import LeanVM.Guest.Deployed.KRetemp
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
public import LeanVM.Guest.Memory.DeadGuest
public import LeanVM.Core.Memory.CanonKeep
import LeanVM.Guest.Bridge.CanonKeep
import LeanVM.Guest.Start
import LeanVM.Guest.Deployed.Atoms
import LeanVM.Guest.B1.Main.VerifySubGoals

/-!
# The guest's core run at a compiled world

`hintsIn_iff`: a valid tree's heap hints are in a region at two agreeing layouts alike (as
`Complete.loadsIn_iff`).

`GuestWorld W cert`: the world `W` runs the guest's core IR, its layout agrees with the deployed
frame sizes `Deployed.fs` and the cells `cert` on every function (`Complete.AgreeOn`, tail keys
included), the cells `cert` are as the deployed instance reads them (`B1.VerifySub.DeployedRuns`:
the frame runs fit their frames, consecutively, one value a cell), and `main`'s frame is below
`2^23` words.

`guest_run_hyps`: at such a world, for the node relation within the deployed limits, B1's tree of
`main` (`mainCompletePE_deployed`, `mainExactHyp`), its dead values taken canonical (`Memory.Tree.canon`,
`Memory.deadList`: a range row's unread second output cells, which B1's tree leaves free past the bytes the
`KECCAK` writes), on the memory image of its layout and the statement's public input is a run with `RunHyps`,
within the deployed budget's words and instructions (`Deployed.cnt`), its pops the honest pushes, every node
exact, its heap hints in its data, its dead values canonical (`Memory.DeadSlot`). The words are at most
`2^26` at the deployed limits (`Budget.words_le`), so the memory is at most `2^26` words.

`progCost_reT`: when the world's cost of each function is the deployed count of its path
(`Deployed.pathCountN`) and its jump tables have `Data.jtSlots` slots, the world's budget of the
re-chosen run and the jump tables' `SET`s is the deployed count of the run; `steps_le_maxSteps`:
within a committed size of `2^30`, that budget is within the executor's `maxSteps`.
-/

namespace LeanVM.Compiler.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

variable {P : Core.Program} {rd : Reader} {fs fs' : FnId → ℕ} {cert cert' : FnId → V → ℕ}

mutual
/-- **A valid tree's heap hints are in a region** at two agreeing layouts alike. -/
theorem hintsIn_iff (hA : AgreeOn P fs fs' cert cert') :
    ∀ (t : Tree) {args rets : List E} (R : ℕ → Prop) (p : ℕ × ℕ), t.Valid P rd args rets →
      (t.HintsIn P fs cert R p ↔ t.HintsIn P fs' cert' R p)
  | .node f σ bufs kids, args, rets, R, p, hv => by
      have hD : Tree.Data P fs cert p (.node f σ bufs kids) =
          Tree.Data P fs' cert' p (.node f σ bufs kids) :=
        funext fun i => propext (data_iff hA _ p i hv)
      obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
      obtain ⟨hfs, -, -⟩ := hA f fn hf
      rw [hintsIn_node, hintsIn_node, hD, mapSz_eq hA hk, kidPos_eq hfs,
        hintsInKids_iff hA kids _ _ hk]
  | .phantom .., _, _, _, _, hv => hv.elim

/-- `hintsIn_iff` for valid callees. -/
theorem hintsInKids_iff (hA : AgreeOn P fs fs' cert cert') :
    ∀ (ks : List Tree) {σ : Val} {cs : List Call} (R : ℕ → Prop) (ps : List (ℕ × ℕ)),
      Tree.KidsValid P rd σ cs ks →
      (Tree.HintsInKids P fs cert R ps ks ↔ Tree.HintsInKids P fs' cert' R ps ks)
  | [], _, _, _, _, _ => iff_of_true hintsInKids_nil hintsInKids_nil
  | _ :: _, _, _, _, [], _ => iff_of_true (by rw [Tree.HintsInKids]; trivial)
      (by rw [Tree.HintsInKids]; trivial)
  | _ :: _, _, [], _, _ :: _, hv => hv.elim
  | k :: ks, σ, c :: cs, R, p :: ps, hv => by
      obtain ⟨-, hk, hv'⟩ := hv
      rw [hintsInKids_cons, hintsInKids_cons, hintsInKids_iff hA ks R ps hv']
      by_cases ht : c.taken = true
      · simp only [ht, ↓reduceIte] at hk
        rw [hintsIn_iff hA k R p hk]
      · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hk
        obtain ⟨⟨f', σ', rfl⟩, -⟩ := hk
        exact and_congr_left' (iff_of_true hintsIn_phantom hintsIn_phantom)
end

end
end LeanVM.Compiler.Complete

namespace LeanVM.Guest.Budget

open LeanVM.Compiler LeanVM.Compiler.Complete
open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Node LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.End (bytecode bytecode_length work hdrOf)
open LeanVM.Guest.B1.VerifySub (vsBoundAt vkBound)

@[expose] public section

/-! ## The world -/

/-- **A compiled world of the guest at the cells `cert`**: it runs the guest's core IR, its layout
agrees with the deployed frame sizes and the cells `cert` on every function, the cells are as the
deployed instance reads them, and `main`'s frame is below `2^23` words. -/
structure GuestWorld {κ₀ : ℕ} (W : World κ₀) (cert : FnId → V → ℕ) : Prop where
  core : W.core = coreProgram
  agree : AgreeOn coreProgram Deployed.fs W.fsB cert W.cellB
  runs : B1.VerifySub.DeployedRuns cert
  frame : W.fsB fn_idx% «main» < 2 ^ 23

/-! ## The words -/

/-- The deployed budget's words grow with `verify_sub`'s words at the work's children's shapes. -/
theorem deployedBudget_words_mono {Bvf Bvf' : ℕ → ℕ → ℕ} (u : End.Work)
    (h : ∀ p ∈ u.childShapes, Bvf p.1 p.2 ≤ Bvf' p.1 p.2) :
    (deployedBudget Bvf).words.eval u ≤ (deployedBudget Bvf').words.eval u := by
  simp only [deployedBudget, mainBudget, End.Linear.eval, B1.Main.mainWords]
  have := List.sum_le_sum (l := u.childShapes) (f := fun p => Bvf p.1 p.2)
    (g := fun p => Bvf' p.1 p.2) h
  omega

/-- **The deployed budget's words at a node within the deployed limits** are at most `2^26`. -/
theorem deployed_words_le {seed : Digest256} {s : NodeStatement} {w : NodeWitness}
    (hlim : GuestLimits s w) (hok : ChildrenOk bytecode seed w) :
    (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).words.eval (work s w) ≤ 2 ^ 26 := by
  refine (deployedBudget_words_mono (Bvf' := deployedBvAt) (work s w) fun (p : ℕ × ℕ) hp ↦ ?_).trans ?_
  · obtain ⟨ch, hch, rfl⟩ :=
      List.mem_map.mp (show p ∈ w.children.map (childShape bytecode) from hp)
    obtain ⟨h1, h2, h3, h4⟩ := B1.Main.childShape_bounds bytecode_length hok hch
    exact (vsBoundAt_eq_deployedBvAt h1 h2 h3 h4).le
  · rw [Count.deployedBudget_words]
    exact (words_le hlim.toDeployedLimitsB hlim.signatureClaimsHeld).trans (by norm_num)

theorem logMem_le_of_le {n m : ℕ} (h : n ≤ 2 ^ m) (hm : 23 ≤ m) : logMem n ≤ m :=
  max_le hm ((Nat.clog_le_iff_le_pow (by norm_num)).mpr h)

/-! ## The run -/

mutual
private theorem stmtAtoms_eq : ∀ s : Stmt, Lift.stmtAtoms s = Deployed.stmtAtoms s
  | .atom _ => rfl
  | .ite _ z n => by rw [Lift.stmtAtoms, Deployed.stmtAtoms, blockAtoms_eq z, blockAtoms_eq n]
  | .match_ _ arms => by rw [Lift.stmtAtoms, Deployed.stmtAtoms, armsAtoms_eq arms]
  | .call .. => rfl
  | .callIf .. => rfl
  | .dispatch .. => rfl
  | .ret _ => rfl

private theorem blockAtoms_eq : ∀ ss : List Stmt, Lift.blockAtoms ss = Deployed.blockAtoms ss
  | [] => rfl
  | s :: ss => by rw [Lift.blockAtoms, Deployed.blockAtoms, stmtAtoms_eq s, blockAtoms_eq ss]

private theorem armsAtoms_eq : ∀ as : List (List Stmt), Lift.armsAtoms as = Deployed.armsAtoms as
  | [] => rfl
  | a :: as => by rw [Lift.armsAtoms, Deployed.armsAtoms, blockAtoms_eq a, armsAtoms_eq as]
end

/-- **A frame run's cells are in the memory**: an instance's frame run, at cells that fit the frame
runs, is within the run's words. -/
theorem run_lt {cert : FnId → V → ℕ} (hrf : Lift.RunsFit Deployed.fs cert) {κ : ℕ}
    {H : LeanVM.Core.Memory.Inst → ℕ → E × E} {hdr : E × E} {T : Tree} (hT : T.total Deployed.fs ≤ 2 ^ κ) :
    ∀ I ∈ honestInsts coreProgram Deployed.fs H hdr T, ∀ f σ bufs kids, I.t = .node f σ bufs kids →
      ∀ p r rs, Ev.atom (.frameAddr p (r :: rs)) ∈ I.t.events coreProgram →
        ∀ k < (r :: rs).length, I.fp + (cert f r + k) < 2 ^ κ := by
  intro I hI f σ bufs kids ht p r rs he k hk
  have hw := honest_within_node hI ht (by rw [ht, Tree.fsz]; have := Deployed.two_le_fs f; omega)
  rw [ht] at he hw
  simp only [Tree.name] at hw
  cases hf : coreProgram.find? f with
  | none => simp [Tree.events, Tree.name, hf] at he
  | some fn =>
    cases hwk : walk σ fn.body with
    | ret es vs =>
      rw [events_node hf hwk] at he
      have ha : Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body := by
        rw [blockAtoms_eq]; exact Deployed.walk_blockAtoms (σ := σ) _ (by rw [hwk]; exact he)
      have hfit := hrf f fn hf p r rs ha
      simp only [List.length_cons] at hk
      omega
    | fall es => simp [Tree.events, Tree.name, Tree.val, hf, hwk] at he
    | stuck => simp [Tree.events, Tree.name, Tree.val, hf, hwk] at he

/-- **The guest's honest core run at a compiled world**: for the node relation within the deployed
limits and the deployed budget within `2^30` committed words, B1's tree of `main` at the cells
`cert`, on the memory image of its layout and the statement's public input, has the executor's run
hypotheses at `W`, is within the deployed budget's words and instructions, pops the honest pushes,
is exact at every node, has its heap hints in its data or the public input, and its dead values canonical:
B1's tree with its dead values taken canonical (`Memory.Tree.canon`), which keeps every other property. -/
theorem guest_run_hyps {κ₀ : ℕ} {W : World κ₀} {cert : FnId → V → ℕ} (hW : GuestWorld W cert) :
    ∀ seed s w, NodeRelation bytecode seed s w → GuestLimits s w → ChildrenOk bytecode seed w →
      (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).size (work s w) ≤ 2 ^ 30 →
      ∃ (T : Tree) (M : MemoryImage (logMem (T.total W.fsB))),
        RunHyps W (hdrOf (statementDigest seed s)) T M ∧
        T.total W.fsB ≤ (deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).words.eval (work s w) ∧
        (∀ op, Deployed.cnt T op ≤
          ((deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).instrs op).eval (work s w)) ∧
        SameStreams (T.pops coreProgram M.read) (Hints.honestPushes bytecode seed s w) ∧
        T.Every (ExactAt coreProgram M.read) ∧
        T.HintsIn W.core W.fsB W.cellB (fun i => i < 2) (0, T.block W.fsB W.core.loop) ∧
        T.Every (DeadSlot deadList) := by
  intro seed s w hrel hlim hok hbs
  have hA := hW.agree
  obtain ⟨N, L, hcons, hin, hN, hNb, hrelL⟩ :=
    mainCompletePE_deployed hW.runs (mainExactHyp hW.runs) seed s w hrel hlim hok hbs
  have h26 : N ≤ 2 ^ 26 := hNb.trans (deployed_words_le hlim hok)
  set hdr := hdrOf (statementDigest seed s) with hhdr
  have h64 : logMem N < 64 := by have := logMem_le_maxLogMem hN; unfold maxLogMem at this; omega
  have hlow : B1.LowDef (logMem N) (B1.Main.imageOf (logMem N) L hdr).read := fun i hi => by
    rw [MemoryImage.read_gpow h64 _ ⟨i, hi⟩]; rfl
  have hL := B1.Main.memL_imageOf h64 hcons (fun q hq => ⟨(hin q hq).1,
    le_trans (hin q hq).2 (le_two_pow_logMem N)⟩) hdr
  obtain ⟨hh0, hh1⟩ := B1.Main.imageOf_hdr h64 (le_trans (by decide) (twentyThree_le_logMem N)) L hdr
  generalize B1.Main.imageOf (logMem N) L hdr = M at hlow hL hh0 hh1
  have e0 : (1 : K) = Parameters.addressOfIndex 0 := by simp [Parameters.addressOfIndex]
  have e1 : Parameters.g = Parameters.addressOfIndex 1 := by simp [Parameters.addressOfIndex]
  obtain ⟨t0, hn0, hv0, hb0, hp0, ht0, hl0, hc0, hss0, hex0⟩ := hrelL M.read hlow hL (by rw [e0]; exact hh0)
    (by rw [e1]; exact hh1)
  -- the tree with its dead values canonical (`Memory.deadList`) keeps every property
  have hD := deadOk_guest
  set t := t0.canon deadList with htc
  have hn : t.name = _ := (name_canon (D := deadList) t0).trans hn0
  have hv : t.Valid coreProgram M.read [] [] := canon_valid hD t0 hv0
  have hb : t.BufsOk coreProgram := bufsOk_canon hD t0 hv0 hb0
  have hbl : t.block Deployed.fs coreProgram.loop = t0.block Deployed.fs coreProgram.loop := block_canon t0
  have hp := placed_canon hD t0 _ hv0 hp0
  rw [← hbl, ← htc] at hp
  have hl := loadsIn_canon hD t0 _ _ hv0 hl0
  rw [← hbl, ← htc] at hl
  have ht : t.total Deployed.fs = N := (total_canon t0).trans ht0
  have hc : ∀ op, Deployed.cnt t op ≤ ((deployedBudget (vsBoundAt Count.vsWordsOs vkBound)).instrs op).eval
      (work s w) := fun op => by rw [Bridge.cnt_canon hD]; exact hc0 op
  have hss : SameStreams (t.pops coreProgram M.read) (Hints.honestPushes bytecode seed s w) := by
    rw [Bridge.pops_canon hD]; exact hss0
  have hex : t.Every (ExactAt coreProgram M.read) := Bridge.every_exact_canon hD t0 hex0
  have hdead : t.Every (DeadSlot deadList) := every_deadSlot_canon t0
  clear_value t
  have hhi := B1.Main.main_hintsIn ((logMem_le_of_le h26 (by norm_num)).trans (by norm_num)) hn hv hb hp hl
  have hblk : t.block Deployed.fs coreProgram.loop = t.block W.fsB coreProgram.loop := block_eq hA hv
  have htotD := ht
  have htot : t.total W.fsB = N := (total_eq hA hv).symm.trans ht
  subst htot
  have hlog : logMem (t.total W.fsB) ≤ 26 := logMem_le_of_le h26 (by norm_num)
  have ha : ∀ q ∈ t.eqns coreProgram, ∃ i : Fin (2 ^ logMem (t.total W.fsB)),
      q.1 = addressOfIndex i :=
    B1.Main.dischargeAddr (H := W.hdrB) (hdr := hdr) h64 hv hp
      (run_lt hW.runs.fit (htotD.trans_le (le_two_pow_logMem _)))
  rw [hblk] at hp hl hhi
  refine ⟨t, M, ⟨hn, by rw [hW.core]; exact hv, by rw [hW.core]; exact hb, ?_, ?_, hh0, hh1, hN,
    by rw [hW.core]; exact ha, by omega, ?_, ?_⟩, hNb, hc, hss, hex, ?_, hdead⟩
  · rw [hW.core]
    exact (placed_iff hA t _ hv).mp hp
  · rw [hW.core]
    exact (loadsIn_iff hA t _ _ hv).mp hl
  · have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (by norm_num : 26 < 28)
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (twentyThree_le_logMem (t.total W.fsB))
    have := hW.frame
    omega
  · rw [hW.core]
    exact (hintsIn_iff hA t _ _ hv).mp hhi

/-! ## The budget -/

mutual
theorem treeCost_eq_weightV (ω : FnId → Val → ℕ) :
    ∀ t : Tree, treeCost ω t = Deployed.weightV ω t
  | .node f σ bufs kids => by
      rw [treeCost, Deployed.weightV, treeCostKids_eq_weightVKids ω kids]
  | .phantom .. => by rw [treeCost, Deployed.weightV]

theorem treeCostKids_eq_weightVKids (ω : FnId → Val → ℕ) :
    ∀ ks : List Tree, treeCostKids ω ks = Deployed.weightVKids ω ks
  | [] => by rw [treeCostKids, Deployed.weightVKids]
  | k :: ks => by
      rw [treeCostKids, Deployed.weightVKids, treeCost_eq_weightV ω k,
        treeCostKids_eq_weightVKids ω ks]
end

/-- **The world's budget is the deployed count**: when each function costs the deployed count of
its path and the jump tables have `Data.jtSlots` slots, the budget of a run and the jump tables'
`SET`s is `Deployed.cnt`. -/
theorem progCost_eq {κ₀ : ℕ} {W : World κ₀} {keyed : FnId → Bool}
    (hcost : ∀ f σ op, W.fnCost keyed f σ op = Deployed.pathCountN f σ op)
    (hsl : W.slots.size = Deployed.Data.jtSlots) (T : Tree) (op : Opcode) :
    W.progCost keyed T op + prologueOps W op = Deployed.cnt T op := by
  have hω : (fun f σ => W.fnCost keyed f σ op) = fun f σ => Deployed.pathCountN f σ op :=
    funext fun f => funext fun σ => hcost f σ op
  rw [World.progCost, hω, treeCost_eq_weightV, Deployed.cnt, prologueOps, Deployed.jtSets, hsl]

/-- **The world's budget of the re-chosen run is the deployed count of the run.** -/
theorem progCost_reT {κ₀ : ℕ} {W : World κ₀} {keyed : FnId → Bool} (hcore : W.core = coreProgram)
    (hcost : ∀ f σ op, W.fnCost keyed f σ op = Deployed.pathCountN f σ op)
    (hsl : W.slots.size = Deployed.Data.jtSlots) (T : Tree) (ν : ℕ → FnId → Val → V → E)
    (op : Opcode) :
    W.progCost keyed (reT W T ν) op + prologueOps W op = Deployed.cnt T op := by
  rw [progCost_eq hcost hsl, reT, hcore, Deployed.cnt_retemp coreProgram_fresh]

/-- **The instructions within a committed size of `2^30` are within `maxSteps`**: each opcode's
count is at most its table's height, and the committed size charges at least `8` words per row. -/
theorem instrs_le_maxSteps {words : ℕ} {c : Opcode → ℕ} (h : End.sizeOf words c ≤ 2 ^ 30) :
    c .xor + c .mulNative + c .setConstant + c .deref + c .jump + c .keccak ≤
      LeanVM.Prover.Exec.maxSteps := by
  have hp : ∀ op, c op ≤ 2 ^ Nat.clog 2 (c op) := fun op => Nat.le_pow_clog (by norm_num) _
  have hk : 2 ^ Nat.clog 2 (c .keccak) ≤ 2 ^ max (Nat.clog 2 (c .keccak)) 9 :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have := hp .xor; have := hp .mulNative; have := hp .setConstant; have := hp .deref
  have := hp .jump; have := hp .keccak
  have : 1 ≤ 2 ^ guestProgram.logSize := Nat.one_le_two_pow
  dsimp only [End.sizeOf] at h
  rw [show LeanVM.Prover.Exec.maxSteps = 134217728 by decide]
  rw [show (2 : ℕ) ^ 30 = 1073741824 by norm_num] at h
  omega

/-- **The world's budget of the re-chosen run, with the jump tables' `SET`s, is within `maxSteps`**
when the deployed count of the run is within a budget of committed size at most `2^30`. -/
theorem steps_le_maxSteps {κ₀ : ℕ} {W : World κ₀} {keyed : FnId → Bool}
    (hcore : W.core = coreProgram)
    (hcost : ∀ f σ op, W.fnCost keyed f σ op = Deployed.pathCountN f σ op)
    (hsl : W.slots.size = Deployed.Data.jtSlots) {b : End.Budget} {u : End.Work} {T : Tree}
    (hb : b.size u ≤ 2 ^ 30) (hc : ∀ op, Deployed.cnt T op ≤ (b.instrs op).eval u)
    (ν : ℕ → FnId → Val → V → E) :
    W.progCost keyed (reT W T ν) .xor + W.progCost keyed (reT W T ν) .mulNative +
      W.progCost keyed (reT W T ν) .setConstant + W.progCost keyed (reT W T ν) .deref +
      W.progCost keyed (reT W T ν) .jump + W.progCost keyed (reT W T ν) .keccak + W.slots.size ≤
      LeanVM.Prover.Exec.maxSteps := by
  have hm := instrs_le_maxSteps (words := b.words.eval u) (c := fun op => (b.instrs op).eval u) hb
  have e := fun op => progCost_reT (keyed := keyed) hcore hcost hsl T ν op
  have := e .xor; have := e .mulNative; have := e .setConstant; have := e .deref; have := e .jump
  have := e .keccak
  have := hc .xor; have := hc .mulNative; have := hc .setConstant; have := hc .deref
  have := hc .jump; have := hc .keccak
  have p1 : prologueOps W .xor = 0 := by simp [prologueOps]
  have p2 : prologueOps W .mulNative = 0 := by simp [prologueOps]
  have p3 : prologueOps W .setConstant = W.slots.size := by simp [prologueOps]
  have p4 : prologueOps W .deref = 0 := by simp [prologueOps]
  have p5 : prologueOps W .jump = 0 := by simp [prologueOps]
  have p6 : prologueOps W .keccak = 0 := by simp [prologueOps]
  omega

end
end LeanVM.Guest.Budget

/-- info: 'LeanVM.Guest.Budget.guest_run_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.guest_run_hyps

/-- info: 'LeanVM.Guest.Budget.steps_le_maxSteps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Guest.Budget.steps_le_maxSteps

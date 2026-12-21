module

public import ProverAsm.Model.Bus.Balance.ShareEquiv

/-!
# `prove_balance` is the specification's bus phase

On the blocks and owners `layout_of` and `block_owners` build from a layout, with the
specification's leaves, `proveBalance` sends what `busFast` sends (`proveBalance_eq_busFast`):
the fingerprint and the GKR are the same calls; the decomposition's jobs are the memory's three
limbs, then (on the pull side) the memory's and the bytecode's final counts, as the table blocks
own their forms and the claims dedupe the limbs the pull side reads again; the bytecode's share is
`bytecodeShareA` (`proveBytecodeShare_eq`).
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Balance

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

/-! ## The jobs -/

/-- An owned block adds no job. -/
theorem foldl_decomposeStep_owned (lay : LeafLayout) (zeta w : List E) (beta : E)
    (owners : List (Option (Nat × Nat))) (claims : List ColumnClaim) :
    ∀ (L : List (Block × Nat)) (acc : Array BusForm × List (Nat × Nat)),
      (∀ p ∈ L, (owners.getD p.2 none).isSome) →
      (L.foldl (decomposeStep lay zeta w beta owners claims) acc).2 = acc.2
  | [], _, _ => rfl
  | p :: L, acc, h => by
    rw [List.foldl_cons, foldl_decomposeStep_owned lay zeta w beta owners claims L _
      fun q hq ↦ h q (List.mem_cons_of_mem _ hq)]
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h p List.mem_cons_self)
    simp only [decomposeStep, ho]

/-- Every table block of a side is owned. -/
theorem owned_tables (n : Nat) (blocks : List BusBlock) :
    ∀ p ∈ (blocks.map tableBlock).zipIdx n, ((ownersOf n blocks).getD p.2 none).isSome := by
  rintro ⟨x, i⟩ hp
  obtain ⟨hi, hlt, -⟩ := List.mem_zipIdx hp
  simp only [List.length_map] at hlt
  simp [ownersOf, List.getD_eq_getElem?_getD, List.getElem?_append_right, hi,
    List.getElem?_eq_getElem (show i - n < blocks.length by omega)]

/-- No `Public` coordinate adds a job. -/
theorem foldl_coordJob_public (claims : List ColumnClaim) (point : List E) (kappa : Nat) :
    ∀ (l : List Nat) (jobs : List (Nat × Nat)),
      (l.map Coord.publicCol).foldl (coordJob claims point kappa) jobs = jobs
  | [], _ => rfl
  | _ :: l, jobs => foldl_coordJob_public claims point kappa l jobs

/-- The memory's three limbs at `ζ[..logMem]`: the push side's claims. -/
def pushClaims (cols : Array (Array K)) (zeta : List E) (logMem : Nat) : List ColumnClaim :=
  [memory0, memory1, memory2].map fun c ↦
    ⟨c, zeta.take logMem, mleK (cols.getD c #[]) (zeta.take logMem)⟩

theorem pushClaims_values (cols : Array (Array K)) (zeta : List E) (logMem : Nat) :
    (pushClaims cols zeta logMem).map (·.value) =
      [mleK (cols.getD memory0 #[]) (zeta.take logMem), mleK (cols.getD memory1 #[]) (zeta.take logMem),
        mleK (cols.getD memory2 #[]) (zeta.take logMem)] := rfl

/-- The push side's jobs: the memory's three limbs. -/
theorem jobs_push (logMem logBc : Nat) (blocks : List BusBlock) (lay : LeafLayout)
    (zeta w : List E) (beta : E) (forms : Array BusForm) :
    ((frameworkPush logMem logBc ++ blocks.map tableBlock).zipIdx.foldl
      (decomposeStep lay zeta w beta (ownersOf 3 blocks) []) (forms, [])).2 =
        [(memory0, logMem), (memory1, logMem), (memory2, logMem)] := by
  have hl : (frameworkPush logMem logBc).length = 3 := rfl
  rw [List.zipIdx_append, List.foldl_append, hl, Nat.zero_add,
    foldl_decomposeStep_owned _ _ _ _ _ _ _ _ (owned_tables 3 blocks)]
  simp [frameworkPush, bytecodeBlock, Block.full, decomposeStep, ownersOf, coordJob, knownClaim,
    foldl_coordJob_public, memory0, memory1, memory2]

/-- The pull side's jobs, after the push side's claims: the memory's final counts and the
bytecode's; the limbs are claimed already. -/
theorem jobs_pull (logMem logBc : Nat) (blocks : List BusBlock) (lay : LeafLayout)
    (cols : Array (Array K)) (zeta w : List E) (beta : E) (forms : Array BusForm) :
    ((frameworkPull logMem logBc ++ blocks.map tableBlock).zipIdx.foldl
      (decomposeStep lay zeta w beta (ownersOf 3 blocks) (pushClaims cols zeta logMem))
        (forms, [])).2 = [(memoryFinalCounters, logMem), (bytecodeFinalCounters, logBc)] := by
  have hl : (frameworkPull logMem logBc).length = 3 := rfl
  rw [List.zipIdx_append, List.foldl_append, hl, Nat.zero_add,
    foldl_decomposeStep_owned _ _ _ _ _ _ _ _ (owned_tables 3 blocks)]
  simp [frameworkPull, bytecodeBlock, Block.full, decomposeStep, ownersOf, coordJob, knownClaim,
    pushClaims, foldl_coordJob_public, memory0, memory1, memory2,
    memoryFinalCounters, bytecodeFinalCounters]

/-- The count side has no job. -/
theorem jobs_count (blocks : List BusBlock) (lay : LeafLayout) (zeta w : List E) (beta : E)
    (claims : List ColumnClaim) (forms : Array BusForm) :
    ((blocks.map tableBlock).zipIdx.foldl (decomposeStep lay zeta w beta (ownersOf 0 blocks) claims)
      (forms, [])).2 = [] :=
  foldl_decomposeStep_owned _ _ _ _ _ _ _ _ (owned_tables 0 blocks)

/-! ## The sides -/

theorem decompose_push (logMem logBc : Nat) (blocks : List BusBlock) (lay : LeafLayout)
    (cols : Array (Array K)) (zeta w : List E) (beta : E) (forms : Array BusForm) :
    ∃ F, decomposeProve (frameworkPush logMem logBc ++ blocks.map tableBlock) lay cols zeta w beta
      (ownersOf 3 blocks) forms [] =
        (Script.sendList ((pushClaims cols zeta logMem).map (·.value))).bind fun _ ↦
          .ret (F, pushClaims cols zeta logMem) := by
  simp only [decomposeProve, jobs_push]
  exact ⟨_, rfl⟩

theorem decompose_pull (logMem logBc : Nat) (blocks : List BusBlock) (lay : LeafLayout)
    (cols : Array (Array K)) (zeta w : List E) (beta : E) (forms : Array BusForm) :
    ∃ F, decomposeProve (frameworkPull logMem logBc ++ blocks.map tableBlock) lay cols zeta w beta
      (ownersOf 3 blocks) forms (pushClaims cols zeta logMem) =
        (Script.sendE (mleK (cols.getD memoryFinalCounters #[]) (zeta.take logMem))).bind fun _ ↦
        (Script.sendE (mleK (cols.getD bytecodeFinalCounters #[]) (zeta.take logBc))).bind fun _ ↦
          .ret (F, pushClaims cols zeta logMem ++
            [⟨memoryFinalCounters, zeta.take logMem,
                mleK (cols.getD memoryFinalCounters #[]) (zeta.take logMem)⟩,
              ⟨bytecodeFinalCounters, zeta.take logBc,
                mleK (cols.getD bytecodeFinalCounters #[]) (zeta.take logBc)⟩]) := by
  simp only [decomposeProve, jobs_pull]
  exact ⟨_, rfl⟩

theorem decompose_count (blocks : List BusBlock) (lay : LeafLayout) (cols : Array (Array K))
    (zeta w : List E) (beta : E) (forms : Array BusForm) (claims : List ColumnClaim) :
    decomposeProve (blocks.map tableBlock) lay cols zeta w beta (ownersOf 0 blocks) forms claims =
      .ret (((blocks.map tableBlock).zipIdx.foldl
        (decomposeStep lay zeta w beta (ownersOf 0 blocks) claims) (forms, [])).1, claims) := by
  simp only [decomposeProve, jobs_count]
  rfl

/-! ## The phase -/

/-- The push side's depth is the specification's. -/
theorem layout_mu (logMem logBc : Nat) (blocks : List BusBlock) :
    (layout (frameworkPush logMem logBc ++ blocks.map tableBlock)).mu =
      (busLayout [0, logMem, logBc] blocks).depth := by
  simp [layout, busLayout, frameworkPush, bytecodeBlock, Block.full, tableBlock, Function.comp_def]

/-- **`prove_balance` is the bus phase.** On the framework's and the tables' blocks of `layout`
(`layout_of`), their owners (`block_owners`) and the tables' spans, with the specification's
leaves, the model sends what `busFast` sends, for a stacked bytecode of sixteen slots of
`2^logBytecode` words whose first three slots (the separator's, the index's and the count's) are
zero. -/
theorem proveBalance_eq_busFast (layout : Layout) (cols : Array (Array K))
    (hsize : layout.bytecode.length = 2 ^ layout.logBytecode * 2 ^ busBits)
    (hzero : ∀ i < 3 * 2 ^ layout.logBytecode, layout.bytecode.getD i 0 = 0) :
    (proveBalance (frameworkPush layout.logMemory layout.logBytecode ++ layout.push.map tableBlock)
      (frameworkPull layout.logMemory layout.logBytecode ++ layout.pull.map tableBlock)
      (layout.count.map tableBlock) cols layout.bytecode.toArray
      [ownersOf 3 layout.push, ownersOf 3 layout.pull, ownersOf 0 layout.count] tableSpans
      (specLeaves layout cols)).bind (fun _ ↦ .ret ()) = busFast layout cols := by
  unfold proveBalance busFast
  simp only [script_bind_assoc, layout_mu]
  refine sampleN_bind_congr _ _ _ fun w hw ↦ ?_
  simp only [sampleE_bind]
  refine congrArg Script.sample (funext fun beta ↦ ?_)
  refine congrArg _ (funext fun g ↦ ?_)
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  let forms0 : Array BusForm := (tableSpans.map fun t ↦ BusForm.new t.2).toArray
  obtain ⟨F0, h0⟩ := decompose_push layout.logMemory layout.logBytecode layout.push
    (Balance.layout (frameworkPush layout.logMemory layout.logBytecode ++ layout.push.map tableBlock))
    cols g.2.1 w beta forms0
  obtain ⟨F1, h1⟩ := decompose_pull layout.logMemory layout.logBytecode layout.pull
    (Balance.layout (frameworkPull layout.logMemory layout.logBytecode ++ layout.pull.map tableBlock))
    cols g.2.1 w beta forms0
  rw [h0, script_bind_assoc, script_ret_bind, h1]
  simp only [script_bind_assoc]
  rw [script_ret_bind, decompose_count, script_ret_bind, script_ret_bind,
    proveBytecodeShare_eq _ _ _ _ _ _ hw hsize hzero, script_bind_ret_unit, pushClaims_values]

end ProverAsm.Model.Bus.Balance

end

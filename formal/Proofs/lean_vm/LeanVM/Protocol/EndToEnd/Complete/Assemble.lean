/-
  LeanVM.Protocol.EndToEnd.Complete.Assemble

  The honest run of the whole verifier program assembled from honest phases: the announcement,
  the stack's commitment, the bus, the table sumcheck, the public input, the Keccak reduction, ring
  switching and the stacked opening, each following its sub-program to true data, compose into a
  run that accepts, the bytecode's value checked last.

  The honest prover of the verifier program's first two steps: it announces the sizes and the
  rate, which pass every check of `readAnnouncedSizes` and give the verifier's layout, and commits
  the stack's word.
-/

module

public import LeanVM.Protocol.Verifier.Claims
public import LeanVM.Protocol.EndToEnd.Complete.Public
public import LeanVM.Protocol.EndToEnd.Complete.Facts
public import LeanVM.Protocol.EndToEnd.Complete.KeccakVirt
import LeanVM.Protocol.Whir.Complete.OpeningProof
public import LeanVM.Protocol.Whir.Complete.Opening
public import LeanVM.Protocol.EndToEnd.Front.LayoutSizes
import LeanVM.Core.Value.Tower
import LeanVM.Facts.LayoutNumbers

/-!
# The announced sizes and the commitment

Steps 1 and 2 of `verify_execution` (`readAnnouncedSizes`, `commitStack`;
`crates/verifier/src/lib.rs`). The honest prover sends the eight
scalars `announce s ρ` (`Front.announce`: the memory's log-size, the six tables' row counts, then
the WHIR rate, each the scalar `E::new(n, 0)`), then the stack's level-0 word.

* `follows_readSizes`: for sizes admissible for the program and a valid rate, every `require` of
  `readAnnouncedSizes` passes, and it returns `(verifierLayout prog s, ρ)`: the converse of
  `Front.readSizes_ret_sizes`.
* `whirAdmissible`: the stack's size and the rate are in WHIR's window, so the opening's
  completeness (`Whir.Complete.follows_commitStack`, `follows_verifyStackedOpening`) applies at
  the verifier's layout.
* `ZeroPastBlocks`: a stack that holds zeros past its blocks, as a witness's does
  (`zeroPastBlocks_stackOf`), so past the layout's committed lanes, which the opening reads as
  zero; `follows_commitStack_leanIsa`: the stack's word of those lanes follows `commitStack`.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Prover (Script)

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Complete
open LeanVM.Core.Value (eOfNat_limb_one eOfNat_limb_two kToNat_eOfNat)

@[expose] public section

/-! ## The announced scalars -/

/-- **The honest announcement passes `readAnnouncedSizes`.** For sizes admissible for the program
and a valid rate, the honest prover's scalars pass every check, and `readAnnouncedSizes`
returns the verifier's layout at the sizes, and the rate. -/
theorem follows_readSizes (prog : LeanIsaProgram) {s : Sizes} (hs : s.Admissible prog) {ρ : ℕ}
    (hρ : validRate ρ) (cs : Commits) :
    Follows (fun cs' _ b ↦ cs' = cs ∧ b = (verifierLayout prog s, ρ))
      (Script.sendList (announce s ρ)) (readAnnouncedSizes (bytecodeWords prog)) cs := by
  obtain ⟨h1, h2, h3, h5⟩ := hs
  have hlen : (announce s ρ).length = 2 + tables.length := by
    simp [announce, tables]
  unfold readAnnouncedSizes
  simp only [VerifierProgram.bind_eq]
  rw [← hlen, ← Script.bind_ret (Script.sendList (announce s ρ))]
  refine Follows.bind (fun cs' _ b hb ↦ ?_) _ _ _ (Follows.sendList_readN cs _)
  obtain ⟨rfl, rfl⟩ := hb
  have hlimbs : ((announce s ρ).all fun value ↦ decide (value.limb 1 = 0 ∧ value.limb 2 = 0)) =
      true := by
    simp [announce, eOfNat_limb_one, eOfNat_limb_two]
  have hmem : s.logMem < 2 ^ 64 := by
    have : s.logMem ≤ 30 := h2
    omega
  have hhead : kToNat (((announce s ρ).headD 0).limb 0) = s.logMem := by
    simp only [announce, List.cons_append, List.map_cons, List.headD_cons]
    exact kToNat_eOfNat hmem
  have hlast : kToNat (((announce s ρ).getLastD 0).limb 0) = ρ := by
    simp only [announce, List.map_cons, List.map_append, List.map_nil, List.cons_append]
    rw [List.getLastD_eq_getLast?, List.getLast?_cons, List.getLast?_append]
    simp only [List.getLast?_singleton, Option.some_or, Option.getD_some]
    exact kToNat_eOfNat (by have := hρ.2; omega)
  have htab : (((announce s ρ).drop 1).take tables.length).map (fun value ↦ kToNat (value.limb 0))
      = tableRows s := by
    have ht : tables.length = 6 := rfl
    simp only [announce, ht, List.cons_append, List.map_cons, List.drop_succ_cons, List.drop_zero,
      List.map_append, List.map_nil, tableRows, List.ofFn_succ, List.ofFn_zero]
    simp only [List.nil_append, List.take_succ_cons, List.take_zero,
      List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have hτ : ∀ j, kToNat ((eOfNat (s.rows j)).limb 0) = s.rows j := fun j ↦
      kToNat_eOfNat (lt_of_le_of_lt (h3 j) (by decide))
    exact ⟨hτ 0, hτ 1, hτ 2, hτ 3, hτ 4, hτ 5⟩
  have hok : LayoutOk s := ⟨h1, h2, h3⟩
  have hb := buildLayout_eq prog s
  simp only [hok, ↓reduceIte] at hb
  have hwin : Whir.minLogStack ≤ (verifierLayout prog s).stackLog ∧
      (verifierLayout prog s).stackLog ≤ Whir.maxLogStack := by
    rw [stackLog_verifierLayout]
    exact ⟨le_max_right _ _, h5⟩
  simp only [VerifierProgram.require, hlimbs, ↓reduceIte, VerifierProgram.ret_bind, hlast, hhead,
      htab, hb,
    Verifier.liftOption, hwin, and_self, VerifierProgram.pure_eq]
  simp only [show 1 ≤ ρ ∧ ρ ≤ 4 from hρ, and_self, ↓reduceIte, VerifierProgram.ret_bind]
  exact ⟨rfl, rfl⟩

/-- The stack's size and an admissible rate are in WHIR's window. -/
theorem whirAdmissible (prog : LeanIsaProgram) {s : Sizes} (hs : s.Admissible prog) {ρ : ℕ}
    (hρ : validRate ρ) : Whir.Admissible (leanIsaμ prog s) ρ :=
  ⟨le_max_right _ _, hs.2.2.2, hρ.1, hρ.2⟩

/-! ## The commitment -/

/-- The stack holds zeros past its blocks: the cells the committed lanes leave out. -/
def ZeroPastBlocks (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s)) : Prop :=
  ∀ x, (blocks prog s).total ≤ x → q.values.getD x 0 = 0

/-- A witness's stack holds zeros past its blocks. -/
theorem zeroPastBlocks_stackOf {prog : LeanIsaProgram} {s : Sizes} {κ : ℕ}
    (w : Air.Flat.EnsembleWitness (Arithmetization.leanIsaEnsemble prog κ)) :
    ZeroPastBlocks prog s (stackOf prog s w) := by
  intro x hx
  by_cases h : x < 2 ^ leanIsaμ prog s
  · simp only [stackOf, Blocks.stackColumn, Vector.getD, Array.getD, Vector.size_toArray, h,
      ↓reduceDIte]
    exact (blocks prog s).stackAt_getElem_of_total_le _ 0 h hx
  · simp [Vector.getD, h]

/-- **The honest commitment follows `commitStack`** at the layout's committed lanes. -/
theorem follows_commitStack_leanIsa (prog : LeanIsaProgram) {s : Sizes} (hs : s.Admissible prog)
    {ρ : ℕ} (hρ : validRate ρ) (q : Column (leanIsaμ prog s)) (cs : Commits) :
    Follows (fun cs' _ _ ↦ cs' = cs ++
        [stackCommit (leanIsaμ prog s) ρ (verifierLayout prog s).stackLanes q])
      (Script.commitS (stackWord (leanIsaμ prog s) ρ (verifierLayout prog s).stackLanes q))
      (commitStack (leanIsaμ prog s) ρ (verifierLayout prog s).stackLanes) cs :=
  follows_commitStack (whirAdmissible prog hs hρ) q cs

/-- A stack that holds zeros past its blocks holds zeros past the layout's committed lanes. -/
theorem zeroPastLanes {prog : LeanIsaProgram} {s : Sizes} {q : Column (leanIsaμ prog s)}
    (hz : ZeroPastBlocks prog s q) :
    ∀ x, (verifierLayout prog s).stackLanes * 2 ^ (leanIsaμ prog s - laneBits) ≤ x →
      q.values.getD x 0 = 0 :=
  fun x hx ↦ hz x ((total_le_stackLanes_mul prog s).trans hx)

/-! ## The commitment's out-of-domain sample -/

/-- The stack's multilinear extension at `z`: the value the out-of-domain claim holds. -/
noncomputable def oodValue {μ : ℕ} (q : Column μ) (z : List E) : E :=
  ∑ x : Fin (2 ^ μ), eqEval z (boolPoint μ x) * ofK (q.values.getD x 0)

/-- **The honest prover of the commitment's out-of-domain sample** (`readOod`; `ood_sample`,
`crates/pcs/src/ood.rs`): receive the point `z` of the stack's variables,
send the stack's extension there; return the program's claim. -/
noncomputable def hOod {μ : ℕ} (q : Column μ) : Script StackClaim :=
  (Script.sampleN μ).bind fun z ↦
  (Script.sendE (oodValue q z)).bind fun _ ↦
  .ret (fun x ↦ eqEval z x, oodValue q z)

/-- **Completeness of the out-of-domain sample.** The honest prover follows `readOod`, and the
claim the program returns holds of the stack with a multilinear weight. -/
theorem follows_readOod {μ : ℕ} (q : Column μ) (cs : Commits) :
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ StackClaim.Holds μ b q ∧ IsMultilinearFn μ b.1)
      (hOod q) (readOod μ) cs := by
  unfold hOod readOod
  simp only [VerifierProgram.bind_eq]
  refine Follows.bind (fun cs₁ z z' h ↦ ?_) _ _ _ (Follows.sampleN_sampleN cs μ)
  obtain ⟨rfl, rfl, hl⟩ := h
  refine Follows.bind (fun cs₂ _ v h ↦ ?_) _ _ _ (Follows.sendE_readE _ cs₁)
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, ?_⟩
  have := isMultilinearFn_eqEval z
  rwa [hl] at this

end
end LeanVM.Protocol.EndToEnd.Complete

/-!
# Assembling the honest run

`verifyExecution` (`LeanVM.Protocol.Verifier`, `crates/verifier/src/lib.rs`) is a sequence of phases. Its honest prover is the
sequence of the phases' honest scripts (`honestRun`), and the simulation composes along `bind`
(`Follows.bind`), each phase handing the next the facts it needs:

| phase | honest script | fact handed on |
| --- | --- | --- |
| `readAnnouncedSizes` | `announce s ρ` | the layout is `verifierLayout prog s`, the rate `ρ` |
| `commitStack` | the stack's word of the committed lanes | the commitments are `[stackCommit μ ρ lanes q]` |
| `readOod` | `hOod` | the out-of-domain claim holds and is multilinear |
| `verifyBusBalance` | `Phases.bus` | `BusGood`; its claims are on the framework's columns |
| `tablePhase` | `Phases.table` | the claims are true, the virtual columns' the honest ones |
| `publicInputPhase` | `hPub` | the claims are true, on the memory columns |
| `keccakPhase` | `Phases.keccak` | true claims on no virtual column, the true slices of `q_keccak` |
| `ringSwitch` | `Phases.ring` | the ring-switching claim holds and is multilinear |
| `verifyStackedOpening` | `Whir.Complete.honestOpening` | accepts (`openingComplete`) |
| `computedBytecodeValue` | nothing | holds (`BusGood.bytecodeValue`) |

`Phases` packages the four phase scripts whose proofs live in their own modules, and
`Phases.Honest` their simulation statements; `follows_verifyExecution` composes them with the
proved steps (`follows_readSizes`, `follows_commitStack_leanIsa`, `follows_readOod`,
`follows_publicInputPhase`, `follows_verifyStackedOpening`). The stacked opening's completeness is
`Whir.Complete.openingComplete` (`Whir.Complete.OpeningProof`); the opening receives
at most `maxStackedClaims` claims (counted in `follows_verifyExecution`). The bus's and the public
input's claims are on the framework's columns whatever the run (`retOK_busColumns`,
`retOK_publicColumns`, through `follows_retOK`), so the claims on the virtual columns the Keccak
phase checks are the table's. Between the commitment and
the opening no phase commits, so the opening runs from the commitments `[stackCommit μ ρ lanes q]`
it needs, the stack zero past the committed lanes.
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Prover (Script)

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Complete

@[expose] public section

/-- The four phase scripts whose simulations are proved in their own modules: the bus, the table
sumcheck, the Keccak phase and ring switching. -/
structure Phases where
  /-- The bus phase. -/
  bus : Script BusResult
  /-- The table sumcheck, from the bus's result. -/
  table : BusResult → Script (List Verifier.ColumnClaim)
  /-- The Keccak phase, from the claims so far. -/
  keccak : List Verifier.ColumnClaim → Script (List Verifier.ColumnClaim × List E × List E)
  /-- Ring switching, from the Keccak phase's point and slices. -/
  ring : List E → List E → Script (E × (List E → E))

/-- **The phases are honest** for the stack `q`: each follows its sub-program of the verifier
program, at the verifier's layout, to true data. -/
structure Phases.Honest (prog : LeanIsaProgram) (s : Sizes) (q : Column (leanIsaμ prog s))
    (P : Phases) : Prop where
  /-- The bus phase ends in a true result. -/
  bus : ∀ cs, Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ BusGood prog s q b) P.bus
    (verifyBusBalance (verifierLayout prog s)) cs
  /-- The table sumcheck, from a true bus result, ends in true claims, its claims on the virtual
  columns the honest ones. -/
  table : ∀ bus, BusGood prog s q bus → ∀ cs,
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧ TrueClaims prog s q b ∧
        ∃ tc, b = bus.claims ++ tc ∧ tc.length = lit% nTableCols ∧ ∃ z : Vector E (s.τ 5),
          tc.filter (fun c ↦ c.column ∈ keccakVirtualColumns) = honestVirt prog s q z)
      (P.table bus) (tablePhaseClaims (verifierLayout prog s) bus) cs
  /-- The Keccak phase, from true claims whose virtual claims are the honest ones, ends in true
  claims on no virtual column and the true slices of `q_keccak`. -/
  keccak : ∀ claims, TrueClaims prog s q claims → ∀ z : Vector E (s.τ 5),
    virtOf claims = honestVirt prog s q z → ∀ cs,
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧
        (∀ c ∈ b.1, TrueClaim prog s q c ∧ c.column ∉ keccakVirtualColumns) ∧
        KeccakGkr.slicesTrue (s.τ 5) (qkH prog s q) b.2.1 b.2.2 ∧ b.1.length ≤ claims.length)
      (P.keccak claims) (keccakPhaseClaims (verifierLayout prog s) claims) cs
  /-- Ring switching, from the true slices, ends in a true multilinear claim. -/
  ring : ∀ r : List E × List E, KeccakGkr.slicesTrue (s.τ 5) (qkH prog s q) r.1 r.2 → ∀ cs,
    Follows (fun cs' a b ↦ cs' = cs ∧ a = b ∧
        StackClaim.Holds (leanIsaμ prog s) (ringSwitchClaim (verifierLayout prog s) b.1 b.2) q ∧
        IsMultilinearFn (leanIsaμ prog s) (ringSwitchClaim (verifierLayout prog s) b.1 b.2).1)
      (P.ring r.1 r.2) (ringSwitch r.1 r.2) cs

/-- The claims the opening receives from the honest run: the ring-switching claim, the column
claims, then the commitment's out-of-domain claim. -/
def openingClaims (prog : LeanIsaProgram) (s : Sizes) (rs : E × (List E → E))
    (claims : List Verifier.ColumnClaim) (ood : StackClaim) : List StackClaim :=
  ringSwitchClaim (verifierLayout prog s) rs.1 rs.2 ::
    claims.map (·.stackClaim (verifierLayout prog s)) ++ [ood]

/-- **The honest run of `verify_execution`**: announce, commit, take the commitment's
out-of-domain sample, then the phases in order, then the stacked opening of every claim the run
accumulated. The bytecode's check, last, takes no move. -/
noncomputable def honestRun (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ) (q : Column (leanIsaμ
    prog s))
    (P : Phases) : Script Unit :=
  (Script.sendList (announce s ρ)).bind fun _ ↦
  (Script.commitS (stackWord (leanIsaμ prog s) ρ (verifierLayout prog s).stackLanes q)).bind fun _ ↦
  (hOod q).bind fun ood ↦
  P.bus.bind fun bus ↦
  (P.table bus).bind fun claims ↦
  (hPub prog s q).bind fun pub ↦
  (P.keccak (claims ++ pub)).bind fun kr ↦
  (P.ring kr.2.1 kr.2.2).bind fun rs ↦
  honestOpening (leanIsaμ prog s) ρ q (openingClaims prog s rs kr.1 ood)

/-- **The honest run follows `verify_execution`.** For sizes admissible for the program, a valid
rate, a stack satisfying `M3Holds` of the leanISA instance and zero past its blocks, honest phases
and the stacked opening's completeness, the honest run follows the verifier program from no
commitment: every `require` passes, whatever the challenges. -/
theorem follows_verifyExecution {prog : LeanIsaProgram} {s : Sizes}
    {input : PublicInput} {ρ : ℕ} {q : Column (leanIsaμ prog s)} (hs : s.Admissible prog)
    (hρ : validRate ρ) (hq : M3Holds (inst prog s) input q) (hzero : ZeroPastBlocks prog s q)
    (P : Phases) (hP : P.Honest prog s q) :
    Follows (fun _ _ _ ↦ True) (honestRun prog s ρ q P)
      (verifyExecutionClaims computedBytecodeValue (bytecodeWords prog) (publicInputDigest input))
          [] := by
  have hadm := whirAdmissible prog hs hρ
  unfold verifyExecutionClaims honestRun
  simp only [VerifierProgram.bind_eq]
  refine Follows.bind (fun cs₁ _ b hb ↦ ?_) _ _ _ (follows_readSizes prog hs hρ [])
  obtain ⟨rfl, rfl⟩ := hb
  simp only [stackLog_verifierLayout]
  refine Follows.bind (fun cs₂ _ _ hc ↦ ?_) _ _ _ (follows_commitStack_leanIsa prog hs hρ q [])
  subst hc
  refine Follows.bind (fun cs₂' ood ood' hc ↦ ?_) _ _ _ (follows_readOod q _)
  obtain ⟨rfl, rfl, hoh, hom⟩ := hc
  refine Follows.bind (fun cs₃ bus bus' hb ↦ ?_) _ _ _
    (follows_retOK _ _ _ (hP.bus _) (retOK_busColumns _))
  obtain ⟨⟨rfl, rfl, hbus⟩, hbcol⟩ := hb
  refine Follows.bind (fun cs₄ cl cl' hc ↦ ?_) _ _ _ (hP.table bus hbus _)
  obtain ⟨rfl, rfl, htab, tc, rfl, htc, z, hz⟩ := hc
  refine Follows.bind (fun cs₅ pub pub' hc ↦ ?_) _ _ _
    (follows_retOK _ _ _ (follows_publicInputPhase hq _) (retOK_publicColumns _ _))
  obtain ⟨⟨rfl, rfl, hpub, hpl⟩, hpcol⟩ := hc
  refine Follows.bind (fun cs₆ kr kr' hc ↦ ?_) _ _ _
    (hP.keccak _ (trueClaims_append htab hpub) z
      (virtOf_honest prog s q (fun c hc ↦ (hbcol c hc).trans (by norm_num))
        (fun c hc ↦ (hpcol c hc).trans (by norm_num)) z hz) _)
  obtain ⟨rfl, rfl, hkc, hsl, hkl⟩ := hc
  refine Follows.bind (fun cs₇ rs rs' hc ↦ ?_) _ _ _ (hP.ring (kr.2.1, kr.2.2) hsl _)
  obtain ⟨rfl, rfl, hrh, hrm⟩ := hc
  rw [← Script.bind_ret (honestOpening _ _ _ _)]
  refine Follows.bind (fun _ _ _ _ ↦ Follows.ret_require hbus.bytecodeValue.symm trivial) _ _ _
    (follows_verifyStackedOpening Whir.Complete.openingComplete hadm (stackLanes_le prog s) q
      (zeroPastLanes hzero) _ ?_ ?_ ?_)
  · have hl : (openingClaims prog s rs kr.1 ood).length = kr.1.length + 2 := by
      simp [openingClaims]
    rw [hl]
    simp only [List.length_append, hbus.claims_length, htc, hpl] at hkl
    simp only [maxStackedClaims]
    omega
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hrh
      · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hc
        exact (hkc cl hcl).1.holds (hkc cl hcl).2
    · rw [List.mem_singleton.mp hc]
      exact hoh
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hrm
      · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hc
        exact (hkc cl hcl).1.multilinear (hkc cl hcl).2
    · rw [List.mem_singleton.mp hc]
      exact hom

/-! ## The whole program -/

/-- The honest prover of the whole verifier program: the honest run, then accept. -/
noncomputable def honestProver (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ) (q : Column (leanIsaμ
    prog s))
    (P : Phases) : Script Unit :=
  honestRun prog s ρ q P >>= fun _ ↦ Script.ret ()

/-- The honest strategy: the replay of the honest prover from the empty history. -/
noncomputable def honestStrategy (prog : LeanIsaProgram) (s : Sizes) (ρ : ℕ)
    (q : Column (leanIsaμ prog s)) (P : Phases) : Strategy :=
  Strategy.ofScript (honestProver prog s ρ q P) 0

private theorem follows_ret {R : Commits → Unit → Bool → Prop} {cs : Commits} {a : Unit} {b : Bool}
    (h : R cs a b) : Follows R (.ret a) (.ret b) cs := h

attribute [local irreducible] Follows in
/-- The honest prover follows `leanVmVerifierProgram` to `true`. -/
theorem follows_leanVmProgram {prog : LeanIsaProgram} {s : Sizes}
    {input : PublicInput} {ρ : ℕ}
    {q : Column (leanIsaμ prog s)} (hs : s.Admissible prog) (hρ : validRate ρ)
    (hq : M3Holds (inst prog s) input q) (hz : ZeroPastBlocks prog s q) (P : Phases)
    (hP : P.Honest prog s q) :
    Follows (fun _ _ b ↦ b = true) (honestProver prog s ρ q P)
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) [] := by
  rw [leanVmProgram_eq]
  exact Follows.bind_of (follows_verifyExecution hs hρ hq hz P hP) fun _ _ _ _ ↦ follows_ret rfl

/-- **The honest strategy wins every interactive run** of the verifier program, its run shaped,
from honest phases. -/
theorem runI_leanVmProgram_of {prog : LeanIsaProgram} {s : Sizes}
    {input : PublicInput} {ρ : ℕ}
    {q : Column (leanIsaμ prog s)} (hs : s.Admissible prog) (hρ : validRate ρ)
    (hq : M3Holds (inst prog s) input q) (hz : ZeroPastBlocks prog s q) (P : Phases)
    (hP : P.Honest prog s q) (chal : List Ev → E) :
    runI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (honestStrategy prog s ρ q P) chal = some true ∧
      shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input))
        (honestStrategy prog s ρ q P) chal := by
  unfold runI shapedI
  -- No local of type `ShapedFrom …`: under 4.35 the elaborator and the linters would unfold the run.
  have h := runFrom_of_follows' (h₀ := []) (H := honestProver prog s ρ q P)
    (honestStrategy prog s ρ q P) chal (ofScript_agrees (honestProver prog s ρ q P) [])
    (follows_leanVmProgram hs hρ hq hz P hP)
  refine ⟨?_, by with_reducible exact h.2⟩
  obtain ⟨b, hb, -, -, hbt⟩ := h.1
  rw [← hbt]
  with_reducible exact hb

end
end LeanVM.Protocol.EndToEnd.Complete

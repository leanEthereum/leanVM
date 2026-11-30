/-
  LeanVM.FvEntry.PhasesHonestSteps

  Each of the honest prover's nine phases, run beside the verifier's phase, ends together with its
  script, unless a proof of work finds no nonce.
-/

module

public import LeanVM.FvEntry.PhasesHonestLock
public import LeanVM.Prover.Assemble
public import LeanVM.Protocol.EndToEnd.Complete.Theorem
public import LeanVM.Protocol.Whir.Complete.OpeningProof

/-!
# The honest phases, one by one

`PhaseEnds o Q`: the phase run `o` finds no nonce for a proof of work, or ends together with its
script, `.done a (some (.ret b)) σ'`, with `Q a b σ'`.

`HonestData prog input s q W ρ`: what the honest run needs (admissible sizes, a valid rate, an
honest stack, the executable data `W` the specification's), from a valid execution within the cap
by `honestData_of`.

One lemma per phase (`ends_announce`, `ends_commit`, `ends_ood`, `ends_bus`, `ends_table`,
`ends_pub`, `ends_keccak`, `ends_ring`, `ends_opening`), each from `phaseRun_lock` with the phase's
simulations as `corr_honestScript` and `follows_verifyExecution` compose them: the honest script's
phase makes the moves of the specification's (`Corr`), which follows the verifier's phase
(`Follows`). Each says what the next phases need: the verifier's value is the script's (for the
phases run beside the verifier's, `phaseRun_alongside_eq`), its facts, and the state's trees, which
after the commitment are the stack's.
-/

@[expose] public section

namespace LeanVM.FvEntry.Phases

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete
open LeanVM.Protocol.Whir.Complete LeanVM.Prover

/-- A phase run that finds no nonce, or ends together with its script, its ends satisfying `Q`. -/
def PhaseEnds {α β : Type} (o : Id (Option (PhaseEnd α β))) (Q : α → β → PState → Prop) : Prop :=
  o = pure none ∨ ∃ a b σ', o = pure (some (.done a (some (.ret b)) σ')) ∧ Q a b σ'

section Lock

variable (F : KeccakState → Id KeccakState) (fuel : ℕ)

theorem ends_of_lock {α β γ : Type} {Rc : γ → α → Prop} {Rf : Commits → α → β → Prop}
    {S : Script γ} {H : Script α} {P : VerifierProgram β} {cs : Commits} {σ : PState}
    {Q : β → γ → PState → Prop} (hc : Corr Rc S H) (hf : Follows Rf H P cs)
    (ht : TreesAgree σ.trees cs)
    (hQ : ∀ a b σ' h cs', Rc b h → Rf cs' h a → TreesAgree σ'.trees cs' → Q a b σ') :
    PhaseEnds (phaseRun F fuel P (some S) σ) Q := by
  rcases phaseRun_lock F fuel S H P cs σ hc hf ht with h | ⟨a, b, σ', h, hh, cs', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨a, b, σ', h, hQ a b σ' hh cs' h1 h2 h3⟩

/-- A phase run beside `Script.alongside P S`: the verifier's value is the script's. -/
theorem ends_of_lock_alongside {α β γ : Type} [Inhabited β] {Rc : β → α → Prop}
    {Rf : Commits → α → β → Prop} {S : Script γ} {H : Script α} {P : VerifierProgram β}
    {cs : Commits} {σ : PState} {Q : β → β → PState → Prop}
    (hc : Corr Rc (Script.alongside P S) H) (hf : Follows Rf H P cs) (ht : TreesAgree σ.trees cs)
    (hQ : ∀ b σ' h cs', Rf cs' h b → TreesAgree σ'.trees cs' → Q b b σ') :
    PhaseEnds (phaseRun F fuel P (some (Script.alongside P S)) σ) Q := by
  rcases phaseRun_lock F fuel _ H P cs σ hc hf ht with h | ⟨a, b, σ', h, hh, cs', -, h2, h3⟩
  · exact Or.inl h
  · obtain rfl := phaseRun_alongside_eq F fuel P S σ σ' a b h
    exact Or.inr ⟨a, a, σ', h, hQ a σ' hh cs' h2 h3⟩

end Lock

/-- **What the honest run needs**: admissible sizes, a valid rate, a stack satisfying `M3Honest`,
and the executable data the specification's at the sizes and the stack. -/
structure HonestData (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes)
    (q : Column (leanIsaμ prog s)) (W : Witness) (ρ : ℕ) : Prop where
  adm : s.Admissible prog
  rate : validRate ρ
  honest : M3Honest (inst prog s) input q
  layout : W.layout = verifierLayout prog s
  cols : ColsOk prog s q W.cols
  stack : W.stack = q.values.toArray
  announce : W.announce ρ = announce s ρ

theorem honestData_of {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30) {ρ : ℕ}
    (hρ : validRate ρ) {W : Witness} (hW : WitnessSpec prog input t W) :
    HonestData prog input (traceSizes prog input t)
      (stackOf prog (traceSizes prog input t) (traceWitness prog input t)) W ρ := by
  obtain ⟨⟨-, hw, hs, hadm, -⟩, -⟩ := childFor_trace hv hcap hρ
  exact ⟨hadm, hρ, m3Honest_stackOf hw hs, hW.layout, hW.cols, hW.stack, hW.announce ρ⟩

/-- The out-of-domain claim of the script's point and value. -/
def scriptOod (o : List E × E) : StackClaim := (fun x ↦ eqEval o.1 x, o.2)

/-- Ring switching's target and weight, of the script's result. -/
def ringValue (r : RingOut) : E × (List E → E) :=
  (r.target, fun rPrime ↦ ringWeight r.point rPrime (Protocol.Ring.ringCoefficients r.f r.g))

section Phases

/- The scripts are kept folded: a failed match must not evaluate them. -/
attribute [local irreducible] Corr Follows Script.bind Script.NoQuery Script.alongside hBus hTable
  hPub hKeccakPhase hRing honestOpening busFast tableFast KeccakGkr.keccakPhaseProve ringFast
  openingFast hOod oodFast

variable (F : KeccakState → Id KeccakState) (fuel : ℕ)
variable {prog : LeanIsaProgram} {input : PublicInput} {s : Sizes} {q : Column (leanIsaμ prog s)}
variable {W : Witness} {ρ : ℕ}

theorem HonestData.mu_le (hd : HonestData prog input s q W ρ) : leanIsaμ prog s ≤ 64 := by
  have := hd.adm.2.2.2; unfold maxMu at this; omega

theorem HonestData.layoutOk (hd : HonestData prog input s q W ρ) :
    Claims.LayoutOk (verifierLayout prog s) :=
  layoutOk_verifierLayout ⟨hd.adm.1, hd.adm.2.1, hd.adm.2.2.1⟩

/-- The announcement: the verifier reads the layout and the rate. -/
theorem ends_announce (hd : HonestData prog input s q W ρ) (σ : PState)
    (ht : TreesAgree σ.trees []) :
    PhaseEnds (phaseRun F fuel (readAnnouncedSizes (bytecodeWords prog))
      (some (Script.sendList (W.announce ρ))) σ)
      (fun a _ σ' ↦ a = (W.layout, ρ) ∧ TreesAgree σ'.trees []) := by
  rw [hd.announce, hd.layout]
  refine ends_of_lock F fuel (Corr.refl _) (follows_readSizes prog hd.adm hd.rate []) ht ?_
  rintro a b σ' h cs' - ⟨rfl, rfl⟩ ht'
  exact ⟨rfl, ht'⟩

/-- The stack's commitment: the state's trees are the stack's. -/
theorem ends_commit (hd : HonestData prog input s q W ρ) (σ : PState)
    (ht : TreesAgree σ.trees []) :
    PhaseEnds (phaseRun F fuel (commitStack W.layout.stackLog ρ)
      (some (Script.commitS (stackWordFast W.layout.stackLog ρ W.stack))) σ)
      (fun _ _ σ' ↦ TreesAgree σ'.trees [stackCommit (leanIsaμ prog s) ρ q]) := by
  rw [hd.layout, hd.stack, stackLog_verifierLayout, Enc.stackWordFast_eq hd.mu_le]
  refine ends_of_lock F fuel (Corr.refl _)
    (follows_commitStack (whirAdmissible prog hd.adm hd.rate) q []) ht ?_
  rintro a b σ' h cs' - rfl ht'
  exact ht'

/-- The out-of-domain sample: the verifier's claim is the script's point and value, and holds. -/
theorem ends_ood (hd : HonestData prog input s q W ρ) (cs : Commits) (σ : PState)
    (ht : TreesAgree σ.trees cs) :
    PhaseEnds (phaseRun F fuel (readOod W.layout.stackLog) (some (oodFast W.layout.stackLog W.stack))
      σ)
      (fun a b σ' ↦ a = scriptOod b ∧ StackClaim.Holds (leanIsaμ prog s) a q ∧
        IsMultilinearFn (leanIsaμ prog s) a.1 ∧ TreesAgree σ'.trees cs) := by
  rw [hd.layout, hd.stack, stackLog_verifierLayout]
  refine ends_of_lock F fuel (corr_oodFast q) (follows_readOod q cs) ht ?_
  rintro a b σ' h cs' rfl ⟨rfl, rfl, hh, hm⟩ ht'
  exact ⟨rfl, hh, hm, ht'⟩

/-- The bus: the verifier's result is the script's, true. -/
theorem ends_bus (hd : HonestData prog input s q W ρ) (cs : Commits) (σ : PState)
    (ht : TreesAgree σ.trees cs) :
    PhaseEnds (phaseRun F fuel (verifyBusBalance computedBytecodeValue W.layout)
      (some (Script.alongside (verifyBusBalance computedBytecodeValue W.layout)
        (busFast W.layout W.cols))) σ)
      (fun a b σ' ↦ a = b ∧ BusGood prog s q b ∧ (∀ c ∈ b.claims, c.column < 6) ∧
        Claims.BusOk b ∧ TreesAgree σ'.trees cs) := by
  rw [hd.layout]
  have hP := leanVmPhases_honest hd.adm hd.honest
  have hf := follows_and_allRet _ _ _ (follows_retOK _ _ _ (hP.bus cs) (retOK_busColumns _))
    (Claims.allRet_verifyBusBalance computedBytecodeValue (verifierLayout prog s))
  refine ends_of_lock_alongside F fuel
    (corr_alongside _ _ _ cs (noQuery_hBus prog s q) (corr_busFast hd.cols) hf) hf ht ?_
  rintro b σ' h cs' ⟨⟨⟨rfl, rfl, hg⟩, hcol⟩, hok⟩ ht'
  exact ⟨rfl, hg, hcol, hok, ht'⟩

/-- The table sumcheck: the verifier's evaluations are the script's, their claims true. -/
theorem ends_table (hd : HonestData prog input s q W ρ) {bus : BusResult}
    (hbg : BusGood prog s q bus) (hbok : Claims.BusOk bus) (cs : Commits) (σ : PState)
    (ht : TreesAgree σ.trees cs) :
    PhaseEnds (phaseRun F fuel (tablePhase W.layout bus)
      (some (Script.alongside (tablePhase W.layout bus)
        (tableFast W.cols W.layout.tableLogHeights bus))) σ)
      (fun a b σ' ↦ a = b ∧ Claims.RowsOk b ∧
        TrueClaims prog s q (bus.claims ++ tableColumnClaims b) ∧
        (tableColumnClaims b).length = 153 ∧ (∃ z : Vector E (s.τ 5),
          (tableColumnClaims b).filter (fun c ↦ c.column ∈ keccakOutputColumns) =
            honestLanes prog s q z) ∧ TreesAgree σ'.trees cs) := by
  rw [hd.layout]
  have hP := leanVmPhases_honest hd.adm hd.honest
  have htab := hP.table bus hbg cs
  rw [Claims.tablePhaseClaims_eq] at htab
  have hf := follows_and_allRet _ _ _ (follows_of_bind_ret _ _ _ htab)
    (Claims.allRet_tablePhase hd.layoutOk hbok)
  refine ends_of_lock_alongside F fuel
    (corr_alongside _ _ _ cs (noQuery_hTable prog s q bus)
      (corr_tableFast W.cols hd.cols _ (verifierLayout_tableLogHeights s) bus hbg) hf) hf ht ?_
  rintro b σ' h cs' ⟨⟨rfl, rfl, htrue, tc, htc, hlen, z, hz⟩, hrows⟩ ht'
  obtain rfl := List.append_cancel_left htc
  exact ⟨rfl, hrows, htrue, hlen, ⟨z, hz⟩, ht'⟩

/-- The public input: the verifier's claims are the script's, true, on the memory's columns. -/
theorem ends_pub (hd : HonestData prog input s q W ρ) (cs : Commits) (σ : PState)
    (ht : TreesAgree σ.trees cs) :
    PhaseEnds (phaseRun F fuel (publicInputPhase W.layout (publicInputDigest input))
      (some (Script.alongside (publicInputPhase W.layout (publicInputDigest input))
        Script.sampleE)) σ)
      (fun a b σ' ↦ a = b ∧ TrueClaims prog s q b ∧ b.length = 2 ∧ (∀ c ∈ b, c.column < 6) ∧
        (∀ c ∈ b, c.column ∈ [memory0, memory1]) ∧ TreesAgree σ'.trees cs) := by
  rw [hd.layout]
  have hf := follows_and_allRet _ _ _ (follows_retOK _ _ _
    (follows_publicInputPhase hd.honest.1 cs) (retOK_publicColumns _ _))
    (Claims.allRet_publicInputPhase (verifierLayout prog s) (publicInputDigest input))
  refine ends_of_lock_alongside F fuel
    (corr_alongside _ _ _ cs (noQuery_hPub prog s q) (corr_sampleE_hPub prog s q) hf) hf ht ?_
  rintro b σ' h cs' ⟨⟨⟨rfl, rfl, hpub, hpl⟩, hpcol⟩, hpmem⟩ ht'
  exact ⟨rfl, hpub, hpl, hpcol, hpmem, ht'⟩

/-- The Keccak phase: the verifier's result is the script's; the claims the opening receives are
true and on no output lane, the slices true. -/
theorem ends_keccak (hd : HonestData prog input s q W ρ) {bus : BusResult}
    {ev : List (List E × List E)} {pub : List ColumnClaim}
    (hbcol : ∀ c ∈ bus.claims, c.column < 6) (hbok : Claims.BusOk bus) (hrows : Claims.RowsOk ev)
    (htrue : TrueClaims prog s q (bus.claims ++ tableColumnClaims ev)) (z : Vector E (s.τ 5))
    (hz : (tableColumnClaims ev).filter (fun c ↦ c.column ∈ keccakOutputColumns) =
      honestLanes prog s q z)
    (hpub : TrueClaims prog s q pub) (hpcol : ∀ c ∈ pub, c.column < 6)
    (hpmem : ∀ c ∈ pub, c.column ∈ [memory0, memory1]) (cs : Commits) (σ : PState)
    (ht : TreesAgree σ.trees cs) :
    PhaseEnds (phaseRun F fuel (keccakPhase W.layout ev)
      (some (Script.alongside (keccakPhase W.layout ev) (KeccakGkr.keccakPhaseProve
        (W.layout.tableLogHeights.getD opKeccak 0) W.cols ev))) σ)
      (fun a b σ' ↦ a = b ∧ (∀ c ∈ b.1, c.column = qkeccak) ∧
        (∀ c ∈ (bus.claims ++ tableColumnClaims ev ++ pub).filter
            (fun c ↦ c.column ∉ keccakOutputColumns) ++ b.1,
          TrueClaim prog s q c ∧ c.column ∉ keccakOutputColumns) ∧
        KeccakGkr.slicesTrue (s.τ 5) (qkH prog s q) b.2.1 b.2.2 ∧
        ((bus.claims ++ tableColumnClaims ev ++ pub).filter
            (fun c ↦ c.column ∉ keccakOutputColumns) ++ b.1).length ≤
          (bus.claims ++ tableColumnClaims ev ++ pub).length + 1 ∧
        TreesAgree σ'.trees cs) := by
  rw [hd.layout]
  have hP := leanVmPhases_honest hd.adm hd.honest
  have hlanes : lanesOf (bus.claims ++ tableColumnClaims ev ++ pub) =
      Claims.laneClaims (ev.getD opKeccak ([], [])) := Claims.lanes_eq hbok.2 hpmem hrows
  have hlen : (ev.getD opKeccak ([], [])).1.length = s.τ 5 := by
    have h := lanes_point_length hbcol hpcol z hz
    rw [hlanes] at h
    exact h
  have hk := hP.keccak _ (trueClaims_append htrue hpub) z
    (lanesOf_honest prog s q hbcol hpcol z hz) cs
  rw [Claims.keccakPhaseClaims_eq hbok.2 hpmem hrows] at hk
  have hf := follows_and_allRet _ _ _ (follows_of_bind_ret _ _ _ hk)
    (Claims.allRet_keccakPhase (verifierLayout prog s) ev)
  rw [verifierLayout_tableLogHeights, getD_tableLogs_keccak]
  refine ends_of_lock_alongside F fuel
    (corr_alongside _ _ _ cs (noQuery_hKeccakPhase prog s q _)
      (KeccakGkr.corr_keccakPhase prog s q W.cols hd.cols _ ev hlanes hlen) hf) hf ht ?_
  rintro b σ' h cs' ⟨⟨rfl, rfl, hkc, hsl, hkl⟩, hout⟩ ht'
  exact ⟨rfl, hout, hkc, hsl, hkl, ht'⟩

/-- Ring switching: the verifier's target and weight are the script's, the claim true. -/
theorem ends_ring (hd : HonestData prog input s q W ρ) {pt sl : List E}
    (hsl : KeccakGkr.slicesTrue (s.τ 5) (qkH prog s q) pt sl) (cs : Commits) (σ : PState)
    (ht : TreesAgree σ.trees cs) :
    PhaseEnds (phaseRun F fuel (ringSwitch pt sl) (some (ringFast pt sl)) σ)
      (fun a b σ' ↦ a = ringValue b ∧
        StackClaim.Holds (leanIsaμ prog s) (ringSwitchClaim (verifierLayout prog s) a.1 a.2) q ∧
        IsMultilinearFn (leanIsaμ prog s) (ringSwitchClaim (verifierLayout prog s) a.1 a.2).1 ∧
        TreesAgree σ'.trees cs) := by
  have hP := leanVmPhases_honest hd.adm hd.honest
  refine ends_of_lock F fuel (corr_ringFast pt sl) (hP.ring (pt, sl) hsl cs) ht ?_
  rintro a b σ' h cs' ⟨rfl, -, -, -⟩ ⟨rfl, rfl, hh, hm⟩ ht'
  exact ⟨rfl, hh, hm, ht'⟩

/-- The script's opening claims are the specification's. -/
theorem scriptOpeningClaims_denote (prog : LeanIsaProgram) (s : Sizes) (bus : BusResult)
    (ev : List (List E × List E)) (pub : List ColumnClaim)
    (kc : List ColumnClaim × List E × List E) (oodS : List E × E) (ringS : RingOut) :
    (scriptOpeningClaims (verifierLayout prog s) bus ev pub kc oodS ringS).map ClaimDesc.denote =
      openingClaims prog s (ringValue ringS)
        ((bus.claims ++ tableColumnClaims ev ++ pub).filter
          (fun c ↦ c.column ∉ keccakOutputColumns) ++ kc.1) (scriptOod oodS) := by
  simp only [scriptOpeningClaims, openingClaims, RingOut.claim, ClaimDesc.denote, List.map_cons,
    List.map_append, List.map_map, Function.comp_def, Protocol.Ring.verifier_ringCoefficients,
    List.map_nil, List.cons_append, ringValue, scriptOod]
  rfl

/-- The verifier's opening claims are the specification's. -/
theorem verifierOpeningClaims_eq {prog : LeanIsaProgram} {s : Sizes} (hl : Claims.LayoutOk
    (verifierLayout prog s)) {bus : BusResult} {ev : List (List E × List E)}
    {pub kOut : List ColumnClaim} (ood : StackClaim) (ring : E × (List E → E))
    (hbok : Claims.BusOk bus) (hrows : Claims.RowsOk ev)
    (hpmem : ∀ c ∈ pub, c.column ∈ [memory0, memory1]) (hout : ∀ c ∈ kOut, c.column = qkeccak) :
    verifierOpeningClaims (verifierLayout prog s) bus ev pub kOut ood ring =
      openingClaims prog s ring
        ((bus.claims ++ tableColumnClaims ev ++ pub).filter
          (fun c ↦ c.column ∉ keccakOutputColumns) ++ kOut) ood := by
  have hlt : ∀ c ∈ bus.claims ++ tableColumnClaims ev ++ pub ++ kOut, c.column < 158 := by
    intro c hc
    simp only [List.mem_append] at hc
    rcases hc with ((hc | hc) | hc) | hc
    · have := hbok.2 c hc
      simp only [Claims.framework, memory0, memory1, memoryFinalCounters, bytecodeFinalCounters,
        List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    · exact Claims.tableClaims_lt hrows c hc
    · have := hpmem c hc
      simp only [memory0, memory1, List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    · rw [hout c hc]; decide
  have hfm := Claims.filterMap_onStack hl _ hlt
  rw [List.filter_append,
    (List.filter_eq_self (l := kOut)).mpr fun c hc ↦ by rw [hout c hc]; decide] at hfm
  simp only [verifierOpeningClaims, openingClaims, hfm, List.map_append]

/-- The stacked opening ends together with its script. -/
theorem ends_opening (hd : HonestData prog input s q W ρ) {bus : BusResult}
    {ev : List (List E × List E)} {pub : List ColumnClaim}
    {kc : List ColumnClaim × List E × List E} {oodS : List E × E} {ringS : RingOut}
    (hbg : BusGood prog s q bus) (hbok : Claims.BusOk bus) (hrows : Claims.RowsOk ev)
    (htl : (tableColumnClaims ev).length = 153) (hpl : pub.length = 2)
    (hpmem : ∀ c ∈ pub, c.column ∈ [memory0, memory1]) (hout : ∀ c ∈ kc.1, c.column = qkeccak)
    (hkc : ∀ c ∈ (bus.claims ++ tableColumnClaims ev ++ pub).filter
        (fun c ↦ c.column ∉ keccakOutputColumns) ++ kc.1,
      TrueClaim prog s q c ∧ c.column ∉ keccakOutputColumns)
    (hkl : ((bus.claims ++ tableColumnClaims ev ++ pub).filter
        (fun c ↦ c.column ∉ keccakOutputColumns) ++ kc.1).length ≤
      (bus.claims ++ tableColumnClaims ev ++ pub).length + 1)
    (hoh : StackClaim.Holds (leanIsaμ prog s) (scriptOod oodS) q)
    (hom : IsMultilinearFn (leanIsaμ prog s) (scriptOod oodS).1)
    (hrh : StackClaim.Holds (leanIsaμ prog s)
      (ringSwitchClaim (verifierLayout prog s) (ringValue ringS).1 (ringValue ringS).2) q)
    (hrm : IsMultilinearFn (leanIsaμ prog s)
      (ringSwitchClaim (verifierLayout prog s) (ringValue ringS).1 (ringValue ringS).2).1)
    (σ : PState) (ht : TreesAgree σ.trees [stackCommit (leanIsaμ prog s) ρ q]) :
    PhaseEnds (phaseRun F fuel
      (verifyStackedOpening W.layout.stackLog ρ
        (verifierOpeningClaims W.layout bus ev pub kc.1 (scriptOod oodS) (ringValue ringS)))
      (some (openingFast W.layout.stackLog ρ W.stack
        (scriptOpeningClaims W.layout bus ev pub kc oodS ringS))) σ)
      (fun _ _ _ ↦ True) := by
  rw [hd.layout, hd.stack, stackLog_verifierLayout,
    verifierOpeningClaims_eq hd.layoutOk _ _ hbok hrows hpmem hout]
  have hc := corr_openingFast ρ q (scriptOpeningClaims (verifierLayout prog s) bus ev pub kc oodS
    ringS)
  rw [scriptOpeningClaims_denote] at hc
  refine ends_of_lock F fuel hc (follows_verifyStackedOpening openingComplete
    (whirAdmissible prog hd.adm hd.rate) q _ ?_ ?_ ?_) ht fun _ _ _ _ _ _ _ _ ↦ trivial
  · simp only [openingClaims, List.length_cons, List.length_append, List.length_map,
      List.length_nil]
    simp only [List.length_append, hbg.claims_length, htl, hpl] at hkl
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

end Phases

end LeanVM.FvEntry.Phases

end

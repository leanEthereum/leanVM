module

public import X86Bridge.TranscriptOps
public import X86Bridge.BatchADField
public import X86.Model.LeanVmCore.Prover
public import X86.Model.KeccakGkr.GrindSample

/-!
# A program of the Rust's moves is a phase of `formal/`'s honest prover

The Rust models (`Prove2Model`, `StackOpenModel`, `WitPModel`) are programs of transcript moves (`Mv`) run against the
prover state (`PS`) by `LeanVmCore.Prover.runM`; `formal/`'s honest prover runs a phase as the verifier's program
beside a script (`Phases.phaseRun`) on its state (`PState`). `Match Q ts held M P S` says the moves of `M` are those of
`P` beside `S`, value for value (`vE`): a send beside a read and a script send of its value, a sample beside samples
(for every challenge), a grind of `0 < bits < 64` beside a proof of work of `bits` bits (no challenge usable outside
`K`), a `grindS` (`grind_sample`) of `0 < bits < 64` beside one whose challenge is usable outside `K`, a grind of zero
bits or a hint beside nothing, two sends of a Merkle root's halves beside a commitment, a hint beside an opening of a
committed tree (`i < ts.length`, the rows the tree answers, `answerT`, as `formal/`'s `Follows` takes `answerOf`).
`held` says a grind's challenge waits for the next sample, `ts` the trees committed so far (a commitment appends its
tree); at the end `Q` relates the three results and the trees.

`phase_match`, the reusable core of every per-phase pin: from related states (`Rel`: `PRel` of the lanes, the held
challenge and the stream) and the trees `ts`, `runM M` and the phase's run agree (`PhaseRel`): both find no nonce, or
both end, the states related and the results and the trees in `Q`. The Merkle hints `M` pushes and the openings the
phase appends are not related here (the openings' pins).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.FvEntry.Phases (PState PhaseEnd phaseRun observe grind commit openAt)
open X86Bridge.Hash (kf fsOfT eOf FsRel)
open X86Bridge.Transcript (PRel eOfL grindState)
open X86Bridge.BatchAD (vE)
open X86.Model (V pair)
open X86.Pilot.ProverTr (T stT)
open X86.Pilot.StackOpenModel (Mv PS sampleT)
open X86.Model.LeanVmCore.Prover (runM nonce)
open X86Bridge.Transcript (passesB passesB_iff)
open X86.Model.KeccakGkr.GrindSample (Usable IsNonceS nonceS nonceS_spec nonceS_none)

/-- The proof-of-work search's bound: the nonces below `u64::MAX`. -/
abbrev fuelP : Nat := 2 ^ 64 - 1

/-- **The Rust's prover state holds `σ`**: its lanes, count and held challenge `σ`'s sponge, its stream `σ`'s, at most
four scalars waiting. -/
def Rel (s : PS) (σ : PState) : Prop := PRel (fsOfT s.t s.ground) s.stream σ ∧ s.t.n ≤ 4

/-- The trees committed so far. -/
abbrev Trees : Type := List Tree

/-- **The rows the `i`-th tree answers** at the positions `qs`: `openAt`'s, `formal/`'s `answerOf`. -/
def answerT (ts : Trees) (i : Nat) (qs : List Nat) : Option (List (List K)) :=
  ts[i]?.map fun tree => qs.map fun q => tree.word (q % 2 ^ tree.height)

theorem answerT_some {ts : Trees} {i : Nat} (qs : List Nat) (hi : i < ts.length) :
    ∃ rows, answerT ts i qs = some rows :=
  ⟨_, by unfold answerT; rw [List.getElem?_eq_getElem hi]; rfl⟩

/-- **The moves of `M` are those of `P` beside `S`**, `held` a challenge waiting, `ts` the trees committed. -/
inductive Match {α γ β : Type} (Q : α → γ → β → Trees → Prop) :
    Trees → Bool → Mv α → VerifierProgram γ → Script β → Prop where
  | ret {ts : Trees} {a : α} {a' : γ} {b : β} (h : Q a a' b ts) : Match Q ts false (.ret a) (.ret a') (.ret b)
  | send {ts : Trees} {x : V} {e : E} {k : Mv α} {P : E → VerifierProgram γ} {S : Script β} (he : vE x = e)
      (h : Match Q ts false k (P e) S) : Match Q ts false (.send x k) (.read P) (.send e S)
  | sample {ts : Trees} {held : Bool} {k : V → Mv α} {P : E → VerifierProgram γ} {S : E → Script β}
      (h : ∀ c, Match Q ts false (k c) (P (vE c)) (S (vE c))) : Match Q ts held (.sample k) (.sample P) (.sample S)
  | grind {ts : Trees} {bits : Nat} {k : Mv α} {P : VerifierProgram γ} {S : Script β} (h0 : 0 < bits)
      (h64 : bits < 64) (h : Match Q ts true k P S) : Match Q ts false (.grind bits k) (.grind bits P) (.grind false S)
  | grindS {ts : Trees} {bits : Nat} {k : Mv α} {P : VerifierProgram γ} {S : Script β} (h0 : 0 < bits)
      (h64 : bits < 64) (h : Match Q ts true k P S) : Match Q ts false (.grindS bits k) (.grind bits P) (.grind true S)
  | grind0 {ts : Trees} {held : Bool} {k : Mv α} {P : VerifierProgram γ} {S : Script β}
      (h : Match Q ts held k P S) : Match Q ts held (.grind 0 k) P S
  | hint {ts : Trees} {held : Bool} {ps : List X86.Pilot.StackOpenModel.Path} {k : Mv α} {P : VerifierProgram γ}
      {S : Script β} (h : Match Q ts held k P S) : Match Q ts held (.hint ps k) P S
  | commit {ts : Trees} {x1 x2 : V} {k : Mv α} {ht w : Nat} {P : VerifierProgram γ} {word : Word} {S : Script β}
      (h1 : vE x1 = (digestHalves (Id.run (buildTreeM kf ht word)).root).1)
      (h2 : vE x2 = (digestHalves (Id.run (buildTreeM kf ht word)).root).2)
      (h : Match Q (ts ++ [Id.run (buildTreeM kf ht word)]) false k P S) :
      Match Q ts false (.send x1 (.send x2 k)) (.commit ht w P) (.commit word S)
  | query {ts : Trees} {held : Bool} {ps : List X86.Pilot.StackOpenModel.Path} {k : Mv α} {i : Nat} {qs : List Nat}
      {P : List (List K) → VerifierProgram γ} {S : List (List K) → Script β} (hi : i < ts.length)
      (h : ∀ rows, answerT ts i qs = some rows → Match Q ts held k (P rows) (S rows)) :
      Match Q ts held (.hint ps k) (.query i qs P) (.query S)

/-- **The two runs agree**: neither ends (no nonce), or both end, the states related, nothing held, and the results
and the trees after in `Q`. -/
def PhaseRel {α γ β : Type} (Q : α → γ → β → Trees → Prop) (x : Option (α × PS))
    (y : Option (PhaseEnd γ β)) : Prop :=
  (x = none ∧ y = none) ∨ ∃ a s' a' b σ', x = some (a, s') ∧ y = some (.done a' (some (.ret b)) σ') ∧
    Rel s' σ' ∧ s'.ground = none ∧ Q a a' b σ'.trees

/-! ## The steps -/

theorem vE_lohi (x : V) : eOfL [X86.Pilot.FieldPowers.lo x, X86.Pilot.FieldPowers.hi x] = vE x := rfl

/-- A send keeps `Rel`, `observe` of its value. -/
theorem rel_send {s : PS} {σ : PState} (h : Rel s σ) (x : V) :
    Rel (s.send x) (Id.run (observe kf σ (vE x))) := by
  have r := X86Bridge.Transcript.observe_rel h.1 h.2 [X86.Pilot.FieldPowers.lo x, X86.Pilot.FieldPowers.hi x]
  exact ⟨r, X86.Pilot.ProverTr.absorb_n h.2⟩

/-- The rate zeroed after the permutation is `sampleT`'s state. -/
theorem stT_sampleT (t : T) :
    stT (sampleT t).1 = X86.Pilot.SampleVecModel.zeroRate (keccakF1600 (stT t)) := by
  unfold stT sampleT X86.Pilot.SampleVecModel.zeroRate
  refine congrArg Vector.ofFn (funext fun j => ?_)
  by_cases hj : j.val < 16
  · simp only [hj, ↓reduceIte]
    rfl
  · simp only [hj, ↓reduceIte, UInt64.ofBitVec_toBitVec]
    rfl

/-- A sample with nothing held: the state after and the challenge. -/
theorem sample_new {s : PS} {σ : PState} (h : Rel s σ) (hg : s.ground = none) :
    Rel { s with t := (sampleT s.t).1 } (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).2 ∧
      vE (sampleT s.t).2 = (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).1 := by
  have r := X86Bridge.Transcript.sample_rel h.1
  rw [hg] at r
  have hf : (X86.Pilot.SampleVecModel.sample (fsOfT s.t none)).1 = fsOfT (sampleT s.t).1 none := by
    refine X86.Pilot.SampleVecModel.Fs.ext ?_ rfl rfl
    exact (stT_sampleT s.t).symm
  rw [hf] at r
  refine ⟨⟨?_, Nat.zero_le _⟩, ?_⟩
  · show PRel (fsOfT (sampleT s.t).1 s.ground) s.stream _
    rw [hg]
    exact r.1
  · have e1 : (sampleT s.t).2 = pair (X86.Model.Keccak.lane (keccakF1600 (stT s.t)) 1).toBitVec
        (X86.Model.Keccak.lane (keccakF1600 (stT s.t)) 0).toBitVec := rfl
    have e2 : (X86.Pilot.SampleVecModel.sample (fsOfT s.t none)).2 =
        ((X86.Model.Keccak.lane (keccakF1600 (stT s.t)) 0).toBitVec,
          (X86.Model.Keccak.lane (keccakF1600 (stT s.t)) 1).toBitVec) := rfl
    rw [← r.2, e1, X86Bridge.BatchAD.vE_pair, e2]

/-- A sample with a challenge held: the state after and the challenge. -/
theorem sample_held {s : PS} {σ : PState} (h : Rel s σ) {c0 c1 : BitVec 64} (hg : s.ground = some (c0, c1)) :
    Rel { s with ground := none } (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).2 ∧
      vE (pair c1 c0) = (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).1 := by
  have r := X86Bridge.Transcript.sample_rel h.1
  rw [hg] at r
  refine ⟨⟨r.1, h.2⟩, ?_⟩
  rw [← r.2]
  exact X86Bridge.BatchAD.vE_pair _ _

/-- No nonce for the Rust (none below `u64::MAX`), none for `formal/`. -/
theorem grind_none {s : PS} {σ : PState} (h : Rel s σ) (hg : s.ground = none) {bits fuel : Nat}
    (hfuel : fuel = fuelP) (hno : nonce s.t bits = none) : Id.run (grind kf bits false fuel σ) = none := by
  have hfs : PRel (fsOfT s.t none) s.stream σ := hg ▸ h.1
  rw [X86Bridge.Transcript.grind_run, X86Bridge.Transcript.findNonce_eq hfs.fs hfs.pend h.2]
  cases e : X86Bridge.Transcript.firstIn (fun j => X86Bridge.Transcript.passesB s.t bits j &&
      nonceUsable false (challengeOf (X86.Pilot.GrindN.permN s.t j))) 0 fuel with
  | none => rfl
  | some n =>
    exfalso
    obtain ⟨-, h2, h3, h4⟩ := X86Bridge.Transcript.firstIn_some_spec _ _ 0 fuel rfl e
    have hf' : fuel = 2 ^ 64 - 1 := hfuel
    refine X86.Model.LeanVmCore.Prover.nonce_none hno ⟨n, ⟨Nat.zero_le _, by omega, ?_, fun j _ hj => ?_⟩,
      by omega⟩
    · have := h3
      simp only [nonceUsable, Bool.not_false, Bool.true_or, Bool.and_true] at this
      exact (X86Bridge.Transcript.passesB_iff _ _ _).1 this
    · have := h4 j (Nat.zero_le _) hj
      simp only [nonceUsable, Bool.not_false, Bool.true_or, Bool.and_true] at this
      intro hp
      rw [← X86Bridge.Transcript.passesB_iff] at hp
      rw [hp] at this
      cases this

/-! ## `grind_sample` beside a grind outside `K` -/

theorem kOf_ne_zero (b : BitVec 64) : BF64.ofBitVec b ≠ 0 ↔ b ≠ 0 := by
  constructor
  · intro h hb
    exact h (by rw [hb]; rfl)
  · intro h hb
    apply h
    have e := congrArg BF64.toBitVec hb
    rw [BF64.toBitVec_ofBitVec] at e
    exact e

/-- **The search's test outside `K` is `usable`.** -/
theorem usableB_iff (t : T) (j : Nat) :
    nonceUsable true (challengeOf (X86.Pilot.GrindN.permN t j)) = true ↔ Usable t j := by
  rw [X86Bridge.Hash.challengeOf_eq]
  unfold nonceUsable Usable eOf
  rw [limb_ofLimbs, Bool.not_true, Bool.false_or, bne_iff_ne]
  exact kOf_ne_zero _

theorem testK_iff (t : T) (bits j : Nat) :
    (passesB t bits j && nonceUsable true (challengeOf (X86.Pilot.GrindN.permN t j))) = true ↔
      X86.Pilot.GrindN.passes t bits j ∧ Usable t j := by
  rw [Bool.and_eq_true, passesB_iff, usableB_iff]

/-- **`grind_sample`'s nonce is `formal/`'s grind outside `K`**, and the state after it holds `grindState`. -/
theorem grindK_some {s : PS} {σ : PState} (h : Rel s σ) (hg : s.ground = none) {bits n fuel : Nat}
    (hfuel : fuel = fuelP) (hn : nonceS s.t bits = some n) :
    Id.run (grind kf bits true fuel σ) = some (nonceOf n, grindState σ n) ∧ Rel (s.grind n) (grindState σ n) := by
  obtain ⟨⟨-, hp, hu, hmin⟩, hn1⟩ := nonceS_spec hn
  have hfs : PRel (fsOfT s.t none) s.stream σ := hg ▸ h.1
  have hf' : fuel = 2 ^ 64 - 1 := hfuel
  have hfind : Id.run (findNonceM kf bits true σ.sponge fuel) = some (nonceOf n) := by
    have hsome := X86Bridge.Transcript.firstIn_eq_some (fun j => passesB s.t bits j &&
        nonceUsable true (challengeOf (X86.Pilot.GrindN.permN s.t j))) ((testK_iff s.t bits n).2 ⟨hp, hu⟩)
      (fuel - 0) 0 fuel rfl (Nat.zero_le _) (by omega) fun j _ hj => Bool.eq_false_iff.2 fun hj' =>
        hmin j hj ((testK_iff s.t bits j).1 hj').1 ((testK_iff s.t bits j).1 hj').2
    rw [X86Bridge.Transcript.findNonce_eq hfs.fs hfs.pend h.2, hsome]
    rfl
  refine ⟨by rw [X86Bridge.Transcript.grind_run, hfind]; rfl, ?_⟩
  have hs : (grindState σ n).sponge = ⟨X86.Pilot.GrindN.permN s.t n, [],
      some (challengeOf (X86.Pilot.GrindN.permN s.t n))⟩ := by
    show (Id.run (absorbNonce kf σ.sponge (nonceOf n))).2 = _
    rw [X86Bridge.Transcript.absorbNonce_perm hfs.fs hfs.pend h.2 n]
  have e2 : PRel (fsOfT (X86.Pilot.GrindN.grindT s.t n) (some ((X86.Model.Keccak.lane
      (X86.Pilot.GrindN.permN s.t n) 0).toBitVec, (X86.Model.Keccak.lane (X86.Pilot.GrindN.permN s.t n) 1).toBitVec)))
      (s.stream ++ [[BitVec.ofNat 64 n, 0]]) (grindState σ n) := by
    refine ⟨?_, by rw [hs]; exact Nat.zero_le _, ?_⟩
    · rw [hs]
      refine ⟨?_, rfl, ?_⟩
      · show stT (X86.Pilot.GrindN.grindT s.t n) = _
        rw [X86Bridge.Transcript.stT_grindT, X86Bridge.Hash.zeroRate_eq]
      · show some (eOf _ _) = some _
        rw [X86Bridge.Hash.challengeOf_eq]
    · show σ.stream ++ [nonceOf n] = _
      rw [hfs.stream, List.map_append, List.map_cons, List.map_nil, X86Bridge.Transcript.nonceOf_eq]
      rfl
  exact ⟨e2, Nat.zero_le _⟩

/-- **No `grind_sample` nonce below `u64::MAX`, none for `formal/`.** -/
theorem grindK_none {s : PS} {σ : PState} (h : Rel s σ) (hg : s.ground = none) {bits fuel : Nat}
    (hfuel : fuel = fuelP) (hn : nonceS s.t bits = none) : Id.run (grind kf bits true fuel σ) = none := by
  have hfs : PRel (fsOfT s.t none) s.stream σ := hg ▸ h.1
  have hf' : fuel = 2 ^ 64 - 1 := hfuel
  rw [X86Bridge.Transcript.grind_run, X86Bridge.Transcript.findNonce_eq hfs.fs hfs.pend h.2]
  cases e : X86Bridge.Transcript.firstIn (fun j => passesB s.t bits j &&
      nonceUsable true (challengeOf (X86.Pilot.GrindN.permN s.t j))) 0 fuel with
  | none => rfl
  | some n =>
    exfalso
    obtain ⟨-, h2, h3, h4⟩ := X86Bridge.Transcript.firstIn_some_spec _ _ 0 fuel rfl e
    obtain ⟨hp, hu⟩ := (testK_iff s.t bits n).1 h3
    refine nonceS_none hn ⟨n, ⟨by omega, hp, hu, fun j hj hpj huj => ?_⟩, by omega⟩
    have := h4 j (Nat.zero_le _) hj
    rw [show (passesB s.t bits j && nonceUsable true (challengeOf (X86.Pilot.GrindN.permN s.t j))) = true from
      (testK_iff s.t bits j).2 ⟨hpj, huj⟩] at this
    cases this

/-- An opening of a committed tree, beside an opening. -/
theorem phaseRun_query {γ β : Type} (fuel : Nat) {i : Nat} {qs : List Nat} {P : List (List K) → VerifierProgram γ}
    {S : List (List K) → Script β} {σ : PState} {r : List (List K) × PState} (h : openAt i qs σ = some r) :
    Id.run (phaseRun kf fuel (.query i qs P) (some (.query S)) σ) =
      Id.run (phaseRun kf fuel (P r.1) (some (S r.1)) r.2) := by
  simp only [phaseRun, LeanVM.FvEntry.Phases.retOf, h]
  rfl

/-! ## The core -/

/-- **A matching program runs as its phase**: from related states (the held challenge as `held` says, the trees
`ts`), `runM M` and `phaseRun` of `P` beside `S` (the nonces below `u64::MAX`) agree (`PhaseRel`). -/
theorem phase_match {α γ β : Type} {Q : α → γ → β → Trees → Prop} {ts : Trees} {held : Bool} {M : Mv α}
    {P : VerifierProgram γ} {S : Script β} (hm : Match Q ts held M P S) {fuel : Nat} (hfuel : fuel = fuelP) :
    ∀ {s : PS} {σ : PState}, Rel s σ → s.ground.isSome = held → σ.trees = ts →
      PhaseRel Q (runM M s) (Id.run (phaseRun kf fuel P (some S) σ)) := by
  induction hm with
  | ret hq =>
    intro s σ hr hg ht
    have hg' : s.ground = none := Option.not_isSome_iff_eq_none.1 (by simp [hg])
    exact Or.inr ⟨_, s, _, _, σ, rfl, rfl, hr, hg', ht ▸ hq⟩
  | @send ts x e k P S he _ ih =>
    intro s σ hr hg ht
    have hg' : s.ground = none := Option.not_isSome_iff_eq_none.1 (by simp [hg])
    have hx : runM (.send x k) s = runM k (s.send x) := by simp only [runM, hg', ↓reduceIte]
    have hy : Id.run (phaseRun kf fuel (.read P) (some (.send e S)) σ) =
        Id.run (phaseRun kf fuel (P e) (some S) (Id.run (observe kf σ e))) := rfl
    have hr' := rel_send hr x
    rw [he] at hr'
    rw [hx, hy]
    exact ih hr' hg ht
  | @sample ts held k P S _ ih =>
    intro s σ hr hg ht
    have hy : Id.run (phaseRun kf fuel (.sample P) (some (.sample S)) σ) =
        Id.run (phaseRun kf fuel (P (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).1)
          (some (S (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).1))
          (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).2) := rfl
    rw [hy]
    cases hgr : s.ground with
    | none =>
      have hx : runM (.sample k) s = runM (k (sampleT s.t).2) { s with t := (sampleT s.t).1 } := by
        simp only [runM, hgr]
      obtain ⟨r1, r2⟩ := sample_new hr hgr
      rw [hx, ← r2]
      exact ih _ r1 (by simp [hgr]) ht
    | some c =>
      obtain ⟨c0, c1⟩ := c
      have hx : runM (.sample k) s = runM (k (pair c1 c0)) { s with ground := none } := by
        simp only [runM, hgr]
      obtain ⟨r1, r2⟩ := sample_held hr hgr
      rw [hx, ← r2]
      exact ih _ r1 rfl ht
  | @grind ts bits k P S h0 h64 _ ih =>
    intro s σ hr hg ht
    have hg' : s.ground = none := Option.not_isSome_iff_eq_none.1 (by simp [hg])
    have hy : Id.run (phaseRun kf fuel (.grind bits P) (some (.grind false S)) σ) =
        match Id.run (grind kf bits false fuel σ) with
        | none => none
        | some r => Id.run (phaseRun kf fuel P (some S) r.2) := rfl
    have hb : bits ≠ 0 := by omega
    cases hn : nonce s.t bits with
    | none =>
      have hx : runM (.grind bits k) s = none := by
        simp only [runM, hb, h64, hg', hn, and_self, ↓reduceIte]
      rw [hy, hx, grind_none hr hg' hfuel hn]
      exact Or.inl ⟨rfl, rfl⟩
    | some n =>
      have hx : runM (.grind bits k) s = runM k (s.grind n) := by
        simp only [runM, hb, h64, hg', hn, and_self, ↓reduceIte]
      obtain ⟨hN, hn1⟩ := X86.Model.LeanVmCore.Prover.nonce_isNonce hn
      have hfs : PRel (fsOfT s.t none) s.stream σ := hg' ▸ hr.1
      have hf' : fuel = 2 ^ 64 - 1 := hfuel
      have hlt : n < fuel := by omega
      have e2 := (X86Bridge.Transcript.grind_rel hfs hr.2 hN hlt).2
      have hy2 : Id.run (phaseRun kf fuel (.grind bits P) (some (.grind false S)) σ) =
          Id.run (phaseRun kf fuel P (some S) (grindState σ n)) :=
        X86Bridge.Transcript.phaseRun_grind hfs hr.2 hN hlt P S
      have hr' : Rel (s.grind n) (grindState σ n) := ⟨e2, Nat.zero_le _⟩
      have hg2 : (s.grind n).ground.isSome = true := rfl
      have ht2 : (grindState σ n).trees = ts := by
        unfold grindState
        exact ht
      rw [hx, hy2]
      exact ih hr' hg2 ht2
  | @grindS ts bits k P S h0 h64 _ ih =>
    intro s σ hr hg ht
    have hg' : s.ground = none := Option.not_isSome_iff_eq_none.1 (by simp [hg])
    have hy : Id.run (phaseRun kf fuel (.grind bits P) (some (.grind true S)) σ) =
        match Id.run (grind kf bits true fuel σ) with
        | none => none
        | some r => Id.run (phaseRun kf fuel P (some S) r.2) := rfl
    rw [hy]
    cases hn : nonceS s.t bits with
    | none =>
      have hx : runM (.grindS bits k) s = none := by
        simp only [runM, h0, h64, hg', hn, and_self, ↓reduceIte]
      rw [hx, grindK_none hr hg' hfuel hn]
      exact Or.inl ⟨rfl, rfl⟩
    | some n =>
      have hx : runM (.grindS bits k) s = runM k (s.grind n) := by
        simp only [runM, h0, h64, hg', hn, and_self, ↓reduceIte]
      obtain ⟨e1, hr'⟩ := grindK_some hr hg' hfuel hn
      have ht2 : (grindState σ n).trees = ts := by
        unfold grindState
        exact ht
      rw [hx, e1]
      exact ih hr' rfl ht2
  | @grind0 ts held k P S _ ih =>
    intro s σ hr hg ht
    have hx : runM (.grind 0 k) s = runM k s := by simp only [runM, ↓reduceIte]
    rw [hx]
    exact ih hr hg ht
  | @hint ts held ps k P S _ ih =>
    intro s σ hr hg ht
    have hx : runM (.hint ps k) s = runM k { s with merkle := s.merkle ++ [ps] } := rfl
    rw [hx]
    exact ih hr hg ht
  | @commit ts x1 x2 k ht' w P word S h1 h2 _ ih =>
    intro s σ hr hg ht
    have hg' : s.ground = none := Option.not_isSome_iff_eq_none.1 (by simp [hg])
    have hx : runM (.send x1 (.send x2 k)) s = runM k ((s.send x1).send x2) := by
      have hg1 : (s.send x1).ground = none := hg'
      simp only [runM, hg', hg1, ↓reduceIte]
    have hy : Id.run (phaseRun kf fuel (.commit ht' w P) (some (.commit word S)) σ) =
        Id.run (phaseRun kf fuel P (some S) (Id.run (commit kf ht' word σ))) := rfl
    obtain ⟨c1, c2, -⟩ := X86Bridge.Transcript.commit_rel hr.1 hr.2 ht' word
      [X86.Pilot.FieldPowers.lo x1, X86.Pilot.FieldPowers.hi x1]
      [X86.Pilot.FieldPowers.lo x2, X86.Pilot.FieldPowers.hi x2] (by rw [vE_lohi]; exact h1)
      (by rw [vE_lohi]; exact h2)
    have hr' : Rel ((s.send x1).send x2) (Id.run (commit kf ht' word σ)) := by
      refine ⟨?_, X86.Pilot.ProverTr.absorb_n (X86.Pilot.ProverTr.absorb_n hr.2)⟩
      have e : ((s.send x1).send x2).stream = s.stream ++ [[X86.Pilot.FieldPowers.lo x1,
          X86.Pilot.FieldPowers.hi x1], [X86.Pilot.FieldPowers.lo x2, X86.Pilot.FieldPowers.hi x2]] := by
        show (s.stream ++ _) ++ _ = _
        rw [List.append_assoc]
        rfl
      rw [e]
      exact c1
    rw [hx, hy]
    refine ih hr' hg ?_
    rw [c2, ht]
  | @query ts held ps k i qs P S hi _ ih =>
    intro s σ hr hg ht
    have hx : runM (.hint ps k) s = runM k { s with merkle := s.merkle ++ [ps] } := rfl
    obtain ⟨tree, htr⟩ : ∃ tree, σ.trees[i]? = some tree :=
      ⟨σ.trees[i]'(by rw [ht]; exact hi), List.getElem?_eq_getElem _⟩
    have ho : openAt i qs σ = some (qs.map fun q => tree.word (q % 2 ^ tree.height),
        { σ with openings := σ.openings ++ [qs.map tree.opening] }) := by
      unfold openAt
      rw [htr]
      rfl
    have ha : answerT ts i qs = some (qs.map fun q => tree.word (q % 2 ^ tree.height)) := by
      unfold answerT
      rw [← ht, htr]
      rfl
    have hy := phaseRun_query fuel (P := P) (S := S) ho
    rw [hx, hy]
    exact ih _ ha ⟨⟨hr.1.fs, hr.1.pend, hr.1.stream⟩, hr.2⟩ hg ht

end X86Bridge.Pin

end

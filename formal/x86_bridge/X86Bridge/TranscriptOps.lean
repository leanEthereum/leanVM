module

public import X86Bridge.HashAbsorb
public import X86Bridge.TranscriptSearch
public import X86.Pilot.GrindNDefs
public import X86.Pilot.RoundPolyDefs
public import LeanVM.FvEntry.Phases

/-!
# The prover's transcript operations are `formal/`'s prover-state steps

`formal/lean_vm/LeanVM/FvEntry/Phases.lean` runs the honest prover (`runScript` of `honestScript`) as one prover state
`PState` (the sponge, the trees, the stream, the openings) threaded through nine phases (`runScript_honest`), each
phase's moves the state's operations `observe`, `sample`, `grind`, `commit`, `openAt`. The binary's `ProverState`
(`crates/fiat_shamir_prover/src/transcript.rs`) holds the Fiat-Shamir state (`SampleVecModel.Fs`, its lanes and count
`ProverTr.T`) and the stream (`Vec<F128>` at `self + 232`, `streamOf`). `PRel f ys σ`: the x86 state `f` and stream
`ys` hold `σ`'s sponge and stream. Each x86 operation keeps it, as the matching `PState` step:

* `observe_rel`, `observes_rel`: `add_scalar` (`ProverTr.absorb`), `add_scalars` (`observeAll`) are `observe`s;
  `addScalars_rel` from `add_scalars`' contract (`AddScalars.Post`);
* `roundPoly_rel`, `doneL_wire`: `add_round_poly`'s contract (`RoundPoly.Post`, whose grind is `grind(0)`) is the
  `observe`s of the round polynomial's wire coefficients (`wire`), the grind none (`Script.grindBits 0`);
* `sample_rel`: `FiatShamirState::sample` is `sample`;
* `findNonce_eq`, `grind_rel`, `grind_post_rel`: the nonce search is `findNonceM` over the x86 pass test
  (`GrindN.passes`), so the smallest passing nonce of `grind`'s contract (`GrindN.Post`) is `grind`'s, and the state
  it leaves (`GrindN.Ground`) holds `grind`'s; `grindSample_nonce`: `grind_sample`'s loop is `findNonceM` with
  `outsideK`;
* `commit_rel`: `add_root`'s two scalars are `commit`'s observes;
* `init_rel`: `FiatShamirState::new` holds `PState.init`'s sponge; `proof_of_rel`, `runScript_of_rel`: a related
  last state's proof is the x86 stream and the openings;
* `phaseRun_reads`, `phaseRun_sample`, `phaseRun_grind`: inside a phase (`phaseRun`), reads beside sends, a sample and
  a proof of work step the state as `observes`, `sample` and `grindState`.
-/

@[expose] public section

namespace X86Bridge.Transcript

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open LeanVM.FvEntry.Phases (PState observe grind commit nonceOk findNonce_eq_find? phaseRun vbind_assoc)
open X86Bridge.Hash
open LeanVM.Protocol.Verifier (spongeSeedWith fiatShamirIvWith)
open X86.Pilot.SampleVecModel (Fs)
open X86.Pilot.ProverTr (T stT tOf TAt observeAll)
open X86.Pilot.PushKit (elems ptrAt lenAt)

/-! ## The relation -/

/-- A stream element, its two limbs, as a scalar. -/
def eOfL (x : List (BitVec 64)) : E := eOf (x.getD 0 0) (x.getD 1 0)

/-- **The x86 prover state holds `σ`'s sponge and stream**: the Fiat-Shamir state `f` holds the sponge (`FsRel`), at
most four scalars wait, and the stream's elements `ys` are `σ`'s scalars. The trees and the openings are the
phases'. -/
structure PRel (f : Fs) (ys : List (List (BitVec 64))) (σ : PState) : Prop where
  fs : FsRel f σ.sponge
  pend : σ.sponge.pending.length ≤ 4
  stream : σ.stream = ys.map eOfL

/-- The stream at `self`: the `Vec<F128>` whose header is at `self + 232`. -/
def streamOf (d : DataMem) (self : BitVec 64) : List (List (BitVec 64)) :=
  elems d (ptrAt d (self + BitVec.ofNat 64 232)) 2 (lenAt d (self + BitVec.ofNat 64 232))

/-- The lanes and count at `self` are those `TAt` states. -/
theorem fsOfT_tOf {d : DataMem} {self : BitVec 64} {t : T} (ht : TAt d self t) (hn : t.n < 2 ^ 64)
    (g : Option (BitVec 64 × BitVec 64)) : fsOfT (tOf d self) g = fsOfT t g := by
  refine Fs.ext ?_ rfl ?_
  · exact congrArg Vector.ofFn (funext fun j => congrArg UInt64.ofBitVec (ht.1 j.val j.isLt))
  · show BitVec.ofNat 64 (X86.word d (self + BitVec.ofNat 64 224)).toNat = BitVec.ofNat 64 t.n
    rw [ht.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- **A related state's proof** is the x86 stream's scalars and the openings. -/
theorem proof_of_rel {f : Fs} {ys : List (List (BitVec 64))} {σ : PState} (h : PRel f ys σ) :
    σ.proof = ⟨ys.map eOfL, σ.openings⟩ := by
  unfold PState.proof
  rw [h.stream]

/-- **The honest proof from a related last state** (`runScript_honest` gives the first hypothesis). -/
theorem runScript_of_rel {P : VerifierProgram Bool} {β : Type} {S : Script β} {seed : KeccakState} {fuel : ℕ}
    {σ : PState} {f : Fs} {ys : List (List (BitVec 64))} (hrun : runScript kf P S seed fuel = pure (some σ.proof))
    (h : PRel f ys σ) : Id.run (runScript kf P S seed fuel) = some ⟨ys.map eOfL, σ.openings⟩ := by
  rw [hrun, proof_of_rel h]
  rfl

/-! ## Observes -/

theorem observe_run (σ : PState) (x : E) :
    Id.run (observe kf σ x) =
      { σ with sponge := Id.run (absorb kf σ.sponge x dsObserve), stream := σ.stream ++ [x] } := rfl

/-- **`add_scalar` is `observe`.** -/
theorem observe_rel {t : T} {g : Option (BitVec 64 × BitVec 64)} {ys : List (List (BitVec 64))} {σ : PState}
    (h : PRel (fsOfT t g) ys σ) (hn : t.n ≤ 4) (x : List (BitVec 64)) :
    PRel (fsOfT (X86.Pilot.ProverTr.absorb t (x.getD 0 0) (x.getD 1 0) 1) g) (ys ++ [x])
      (Id.run (observe kf σ (eOfL x))) := by
  have hr := fs_absorb_rel h.fs h.pend (x.getD 0 0) (x.getD 1 0) 1
  rw [fsOfT_absorb t g hn] at hr
  rw [observe_run]
  refine ⟨hr.1, hr.2, ?_⟩
  show σ.stream ++ [eOfL x] = _
  rw [h.stream, List.map_append, List.map_cons, List.map_nil]

/-- Scalars observed in order. -/
def observes (σ : PState) : List (List (BitVec 64)) → PState
  | [] => σ
  | x :: xs => observes (Id.run (observe kf σ (eOfL x))) xs

/-- **`add_scalars` is `observe`s in order.** -/
theorem observes_rel : ∀ (xs : List (List (BitVec 64))) {t : T} {g : Option (BitVec 64 × BitVec 64)}
    {ys : List (List (BitVec 64))} {σ : PState}, PRel (fsOfT t g) ys σ → t.n ≤ 4 →
    PRel (fsOfT (observeAll t xs) g) (ys ++ xs) (observes σ xs) ∧ (observeAll t xs).n ≤ 4
  | [], _, _, ys, _, h, hn => by rw [List.append_nil]; exact ⟨h, hn⟩
  | x :: xs, _, _, ys, _, h, hn => by
    have := observes_rel xs (observe_rel h hn x) (X86.Pilot.ProverTr.absorb_n hn)
    rw [List.append_assoc, List.singleton_append] at this
    exact this

/-- `observes` keeps the trees and the openings. -/
theorem observes_trees : ∀ (xs : List (List (BitVec 64))) (σ : PState),
    (observes σ xs).trees = σ.trees ∧ (observes σ xs).openings = σ.openings
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, σ => observes_trees xs (Id.run (observe kf σ (eOfL x)))

section Contracts

variable {hA : X86.AllocModel} {hHost : X86.XHost}

/-- **`add_scalars`' contract is `observe`s**: the state at `self` after it holds the scalars observed in order. -/
theorem addScalars_rel {m m' : MachineData} (hq : X86.Pilot.AddScalars.Post m m') {g : Option (BitVec 64 × BitVec 64)}
    {σ : PState} (h : PRel (fsOfT (X86.Pilot.AddScalars.t0 m) g) (X86.Pilot.AddScalars.ysOf m) σ)
    (hn : (X86.Pilot.AddScalars.t0 m).n ≤ 4) :
    PRel (fsOfT (tOf m'.dmem (X86.Pilot.AddScalars.selfOf m)) g) (streamOf m'.dmem (X86.Pilot.AddScalars.selfOf m))
      (observes σ (X86.Pilot.AddScalars.xsOf m)) := by
  obtain ⟨ht, -, hl, he, -⟩ := hq
  obtain ⟨h1, h2⟩ := observes_rel (X86.Pilot.AddScalars.xsOf m) h hn
  rw [fsOfT_tOf ht (by omega)]
  have hs : streamOf m'.dmem (X86.Pilot.AddScalars.selfOf m) =
      X86.Pilot.AddScalars.ysOf m ++ X86.Pilot.AddScalars.xsOf m := by
    show elems m'.dmem (ptrAt m'.dmem (X86.Pilot.AddScalars.vOf m)) 2 (lenAt m'.dmem (X86.Pilot.AddScalars.vOf m)) = _
    rw [hl, he]
  rw [hs]
  exact h1

end Contracts

/-! ## Round polynomials -/

theorem filterMap_some {β : Type} (f : Nat → Option β) (g : Nat → β) (h : ∀ a, f a = some (g a)) :
    ∀ l : List Nat, l.filterMap f = l.map g
  | [] => rfl
  | a :: l => by rw [List.filterMap_cons, h a, List.map_cons, filterMap_some f g h l]

theorem filterMap_skip0 {α : Type} (e : Nat → α) :
    ∀ n, (List.range n).filterMap (fun t => if t = 0 then none else some (e t)) = ((List.range n).map e).drop 1
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ_eq_map, List.filterMap_cons, ite_eq_left rfl, List.map_cons, List.drop_succ_cons,
      List.drop_zero, List.filterMap_map, List.map_map]
    show List.filterMap ((fun t => if t = 0 then none else some (e t)) ∘ Nat.succ) (List.range n) = _
    exact filterMap_some _ _ (fun t => by simp) _

theorem filterMap_skip1 {α : Type} (e : Nat → α) (n : Nat) :
    (List.range (n + 1)).filterMap (fun t => if t = 1 then none else some (e t)) =
      e 0 :: ((List.range (n + 1)).map e).drop 2 := by
  rw [List.range_succ_eq_map, List.filterMap_cons, ite_eq_right (by decide), List.map_cons, List.drop_succ_cons,
    List.filterMap_map, List.map_map]
  show e 0 :: List.filterMap ((fun t => if t = 1 then none else some (e t)) ∘ Nat.succ) (List.range n) = _
  rw [← filterMap_skip0 (e ∘ Nat.succ) n]
  congr 1
  exact List.filterMap_congr fun t _ => by simp

theorem headD_map_range {α : Type} (f : Nat → α) (k : Nat) (z : α) :
    ((List.range (k + 1)).map f).headD z = f 0 := by
  rw [List.range_succ_eq_map]
  rfl

open X86.Pilot.RoundPoly in
/-- **The coefficients `add_round_poly` sends are the wire's** (`wire`), the mode equality (`some`) exactly when `eq`
is set. -/
theorem doneL_wire (m : MachineData) (hn : 0 < nOf m) (mode : Option E) (hmode : mode = none ↔ eqOf m = 0) :
    (doneL m (nOf m)).map eOfL = wire mode ((xsOf m).map eOfL) := by
  obtain ⟨k, hk⟩ : ∃ k, nOf m = k + 1 := ⟨nOf m - 1, by omega⟩
  unfold doneL xsOf elems
  rw [hk]
  cases mode with
  | none =>
    have hf : fixOf m = 1 := by unfold fixOf; rw [ite_eq_left (hmode.1 rfl)]
    rw [hf, filterMap_skip1, List.map_cons, List.map_drop, List.map_map, List.map_map]
    show _ = (List.map (eOfL ∘ elemAt m) (List.range (k + 1))).headD 0 ::
      (List.map (eOfL ∘ elemAt m) (List.range (k + 1))).drop 2
    rw [headD_map_range]
    rfl
  | some r =>
    have hf : fixOf m = 0 := by
      unfold fixOf
      rw [ite_eq_right fun h => absurd (hmode.2 h) (by simp)]
    rw [hf, filterMap_skip0, List.map_drop, List.map_map, List.map_map]
    rfl

section Contracts

variable {hA : X86.AllocModel} {hHost : X86.XHost}

open X86.Pilot.RoundPoly in
/-- **`add_round_poly`'s contract is `observe`s** of the coefficients but the fixed one (`doneL_wire`: the wire's);
its grind is `grind(0)`, nothing (`Script.grindBits 0`). -/
theorem roundPoly_rel {m m' : MachineData} (hq : Post m m') {g : Option (BitVec 64 × BitVec 64)} {σ : PState}
    (h : PRel (fsOfT (t0 m) g) (ysOf m) σ) (hn : (t0 m).n ≤ 4) :
    PRel (fsOfT (tOf m'.dmem (selfOf m)) g) (streamOf m'.dmem (selfOf m)) (observes σ (doneL m (nOf m))) := by
  obtain ⟨ht, -, hl, he, -⟩ := hq
  obtain ⟨h1, h2⟩ := observes_rel (doneL m (nOf m)) h hn
  rw [fsOfT_tOf ht (by omega)]
  have hs : streamOf m'.dmem (selfOf m) = ysOf m ++ doneL m (nOf m) := by
    show elems m'.dmem (ptrAt m'.dmem (vOf m)) 2 (lenAt m'.dmem (vOf m)) = _
    rw [hl, he]
  rw [hs]
  exact h1

end Contracts

/-! ## Samples -/

theorem squeeze_pending (sp : LeanVM.Protocol.Compile.Sponge) :
    (Id.run (squeeze kf sp)).2.pending.length ≤ sp.pending.length := by
  obtain ⟨st, pd, g⟩ := sp
  cases g with
  | none => exact Nat.zero_le _
  | some c => exact Nat.le_refl _

/-- **`FiatShamirState::sample` is `sample`**: the same challenge, the states after related. -/
theorem sample_rel {f : Fs} {ys : List (List (BitVec 64))} {σ : PState} (h : PRel f ys σ) :
    PRel (X86.Pilot.SampleVecModel.sample f).1 ys (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).2 ∧
      eOf (X86.Pilot.SampleVecModel.sample f).2.1 (X86.Pilot.SampleVecModel.sample f).2.2 =
        (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).1 := by
  obtain ⟨h1, h2⟩ := fs_sample_rel h.fs
  exact ⟨⟨h1, Nat.le_trans (squeeze_pending _) h.pend, h.stream⟩, h2⟩

/-! ## Proofs of work -/

theorem nonceOf_eq (n : Nat) : nonceOf n = eOf (BitVec.ofNat 64 n) 0 := by
  apply CompPoly.Extension.Ext.ext
  intro i
  fin_cases i <;> rfl

/-- **A nonce's permutation is the x86 one** (`GrindN.permN`): its proof-of-work lane, and the sponge after with its
challenge held. -/
theorem absorbNonce_perm {t : T} {sp : LeanVM.Protocol.Compile.Sponge} (h : FsRel (fsOfT t none) sp)
    (hl : sp.pending.length ≤ 4) (hn : t.n ≤ 4) (j : Nat) :
    Id.run (absorbNonce kf sp (nonceOf j)) = (X86.Model.Keccak.lane (X86.Pilot.GrindN.permN t j) 2,
      ⟨X86.Pilot.GrindN.permN t j, [], some (challengeOf (X86.Pilot.GrindN.permN t j))⟩) := by
  have hr := fs_absorb_rel h hl (BitVec.ofNat 64 j) 0 4
  rw [fsOfT_absorb t none hn] at hr
  have hs : duplexInput (Id.run (absorb kf sp (eOf (BitVec.ofNat 64 j) 0) (4 : BitVec 64).toNat)) =
      stT (X86.Pilot.ProverTr.absorb t (BitVec.ofNat 64 j) 0 4) := hr.1.state.symm
  rw [nonceOf_eq]
  show (Keccak.lane (keccakF1600 (duplexInput (Id.run (absorb kf sp (eOf (BitVec.ofNat 64 j) 0)
      (4 : BitVec 64).toNat)))) 2,
    (⟨keccakF1600 (duplexInput (Id.run (absorb kf sp (eOf (BitVec.ofNat 64 j) 0) (4 : BitVec 64).toNat))), [],
      some (challengeOf (keccakF1600 (duplexInput (Id.run (absorb kf sp (eOf (BitVec.ofNat 64 j) 0)
        (4 : BitVec 64).toNat)))))⟩ : LeanVM.Protocol.Compile.Sponge)) = _
  rw [hs, X86.Pilot.GrindN.permN, keccakF1600_eq, lane_eq]

/-- The x86 pass test (`GrindN.passes`) as a predicate on nonces. -/
def passesB (t : T) (bits j : Nat) : Bool :=
  decide ((X86.Model.Keccak.lane (X86.Pilot.GrindN.permN t j) 2).toNat % 2 ^ bits = 0)

theorem passesB_iff (t : T) (bits j : Nat) : passesB t bits j = true ↔ X86.Pilot.GrindN.passes t bits j :=
  decide_eq_true_iff

/-- **The pass test is the x86 one.** -/
theorem nonceOk_eq {t : T} {sp : LeanVM.Protocol.Compile.Sponge} (h : FsRel (fsOfT t none) sp)
    (hl : sp.pending.length ≤ 4) (hn : t.n ≤ 4) (bits : Nat) (o : Bool) (j : Nat) :
    nonceOk kf bits o sp j =
      (passesB t bits j && nonceUsable o (challengeOf (X86.Pilot.GrindN.permN t j))) := by
  show (powOk bits (Id.run (absorbNonce kf sp (nonceOf j))).1 &&
    nonceUsable o (challengeOf (Id.run (absorbNonce kf sp (nonceOf j))).2.state)) = _
  rw [absorbNonce_perm h hl hn j]
  dsimp only
  unfold passesB powOk
  rfl

/-- **The nonce search is the first passing nonce of the x86 test** (with `outsideK`, whose challenge is usable). -/
theorem findNonce_eq {t : T} {sp : LeanVM.Protocol.Compile.Sponge} (h : FsRel (fsOfT t none) sp)
    (hl : sp.pending.length ≤ 4) (hn : t.n ≤ 4) (bits : Nat) (o : Bool) (fuel : Nat) :
    Id.run (findNonceM kf bits o sp fuel) = (firstIn (fun j => passesB t bits j &&
      nonceUsable o (challengeOf (X86.Pilot.GrindN.permN t j))) 0 fuel).map nonceOf := by
  rw [findNonce_eq_find?, List.range_eq_range', funext (nonceOk_eq h hl hn bits o)]
  unfold firstIn
  rw [Nat.sub_zero]

/-- **`grind_from`'s nonce is the smallest passing one** (`TranscriptSearch`'s `Least`), below `2 ^ 64`. -/
theorem isNonce_iff (t : T) (bits frm n : Nat) :
    X86.Pilot.GrindN.IsNonce t bits frm n ↔ Least (passesB t bits) frm n ∧ n < 2 ^ 64 := by
  unfold X86.Pilot.GrindN.IsNonce Least
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, (passesB_iff t bits n).2 h3, fun j hj1 hj2 =>
      Bool.eq_false_iff.2 fun h => h4 j hj1 hj2 ((passesB_iff t bits j).1 h)⟩, h2⟩
  · rintro ⟨⟨h1, h3, h4⟩, h2⟩
    exact ⟨h1, h2, (passesB_iff t bits n).1 h3, fun j hj1 hj2 h =>
      absurd ((passesB_iff t bits j).2 h) (by rw [h4 j hj1 hj2]; decide)⟩

/-- The state a grind of nonce `n` leaves: the nonce absorbed and permuted, its challenge held, the nonce sent. -/
def grindState (σ : PState) (n : Nat) : PState :=
  { σ with sponge := (Id.run (absorbNonce kf σ.sponge (nonceOf n))).2, stream := σ.stream ++ [nonceOf n] }

theorem grind_run (bits : Nat) (o : Bool) (fuel : Nat) (σ : PState) :
    Id.run (grind kf bits o fuel σ) = (Id.run (findNonceM kf bits o σ.sponge fuel)).map fun n =>
      (n, { σ with sponge := (Id.run (absorbNonce kf σ.sponge n)).2, stream := σ.stream ++ [n] }) := by
  show (match Id.run (findNonceM kf bits o σ.sponge fuel) with
    | none => none
    | some n => some (n, { σ with sponge := (Id.run (absorbNonce kf σ.sponge n)).2, stream := σ.stream ++ [n] })) = _
  cases Id.run (findNonceM kf bits o σ.sponge fuel) <;> rfl

/-- The rate zeroed after the permutation is `grindT`'s state. -/
theorem stT_grindT (t : T) (n : Nat) : stT (X86.Pilot.GrindN.grindT t n) =
    X86.Pilot.SampleVecModel.zeroRate (X86.Pilot.GrindN.permN t n) := by
  unfold stT X86.Pilot.GrindN.grindT X86.Pilot.SampleVecModel.zeroRate
  refine congrArg Vector.ofFn (funext fun j => ?_)
  by_cases hj : j.val < 16
  · simp only [hj, ↓reduceIte]
    rfl
  · simp only [hj, ↓reduceIte, UInt64.ofBitVec_toBitVec]

/-- **`grind` is the x86 grind**: for the smallest passing nonce `n` below `fuel` (`GrindN.IsNonce` from zero, as
`grind`'s contract gives it), the search finds `n`, and the state `grind` leaves (`grindT`, the challenge held) holds
`grindState σ n`, the stream with `(n, 0)` pushed. -/
theorem grind_rel {t : T} {ys : List (List (BitVec 64))} {σ : PState} (h : PRel (fsOfT t none) ys σ) (hn : t.n ≤ 4)
    {bits n fuel : Nat} (hN : X86.Pilot.GrindN.IsNonce t bits 0 n) (hf : n < fuel) :
    Id.run (grind kf bits false fuel σ) = some (nonceOf n, grindState σ n) ∧
      PRel (fsOfT (X86.Pilot.GrindN.grindT t n) (some ((X86.Model.Keccak.lane (X86.Pilot.GrindN.permN t n) 0).toBitVec,
        (X86.Model.Keccak.lane (X86.Pilot.GrindN.permN t n) 1).toBitVec))) (ys ++ [[BitVec.ofNat 64 n, 0]])
        (grindState σ n) := by
  obtain ⟨⟨_, h3, h4⟩, -⟩ := (isNonce_iff t bits 0 n).1 hN
  have hfind : Id.run (findNonceM kf bits false σ.sponge fuel) = some (nonceOf n) := by
    rw [findNonce_eq h.fs h.pend hn]
    have hp : ∀ j, (passesB t bits j &&
        nonceUsable false (challengeOf (X86.Pilot.GrindN.permN t j))) = passesB t bits j := fun j => by
      unfold nonceUsable
      rw [Bool.not_false, Bool.true_or, Bool.and_true]
    simp only [hp]
    rw [firstIn_eq_some _ h3 _ 0 fuel rfl (Nat.zero_le _) hf fun j hj1 hj2 => h4 j hj1 hj2]
    rfl
  refine ⟨by rw [grind_run, hfind]; rfl, ?_⟩
  have hs : (grindState σ n).sponge = ⟨X86.Pilot.GrindN.permN t n, [],
      some (challengeOf (X86.Pilot.GrindN.permN t n))⟩ := by
    show (Id.run (absorbNonce kf σ.sponge (nonceOf n))).2 = _
    rw [absorbNonce_perm h.fs h.pend hn n]
  refine ⟨?_, by rw [hs]; exact Nat.zero_le _, ?_⟩
  · rw [hs]
    refine ⟨?_, rfl, ?_⟩
    · show stT (X86.Pilot.GrindN.grindT t n) = _
      rw [stT_grindT, zeroRate_eq]
    · show some (eOf _ _) = some _
      rw [challengeOf_eq]
  · show σ.stream ++ [nonceOf n] = _
    rw [h.stream, List.map_append, List.map_cons, List.map_nil, nonceOf_eq]
    rfl

/-- **`grind_sample`'s loop is the search with `outsideK`**: `grind_from` from zero, then from the nonce after each
passing nonce whose challenge is not usable, each search over the nonces below `B`, finds `findNonceM`'s nonce over `B`
nonces (`grind_from` tries the nonces below `2 ^ 64 - 1`: its last batch ends at `u64::MAX`, exclusive). -/
theorem grindSample_nonce {t : T} {sp : LeanVM.Protocol.Compile.Sponge} (h : FsRel (fsOfT t none) sp)
    (hl : sp.pending.length ≤ 4) (hn : t.n ≤ 4) (bits : Nat) {B fuel : Nat} (hfuel : B ≤ fuel) :
    (sampleLoop (passesB t bits) (fun j => nonceUsable true (challengeOf (X86.Pilot.GrindN.permN t j))) B
      fuel 0).map nonceOf = Id.run (findNonceM kf bits true sp B) := by
  rw [sampleLoop_eq _ _ _ fuel 0 (by omega), findNonce_eq h hl hn]

section Contracts

variable {hA : X86.AllocModel} {hHost : X86.XHost}

/-- **`grind`'s contract is `grind`**: from a state holding `σ` with no challenge held, some nonce below `fuel`
passing, the contract's nonce is `grind`'s, and the state at `self` after (lanes, count, the held challenge `Ground`
writes) and the stream hold the state `grind` leaves. -/
theorem grind_post_rel {K : Nat} {m m' : MachineData} (hq : X86.Pilot.GrindN.Post K m m') {σ : PState}
    (h : PRel (fsOfT (X86.Pilot.GrindN.tIn m) none) (streamOf m.dmem (X86.Pilot.AddScalar.selfOf m)) σ)
    (hn : (X86.Pilot.GrindN.tIn m).n ≤ 4) {fuel : Nat}
    (hf : ∃ j, j < fuel ∧ X86.Pilot.GrindN.passes (X86.Pilot.GrindN.tIn m) (X86.Pilot.GrindN.bitsOf m) j) :
    ∃ n, Id.run (grind kf (X86.Pilot.GrindN.bitsOf m) false fuel σ) = some (nonceOf n, grindState σ n) ∧
      PRel (fsOfT (tOf m'.dmem (X86.Pilot.AddScalar.selfOf m))
        (some (X86.word m'.dmem (X86.Pilot.AddScalar.selfOf m + BitVec.ofNat 64 8),
          X86.word m'.dmem (X86.Pilot.AddScalar.selfOf m + BitVec.ofNat 64 16))))
        (streamOf m'.dmem (X86.Pilot.AddScalar.selfOf m)) (grindState σ n) := by
  obtain ⟨n, hN, hG, -, he, -⟩ := hq
  have hlt : n < fuel := by
    obtain ⟨j, hj, hp⟩ := hf
    exact Nat.lt_of_not_le fun hle => absurd hp (hN.2.2.2 j (Nat.zero_le j) (by omega))
  obtain ⟨h1, h2⟩ := grind_rel h hn hN hlt
  refine ⟨n, h1, ?_⟩
  obtain ⟨ht, -, h8, h16⟩ := hG
  rw [fsOfT_tOf ht (by show 0 < 2 ^ 64; exact Nat.two_pow_pos 64), h8, h16]
  have hs : streamOf m'.dmem (X86.Pilot.AddScalar.selfOf m) =
      streamOf m.dmem (X86.Pilot.AddScalar.selfOf m) ++ [[BitVec.ofNat 64 n, 0]] := he
  rw [hs]
  exact h2

end Contracts

/-! ## Commitments and the seed -/

/-- **`add_root` is `commit`'s observes**: the root's two scalars observed (`x1`, `x2`, the halves of the matrix's
Merkle root), the tree kept, the openings unchanged. -/
theorem commit_rel {t : T} {g : Option (BitVec 64 × BitVec 64)} {ys : List (List (BitVec 64))} {σ : PState}
    (h : PRel (fsOfT t g) ys σ) (hn : t.n ≤ 4) (ht : ℕ) (w : Word) (x1 x2 : List (BitVec 64))
    (h1 : eOfL x1 = (digestHalves (Id.run (buildTreeM kf ht w)).root).1)
    (h2 : eOfL x2 = (digestHalves (Id.run (buildTreeM kf ht w)).root).2) :
    PRel (fsOfT (observeAll t [x1, x2]) g) (ys ++ [x1, x2]) (Id.run (commit kf ht w σ)) ∧
      (Id.run (commit kf ht w σ)).trees = σ.trees ++ [Id.run (buildTreeM kf ht w)] ∧
      (Id.run (commit kf ht w σ)).openings = σ.openings := by
  obtain ⟨hr, -⟩ := observes_rel [x1, x2] h hn
  have hsp : (observes σ [x1, x2]).sponge = (Id.run (commit kf ht w σ)).sponge := by
    show Id.run (absorb kf (Id.run (absorb kf σ.sponge (eOfL x1) dsObserve)) (eOfL x2) dsObserve) =
      Id.run (absorb kf (Id.run (absorb kf σ.sponge (digestHalves (Id.run (buildTreeM kf ht w)).root).1 dsObserve))
        (digestHalves (Id.run (buildTreeM kf ht w)).root).2 dsObserve)
    rw [h1, h2]
  refine ⟨⟨hsp ▸ hr.fs, hsp ▸ hr.pend, ?_⟩, rfl, rfl⟩
  show σ.stream ++ [(digestHalves (Id.run (buildTreeM kf ht w)).root).1,
    (digestHalves (Id.run (buildTreeM kf ht w)).root).2] = _
  rw [h.stream, ← h1, ← h2, List.map_append]
  rfl

/-- The lanes and count of `FiatShamirState::new(iv, public_input)`. -/
def tNew (iv pu : Nat → BitVec 64) : T :=
  ⟨fun j => (X86.Model.Keccak.lane (fsNew iv pu).state j).toBitVec, 0⟩

theorem fsNew_eq (iv pu : Nat → BitVec 64) : fsOfT (tNew iv pu) none = fsNew iv pu := by
  refine Fs.ext ?_ rfl rfl
  refine Vector.ext fun j hj => ?_
  simp only [fsOfT, stT, tNew, Vector.getElem_ofFn, UInt64.ofBitVec_toBitVec]
  exact X86.Model.Keccak.lane_eq hj

/-- **`FiatShamirState::new(iv, public_input)` holds the seed's state** (`PState.init` of `π (seedInput iv pu)`, the
seed `prove_eq_runScript` runs from at the Fiat-Shamir IV and the public input's digest). -/
theorem init_rel (iv pu : Nat → BitVec 64) (div dpu : LeanVM.Protocol.Digest)
    (hiv : ∀ j < 4, div[j]! = UInt64.ofBitVec (iv j)) (hpu : ∀ j < 4, dpu[j]! = UInt64.ofBitVec (pu j)) :
    PRel (fsOfT (tNew iv pu) none) [] (PState.init (keccakF1600 (seedInput div dpu))) := by
  rw [fsNew_eq]
  exact ⟨fsNew_rel iv pu div dpu hiv hpu, Nat.zero_le _, rfl⟩

/-- The seed of `prove_eq_runScript` is the permutation of `seedInput`. -/
theorem spongeSeed_eq (bytecode : List K) (pi : LeanVM.Protocol.Digest) :
    Id.run (spongeSeedWith kf bytecode pi) =
      keccakF1600 (seedInput (Id.run (fiatShamirIvWith kf bytecode)) pi) := rfl

/-! ## Phase steps

A phase's run (`phaseRun`) steps the state as the x86 operations do: the verifier's reads beside the script's sends
are `observes` (`phaseRun_reads`, the shape of `add_scalars` and `add_round_poly`), a sample is `sample`
(`phaseRun_sample`), a proof of work is `grindState` (`phaseRun_grind`). -/

/-- **Reads beside sends are `observes`.** -/
theorem phaseRun_reads {α β : Type} (fuel : ℕ) :
    ∀ (xs : List (List (BitVec 64))) (k : List E → VerifierProgram α) (g : Unit → Script β) (σ : PState),
    Id.run (phaseRun kf fuel ((VerifierProgram.readScalars xs.length).bind k)
      (some ((Script.sendList (xs.map eOfL)).bind g)) σ) =
      Id.run (phaseRun kf fuel (k (xs.map eOfL)) (some (g ())) (observes σ xs))
  | [], k, g, σ => rfl
  | x :: xs, k, g, σ => by
    have e : (VerifierProgram.readScalars (x :: xs).length).bind k =
        .read fun y => (VerifierProgram.readScalars xs.length).bind fun ys => k (y :: ys) := by
      show VerifierProgram.read (fun y => ((VerifierProgram.readScalars xs.length).bind
        fun ys => .ret (y :: ys)).bind k) = _
      congr 1
      funext y
      rw [vbind_assoc]
      rfl
    rw [e]
    have ih := phaseRun_reads fuel xs (fun ys => k (eOfL x :: ys)) g (Id.run (observe kf σ (eOfL x)))
    exact ih

/-- **A sample beside a sample is `sample`.** -/
theorem phaseRun_sample {α β : Type} (fuel : ℕ) (k : E → VerifierProgram α) (g : E → Script β) (σ : PState) :
    Id.run (phaseRun kf fuel (.sample k) (some (.sample g)) σ) =
      Id.run (phaseRun kf fuel (k (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).1)
        (some (g (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).1)) (Id.run (LeanVM.FvEntry.Phases.sample kf σ)).2) :=
  rfl

/-- **A proof of work beside a grind is `grindState`**, at the smallest passing nonce. -/
theorem phaseRun_grind {α β : Type} {t : T} {ys : List (List (BitVec 64))} {σ : PState}
    (h : PRel (fsOfT t none) ys σ) (hn : t.n ≤ 4) {bits n fuel : Nat} (hN : X86.Pilot.GrindN.IsNonce t bits 0 n)
    (hf : n < fuel) (k : VerifierProgram α) (S : Script β) :
    Id.run (phaseRun kf fuel (.grind bits k) (some (.grind false S)) σ) =
      Id.run (phaseRun kf fuel k (some S) (grindState σ n)) := by
  have hg := (grind_rel h hn hN hf).1
  show (match Id.run (grind kf bits false fuel σ) with
    | none => none
    | some r => Id.run (phaseRun kf fuel k (some S) r.2)) = _
  rw [hg]

end X86Bridge.Transcript

end

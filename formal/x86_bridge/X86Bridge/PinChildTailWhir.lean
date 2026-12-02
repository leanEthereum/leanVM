module

public import X86Bridge.PinChildTailWhirQ

/-!
# C7: `whir::replay_whir`

`RV2.replayWhir (wpC P n r)` and `Replay.replayWhir n r` agree (`whir_agr : WhirAgr hV P S O`) where `derive_config`'s
query table in memory is `queryTable` (`TabRel`, an image fact) and the proof record's openings in memory are `O`
(`ORel`). `derive_config`: `formal/`'s ladder is the model's closed form, level `l` folding `foldAt l` at rate
`rateAt r l` with the table's count (`ladder_eq`, decided). Each level: its folds (`foO_agr`), then the last level's
`fin` (`fin_agr`) or a middle level's `mid` and the next (`levels_agr`); `formal/`'s loop body is `wB`.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay
open X86Bridge.Hash (toSponge eOf)
open X86.Pilot.NewCall0CModel (CP skS gr ns rs opt wpC)
open X86.Pilot.WdcModel (rounds foldAt rateAt)

/-! ## `derive_config` -/

/-- `WHIR_QUERIES`' entry at the rate `r` and the stack size `n`. -/
def qt (r n : ℕ) : List ℕ := (Whir.queryTable.getD (r - 1) []).getD (n - 16) []

theorem qt_facts : ∀ n, 16 ≤ n → n ≤ 30 → ∀ r, 1 ≤ r → r ≤ 4 → (qt r n).length = rounds n + 1 ∧
    ∀ l, l < (qt r n).length → 0 < (qt r n).getD l 0 := by decide

/-- A level of the ladder. -/
def lvOf (r n l : ℕ) : Whir.Level := ⟨foldAt l, rateAt r l, (qt r n).getD l 0⟩

theorem ladder_all : ∀ n, 16 ≤ n → n ≤ 30 → ∀ r, 1 ≤ r → r ≤ 4 →
    Whir.ladder n r = some ((List.range (rounds n + 1)).map (lvOf r n)) := by decide

/-- **`derive_config`'s table in memory is `WHIR_QUERIES`**: each entry's length and counts. -/
def TabRel (hV : X86.XHostV) (d : DataMem) : Prop :=
  ∀ r n, 1 ≤ r → r ≤ 4 → 16 ≤ n → n ≤ 30 →
    (X86.word d (X86.Pilot.WdcModel.T + BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16) + 8))).toNat =
      (qt r n).length ∧
    ∀ l, l < (qt r n).length → (X86.word d (X86.word d (X86.Pilot.WdcModel.T +
      BitVec.ofNat 64 (240 * (r - 1) + 16 * (n - 16))) + BitVec.ofNat 64 (8 * l))).toNat = (qt r n).getD l 0

/-! ## `formal/`'s loop -/

/-- `replay_whir`'s loop body, `len` levels. -/
def wB (n len : ℕ) : Whir.Level × ℕ → ℕ → ReplayM (ForInStep ℕ) := fun x s => do
  forIn [:x.1.fold] PUnit.unit fun _ _ => do
    skipScalars 4
    grindCheck Whir.foldGrindingBits
    skipSamples 2
    pure (ForInStep.yield PUnit.unit)
  if x.2 = len - 1 then do
    skipScalars (2 ^ (n - (s + x.1.fold)) + x.1.fold)
    grindCheck Whir.queryGrindingBits
    let queries ← LeanVM.FvEntry.Replay.sampleQueries (2 ^ (n - (s + x.1.fold) + x.1.logInvRate)) x.1.queries
    merklePaths (2 ^ (n - (s + x.1.fold) + x.1.logInvRate)) queries (if x.2 = 0 then 2 ^ x.1.fold else 2 * 2 ^ x.1.fold)
    discard (replaySumcheck 3 false (n - (s + x.1.fold)) [])
    pure (ForInStep.done (s + x.1.fold))
  else do
    skipScalars (2 + x.1.fold)
    grindCheck Whir.oodGrindingBits
    skipSamples (n - (s + x.1.fold))
    discard nextScalar
    grindCheck Whir.queryGrindingBits
    let queries ← LeanVM.FvEntry.Replay.sampleQueries (2 ^ (n - (s + x.1.fold) + x.1.logInvRate)) x.1.queries
    discard sample
    merklePaths (2 ^ (n - (s + x.1.fold) + x.1.logInvRate)) queries (if x.2 = 0 then 2 ^ x.1.fold else 2 * 2 ^ x.1.fold)
    pure (ForInStep.yield (s + x.1.fold))

/-- A fold round in `formal/`. -/
def foldB : ReplayM Unit := do
  skipScalars 4
  grindCheck Whir.foldGrindingBits
  skipSamples 2

theorem foldLoop_eq (k : ℕ) : (forIn [:k] PUnit.unit (fun _ _ => do
    skipScalars 4
    grindCheck Whir.foldGrindingBits
    skipSamples 2
    pure (ForInStep.yield PUnit.unit)) : ReplayM PUnit) = repU foldB k := by
  have e := forIn_repU foldB (List.range' 0 k)
  simp only [foldB, bind_assoc] at e
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one] at e ⊢
  rw [e, List.length_range']
  rfl

/-! ## The model's level, cut -/

theorem opt_bind (a : X86.Pilot.RV2.Res) (f : WS → X86.Pilot.RV2.Res) :
    opt (a.bind f) = (opt a).bind fun y => opt (f y) := by
  cases a <;> rfl

/-- `j` fold rounds in the model. -/
def foO (z : X86.Pilot.RVKc.Strm) : ℕ → WS → Option WS
  | 0, x => some x
  | j + 1, x => (skS z 4 x).bind fun y => (gr z 7 y).bind fun y => foO z j (X86.Model.Sponge.skip 2 y.1, y.2)

theorem folds_eq (W : X86.Pilot.RV2.WP) (Kn : WS → X86.Pilot.RV2.Res) :
    ∀ (j : ℕ) (x : WS), opt (X86.Pilot.RV2.folds W Kn j x) = (foO W.z j x).bind fun y => opt (Kn y)
  | 0, _ => rfl
  | j + 1, x => by
    simp only [X86.Pilot.RV2.folds, opt_bind, foO, Option.bind_assoc]
    refine congrArg _ (funext fun y => congrArg _ (funext fun w => ?_))
    exact folds_eq W Kn j _

theorem foO_agr {z : X86.Pilot.RVKc.Strm} {S : List E} {O : List (List Opening)} (hz : ZRel z S) :
    ∀ (j : ℕ) (x : WS) (t : Transcript), RRel S O x t → x.1.ground = none →
      Agr (fun y q => RRel S O y q.2 ∧ y.1.ground = none) (foO z j x) ((repU foldB j).run t)
  | 0, _, _, h, hg => ⟨h, hg⟩
  | j + 1, x, t, h, hg => by
    rw [repU_succ_run]
    simp only [foO, foldB, StateT.run_bind, bind_assoc, show Whir.foldGrindingBits = 7 from rfl]
    refine (skS_agr hz 4 h hg).bind fun y q ⟨hy, hgy, _⟩ => ?_
    refine (gr_agr hz hy hgy 7).bind fun w q' ⟨hw, _⟩ => ?_
    obtain ⟨q'', hq, hr, -⟩ := agr_some_inv (skip_agr (S := S) (O := O) 2 hw)
    rw [hq, ok_bind]
    exact foO_agr hz j _ q''.2 hr (ground_skip _ _ (by decide))

theorem mid_eq (W : X86.Pilot.RV2.WP) (l : ℕ) (Kn : WS → X86.Pilot.RV2.Res) (x : WS) :
    opt (X86.Pilot.RV2.mid W l Kn x) = (skS W.z (2 + foldAt l) x).bind fun y => (gr W.z 15 y).bind fun y =>
      (ns W.z (X86.Model.Sponge.skip (W.mu l) y.1, y.2)).bind fun y => (gr W.z 17 y).bind fun y =>
        (opt (X86.Pilot.RV2.merk W l (X86.Pilot.RV2.sq W l y).1 (X86.Pilot.RV2.smp (X86.Pilot.RV2.sq W l y).2))).bind
          fun y => opt (Kn y) := by
  simp only [X86.Pilot.RV2.mid, X86.Pilot.RV2.md2, X86.Pilot.RV2.md3, X86.Pilot.RV2.md4, X86.Pilot.RV2.md5,
    opt_bind]
  rfl

theorem fin_eq (W : X86.Pilot.RV2.WP) (l : ℕ) (x : WS) :
    opt (X86.Pilot.RV2.fin W l x) = (skS W.z (2 ^ W.mu l + foldAt l) x).bind fun y => (gr W.z 17 y).bind fun y =>
      (opt (X86.Pilot.RV2.merk W l (X86.Pilot.RV2.sq W l y).1 (X86.Pilot.RV2.sq W l y).2)).bind
        fun y => rs W.z 3 (W.mu l) y := by
  simp only [X86.Pilot.RV2.fin, X86.Pilot.RV2.fn2, X86.Pilot.RV2.fn3, X86.Pilot.RV2.fn4, opt_bind]
  rfl

end X86Bridge.Pin

end

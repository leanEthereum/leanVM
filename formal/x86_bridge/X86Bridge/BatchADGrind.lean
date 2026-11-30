module

public import X86Bridge.BatchADRounds
public import LeanVM.FvEntry.Phases

/-!
# `aggregate_deferred_claims`' transcript before its rounds: the x86 model's is `formal/`'s

* `fsNew_label`: `FiatShamirState::from_label` seeded with the label's lanes is `FvEntry.Batch.fromLabel`;
* `obsAll_rel`: the cells observed in order (`ADModel.obsAll`) are `observe`s;
* `cells_eq`: the model's cells (`ADModel.cells`, from the input's count, public inputs and claims) are the statement's
  `cellsBeforeChallenge` of the children whose claims and public inputs the input holds (`ChildrenAt`);
* `grind_lam`: the least passing nonce (`ADModel.IsNonce`) is `grind`'s, and the challenge drawn after it (`grindS`)
  is `sample`'s.
-/

@[expose] public section

namespace X86Bridge.BatchAD

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gpow)
open LeanVM.FvEntry.Batch (observe sample grind fromLabel)
open LeanVM.Node (ChildClaims batchingLabel padToRate)
open LeanVM.Guest.Batch (cellsBeforeChallenge childCells childCountCells)
open X86.Model (V pair)
open X86.Pilot.SampleVecModel (Fs zeroRate)
open X86.Pilot.ADModel (In obs obsAll cells pad permN IsNonce grindS lamBits)
open X86Bridge.Hash (FsRel fs_absorb_rel kf eOf)

/-! ## The seed and the observes -/

/-- **`from_label` with the label's lanes** is `formal/`'s `fromLabel`. -/
theorem fsNew_label (h : Nat → BitVec 64)
    (hh : ∀ j < 4, h j = (X86.Model.Keccak.lane (X86.Pilot.HasherModel.keccak256L batchingLabel) j).toBitVec) :
    FsRel (X86.Pilot.ADModel.fsNew h fun _ => 0) (fromLabel batchingLabel) := by
  have hs : X86.Pilot.ADModel.seedW h (fun _ => 0) = X86Bridge.Hash.seedW
      (fun j => (X86.Model.Keccak.lane (X86.Pilot.HasherModel.keccak256L batchingLabel) j).toBitVec) fun _ => 0 := by
    unfold X86.Pilot.ADModel.seedW X86Bridge.Hash.seedW
    refine congrArg Vector.ofFn (funext fun j => ?_)
    by_cases hj : j.val < 4
    · simp only [hj, ↓reduceIte, hh j.val hj]
    · simp only [hj, ↓reduceIte]
  have hr := X86Bridge.Hash.fsFromLabel_rel batchingLabel
  unfold X86.Pilot.ADModel.fsNew
  rw [hs]
  exact hr

/-- **Observes in order keep the relation.** -/
theorem obsAll_rel : ∀ (xs : List V) {f : Fs} {sp : Sponge}, FsRel f sp → sp.pending.length ≤ 4 →
    FsRel (obsAll f xs) ((xs.map vE).foldl observe sp) ∧ ((xs.map vE).foldl observe sp).pending.length ≤ 4
  | [], _, _, h, hl => ⟨h, hl⟩
  | x :: xs, _, _, h, hl => by
    obtain ⟨h1, h2⟩ := obs_rel h hl x
    exact obsAll_rel xs h1 h2

/-! ## The cells -/

/-- **What the input holds of the children**: child `i`'s public input's halves, its fresh claim at `2 i` and its
carried claim at `2 i + 1`. -/
structure ChildrenAt (I : In) (children : List ChildClaims) : Prop where
  len : children.length = I.npi
  pi : ∀ i (h : i < children.length), digestHalves children[i].publicInput = (vE (I.pi i 0), vE (I.pi i 1))
  fresh : ∀ i (h : i < children.length), children[i].freshClaim = ⟨(I.pt (2 * i)).map vE, vE (I.val (2 * i))⟩
  carried : ∀ i (h : i < children.length),
    children[i].carriedClaim = ⟨(I.pt (2 * i + 1)).map vE, vE (I.val (2 * i + 1))⟩

theorem pad_map (xs : List V) : (pad xs).map vE = padToRate (xs.map vE) := by
  unfold pad padToRate LeanVM.Guest.Batch.zerosToWholeRate
  rw [List.map_append, List.map_replicate, vE_zero, List.length_map]
  rfl

/-- A list's `flatMap`, by index. -/
theorem flatMap_index {α β : Type} (F : α → List β) : ∀ (l : List α) (G : Nat → List β),
    (∀ i (h : i < l.length), F l[i] = G i) → l.flatMap F = (List.range l.length).flatMap G
  | [], _, _ => rfl
  | a :: l, G, hG => by
    have h0 : F a = G 0 := hG 0 (by simp)
    rw [List.flatMap_cons, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, h0,
      flatMap_index F l (fun i => G (i + 1)) fun i h => hG (i + 1) (by simp; omega)]

/-- **The cells before the challenge are the statement's.** -/
theorem cells_eq {I : In} {children : List ChildClaims} (hc : ChildrenAt I children)
    (hcnt : vE I.cnt = gpow I.npi) : (cells I).map vE = cellsBeforeChallenge children := by
  unfold cells cellsBeforeChallenge childCountCells
  rw [List.map_append, pad_map, List.map_cons, List.map_nil, hcnt, hc.len, List.map_flatMap,
    flatMap_index childCells children (fun i => (pad ([I.pi i 0, I.pi i 1] ++ I.pt (2 * i) ++ [I.val (2 * i)] ++
      I.pt (2 * i + 1) ++ [I.val (2 * i + 1)])).map vE) fun i h => ?_, hc.len]
  rw [pad_map]
  unfold childCells LeanVM.Node.ChildClaims.words LeanVM.Node.DeferredBytecodeClaim.cells
  rw [hc.pi i h, hc.fresh i h, hc.carried i h]
  simp

/-! ## The batching challenge -/

theorem nonceOf_eq (n : Nat) : LeanVM.Prover.nonceOf n = eOf (BitVec.ofNat 64 n) 0 := rfl

theorem kf_eq : (keccakF1600 : KeccakState → Id KeccakState) = kf := rfl

/-- **A nonce's permutation is the model's** (`ADModel.permN`): its proof-of-work lane, and the sponge after with
its challenge held. -/
theorem absorbNonce_perm {f : Fs} {sp : Sponge} (h : FsRel f sp) (hl : sp.pending.length ≤ 4) (j : Nat) :
    Id.run (absorbNonce kf sp (LeanVM.Prover.nonceOf j)) = (X86.Model.Keccak.lane (permN f j) 2,
      ⟨permN f j, [], some (challengeOf (permN f j))⟩) := by
  have hr := fs_absorb_rel h hl (BitVec.ofNat 64 j) 0 4
  have hs : duplexInput (Id.run (absorb kf sp (eOf (BitVec.ofNat 64 j) 0) (4 : BitVec 64).toNat)) =
      (X86.Pilot.ADModel.fsAbsorb f (BitVec.ofNat 64 j) 0 4).state := hr.1.state.symm
  rw [nonceOf_eq]
  show (Keccak.lane (keccakF1600 (duplexInput (Id.run (absorb kf sp (eOf (BitVec.ofNat 64 j) 0)
      (4 : BitVec 64).toNat)))) 2,
    (⟨keccakF1600 (duplexInput (Id.run (absorb kf sp (eOf (BitVec.ofNat 64 j) 0) (4 : BitVec 64).toNat))), [],
      some (challengeOf (keccakF1600 (duplexInput (Id.run (absorb kf sp (eOf (BitVec.ofNat 64 j) 0)
        (4 : BitVec 64).toNat)))))⟩ : Sponge)) = _
  rw [hs, permN, X86Bridge.Hash.keccakF1600_eq, X86Bridge.Hash.lane_eq]

/-- **The pass test is the model's.** -/
theorem nonceOk_eq {f : Fs} {sp : Sponge} (h : FsRel f sp) (hl : sp.pending.length ≤ 4) (bits j : Nat) :
    LeanVM.FvEntry.Phases.nonceOk kf bits false sp j =
      decide ((X86.Model.Keccak.lane (permN f j) 2).toNat % 2 ^ bits = 0) := by
  unfold LeanVM.FvEntry.Phases.nonceOk
  rw [absorbNonce_perm h hl j]
  simp only [powOk, LeanVM.Prover.nonceUsable, Bool.not_false, Bool.true_or, Bool.and_true]

theorem lamBits_eq : LeanVM.Guest.Batch.batchLambdaGrindBits = lamBits := by decide

/-- **The batching grind and challenge**: the least passing nonce below `u64::MAX` is `grind`'s, and the state and
challenge after it (`grindS`) are `sample`'s. -/
theorem grind_lam {f : Fs} {sp : Sponge} (h : FsRel f sp) (hl : sp.pending.length ≤ 4) {n : Nat}
    (hN : IsNonce f lamBits n) (hn : n + 1 < 2 ^ 64) :
    ∃ sp1, grind LeanVM.Guest.Batch.batchLambdaGrindBits sp = some (some (LeanVM.Prover.nonceOf n), sp1) ∧
      FsRel (grindS f n).1 (sample sp1).2 ∧ (sample sp1).2.pending.length ≤ 4 ∧ vE (grindS f n).2 = (sample sp1).1 := by
  obtain ⟨-, hp, hmin⟩ := hN
  have hfind : Id.run (LeanVM.Prover.findNonceM kf lamBits false sp (2 ^ 64 - 1)) =
      some (LeanVM.Prover.nonceOf n) := by
    refine (LeanVM.FvEntry.Phases.findNonce_eq_some_iff kf lamBits false sp _ _).2
      ⟨n, by omega, ?_, fun j hj => ?_, rfl⟩
    · rw [nonceOk_eq h hl]
      exact decide_eq_true hp
    · rw [nonceOk_eq h hl]
      exact decide_eq_false (hmin j hj)
  refine ⟨⟨permN f n, [], some (challengeOf (permN f n))⟩, ?_, ⟨?_, rfl, rfl⟩, Nat.zero_le _, ?_⟩
  · have h2 : lamBits ≠ 0 := by decide
    simp only [grind, lamBits_eq, h2, ↓reduceIte, kf_eq, hfind, absorbNonce_perm h hl n]
  · exact X86Bridge.Hash.zeroRate_eq _ _
  · show vE (pair _ _) = challengeOf (permN f n)
    rw [vE_pair, X86Bridge.Hash.challengeOf_eq, X86Bridge.Hash.lane_eq]

end X86Bridge.BatchAD

end

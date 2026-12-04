module

public import Zkvm.Extraction.AgreementSet.Fast.Forward
public import Zkvm.EndToEnd.Sound.SkelPairs
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The seed and the skeleton's replay, on the dictionary

The extractor's permutation is the first forward answer (`fwdF (fwdIndex qs)`), which the
dictionary answers as `fwdD` (`Forward.lean`). Here every function that called it through a
permutation argument, written first-order with the dictionary `d` read and never captured:

* the bytecode's words, each instruction's slots computed once (`bytecodeWordsF`);
* the duplex (`duplexD`, `absorbD`, `squeezeD`, `absorbNonceD`), Keccak-256 (`keccak256D`) and
  the seed (`seedD`), each the generic one at `fwdD d` (`absorbD_eq`, …, `seedD_eq`); a duplex
  builds the waiting scalars' lanes once (`duplexInputD`), a block its lanes in one walk
  (`blockLanes`), read from the data itself, not its first block cut off;
* **`skelReplayD`**: `skelReplayP (fwdD d)` (`skelReplayD_eq`).
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Common
  Common.Parameters Common.Transcript
open Common.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Ram Cost.Ram

@[expose] public section

/-! ## The duplex -/

/-- `duplexInput`, the waiting scalars' lanes built once. -/
def duplexInputD (sp : Sponge) : KeccakState :=
  let lanes := (pendingLanes sp.pending).toArray
  Vector.ofFn fun i ↦ if i.val < 16 then lanes.getD i 0 else Keccak.lane sp.state i

theorem duplexInputD_eq (sp : Sponge) : duplexInputD sp = duplexInput sp := by
  simp [duplexInputD, duplexInput, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- `duplex` at `fwdD d`. -/
def duplexD (d : Dict) (sp : Sponge) : Option Sponge :=
  match fwdD d (duplexInputD sp) with
  | some s => some ⟨s, [], sp.ground⟩
  | none => none

theorem duplexD_eq (d : Dict) (sp : Sponge) : duplexD d sp = duplex (m := Option) (fwdD d) sp := by
  unfold duplexD duplex
  rw [duplexInputD_eq]
  cases fwdD d (duplexInput sp) <;> rfl

/-- `absorb` at `fwdD d`. -/
def absorbD (d : Dict) (sp : Sponge) (x : E) (tag : ℕ) : Option Sponge :=
  if sp.pending.length = rateScalars then
    match duplexD d sp with
    | some sp => some { sp with pending := sp.pending ++ [(x, tag)] }
    | none => none
  else some { sp with pending := sp.pending ++ [(x, tag)] }

theorem absorbD_eq (d : Dict) (sp : Sponge) (x : E) (tag : ℕ) :
    absorbD d sp x tag = absorb (m := Option) (fwdD d) sp x tag := by
  unfold absorbD Common.Transcript.absorb
  split
  · rw [duplexD_eq]
    cases duplex (m := Option) (fwdD d) sp <;> rfl
  · rfl

/-- `squeeze` at `fwdD d`. -/
def squeezeD (d : Dict) (sp : Sponge) : Option (E × Sponge) :=
  match sp.ground with
  | some c => some (c, { sp with ground := none })
  | none =>
    match duplexD d sp with
    | some sp => some (challengeOf sp.state, sp)
    | none => none

theorem squeezeD_eq (d : Dict) (sp : Sponge) :
    squeezeD d sp = squeeze (m := Option) (fwdD d) sp := by
  obtain ⟨state, pending, ground⟩ := sp
  cases ground with
  | some c => rfl
  | none =>
    unfold squeezeD squeeze
    rw [duplexD_eq]
    cases duplex (m := Option) (fwdD d) ⟨state, pending, none⟩ <;> rfl

/-- `absorbNonce` at `fwdD d`. -/
def absorbNonceD (d : Dict) (sp : Sponge) (nonce : E) : Option (UInt64 × Sponge) :=
  match absorbD d sp nonce dsPowNonce with
  | some sp =>
    match duplexD d sp with
    | some sp => some (Keccak.lane sp.state 2, { sp with ground := some (challengeOf sp.state) })
    | none => none
  | none => none

theorem absorbNonceD_eq (d : Dict) (sp : Sponge) (nonce : E) :
    absorbNonceD d sp nonce = absorbNonce (m := Option) (fwdD d) sp nonce := by
  unfold absorbNonceD absorbNonce
  rw [absorbD_eq]
  cases absorb (m := Option) (fwdD d) sp nonce dsPowNonce with
  | none => rfl
  | some sp =>
    simp only [duplexD_eq, Option.bind_eq_bind, Option.bind_some]
    cases duplex (m := Option) (fwdD d) sp <;> rfl

/-! ## Keccak-256 and the seed -/

/-- `bytecodeWords`, each instruction's slots computed once (as `Cli/FastBytecode`'s
`bytecodeWordsFast`, which compiles it natively and no proof imports), read by `getD`. -/
def bytecodeWordsF (prog : LeanIsaProgram) : List K :=
  let sl : Array (Vector K 16) :=
    Array.ofFn fun i : Fin (2 ^ prog.logSize) ↦
      Arithmetization.instructionSlots (prog.instructions i)
  let idx := List.finRange (2 ^ prog.logSize)
  (List.finRange 16).flatMap fun s ↦ idx.map fun i ↦ (sl.getD i.val 0)[s]

theorem bytecodeWordsF_eq (prog : LeanIsaProgram) : bytecodeWordsF prog = bytecodeWords prog := by
  unfold bytecodeWordsF bytecodeWords
  refine List.flatMap_congr fun s _ ↦ List.map_congr_left fun i _ ↦ ?_
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp

/-- The next `n` bytes' little-endian word, byte `j` shifted by `8·(k + j)`, or'ed into
`acc`: one walk. -/
def leWordGo : ℕ → List UInt8 → ℕ → UInt64 → UInt64
  | 0, _, _, acc => acc
  | _ + 1, [], _, acc => acc
  | n + 1, b :: bs, k, acc => leWordGo n bs (k + 1) (acc ||| b.toUInt64 <<< (8 * k).toUInt64)

/-- The first `n` little-endian lanes of a byte string (`littleEndianLane`), in one pass. -/
def blockLanes : ℕ → List UInt8 → List UInt64
  | 0, _ => []
  | n + 1, bs => leWordGo 8 bs 0 0 :: blockLanes n (bs.drop 8)

theorem leWordGo_eq : ∀ (n : ℕ) (bs : List UInt8) (k : ℕ) (acc : UInt64),
    leWordGo n bs k acc = (List.range n).foldl
      (fun acc j ↦ acc ||| (bs.getD j 0).toUInt64 <<< (8 * (k + j)).toUInt64) acc
  | 0, _, _, acc => rfl
  | n + 1, [], k, acc => by
    simp [leWordGo]
  | n + 1, b :: bs, k, acc => by
    rw [leWordGo, leWordGo_eq n bs (k + 1), List.range_succ_eq_map, List.foldl_cons,
      List.foldl_map]
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
    congr 1
    funext acc j
    rw [show k + (j + 1) = k + 1 + j by omega]

theorem littleEndianLane_drop (bs : List UInt8) (i : ℕ) :
    littleEndianLane (bs.drop 8) i = littleEndianLane bs (i + 1) := by
  unfold littleEndianLane
  congr 1
  funext acc k
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
    show 8 + (8 * i + k) = 8 * (i + 1) + k by omega]

theorem getD_blockLanes : ∀ (n : ℕ) (bs : List UInt8) (i : ℕ), i < n →
    (blockLanes n bs).getD i 0 = littleEndianLane bs i
  | n + 1, bs, 0, _ => by
    rw [blockLanes, List.getD_cons_zero, leWordGo_eq, littleEndianLane]
    simp only [Nat.mul_zero, Nat.zero_add]
  | n + 1, bs, i + 1, h => by
    rw [blockLanes, List.getD_cons_succ, getD_blockLanes n _ i (by omega), littleEndianLane_drop]

/-- A block's lanes below the rate read its first `rate` bytes only. -/
theorem littleEndianLane_take (bs : List UInt8) {i : ℕ} (hi : i < 17) :
    littleEndianLane (bs.take rate) i = littleEndianLane bs i := by
  unfold littleEndianLane
  refine List.foldl_ext _ _ _ fun acc k hk ↦ ?_
  rw [List.mem_range] at hk
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take,
    ite_eq_left_of_eq_true _ _ (eq_true (by simp only [rate]; omega))]

/-- The permutation's input when absorbing a block whose lanes are `lane`. -/
def blockInput (state : KeccakState) (lane : ℕ → UInt64) : KeccakState :=
  Vector.ofFn fun i ↦ if i.val < 17 then Keccak.lane state i ^^^ lane i else Keccak.lane state i

theorem blockInput_congr (state : KeccakState) {f g : ℕ → UInt64} (h : ∀ i < 17, f i = g i) :
    blockInput state f = blockInput state g := by
  ext i hi
  simp only [blockInput, Vector.getElem_ofFn]
  split_ifs with h'
  · rw [h i h']
  · rfl

/-- `absorbBlockWith` at `fwdD d`, the block's lanes read in one pass. -/
def absorbBlockD (d : Dict) (state : KeccakState) (block : List UInt8) : Option KeccakState :=
  let lanes := (blockLanes 17 block).toArray
  fwdD d (blockInput state fun i ↦ lanes.getD i 0)

theorem absorbBlockD_eq (d : Dict) (state : KeccakState) (block : List UInt8) :
    absorbBlockD d state block = absorbBlockWith (m := Option) (fwdD d) state block := by
  have h := blockInput_congr state (f := fun i ↦ (blockLanes 17 block).toArray.getD i 0)
    (g := littleEndianLane block) fun i hi ↦ by
      rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
        getD_blockLanes 17 block i hi]
  rw [absorbBlockD]
  exact congrArg (fwdD d) h

/-- `absorbWith` at `fwdD d`: a whole block read off the data, not cut off it. -/
def absorbWithD (d : Dict) : ℕ → KeccakState → List UInt8 → Option KeccakState
  | 0, state, data => absorbBlockD d state (padBlock data)
  | n + 1, state, data =>
    match absorbBlockD d state data with
    | some state => absorbWithD d n state (data.drop rate)
    | none => none

theorem absorbBlockWith_take (d : Dict) (state : KeccakState) (data : List UInt8) :
    absorbBlockWith (m := Option) (fwdD d) state (data.take rate) =
      absorbBlockWith (m := Option) (fwdD d) state data :=
  congrArg (fwdD d) (blockInput_congr state fun _ hi ↦ littleEndianLane_take data hi)

theorem absorbWithD_eq (d : Dict) :
    ∀ (n : ℕ) (state : KeccakState) (data : List UInt8),
      absorbWithD d n state data = absorbWith (m := Option) (fwdD d) n state data
  | 0, _, _ => absorbBlockD_eq _ _ _
  | n + 1, state, data => by
    rw [absorbWithD, absorbWith, absorbBlockD_eq, absorbBlockWith_take]
    cases absorbBlockWith (m := Option) (fwdD d) state data with
    | none => rfl
    | some s => exact absorbWithD_eq d n s _

/-- `keccak256With` at `fwdD d`. -/
def keccak256D (d : Dict) (data : List UInt8) : Option Digest256 :=
  match absorbWithD d (data.length / rate) (Vector.replicate 25 0) data with
  | some s => some #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]
  | none => none

theorem keccak256D_eq (d : Dict) (data : List UInt8) :
    keccak256D d data = keccak256With (m := Option) (fwdD d) data := by
  unfold keccak256D Common.KeccakHash.keccak256With
  rw [absorbWithD_eq]
  cases absorbWith (m := Option) (fwdD d) _ _ data <;> rfl

/-- `seedWithHash` at `keccak256With (fwdD d)` and `fwdD d`. -/
def seedD (d : Dict) (bytecode : List K) (publicInput : Digest256) : Option KeccakState :=
  match keccak256D d (versionTag ++ bytecode.flatMap K.toBytes) with
  | some iv => fwdD d (seedInput iv publicInput)
  | none => none

theorem seedD_eq (d : Dict) (bytecode : List K) (publicInput : Digest256) :
    seedD d bytecode publicInput =
      seedWithHash (Common.KeccakHash.keccak256With (m := Option) (fwdD d)) (fwdD d) bytecode
        publicInput := by
  unfold seedD seedWithHash fiatShamirIvWithHash
  rw [keccak256D_eq]
  cases keccak256With (m := Option) (fwdD d) _ <;> rfl

/-! ## The skeleton's replay -/

/-- **`skelReplayP` at `fwdD d`.** -/
def skelReplayD (d : Dict) : List Op → VerifierProgramState →
    Option (List EvP × VerifierProgramState)
  | [], s => some ([], s)
  | .read :: sk, s => match s.stream, s.sponge.ground with
    | x :: xs, none =>
      match absorbD d s.sponge x dsObserve with
      | some sp =>
        (skelReplayD d sk { s with sponge := sp, stream := xs }).map fun r ↦
          ((some x, none) :: r.1, r.2)
      | none => none
    | _, _ => none
  | .sample :: sk, s =>
    match squeezeD d s.sponge with
    | some c =>
      (skelReplayD d sk { s with sponge := c.2 }).map fun r ↦ ((none, some c.1) :: r.1, r.2)
    | none => none
  | .grind _ :: sk, s => match s.stream, s.sponge.ground with
    | n :: xs, none =>
      match absorbNonceD d s.sponge n with
      | some c =>
        (skelReplayD d sk { s with sponge := c.2, stream := xs }).map fun r ↦
          ((none, none) :: r.1, r.2)
      | none => none
    | _, _ => none
  | .commit height width :: sk, s => match s.stream, s.sponge.ground with
    | x0 :: x1 :: xs, none =>
      match absorbD d s.sponge x0 dsObserve with
      | some sp0 =>
        match absorbD d sp0 x1 dsObserve with
        | some sp1 =>
          let roots := s.roots ++ [(Common.KeccakHash.digestFromHalves (x0, x1), height, width)]
          (skelReplayD d sk { s with sponge := sp1, stream := xs, roots := roots }).map fun r ↦
            ((none, none) :: r.1, r.2)
        | none => none
      | none => none
    | _, _ => none
  | .query :: sk, s => match s.openings with
    | _ :: rest =>
      (skelReplayD d sk { s with openings := rest }).map fun r ↦ ((none, none) :: r.1, r.2)
    | [] => none

theorem skelReplayD_eq (d : Dict) : ∀ (sk : List Op) (s : VerifierProgramState),
    skelReplayD d sk s = skelReplayP (fwdD d) sk s
  | [], s => rfl
  | op :: sk, ⟨sponge, stream, openings, roots⟩ => by
    cases op with
    | read =>
      rcases stream with _ | ⟨x, xs⟩
      · rfl
      · rcases hg : sponge.ground with _ | g
        · simp only [skelReplayD, skelReplayP, hg, absorbD_eq]
          rcases absorb (m := Option) (fwdD d) sponge x dsObserve with _ | sp
          · rfl
          · simp only [Option.bind_some, skelReplayD_eq d sk]
        · simp only [skelReplayD, skelReplayP, hg]
    | sample =>
      simp only [skelReplayD, skelReplayP, squeezeD_eq]
      rcases squeeze (m := Option) (fwdD d) sponge with _ | c
      · rfl
      · simp only [Option.bind_some, skelReplayD_eq d sk]
    | grind b =>
      rcases stream with _ | ⟨x, xs⟩
      · rfl
      · rcases hg : sponge.ground with _ | g
        · simp only [skelReplayD, skelReplayP, hg, absorbNonceD_eq]
          rcases absorbNonce (m := Option) (fwdD d) sponge x with _ | c
          · rfl
          · simp only [Option.bind_some, skelReplayD_eq d sk]
        · simp only [skelReplayD, skelReplayP, hg]
    | commit ht w =>
      rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · rfl
      · rfl
      · rcases hg : sponge.ground with _ | g
        · simp only [skelReplayD, skelReplayP, hg, absorbD_eq]
          rcases absorb (m := Option) (fwdD d) sponge x0 dsObserve with _ | sp0
          · rfl
          · simp only [Option.bind_some]
            rcases absorb (m := Option) (fwdD d) sp0 x1 dsObserve with _ | sp1
            · rfl
            · simp only [Option.bind_some, skelReplayD_eq d sk]
        · simp only [skelReplayD, skelReplayP, hg]
    | query =>
      rcases openings with _ | ⟨phase, rest⟩
      · rfl
      · simp only [skelReplayD, skelReplayP, skelReplayD_eq d sk]

end

end LeanVM.Extraction.AgreementSet.Direct

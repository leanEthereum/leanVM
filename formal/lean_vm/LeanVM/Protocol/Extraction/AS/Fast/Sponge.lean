module

public import LeanVM.Protocol.LeanVMRpmAS
public import LeanVM.Ram.Tables.Keys
public import LeanVM.Protocol.EndToEnd.Sound.SkelPairs

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 forward256)

/-!
# The seed and the skeleton's replay, on the dictionary

The extractor's permutation is the store's first forward answer, EthLib's `forward256 d`, and
its Keccak-256 is Keccak-256 over those answers (`graphHash d`). Here every function that called
them through a permutation argument, written first-order with the dictionary `d` read and never
captured:

* the bytecode's words, each instruction's slots computed once (`bytecodeWordsF`);
* the duplex (`duplexD`, `absorbD`, `squeezeD`, `absorbNonceD`) and the seed (`seedD`), each the
  generic one at `forward256 d` and `graphHash d` (`absorbD_eq`, …, `seedD_eq`); a duplex builds
  the waiting scalars' lanes once (`duplexInputD`);
* **`skelReplayD`**: `skelReplayP (forward256 d)` (`skelReplayD_eq`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Ram

@[expose] public section

/-! ## The duplex -/

/-- `duplexInput`, the waiting scalars' lanes built once. -/
def duplexInputD (sp : Sponge) : State :=
  let lanes := (pendingLanes sp.pending).toArray
  State.ofFn fun i ↦ if i.val < 16 then lanes.getD i 0 else State.getD sp.state i

theorem duplexInputD_eq (sp : Sponge) : duplexInputD sp = duplexInput sp := by
  ext i
  simp [duplexInputD, duplexInput, Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- `duplex` at `forward256 d`. -/
def duplexD (d : Dict) (sp : Sponge) : Option Sponge :=
  match forward256 d (duplexInputD sp) with
  | some s => some ⟨s, [], sp.ground⟩
  | none => none

theorem duplexD_eq (d : Dict) (sp : Sponge) : duplexD d sp = duplex (m := Option) (forward256 d) sp := by
  unfold duplexD duplex
  rw [duplexInputD_eq]
  cases forward256 d (duplexInput sp) <;> rfl

/-- `absorb` at `forward256 d`. -/
def absorbD (d : Dict) (sp : Sponge) (x : E) (tag : ℕ) : Option Sponge :=
  if sp.pending.length = rateScalars then
    match duplexD d sp with
    | some sp => some { sp with pending := sp.pending ++ [(x, tag)] }
    | none => none
  else some { sp with pending := sp.pending ++ [(x, tag)] }

theorem absorbD_eq (d : Dict) (sp : Sponge) (x : E) (tag : ℕ) :
    absorbD d sp x tag = absorb (m := Option) (forward256 d) sp x tag := by
  unfold absorbD absorb
  split
  · rw [duplexD_eq]
    cases duplex (m := Option) (forward256 d) sp <;> rfl
  · rfl

/-- `squeeze` at `forward256 d`. -/
def squeezeD (d : Dict) (sp : Sponge) : Option (E × Sponge) :=
  match sp.ground with
  | some c => some (c, { sp with ground := none })
  | none =>
    match duplexD d sp with
    | some sp => some (challengeOf sp.state, sp)
    | none => none

theorem squeezeD_eq (d : Dict) (sp : Sponge) :
    squeezeD d sp = squeeze (m := Option) (forward256 d) sp := by
  obtain ⟨state, pending, ground⟩ := sp
  cases ground with
  | some c => rfl
  | none =>
    unfold squeezeD squeeze
    rw [duplexD_eq]
    cases duplex (m := Option) (forward256 d) ⟨state, pending, none⟩ <;> rfl

/-- `absorbNonce` at `forward256 d`. -/
def absorbNonceD (d : Dict) (sp : Sponge) (nonce : E) : Option (UInt64 × Sponge) :=
  match absorbD d sp nonce dsPowNonce with
  | some sp =>
    match duplexD d sp with
    | some sp => some (State.getD sp.state 2, { sp with ground := some (challengeOf sp.state) })
    | none => none
  | none => none

theorem absorbNonceD_eq (d : Dict) (sp : Sponge) (nonce : E) :
    absorbNonceD d sp nonce = absorbNonce (m := Option) (forward256 d) sp nonce := by
  unfold absorbNonceD absorbNonce
  rw [absorbD_eq]
  cases absorb (m := Option) (forward256 d) sp nonce dsPowNonce with
  | none => rfl
  | some sp =>
    simp only [duplexD_eq, Option.bind_eq_bind, Option.bind_some]
    cases duplex (m := Option) (forward256 d) sp <;> rfl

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

/-- **The seed** on the store `d`: Keccak-256 of the bytecode over its first forward answers
(`graphHash`, EthLib's `keccak256ToLanesWith`), then the permutation of the initial state. -/
def seedD (d : Dict) (bytecode : List K) (publicInput : Lanes4) : Option State :=
  match graphHash d (versionTag ++ bytecode.flatMap K.toBytes) with
  | some iv => forward256 d (seedInput iv publicInput)
  | none => none

theorem seedD_eq (d : Dict) (bytecode : List K) (publicInput : Lanes4) :
    seedD d bytecode publicInput =
      seedWithHash (graphHash d) (forward256 d) bytecode publicInput := by
  unfold seedD seedWithHash fiatShamirIvWithHash
  cases graphHash d _ <;> rfl

/-! ## The skeleton's replay -/

/-- **`skelReplayP` at `forward256 d`.** -/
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
          let roots := s.roots ++ [(KeccakHash.digestFromHalves (x0, x1), height, width)]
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
    skelReplayD d sk s = skelReplayP (forward256 d) sk s
  | [], s => rfl
  | op :: sk, ⟨sponge, stream, openings, roots⟩ => by
    cases op with
    | read =>
      rcases stream with _ | ⟨x, xs⟩
      · rfl
      · rcases hg : sponge.ground with _ | g
        · simp only [skelReplayD, skelReplayP, hg, absorbD_eq]
          rcases absorb (m := Option) (forward256 d) sponge x dsObserve with _ | sp
          · rfl
          · simp only [Option.bind_some, skelReplayD_eq d sk]
        · simp only [skelReplayD, skelReplayP, hg]
    | sample =>
      simp only [skelReplayD, skelReplayP, squeezeD_eq]
      rcases squeeze (m := Option) (forward256 d) sponge with _ | c
      · rfl
      · simp only [Option.bind_some, skelReplayD_eq d sk]
    | grind b =>
      rcases stream with _ | ⟨x, xs⟩
      · rfl
      · rcases hg : sponge.ground with _ | g
        · simp only [skelReplayD, skelReplayP, hg, absorbNonceD_eq]
          rcases absorbNonce (m := Option) (forward256 d) sponge x with _ | c
          · rfl
          · simp only [Option.bind_some, skelReplayD_eq d sk]
        · simp only [skelReplayD, skelReplayP, hg]
    | commit ht w =>
      rcases stream with _ | ⟨x0, _ | ⟨x1, xs⟩⟩
      · rfl
      · rfl
      · rcases hg : sponge.ground with _ | g
        · simp only [skelReplayD, skelReplayP, hg, absorbD_eq]
          rcases absorb (m := Option) (forward256 d) sponge x0 dsObserve with _ | sp0
          · rfl
          · simp only [Option.bind_some]
            rcases absorb (m := Option) (forward256 d) sp0 x1 dsObserve with _ | sp1
            · rfl
            · simp only [Option.bind_some, skelReplayD_eq d sk]
        · simp only [skelReplayD, skelReplayP, hg]
    | query =>
      rcases openings with _ | ⟨phase, rest⟩
      · rfl
      · simp only [skelReplayD, skelReplayP, skelReplayD_eq d sk]

end

end LeanVM.Extraction.AS.Direct

module

public import LeanVM.Protocol.Extraction.AS.Fast.Forward
public import LeanVM.Protocol.EndToEnd.Sound.SkelPairs

/-!
# The seed and the skeleton's replay, on the dictionary

The extractor's permutation is the first forward answer (`fwdF (fwdIndex qs)`), which the
dictionary answers as `fwdD` (`Forward.lean`). Here every function that called it through a
permutation argument, written first-order with the dictionary `d` read and never captured:

* the bytecode's words, each instruction's slots computed once (`bytecodeWordsF`);
* the duplex (`duplexD`, `absorbD`, `squeezeD`, `absorbNonceD`), Keccak-256 (`keccak256D`) and
  the seed (`seedD`), each the generic one at `fwdD d` (`absorbD_eq`, …, `seedD_eq`);
* **`skelReplayD`**: `skelReplayP (fwdD d)` (`skelReplayD_eq`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Ram

@[expose] public section

/-! ## The duplex -/

/-- `duplex` at `fwdD d`. -/
def duplexD (d : Dict) (sp : Sponge) : Option Sponge :=
  match fwdD d (duplexInput sp) with
  | some s => some ⟨s, [], sp.ground⟩
  | none => none

theorem duplexD_eq (d : Dict) (sp : Sponge) : duplexD d sp = duplex (m := Option) (fwdD d) sp := by
  unfold duplexD duplex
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
  unfold absorbD absorb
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
    show _ = Option.bind (duplex (m := Option) (fwdD d) sp) _
    simp only [duplexD_eq]
    cases duplex (m := Option) (fwdD d) sp <;> rfl

/-! ## Keccak-256 and the seed -/

/-- `bytecodeWords`, each instruction's slots computed once. -/
def bytecodeWordsF (prog : LeanIsaProgram) : List K :=
  let sl : Array (Vector K 16) :=
    Array.ofFn fun i : Fin (2 ^ prog.logSize) ↦ Arithmetization.instructionSlots (prog.instructions i)
  let idx := List.finRange (2 ^ prog.logSize)
  (List.finRange 16).flatMap fun s ↦ idx.map fun i ↦ (sl.getD i.val 0)[s]

theorem bytecodeWordsF_eq (prog : LeanIsaProgram) : bytecodeWordsF prog = bytecodeWords prog := by
  unfold bytecodeWordsF bytecodeWords
  refine List.flatMap_congr fun s _ ↦ List.map_congr_left fun i _ ↦ ?_
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp

/-- `absorbBlockWith` at `fwdD d`. -/
def absorbBlockD (d : Dict) (state : KeccakState) (block : List UInt8) : Option KeccakState :=
  fwdD d (Vector.ofFn fun i ↦
    if i.val < 17 then Keccak.lane state i ^^^ littleEndianLane block i else Keccak.lane state i)

/-- `absorbWith` at `fwdD d`. -/
def absorbWithD (d : Dict) : ℕ → KeccakState → List UInt8 → Option KeccakState
  | 0, state, data => absorbBlockD d state (padBlock data)
  | n + 1, state, data =>
    match absorbBlockD d state (data.take rate) with
    | some state => absorbWithD d n state (data.drop rate)
    | none => none

theorem absorbWithD_eq (d : Dict) :
    ∀ (n : ℕ) (state : KeccakState) (data : List UInt8),
      absorbWithD d n state data = absorbWith (m := Option) (fwdD d) n state data
  | 0, _, _ => rfl
  | n + 1, state, data => by
    rw [absorbWithD, absorbWith]
    change _ = Option.bind (absorbBlockD d state (data.take rate)) _
    cases absorbBlockD d state (data.take rate) with
    | none => rfl
    | some s => exact absorbWithD_eq d n s _

/-- `keccak256With` at `fwdD d`. -/
def keccak256D (d : Dict) (data : List UInt8) : Option Digest256 :=
  match absorbWithD d (data.length / rate) (Vector.replicate 25 0) data with
  | some s => some #v[Keccak.lane s 0, Keccak.lane s 1, Keccak.lane s 2, Keccak.lane s 3]
  | none => none

theorem keccak256D_eq (d : Dict) (data : List UInt8) :
    keccak256D d data = keccak256With (m := Option) (fwdD d) data := by
  unfold keccak256D keccak256With
  rw [absorbWithD_eq]
  cases absorbWith (m := Option) (fwdD d) _ _ data <;> rfl

/-- `seedWithHash` at `keccak256With (fwdD d)` and `fwdD d`. -/
def seedD (d : Dict) (bytecode : List K) (publicInput : Digest256) : Option KeccakState :=
  match keccak256D d (versionTag ++ bytecode.flatMap K.toBytes) with
  | some iv => fwdD d (seedInput iv publicInput)
  | none => none

theorem seedD_eq (d : Dict) (bytecode : List K) (publicInput : Digest256) :
    seedD d bytecode publicInput =
      seedWithHash (KeccakHash.keccak256With (m := Option) (fwdD d)) (fwdD d) bytecode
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

end LeanVM.Extraction.AS.Direct

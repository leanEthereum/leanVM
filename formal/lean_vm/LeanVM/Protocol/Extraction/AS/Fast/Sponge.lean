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
  the seed (`seedD`), each the generic one at `fwdD d` (`absorbD_eq`, …, `seedD_eq`); a duplex
  builds the waiting scalars' lanes once (`duplexInputD`), a block its lanes in one walk
  (`blockLanes`), read from the data itself, not its first block cut off;
* **`skelReplayD`**: `skelReplayP (fwdD d)` on the state without the record of what a run read
  (`ReplayState`, `skelReplayD_eq`): the replay reads the sponge, the bytes and the roots only;
  what it leaves, `skelReplayD_spec`.
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Ram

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

/-- The replay's state without the record of what a run read: the sponge, the bytes not yet read
and the roots. The replay reads nothing else. -/
structure ReplayState where
  sponge : Sponge
  proof : Bytes
  roots : List (Digest256 × ℕ × ℕ × ℕ)

/-- A verifier state's sponge, bytes and roots. -/
def ReplayState.of (s : VerifierProgramState) : ReplayState := ⟨s.sponge, s.proof, s.roots⟩

/-- **`skelReplayP` at `fwdD d`**, on the state without the record. -/
def skelReplayD (d : Dict) : List Op → List E → ReplayState → Option (List EvP × ReplayState)
  | [], _, s => some ([], s)
  | .read :: sk, cs, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none =>
      match absorbD d s.sponge x dsObserve with
      | some sp =>
        (skelReplayD d sk cs ⟨sp, rest, s.roots⟩).map fun r ↦ ((some x, none) :: r.1, r.2)
      | none => none
    | _, _ => none
  | .sample :: sk, cs, s =>
    match squeezeD d s.sponge with
    | some c =>
      (skelReplayD d sk (c.1 :: cs) ⟨c.2, s.proof, s.roots⟩).map fun r ↦
        ((none, some c.1) :: r.1, r.2)
    | none => none
  | .grind _ :: sk, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none =>
      match absorbNonceD d s.sponge n with
      | some c =>
        (skelReplayD d sk [] ⟨c.2, rest, s.roots⟩).map fun r ↦ ((none, none) :: r.1, r.2)
      | none => none
    | _, _ => none
  | .commit height width row :: sk, _, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest0), none =>
      match takeScalar rest0 with
      | some (x1, rest) =>
        match absorbD d s.sponge x0 dsObserve with
        | some sp0 =>
          match absorbD d sp0 x1 dsObserve with
          | some sp1 =>
            let roots := s.roots ++ [(KeccakHash.digestFromHalves (x0, x1), height, width, row)]
            (skelReplayD d sk [] ⟨sp1, rest, roots⟩).map fun r ↦ ((none, none) :: r.1, r.2)
          | none => none
        | none => none
      | none => none
    | _, _ => none
  | .query i depth count :: sk, cs, s => match s.roots[i]? with
    | some (_, height, _, row) =>
      match skipOpeningBytes height row (positionsOf depth count count cs.reverse) s.proof with
      | some rest =>
        (skelReplayD d sk [] ⟨s.sponge, rest, s.roots⟩).map fun r ↦ ((none, none) :: r.1, r.2)
      | none => none
    | none => none

/-- **The replay without the record is the replay's**: its events, and its state's sponge, bytes
and roots. -/
theorem skelReplayD_eq (d : Dict) : ∀ (sk : List Op) (cs : List E) (s : VerifierProgramState),
    skelReplayD d sk cs (.of s) =
      (skelReplayP (fwdD d) sk cs s).map fun r ↦ (r.1, ReplayState.of r.2)
  | [], _, s => rfl
  | op :: sk, cs, s => by
    cases op with
    | read =>
      simp only [skelReplayD, skelReplayP, ReplayState.of, absorbD_eq]
      rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g
      · rfl
      · rfl
      · dsimp only
        rcases absorb (m := Option) (fwdD d) s.sponge x dsObserve with _ | sp
        · rfl
        · have ih := skelReplayD_eq d sk cs { s with sponge := sp, proof := rest }
          simp only [ReplayState.of] at ih
          simp only [Option.bind_some, ih]
          rcases skelReplayP (fwdD d) sk cs _ with _ | r <;> rfl
      · rfl
    | sample =>
      simp only [skelReplayD, skelReplayP, ReplayState.of, squeezeD_eq]
      rcases squeeze (m := Option) (fwdD d) s.sponge with _ | c
      · rfl
      · have ih := skelReplayD_eq d sk (c.1 :: cs) { s with sponge := c.2 }
        simp only [ReplayState.of] at ih
        simp only [Option.bind_some, ih]
        rcases skelReplayP (fwdD d) sk _ _ with _ | r <;> rfl
    | grind b =>
      simp only [skelReplayD, skelReplayP, ReplayState.of, absorbNonceD_eq]
      rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g
      · rfl
      · rfl
      · dsimp only
        rcases absorbNonce (m := Option) (fwdD d) s.sponge x with _ | c
        · rfl
        · have ih := skelReplayD_eq d sk [] { s with sponge := c.2, proof := rest }
          simp only [ReplayState.of] at ih
          simp only [Option.bind_some, ih]
          rcases skelReplayP (fwdD d) sk [] _ with _ | r <;> rfl
      · rfl
    | commit ht w row =>
      simp only [skelReplayD, skelReplayP, ReplayState.of, absorbD_eq]
      rcases takeScalar s.proof with _ | ⟨x0, rest0⟩ <;> rcases s.sponge.ground with _ | g
      · rfl
      · rfl
      · dsimp only
        rcases takeScalar rest0 with _ | ⟨x1, rest⟩
        · rfl
        · rcases absorb (m := Option) (fwdD d) s.sponge x0 dsObserve with _ | sp0
          · rfl
          · simp only [Option.bind_some]
            rcases absorb (m := Option) (fwdD d) sp0 x1 dsObserve with _ | sp1
            · rfl
            · have ih := skelReplayD_eq d sk [] { s with
                sponge := sp1, proof := rest,
                roots := s.roots ++ [(KeccakHash.digestFromHalves (x0, x1), ht, w, row)] }
              simp only [ReplayState.of] at ih
              simp only [Option.bind_some, ih]
              rcases skelReplayP (fwdD d) sk [] _ with _ | r <;> rfl
      · rfl
    | query i depth count =>
      simp only [skelReplayD, skelReplayP, ReplayState.of]
      rcases s.roots[i]? with _ | ⟨root, height, width, row⟩
      · rfl
      · dsimp only
        rcases skipOpeningBytes height row _ s.proof with _ | rest
        · rfl
        · have ih := skelReplayD_eq d sk [] { s with proof := rest }
          simp only [ReplayState.of] at ih
          simp only [ih]
          rcases skelReplayP (fwdD d) sk [] _ with _ | r <;> rfl

/-- The shapes `(height, width, row)` of a skeleton's commitments, in order: what its replay
appends to the roots. -/
def skelShapes : List Op → List (ℕ × ℕ × ℕ)
  | [] => []
  | .commit height width row :: sk => (height, width, row) :: skelShapes sk
  | _ :: sk => skelShapes sk

/-- **What a replay leaves**: an entry an operation, the skeleton's commitments' shapes after the
roots, and a suffix of the bytes. -/
theorem skelReplayD_spec {d : Dict} : ∀ (sk : List Op) (cs : List E) (s : ReplayState)
    {r : List EvP × ReplayState}, skelReplayD d sk cs s = some r →
      r.1.length = sk.length ∧
        r.2.roots.map Prod.snd = s.roots.map Prod.snd ++ skelShapes sk ∧
        ∃ pre : Bytes, s.proof = pre ++ r.2.proof
  | [], cs, s, r, h => by
    simp only [skelReplayD, Option.some.injEq] at h
    subst h
    exact ⟨rfl, by simp [skelShapes], [], rfl⟩
  | op :: sk, cs, s, r, h => by
    cases op with
    | read =>
      simp only [skelReplayD] at h
      rcases ht : takeScalar s.proof with _ | ⟨x, rest⟩
      · simp [ht] at h
      rcases hg : s.sponge.ground with _ | g
      · rcases hv : absorbD d s.sponge x dsObserve with _ | sp
        · simp [ht, hg, hv] at h
        · simp only [ht, hg, hv, Option.map_eq_some_iff] at h
          obtain ⟨r', h', rfl⟩ := h
          obtain ⟨hl, hr, p1, hp⟩ := skelReplayD_spec sk _ _ h'
          obtain ⟨p0, -, hp0⟩ := takeScalar_eq_some ht
          exact ⟨by simp [hl], by simpa [skelShapes] using hr, p0 ++ p1, by
            rw [hp0, show rest = p1 ++ r'.2.proof from hp, List.append_assoc]⟩
      · simp [ht, hg] at h
    | sample =>
      simp only [skelReplayD] at h
      rcases hv : squeezeD d s.sponge with _ | c
      · simp [hv] at h
      · simp only [hv, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        obtain ⟨hl, hr, p1, hp⟩ := skelReplayD_spec sk _ _ h'
        exact ⟨by simp [hl], by simpa [skelShapes] using hr, p1, hp⟩
    | grind b =>
      simp only [skelReplayD] at h
      rcases ht : takeScalar s.proof with _ | ⟨x, rest⟩
      · simp [ht] at h
      rcases hg : s.sponge.ground with _ | g
      · rcases hv : absorbNonceD d s.sponge x with _ | c
        · simp [ht, hg, hv] at h
        · simp only [ht, hg, hv, Option.map_eq_some_iff] at h
          obtain ⟨r', h', rfl⟩ := h
          obtain ⟨hl, hr, p1, hp⟩ := skelReplayD_spec sk _ _ h'
          obtain ⟨p0, -, hp0⟩ := takeScalar_eq_some ht
          exact ⟨by simp [hl], by simpa [skelShapes] using hr, p0 ++ p1, by
            rw [hp0, show rest = p1 ++ r'.2.proof from hp, List.append_assoc]⟩
      · simp [ht, hg] at h
    | commit height width row =>
      simp only [skelReplayD] at h
      rcases ht : takeScalar s.proof with _ | ⟨x0, rest0⟩
      · simp [ht] at h
      rcases hg : s.sponge.ground with _ | g
      · rcases ht1 : takeScalar rest0 with _ | ⟨x1, rest⟩
        · simp [ht, hg, ht1] at h
        rcases hv : absorbD d s.sponge x0 dsObserve with _ | sp0
        · simp [ht, hg, ht1, hv] at h
        rcases hu : absorbD d sp0 x1 dsObserve with _ | sp1
        · simp [ht, hg, ht1, hv, hu] at h
        simp only [ht, hg, ht1, hv, hu, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        obtain ⟨hl, hr, p2, hp⟩ := skelReplayD_spec sk _ _ h'
        obtain ⟨p0, -, hp0⟩ := takeScalar_eq_some ht
        obtain ⟨p1, -, hp1⟩ := takeScalar_eq_some ht1
        exact ⟨by simp [hl], by simpa [skelShapes] using hr, p0 ++ (p1 ++ p2), by
          rw [hp0, hp1, show rest = p2 ++ r'.2.proof from hp, List.append_assoc,
            List.append_assoc]⟩
      · simp [ht, hg] at h
    | query i depth count =>
      simp only [skelReplayD] at h
      rcases hroot : s.roots[i]? with _ | ⟨root, height, width, row⟩
      · simp [hroot] at h
      rcases ho : skipOpeningBytes height row (positionsOf depth count count cs.reverse) s.proof
        with _ | rest
      · simp [hroot, ho] at h
      · simp only [hroot, ho, Option.map_eq_some_iff] at h
        obtain ⟨r', h', rfl⟩ := h
        obtain ⟨hl, hr, p1, hp⟩ := skelReplayD_spec sk _ _ h'
        obtain ⟨p0, -, hp0⟩ := dropBytes_eq_some ho
        exact ⟨by simp [hl], by simpa [skelShapes] using hr, p0 ++ p1, by
          rw [hp0, show rest = p1 ++ r'.2.proof from hp, List.append_assoc]⟩

end

end LeanVM.Extraction.AS.Direct

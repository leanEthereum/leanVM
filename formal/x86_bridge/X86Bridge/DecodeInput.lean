module

public import X86Bridge.DecodeRead

/-!
# `fv_entry::decode`: the Rust-shaped model is `formal/`'s `decodeInput`

`decodeW` is `decode` (`crates/fv_entry/src/lib.rs`) step for step over the reader model (`X86Bridge.DecodeRead`):
the inverse rate's byte, the children (each claims' bytes decoded by `AggregateClaims::from_bytes`, `claimsFromBytesW`,
its `decode_claims` reading `count * 64` bytes at once under `checked_mul`; then the proof, `proofW`), the leanXMSS and
the leanSPHINCS signers as raw arrays, and nothing left. Keys, messages, signatures and siblings stay bytes, words
`BitVec 64`; `InputW.toInput` reads them as `formal/` does.

**Where `formal/` differs from the Rust.** `formal/`'s `readProof` fails on a child whose deferred point is not `vars`
long, so `decodeInput` answers `none` (`Error::Decode`, `-1`); the Rust's `Reader::proof` checks nothing
(`AggregateProof::__from_parts`), and `__aggregate_with` refuses such a child as `InvalidChild` (`Error::Prove`, `-2`).
`decodeInput_eq` states exactly that: `decodeInput` is the model's input where every child's point is `vars` long, and
`none` otherwise, including where the model decodes. On an input with a child of another point length, the end
statement's `fvProve` therefore says `-1` where the binary returns `-2`; with the check dropped from `readProof`
(`aggregate` already refuses the child, `Node.lean`), `decodeInput` is `(decodeW input).map InputW.toInput`.
-/

@[expose] public section

namespace X86Bridge.Decode

open LeanVM.Parameters LeanVM.FvEntry LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (laneOfBytes kOfBytes eOfBytes digestOfBytes)

/-! ## The model -/

/-- A Merkle path (`MerklePath`): its leaf index, its leaf's words, its siblings' bytes. -/
structure PathW where
  leafIndex : BitVec 64
  leaf : List (BitVec 64)
  siblings : List (List UInt8)

/-- A child's proof (`AggregateProof`): the deferred point and the stream, each element two words, and the phases of
paths. -/
structure ProofW where
  point : List (BitVec 64 × BitVec 64)
  stream : List (BitVec 64 × BitVec 64)
  openings : List (List PathW)

/-- A path, as `Reader::proof` reads it. -/
def pathW : RdW PathW := do
  let leafIndex ← wordW
  let leaf := (← itemsW 8).map fun w ↦ BitVec.ofNat 64 (Nat.ofBytes w)
  let siblings ← itemsW 32
  return ⟨leafIndex, leaf, siblings⟩

/-- The phases: a count, then each phase's paths, a count and the paths. -/
def openingsW : RdW (List (List PathW)) := do loopW (do loopW pathW (← lenW) []) (← lenW) []

/-- **`Reader::proof`**: the point, the stream, the phases. -/
def proofW : RdW ProofW := do
  let point := (← itemsW 16).map scalarW
  let stream := (← itemsW 16).map scalarW
  let openings ← openingsW
  return ⟨point, stream, openings⟩

/-- Claims (`AggregateClaims`): the leanXMSS and leanSPHINCS key and message bytes, the DA root's bytes. -/
structure ClaimsW where
  xmss : List (List UInt8 × List UInt8)
  sphincs : List (List UInt8 × List UInt8)
  da : Option (List UInt8)

/-- **`decode_claims`**: a `u64` count, then `count * 64` bytes at once (`checked_mul`), as key, message pairs. -/
def decodeClaimsW (bytes : List UInt8) : Option (List (List UInt8 × List UInt8) × List UInt8) := do
  let (count, rest) ← (takeW 8).run bytes
  let count := Nat.ofBytes count
  if count * 64 < 2 ^ 64 then
    let (pairs, rest) ← (takeW (count * 64)).run rest
    return ((chunksW 64 count pairs).map fun p ↦ (p.take 32, p.drop 32), rest)
  else none

/-- The DA root's bytes after the claims: `[0]`, or `1` and 32 bytes. -/
def daW (rest : List UInt8) : Option (Option (List UInt8)) :=
  match rest with
  | [0] => some none
  | 1 :: root => if root.length = 32 then some (some root) else none
  | _ => none

/-- **`AggregateClaims::from_bytes`**. -/
def claimsFromBytesW (bytes : List UInt8) : Option ClaimsW := do
  let (xmss, rest) ← decodeClaimsW bytes
  let (sphincs, rest) ← decodeClaimsW rest
  let da ← daW rest
  return ⟨xmss, sphincs, da⟩

/-- What `decode` returns: the inverse rate's log, the children, the leanXMSS and leanSPHINCS signers' key, message
and signature bytes. -/
structure InputW where
  logInvRate : ℕ
  children : List (ClaimsW × ProofW)
  xmss : List (List UInt8 × List UInt8 × List UInt8)
  sphincs : List (List UInt8 × List UInt8 × List UInt8)

/-- A child: its claims' bytes decoded, then its proof. -/
def childW : RdW (ClaimsW × ProofW) := do
  let some claims := claimsFromBytesW (← bytesW) | failure
  return (claims, ← proofW)

/-- The children: a count, then each child. -/
def childrenW : RdW (List (ClaimsW × ProofW)) := do loopW childW (← lenW) []

/-- A signer: its 32-byte key, 32-byte message and `sigLen`-byte signature. -/
def signerW (sigLen : ℕ) : RdW (List UInt8 × List UInt8 × List UInt8) := do
  let pk ← takeW 32
  return (pk, ← takeW 32, ← takeW sigLen)

/-- The signers: a count, then each signer. -/
def signersW (sigLen : ℕ) : RdW (List (List UInt8 × List UInt8 × List UInt8)) := do
  loopW (signerW sigLen) (← lenW) []

/-- The reads of `decode`. -/
def inputW : RdW InputW := do
  let logInvRate := ((← takeW 1).headD 0).toNat
  let children ← childrenW
  let xmss ← signersW 2404
  let sphincs ← signersW 7740
  return ⟨logInvRate, children, xmss, sphincs⟩

/-- **`decode`**: the input, `None` where a read fails or bytes are left. -/
def decodeW (input : List UInt8) : Option InputW :=
  match inputW.run input with
  | some (decoded, []) => some decoded
  | _ => none

/-! ## As `formal/` reads it -/

/-- A path as `formal/`'s `Opening`. -/
def PathW.toOpening (p : PathW) : Opening := ⟨p.leafIndex.toNat, p.leaf.map toK, p.siblings.map digestOfBytes⟩

/-- A proof as `formal/`'s. -/
def ProofW.toProof (p : ProofW) : AggregateProof :=
  ⟨p.point.map toE, ⟨p.stream.map toE, p.openings.map fun ph ↦ ph.map PathW.toOpening⟩⟩

/-- A claim's key and message as `formal/`'s. -/
def claimOf {PublicKey : Type} (keyOf : List UInt8 → PublicKey) (c : List UInt8 × List UInt8) :
    PublicKey × HashSig.Message :=
  (keyOf c.1, messageOf c.2)

/-- Claims as `formal/`'s. -/
def ClaimsW.toClaims (c : ClaimsW) : AggregateClaims :=
  ⟨c.xmss.map (claimOf xmssPublicKeyOf), c.sphincs.map (claimOf sphincsPublicKeyOf), c.da.map digestOfBytes⟩

/-- A child as `formal/`'s. -/
def toChild (c : ClaimsW × ProofW) : AggregateClaims × AggregateProof := (c.1.toClaims, c.2.toProof)

/-- A leanXMSS signer as `formal/`'s. -/
def toXmss (s : List UInt8 × List UInt8 × List UInt8) : XmssSigner :=
  (xmssPublicKeyOf s.1, messageOf s.2.1, xmssSignatureOf s.2.2)

/-- A leanSPHINCS signer as `formal/`'s. -/
def toSphincs (s : List UInt8 × List UInt8 × List UInt8) : SphincsSigner :=
  (sphincsPublicKeyOf s.1, messageOf s.2.1, sphincsSignatureOf s.2.2)

/-- The input as `formal/`'s. -/
def InputW.toInput (i : InputW) : Input :=
  ⟨i.logInvRate, i.children.map toChild, i.xmss.map toXmss, i.sphincs.map toSphincs⟩

/-- A child's point is `vars` long. -/
def pointOk (vars : ℕ) (c : ClaimsW × ProofW) : Bool := decide (c.2.point.length = vars)

/-! ## `formal/`'s decoder, named by parts -/

/-- `formal/`'s child. -/
def childF (vars : ℕ) : Read (AggregateClaims × AggregateProof) := do
  let some claims := AggregateClaims.fromBytes (← readBytes) | failure
  return (claims, ← readProof vars)

/-- `formal/`'s leanXMSS signer. -/
def xmssF : Read XmssSigner := do
  return (xmssPublicKeyOf (← take 32), messageOf (← take 32), xmssSignatureOf (← take 2404))

/-- `formal/`'s leanSPHINCS signer. -/
def sphincsF : Read SphincsSigner := do
  return (sphincsPublicKeyOf (← take 32), messageOf (← take 32), sphincsSignatureOf (← take 7740))

/-- `formal/`'s reads. -/
def inputF (vars : ℕ) : Read Input := do
  let logInvRate := leNat (← take 1)
  let children ← readCounted (childF vars)
  let xmss ← readCounted xmssF
  let sphincs ← readCounted sphincsF
  return ⟨logInvRate, children, xmss, sphincs⟩

theorem decodeInput_eq_inputF (vars : ℕ) (input : List UInt8) :
    decodeInput vars input = readAll (inputF vars) input :=
  rfl

/-! ## The steps agree -/

theorem take_map_run {β : Type} (N : ℕ) (g : List UInt8 → β) (r : List UInt8) :
    (do return g (← take N) : Read β).run r = ((take N).run r).map fun p ↦ (g p.1, p.2) := by
  simp only [StateT.run_bind, StateT.run_pure]
  cases (take N).run r <;> rfl

theorem failure_run {α : Type} (s : List UInt8) : (failure : Read α).run s = none := by
  rw [StateT.run_failure]
  rfl

theorem take_length {n : ℕ} {r b r' : List UInt8} (h : (take n).run r = some (b, r')) : b.length = n := by
  rw [take_run] at h
  by_cases h1 : n ≤ r.length
  · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    simp [h1]
  · simp [h1] at h

/-- A counted run of `N`-byte reads. -/
theorem readCounted_take {β : Type} (N : ℕ) (g g' : List UInt8 → β) (hg : ∀ b, b.length = N → g b = g' b)
    (r : List UInt8) :
    (readCounted (do return g (← take N))).run r = ((itemsW N).run r).map fun p ↦ (p.1.map g', p.2) :=
  readCounted_items N g g' _ (take_map_run N g) hg r

theorem readScalar_run (r : List UInt8) :
    readScalar.run r = ((take 16).run r).map fun p ↦ (eOfBytes p.1, p.2) :=
  take_map_run 16 eOfBytes r

theorem readU64_run (r : List UInt8) : readU64.run r = (wordW.run r).map fun p ↦ (p.1.toNat, p.2) := by
  simp only [readU64, wordW, takeW_eq, StateT.run_bind, StateT.run_pure, take_run]
  by_cases h : 8 ≤ r.length
  · have hl : (r.take 8).length = 8 := by simp [h]
    have hlt := ofBytes_lt (r.take 8)
    rw [hl] at hlt
    simp only [h, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.map_some,
      BitVec.toNat_ofNat, leNat_eq]
    rw [Nat.mod_eq_of_lt (by omega)]
  · simp [h]

/-- **A path** is the model's. -/
theorem readPath_run (r : List UInt8) : readPath.run r = (pathW.run r).map fun p ↦ (p.1.toOpening, p.2) := by
  simp only [readPath, pathW, StateT.run_bind, readU64_run,
    readCounted_take 8 kOfBytes (fun w ↦ toK (BitVec.ofNat 64 (Nat.ofBytes w))) kOfBytes_eq,
    readCounted_take 32 digestOfBytes digestOfBytes (fun _ _ ↦ rfl)]
  cases (wordW.run r) with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    cases ((itemsW 8).run p.2) with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_some]
      cases ((itemsW 32).run q.2) with
      | none => rfl
      | some u =>
        simp [PathW.toOpening, List.map_map]

/-- **The phases** are the model's. -/
theorem readOpenings_run (r : List UInt8) :
    (readCounted (readCounted readPath)).run r =
      (openingsW.run r).map fun p ↦ (p.1.map fun ph ↦ ph.map PathW.toOpening, p.2) :=
  readCounted_loop_map _ _ _ (readCounted_loop_map readPath pathW PathW.toOpening readPath_run) r

/-- **A child's proof** is the model's, `formal/` refusing a point not `vars` long. -/
theorem readProof_run (vars : ℕ) (r : List UInt8) :
    (readProof vars).run r =
      (proofW.run r).bind fun p ↦ if p.1.point.length = vars then some (p.1.toProof, p.2) else none := by
  simp only [readProof, proofW, StateT.run_bind, readOpenings_run,
    readCounted_items 16 eOfBytes (fun b ↦ toE (scalarW b)) readScalar readScalar_run eOfBytes_eq]
  cases ((itemsW 16).run r) with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    cases ((itemsW 16).run p.2) with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_some]
      cases (openingsW.run q.2) with
      | none => rfl
      | some u =>
        simp only [Option.map_some, Option.bind_some, List.length_map]
        by_cases h : (p.1.map scalarW).length = vars
        · rw [List.length_map] at h
          simp [h, ProofW.toProof, List.map_map]
        · rw [List.length_map] at h
          simp [h]

/-! ## The claims -/

/-- Two reads of 32 bytes are one of 64, split. -/
theorem pair_run {PublicKey : Type} (keyOf : List UInt8 → PublicKey) (r : List UInt8) :
    (do return (keyOf (← take 32), messageOf (← take 32)) : Read (PublicKey × HashSig.Message)).run r =
      ((take 64).run r).map fun p ↦ (claimOf keyOf (p.1.take 32, p.1.drop 32), p.2) := by
  simp only [StateT.run_bind, StateT.run_pure, take_run]
  by_cases h : 64 ≤ r.length
  · simp [h, show 32 ≤ r.length by omega, show 32 ≤ r.length - 32 by omega, claimOf, List.take_take,
      List.drop_take, List.drop_drop]
  · by_cases h2 : 32 ≤ r.length
    · simp [h, h2, show ¬32 ≤ r.length - 32 by omega]
    · simp [h, h2]

theorem decodeClaimsW_length {bytes : List UInt8} {ps : List (List UInt8 × List UInt8)} {rest : List UInt8}
    (h : decodeClaimsW bytes = some (ps, rest)) : rest.length ≤ bytes.length := by
  unfold decodeClaimsW at h
  simp only [takeW, StateT.run] at h
  by_cases h1 : 8 ≤ bytes.length
  · simp only [h1, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
    split_ifs at h
    all_goals simp only [Option.bind_some, Option.bind_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    simp only [List.length_drop]
    omega
  · simp [h1] at h

/-- **`decode_claims`** is `formal/`'s `readClaims`, on fewer than `2^64` bytes. -/
theorem readClaims_run {PublicKey : Type} (keyOf : List UInt8 → PublicKey) (bytes : List UInt8)
    (hb : bytes.length < 2 ^ 64) :
    (readClaims keyOf).run bytes = (decodeClaimsW bytes).map fun p ↦ (p.1.map (claimOf keyOf), p.2) := by
  simp only [readClaims, StateT.run_bind,
    readMany_take 64 (fun x ↦ claimOf keyOf (x.take 32, x.drop 32)) _ (pair_run keyOf), decodeClaimsW, takeW_eq,
    readU64, take_run, StateT.run_pure]
  by_cases h1 : 8 ≤ bytes.length
  · simp only [h1, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, leNat_eq]
    have hd : (bytes.drop 8).length ≤ bytes.length := by simp
    by_cases h3 : Nat.ofBytes (bytes.take 8) * 64 ≤ (bytes.drop 8).length
    · have h2 : Nat.ofBytes (bytes.take 8) * 64 < 2 ^ 64 := by omega
      simp only [h2, h3, ↓reduceIte, Option.bind_some, Option.map_some, List.reverse_nil, List.nil_append,
        List.map_map]
      rfl
    · by_cases h2 : Nat.ofBytes (bytes.take 8) * 64 < 2 ^ 64
      · simp only [h2, h3, ↓reduceIte, Option.bind_none, Option.map_none]
      · simp only [h2, h3, ↓reduceIte, Option.map_none]
  · simp [h1]

/-- **`AggregateClaims::from_bytes`** is `formal/`'s, on fewer than `2^64` bytes. -/
theorem fromBytes_eq (bytes : List UInt8) (hb : bytes.length < 2 ^ 64) :
    AggregateClaims.fromBytes bytes = (claimsFromBytesW bytes).map ClaimsW.toClaims := by
  unfold AggregateClaims.fromBytes claimsFromBytesW
  rw [readClaims_run _ _ hb]
  cases h1 : decodeClaimsW bytes with
  | none => rfl
  | some p =>
    obtain ⟨xs, rest⟩ := p
    have hr : rest.length < 2 ^ 64 := Nat.lt_of_le_of_lt (decodeClaimsW_length h1) hb
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    rw [readClaims_run _ _ hr]
    cases h2 : decodeClaimsW rest with
    | none => rfl
    | some q =>
      obtain ⟨ys, rest2⟩ := q
      simp only [Option.map_some, Option.bind_some]
      unfold daW
      split <;> split <;> simp_all [ClaimsW.toClaims]

/-! ## The children and the signers -/

theorem readU32_lt {r : List UInt8} {n : ℕ} {r' : List UInt8} (h : readU32.run r = some (n, r')) : n < 2 ^ 32 := by
  simp only [readU32, StateT.run_bind, StateT.run_pure, take_run] at h
  by_cases h1 : 4 ≤ r.length
  · simp only [h1, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [← h.1, leNat_eq]
    have := ofBytes_lt (r.take 4)
    rw [show (r.take 4).length = 4 by simp [h1]] at this
    exact this
  · simp [h1] at h

/-- **A child** is the model's, `formal/` refusing a point not `vars` long. -/
theorem childF_run (vars : ℕ) (r : List UInt8) :
    (childF vars).run r =
      (childW.run r).bind fun p ↦ if pointOk vars p.1 then some (toChild p.1, p.2) else none := by
  simp only [childF, childW, bytesW, readBytes, lenW_eq, takeW_eq, StateT.run_bind]
  cases h1 : readU32.run r with
  | none => rfl
  | some p =>
    obtain ⟨n, r1⟩ := p
    have hn := readU32_lt h1
    simp only [Option.bind_eq_bind, Option.bind_some, take_run]
    by_cases h2 : n ≤ r1.length
    · simp only [h2, ↓reduceIte, Option.bind_some]
      rw [fromBytes_eq _ (by simp; omega)]
      cases claimsFromBytesW (r1.take n) with
      | none => simp only [Option.map_none, failure_run, Option.bind_none]
      | some cl =>
        simp only [Option.map_some, StateT.run_bind, StateT.run_pure, readProof_run, Option.bind_eq_bind,
          Option.bind_assoc]
        cases proofW.run (r1.drop n) with
        | none => rfl
        | some q =>
          simp only [Option.bind_some, pointOk, decide_eq_true_eq]
          split <;> simp_all [toChild]
    · simp [h2]

theorem readMany_child (vars n : ℕ) (r : List UInt8) :
    (LeanVM.FvEntry.readMany (childF vars) n []).run r =
      ((loopW childW n []).run r).bind fun p ↦ if p.1.all (pointOk vars) then some (p.1.map toChild, p.2) else none :=
  readMany_loop (childF vars) childW toChild (pointOk vars) (childF_run vars) n [] r rfl

/-- **The children** are the model's, `formal/` refusing a point not `vars` long. -/
theorem readChildren_run (vars : ℕ) (r : List UInt8) :
    (readCounted (childF vars)).run r =
      (childrenW.run r).bind fun p ↦ if p.1.all (pointOk vars) then some (p.1.map toChild, p.2) else none := by
  simp only [readCounted, childrenW, lenW_eq, StateT.run_bind, Option.bind_eq_bind, Option.bind_assoc]
  cases readU32.run r with
  | none => rfl
  | some p => exact readMany_child vars p.1 p.2

theorem signer_run {S : Type} (sigLen : ℕ) (toS : List UInt8 × List UInt8 × List UInt8 → S) (fF : Read S)
    (hF : fF = (do return toS (← take 32, ← take 32, ← take sigLen))) (r : List UInt8) :
    fF.run r = ((signerW sigLen).run r).map fun p ↦ (toS p.1, p.2) := by
  subst hF
  simp only [signerW, takeW_eq, StateT.run_bind, StateT.run_pure]
  cases (take 32).run r with
  | none => rfl
  | some p =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases (take 32).run p.2 with
    | none => rfl
    | some q =>
      simp only [Option.bind_some]
      cases (take sigLen).run q.2 with
      | none => rfl
      | some u => rfl

/-- **The leanXMSS signers** are the model's. -/
theorem readXmss_run (r : List UInt8) :
    (readCounted xmssF).run r = ((signersW 2404).run r).map fun p ↦ (p.1.map toXmss, p.2) :=
  readCounted_loop_map xmssF (signerW 2404) toXmss (signer_run 2404 toXmss xmssF rfl) r

/-- **The leanSPHINCS signers** are the model's. -/
theorem readSphincs_run (r : List UInt8) :
    (readCounted sphincsF).run r = ((signersW 7740).run r).map fun p ↦ (p.1.map toSphincs, p.2) :=
  readCounted_loop_map sphincsF (signerW 7740) toSphincs (signer_run 7740 toSphincs sphincsF rfl) r

/-! ## The input -/

/-- **`formal/`'s reads are `decode`'s**, `formal/` refusing a child whose point is not `vars` long. -/
theorem inputF_run (vars : ℕ) (input : List UInt8) :
    (inputF vars).run input =
      (inputW.run input).bind fun p ↦
        if p.1.children.all (pointOk vars) then some (p.1.toInput, p.2) else none := by
  simp only [inputF, inputW, takeW_eq, StateT.run_bind, readChildren_run, readXmss_run, readSphincs_run,
    Option.bind_eq_bind, Option.bind_assoc]
  cases h0 : (take 1).run input with
  | none => rfl
  | some p =>
    obtain ⟨b, r1⟩ := p
    obtain ⟨x, rfl⟩ : ∃ x, b = [x] := List.length_eq_one_iff.mp (take_length h0)
    simp only [Option.bind_some]
    cases childrenW.run r1 with
    | none => rfl
    | some q =>
      obtain ⟨cs, r2⟩ := q
      simp only [Option.bind_some]
      by_cases hc : cs.all (pointOk vars) = true
      · simp only [hc, ↓reduceIte, Option.bind_some]
        cases (signersW 2404).run r2 with
        | none => rfl
        | some u =>
          simp only [Option.map_some, Option.bind_some]
          cases (signersW 7740).run u.2 with
          | none => rfl
          | some w =>
            simp only [Option.map_some, Option.bind_some, StateT.run_pure, Option.pure_def, hc, ↓reduceIte,
              InputW.toInput, leNat_eq]
            simp [Nat.ofBytes]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.bind_none]
        cases (signersW 2404).run r2 with
        | none => rfl
        | some u =>
          simp only [Option.bind_some]
          cases (signersW 7740).run u.2 with
          | none => rfl
          | some w => simp [hc]

/-- **`decode` is `formal/`'s `decodeInput`** where every child's deferred point is `vars` long; `decodeInput` is
`none` on an input with another point, where `decode` decodes. -/
theorem decodeInput_eq (vars : ℕ) (input : List UInt8) :
    decodeInput vars input =
      (decodeW input).bind fun i ↦ if i.children.all (pointOk vars) then some i.toInput else none := by
  rw [decodeInput_eq_inputF, readAll, inputF_run, decodeW]
  cases inputW.run input with
  | none => rfl
  | some p =>
    obtain ⟨i, rest⟩ := p
    simp only [Option.bind_some]
    by_cases hc : i.children.all (pointOk vars) = true
    · cases rest <;> simp [hc]
    · cases rest <;> simp [hc]

end X86Bridge.Decode

end

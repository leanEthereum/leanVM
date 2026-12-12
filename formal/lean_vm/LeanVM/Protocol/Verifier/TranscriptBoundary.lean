-- SPDX-License-Identifier: CC0-1.0 OR MIT OR Apache-2.0
module

public import Statement.Verifier.Transcript
import LeanVM.Protocol.OpenWithHash

/-!
# Where the verifier's proof readers meet

The front reader consumes scalar encodings and the back reader consumes opening rows and
sibling digests. In an accepted proof, the scalar count identifies their common boundary.
The verifier's final emptiness check requires both readers to consume the whole proof.
-/

@[expose] public section

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics
open LeanVM.Protocol.KeccakHash (digestBytes digestFromHalves)

namespace LeanVM.Protocol.Compile

/-- The suffix a successful back parser consumed is enough to replay it over
any replacement for the unread prefix. -/
private def BackStable {α : Type} (read : Bytes → Option (α × Bytes)) : Prop :=
  ∀ input value rest, read input = some (value, rest) →
    ∃ suffix, input = rest ++ suffix ∧ ∀ fresh, read (fresh ++ suffix) = some (value, fresh)

private theorem atSuffix (n : Nat) (fresh suffix : Bytes) (h : suffix.length = n) :
    takeBytesBack n (fresh ++ suffix) = some (suffix, fresh) := by
  simp [takeBytesBack, h]

private theorem takeBytesBack_stable (n : Nat) : BackStable (takeBytesBack n) := by
  intro input value rest h
  obtain ⟨hlen, hsplit⟩ := takeBytesBack_eq_some h
  exact ⟨value, hsplit, fun fresh ↦ atSuffix n fresh value hlen⟩

private theorem map_back {α β : Type} {read : Bytes → Option (α × Bytes)}
    (stable : BackStable read) (f : α → β) :
    BackStable (fun input ↦ (read input).map fun (value, rest) ↦ (f value, rest)) := by
  intro input value rest h
  obtain ⟨⟨a, remain⟩, ha, heq⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  obtain ⟨suffix, hin, replay⟩ := stable _ _ _ ha
  refine ⟨suffix, hin, fun fresh ↦ ?_⟩
  change (read (fresh ++ suffix)).map (fun (value, rest) ↦ (f value, rest)) = _
  rw [replay]
  rfl

private theorem bind_back {α β : Type} {read : Bytes → Option (α × Bytes)}
    {next : α → Bytes → Option (β × Bytes)} (stable : BackStable read)
    (restStable : ∀ a, BackStable (next a)) :
    BackStable (fun input ↦ do let (value, rest) ← read input; next value rest) := by
  intro input value rest h
  obtain ⟨⟨a, middle⟩, ha, hn⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨outer, hOuter, replayOuter⟩ := stable _ _ _ ha
  obtain ⟨inner, hInner, replayInner⟩ := restStable a _ _ _ hn
  refine ⟨inner ++ outer, by rw [hOuter, hInner, List.append_assoc], ?_⟩
  intro fresh
  change (read (fresh ++ (inner ++ outer)) >>= fun (a, rest) ↦ next a rest) = _
  rw [← List.append_assoc, replayOuter]
  exact replayInner fresh

private theorem takeDigestBack_stable : BackStable takeDigestBack := by
  unfold takeDigestBack
  exact map_back (takeBytesBack_stable 32)
    (fun d ↦ #v[KeccakHash.littleEndianLane d 0, KeccakHash.littleEndianLane d 1,
      KeccakHash.littleEndianLane d 2, KeccakHash.littleEndianLane d 3])

private theorem takeRowBack_stable (n : Nat) : BackStable (takeRowBack n) := by
  unfold takeRowBack
  apply bind_back (next := fun row rest ↦ do
    let (words, _) ← takeWords n row
    pure (words, rest)) (takeBytesBack_stable (8 * n))
  intro row input value rest h
  cases e : takeWords n row with
  | none => simp [e] at h
  | some a =>
    obtain ⟨words, remaining⟩ := a
    simp [e] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp, fun fresh ↦ by simp⟩

private theorem pairUp_nil (bytes : Bytes) : pairUp [] bytes = some ([], bytes) := by
  rw [pairUp.eq_def]

private theorem pairUp_single (i : Nat) (node : Digest256) (bytes : Bytes) :
    pairUp [(i, node)] bytes =
      (takeDigestBack bytes).map fun (sibling, bytes) ↦ ([beside i node sibling], bytes) := by
  rw [pairUp.eq_def]

private theorem pairUp_cons2 (i j : Nat) (node next : Digest256) (rest : List (Nat × Digest256))
    (bytes : Bytes) :
    pairUp ((i, node) :: (j, next) :: rest) bytes =
      if i % 2 = 0 ∧ j = i + 1 then
        (pairUp rest bytes).map fun (pairs, bytes) ↦ ((i / 2, node, next) :: pairs, bytes)
      else (do
        let (sibling, bytes) ← takeDigestBack bytes
        let (pairs, bytes) ← pairUp ((j, next) :: rest) bytes
        pure (beside i node sibling :: pairs, bytes)) := by
  rw [pairUp.eq_def]

private theorem pairUp_stable : ∀ nodes : List (Nat × Digest256), BackStable (pairUp nodes)
  | [] => by
    intro input value rest h
    simp only [pairUp_nil, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp, fun fresh ↦ by simp [pairUp_nil]⟩
  | [(i, node)] => by
    have e : pairUp [(i, node)] = fun bytes ↦
        (takeDigestBack bytes).map fun (sibling, rest) ↦ ([beside i node sibling], rest) :=
      funext (pairUp_single i node)
    rw [e]
    exact map_back takeDigestBack_stable (fun sibling ↦ [beside i node sibling])
  | (i, node) :: (j, next) :: rest => by
    by_cases h : i % 2 = 0 ∧ j = i + 1
    · have e : pairUp ((i, node) :: (j, next) :: rest) = fun bytes ↦
          (pairUp rest bytes).map fun (pairs, remaining) ↦ ((i / 2, node, next) :: pairs, remaining) :=
        funext fun _ ↦ by rw [pairUp_cons2, ite_eq_left h]
      rw [e]
      exact map_back (pairUp_stable rest) (fun pairs ↦ (i / 2, node, next) :: pairs)
    · have e : pairUp ((i, node) :: (j, next) :: rest) = (fun bytes ↦ do
          let (sibling, bytes) ← takeDigestBack bytes
          let (pairs, bytes) ← pairUp ((j, next) :: rest) bytes
          pure (beside i node sibling :: pairs, bytes)) :=
        funext fun _ ↦ by rw [pairUp_cons2, ite_eq_right h]
      rw [e]
      apply bind_back (next := fun sibling bytes ↦ do
        let (pairs, rest) ← pairUp ((j, next) :: rest) bytes
        pure (beside i node sibling :: pairs, rest)) takeDigestBack_stable
      intro sibling
      apply bind_back (next := fun pairs bytes ↦ some (beside i node sibling :: pairs, bytes))
        (pairUp_stable ((j, next) :: rest))
      intro pairs input value remainder hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      exact ⟨[], by simp, fun fresh ↦ by simp⟩
termination_by nodes => nodes.length

private abbrev perm (π : KeccakState → KeccakState) (x : KeccakState) : Id KeccakState := pure (π x)

private theorem climb_step (π : KeccakState → KeccakState) (height : Nat)
    (nodes : List (Nat × Digest256)) (bytes : Bytes) :
    Id.run (climbLevels (perm π) (height + 1) nodes bytes) =
      match pairUp nodes bytes with
      | none => none
      | some (pairs, bytes) =>
        match Id.run (climbLevels (perm π) height
          (Id.run (pairs.mapM fun p ↦ do
            pure (p.1, ← KeccakHash.keccak256With (perm π) (digestBytes p.2.1 ++ digestBytes p.2.2)))) bytes) with
        | none => none
        | some (levels, top, rest) => some (pairs :: levels, top, rest) := rfl

private theorem climb_suffix (π : KeccakState → KeccakState) (height : Nat)
    (nodes : List (Nat × Digest256)) (bytes : Bytes)
    (levels : List (List (Nat × Digest256 × Digest256))) (top : List (Nat × Digest256))
    (rest : Bytes) (h : Id.run (climbLevels (perm π) height nodes bytes) = some (levels, top, rest)) :
    ∃ suffix, bytes = rest ++ suffix ∧ ∀ fresh,
      Id.run (climbLevels (perm π) height nodes (fresh ++ suffix)) = some (levels, top, fresh) := by
  induction height generalizing nodes bytes levels top rest with
  | zero =>
    change some ([], nodes, bytes) = some (levels, top, rest) at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨[], by simp, fun fresh ↦ by simp [climbLevels]⟩
  | succ height ih =>
    rw [climb_step] at h
    cases hp : pairUp nodes bytes with
    | none => simp [hp] at h
    | some result =>
      obtain ⟨pairs, middle⟩ := result
      rw [hp] at h
      let up := Id.run (pairs.mapM fun p ↦ do
        pure (p.1, ← KeccakHash.keccak256With (perm π) (digestBytes p.2.1 ++ digestBytes p.2.2)))
      change (match Id.run (climbLevels (perm π) height up middle) with
        | none => none
        | some (levels, top, rest) => some (pairs :: levels, top, rest)) = _ at h
      cases hc : Id.run (climbLevels (perm π) height up middle) with
      | none => simp [hc] at h
      | some output =>
        obtain ⟨tail, last, remaining⟩ := output
        rw [hc] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        obtain ⟨outer, ho, sameOuter⟩ := pairUp_stable nodes _ _ _ hp
        obtain ⟨inner, hi, sameInner⟩ := ih up middle tail last remaining hc
        refine ⟨inner ++ outer, by rw [ho, hi, List.append_assoc], fun fresh ↦ ?_⟩
        rw [← List.append_assoc, climb_step, sameOuter]
        change (match Id.run (climbLevels (perm π) height up (fresh ++ inner)) with
          | none => none
          | some (ls, t, b) => some (pairs :: ls, t, b)) = _
        rw [sameInner]

private theorem readLeaves_stable (width row : Nat) (positions : List Nat)
    (acc : List (Nat × List K)) : BackStable (readLeaves width row positions acc) := by
  induction positions generalizing acc with
  | nil =>
    intro input value rest h
    change some (acc, input) = some (value, rest) at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp, fun fresh ↦ by simp [readLeaves]⟩
  | cons q positions ih =>
    have e : readLeaves width row (q :: positions) acc = (fun bytes ↦ do
        let (words, rest) ← takeRowBack row bytes
        readLeaves width row positions (acc ++ [(q, List.replicate (width - row) 0 ++ words)]) rest) := by
      funext bytes
      unfold readLeaves
      rw [List.foldlM_cons]
      cases h : takeRowBack row bytes <;> simp [h]
    rw [e]
    exact bind_back (takeRowBack_stable row)
      (fun words ↦ ih (acc ++ [(q, List.replicate (width - row) 0 ++ words)]))

private theorem open_step (π : KeccakState → KeccakState) (root : Digest256)
    (height width row : Nat) (ps : List Nat) (bytes : Bytes) :
    Id.run (openWith (perm π) root height width row ps bytes) =
      match readLeaves width row (ps.eraseDups.mergeSort (· ≤ ·)) [] bytes with
      | none => none
      | some (leaves, bytes) =>
        match Id.run (climbLevels (perm π) height
          (Id.run (leaves.mapM fun p ↦ do pure (p.1, ← merkleLeafDigestWith (perm π) p.2))) bytes) with
        | none => none
        | some (levels, top, bytes) =>
          if top.all (·.2 = root) then
            some (ps.map (fun q ↦ ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
              levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), bytes)
          else none := rfl

private theorem open_suffix (π : KeccakState → KeccakState) (root : Digest256)
    (height width row : Nat) (positions : List Nat) :
    BackStable (fun bytes ↦ Id.run (openWith (perm π) root height width row positions bytes)) := by
  intro input openings rest h
  change Id.run (openWith (perm π) root height width row positions input) = _ at h
  rw [open_step] at h
  cases hl : readLeaves width row (positions.eraseDups.mergeSort (· ≤ ·)) [] input with
  | none => simp [hl] at h
  | some output =>
    obtain ⟨leaves, middle⟩ := output
    let nodes := Id.run (leaves.mapM fun p ↦ do pure (p.1, ← merkleLeafDigestWith (perm π) p.2))
    rw [hl] at h
    change (match Id.run (climbLevels (perm π) height nodes middle) with
      | none => none
      | some (levels, top, bytes) =>
        if top.all (·.2 = root) then
          some (positions.map (fun q ↦ ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
            levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), bytes)
        else none) = some (openings, rest) at h
    cases hc : Id.run (climbLevels (perm π) height nodes middle) with
    | none => simp [hc] at h
    | some output =>
      obtain ⟨levels, top, remaining⟩ := output
      rw [hc] at h
      by_cases good : top.all (·.2 = root) = true
      · simp only [good, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨outer, ho, replayOuter⟩ := readLeaves_stable width row _ [] _ _ _ hl
        obtain ⟨inner, hi, replayInner⟩ := climb_suffix π height nodes middle levels top remaining hc
        refine ⟨inner ++ outer, by rw [ho, hi, List.append_assoc], fun fresh ↦ ?_⟩
        change Id.run (openWith (perm π) root height width row positions (fresh ++ (inner ++ outer))) = _
        rw [← List.append_assoc, open_step, replayOuter]
        dsimp only
        rw [replayInner]
        simp [good]
      · simp [good] at h

private theorem takeWord_prefix (input rest : Bytes) (word : K)
    (h : takeWord input = some (word, rest)) :
    ∃ consumed : Bytes, consumed.length = 8 ∧ input = consumed ++ rest ∧
      ∀ fresh, takeWord (consumed ++ fresh) = some (word, fresh) := by
  unfold takeWord takeBytes at h
  split at h
  · rename_i hLen
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨input.take 8, hLen, (List.take_append_drop _ _).symm, fun fresh ↦ ?_⟩
    unfold takeWord takeBytes
    simp [hLen]
  · simp at h

private theorem takeScalar_prefix (input rest : Bytes) (scalar : E)
    (h : takeScalar input = some (scalar, rest)) :
    ∃ used : Bytes, used.length = 16 ∧ input = used ++ rest ∧
      ∀ fresh, takeScalar (used ++ fresh) = some (scalar, fresh) := by
  unfold takeScalar at h
  cases h0 : takeWord input with
  | none => simp [h0] at h
  | some out =>
    obtain ⟨c0, middle⟩ := out
    rw [h0] at h
    change (takeWord middle >>= fun (c1, remainder) ↦ some (E.ofLimbs c0 c1, remainder)) = _ at h
    cases h1 : takeWord middle with
    | none => simp [h1] at h
    | some out =>
      obtain ⟨c1, remainder⟩ := out
      simp [h1] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨first, hl0, hi0, replay0⟩ := takeWord_prefix input middle c0 h0
      obtain ⟨second, hl1, hi1, replay1⟩ := takeWord_prefix middle remainder c1 h1
      refine ⟨first ++ second, by simp [hl0, hl1], by rw [hi0, hi1, List.append_assoc], ?_⟩
      intro fresh
      rw [List.append_assoc, takeScalar, replay0]
      change (takeWord (second ++ fresh) >>= fun (c1, remainder) ↦ some (E.ofLimbs c0 c1, remainder)) = _
      rw [replay1]
      rfl

-- Interpreter equations adapted from our credited Verified Ethereum #360.
section RunSteps

variable (π : KeccakState → KeccakState) {α : Type}

private theorem run_read (k : E → VerifierProgram α) (s : VerifierProgramState) :
    Id.run (run (perm π) (.read k) s) =
      match takeScalar s.proof, s.sponge.ground with
      | some (x, rest), none => Id.run (run (perm π) (k x)
          { s with
            sponge := Id.run (absorb (perm π) s.sponge x dsObserve)
            proof := rest
            read := { s.read with scalars := s.read.scalars ++ [x] } })
      | _, _ => none := by
  delta run
  rfl

private theorem run_sample (k : E → VerifierProgram α) (s : VerifierProgramState) :
    Id.run (run (perm π) (.sample k) s) =
      Id.run (run (perm π) (k (Id.run (squeeze (perm π) s.sponge)).1)
        { s with sponge := (Id.run (squeeze (perm π) s.sponge)).2 }) := rfl

private theorem run_grind (bits : Nat) (k : VerifierProgram α) (s : VerifierProgramState) :
    Id.run (run (perm π) (.grind bits k) s) =
      match takeScalar s.proof, s.sponge.ground with
      | some (n, rest), none =>
        if powOk bits (Id.run (absorbNonce (perm π) s.sponge n)).1 then
          Id.run (run (perm π) k
            { s with
              sponge := (Id.run (absorbNonce (perm π) s.sponge n)).2
              proof := rest
              read := { s.read with scalars := s.read.scalars ++ [n] } })
        else none
      | _, _ => none := rfl

private theorem run_commit (height width row : Nat) (k : VerifierProgram α) (s : VerifierProgramState) :
    Id.run (run (perm π) (.commit height width row k) s) =
      match takeScalar s.proof, s.sponge.ground with
      | some (x0, rest), none =>
        match takeScalar rest with
        | some (x1, rest) => Id.run (run (perm π) k
            { s with
              sponge := Id.run (absorb (perm π) (Id.run (absorb (perm π) s.sponge x0 dsObserve))
                x1 dsObserve)
              proof := rest
              roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)]
              read := { s.read with scalars := s.read.scalars ++ [x0, x1] } })
        | none => none
      | _, _ => none := rfl

private theorem run_query (i : Nat) (ps : List Nat) (k : List (List K) → VerifierProgram α)
    (s : VerifierProgramState) :
    Id.run (run (perm π) (.query i ps k) s) =
      match s.roots[i]? with
      | some (root, height, width, row) =>
        match Id.run (openWith (perm π) root height width row ps s.proof) with
        | some (openings, rest) => Id.run (run (perm π) (k (openings.map (·.leaf)))
            { s with
              proof := rest
              read := { s.read with openings := s.read.openings ++ [openings] } })
        | none => none
      | none => none := by
  delta run
  rfl

end RunSteps

/-- After a successful run the actual interpreter can replay with only its
unread middle replaced. The front length is recovered from the scalar log. -/
private theorem run_middle (π : KeccakState → KeccakState) {α : Type}
    (program : VerifierProgram α) (initial final : VerifierProgramState) (out : α)
    (success : Id.run (run (perm π) program initial) = some (out, final)) :
    ∃ front back : Bytes,
      initial.proof = front ++ final.proof ++ back ∧
      16 * final.read.scalars.length = 16 * initial.read.scalars.length + front.length ∧
      ∀ middle : Bytes, Id.run (run (perm π) program { initial with proof := front ++ middle ++ back }) =
        some (out, { final with proof := middle }) := by
  induction program generalizing initial final out with
  | ret a =>
    change some (a, initial) = some (out, final) at success
    simp only [Option.some.injEq, Prod.mk.injEq] at success
    rcases success with ⟨rfl, rfl⟩
    exact ⟨[], [], by simp, by simp, fun middle ↦ by simp [run]⟩
  | fail => change none = some (out, final) at success; contradiction
  | read k ih =>
    rw [run_read] at success
    cases htake : takeScalar initial.proof with
    | none => simp [htake] at success
    | some decoded =>
      obtain ⟨x, rest⟩ := decoded
      cases ground : initial.sponge.ground with
      | some challenge => simp [htake, ground] at success
      | none =>
        let next := { initial with sponge := Id.run (absorb (perm π) initial.sponge x dsObserve)
                                   proof := rest, read := { initial.read with scalars := initial.read.scalars ++ [x] } }
        rw [htake, ground] at success
        obtain ⟨front, back, hn, hl, replay⟩ := ih x next final out success
        obtain ⟨seen, len, hinit, readAgain⟩ := takeScalar_prefix initial.proof rest x htake
        refine ⟨seen ++ front, back, ?_, ?_, fun middle ↦ ?_⟩
        · change rest = _ at hn
          simp only [hinit, hn, List.append_assoc]
        · change 16 * final.read.scalars.length =
            16 * (initial.read.scalars ++ [x]).length + front.length at hl
          simp only [List.length_append, List.length_singleton] at hl ⊢
          omega
        · rw [run_read]
          dsimp only
          simp only [List.append_assoc, ground]
          rw [readAgain]
          simpa only [List.append_assoc] using replay middle
  | sample k ih =>
    rw [run_sample] at success
    let squeezed := Id.run (squeeze (perm π) initial.sponge)
    let next := { initial with sponge := squeezed.2 }
    obtain ⟨front, back, hn, hl, replay⟩ := ih squeezed.1 next final out success
    refine ⟨front, back, hn, hl, fun middle ↦ ?_⟩
    rw [run_sample]
    exact replay middle
  | grind bits k ih =>
    rw [run_grind] at success
    cases htake : takeScalar initial.proof with
    | none => simp [htake] at success
    | some decoded =>
      obtain ⟨nonce, rest⟩ := decoded
      cases ground : initial.sponge.ground with
      | some challenge => simp [htake, ground] at success
      | none =>
        let absorbed := Id.run (absorbNonce (perm π) initial.sponge nonce)
        by_cases pow : powOk bits absorbed.1 = true
        · let next := { initial with
                         sponge := absorbed.2
                         proof := rest
                         read := { initial.read with scalars := initial.read.scalars ++ [nonce] } }
          rw [htake, ground] at success
          change (if powOk bits absorbed.1 then Id.run (run (perm π) k next) else none) = _ at success
          rw [ite_eq_left pow] at success
          obtain ⟨front, back, hn, hl, replay⟩ := ih next final out success
          obtain ⟨seen, len, hinit, readAgain⟩ := takeScalar_prefix initial.proof rest nonce htake
          refine ⟨seen ++ front, back, ?_, ?_, fun middle ↦ ?_⟩
          · change rest = _ at hn
            simp only [hinit, hn, List.append_assoc]
          · change 16 * final.read.scalars.length =
              16 * (initial.read.scalars ++ [nonce]).length + front.length at hl
            simp only [List.length_append, List.length_singleton] at hl ⊢
            omega
          · rw [run_grind]
            dsimp only
            simp only [List.append_assoc, ground]
            rw [readAgain]
            change (if powOk bits absorbed.1 then _ else none) = _
            rw [ite_eq_left pow]
            simpa only [List.append_assoc] using replay middle
        · simp [htake, ground, absorbed, pow] at success
  | commit height width row k ih =>
    rw [run_commit] at success
    cases htake : takeScalar initial.proof with
    | none => simp [htake] at success
    | some decoded =>
      obtain ⟨x0, rest0⟩ := decoded
      cases ground : initial.sponge.ground with
      | some challenge => simp [htake, ground] at success
      | none =>
        cases htake1 : takeScalar rest0 with
        | none => simp [htake, ground, htake1] at success
        | some decoded1 =>
          obtain ⟨x1, rest1⟩ := decoded1
          let next := { initial with
            sponge := Id.run (absorb (perm π) (Id.run (absorb (perm π) initial.sponge x0 dsObserve)) x1 dsObserve)
            proof := rest1, roots := initial.roots ++ [(digestFromHalves (x0, x1), height, width, row)],
            read := { initial.read with scalars := initial.read.scalars ++ [x0, x1] } }
          rw [htake, ground] at success
          dsimp only at success
          rw [htake1] at success
          obtain ⟨front, back, hn, hl, replay⟩ := ih next final out success
          obtain ⟨seen0, len0, hinit, replay0⟩ := takeScalar_prefix initial.proof rest0 x0 htake
          obtain ⟨seen1, len1, hrest, replay1⟩ := takeScalar_prefix rest0 rest1 x1 htake1
          refine ⟨seen0 ++ seen1 ++ front, back, ?_, ?_, fun middle ↦ ?_⟩
          · change rest1 = _ at hn
            simp only [hinit, hrest, hn, List.append_assoc]
          · change 16 * final.read.scalars.length =
              16 * (initial.read.scalars ++ [x0, x1]).length + front.length at hl
            simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
            omega
          · rw [run_commit]
            dsimp only
            simp only [List.append_assoc, ground]
            rw [replay0]
            dsimp only
            rw [replay1]
            simpa only [List.append_assoc] using replay middle
  | query rootIndex ps k ih =>
    rw [run_query] at success
    cases hroot : initial.roots[rootIndex]? with
    | none => simp [hroot] at success
    | some rootInfo =>
      obtain ⟨root, height, width, row⟩ := rootInfo
      rw [hroot] at success
      dsimp only at success
      cases opened : Id.run (openWith (perm π) root height width row ps initial.proof) with
      | none => simp [opened] at success
      | some op =>
        obtain ⟨openings, rest⟩ := op
        rw [opened] at success
        let next := { initial with
                      proof := rest
                      read := { initial.read with openings := initial.read.openings ++ [openings] } }
        obtain ⟨front, back, hn, hl, replay⟩ := ih (openings.map (·.leaf)) next final out success
        obtain ⟨suffix, hin, openAgain⟩ := open_suffix π root height width row ps _ _ _ opened
        refine ⟨front, back ++ suffix, ?_, hl, fun middle ↦ ?_⟩
        · change rest = _ at hn
          simp only [hin, hn, List.append_assoc]
        · rw [run_query]
          dsimp only
          rw [hroot]
          dsimp only
          have openedNew := openAgain (front ++ middle ++ back)
          change Id.run (openWith (perm π) root height width row ps
            ((front ++ middle ++ back) ++ suffix)) = _ at openedNew
          rw [← List.append_assoc, openedNew]
          exact replay middle

private theorem runProof_unfold (π : KeccakState → KeccakState) (program : VerifierProgram Unit)
    (seed : KeccakState) (proof : Proof) :
    Id.run (runProof (perm π) program seed proof) =
      match Id.run (run (perm π) program ⟨⟨seed, [], none⟩, proof, [], {}⟩) with
      | some (_, final) => final.proof.isEmpty
      | none => false := rfl

/-- In a proof accepted by `runProof`, the split immediately
after the recorded scalar encodings is the exact meeting point of the two
readers. Insertion there preserves the successful inner interpreter outcome
and every field of its state except the unread bytes, and the final emptiness
check accepts exactly when the inserted sequence is empty. -/
theorem runProof_middle (π : KeccakState → KeccakState) (program : VerifierProgram Unit)
    (seed : KeccakState) (proof : Proof) (accepted : Id.run (runProof (fun s ↦ pure (π s)) program seed proof) = true) :
    ∃ final : VerifierProgramState,
      Id.run (run (fun s ↦ pure (π s)) program ⟨⟨seed, [], none⟩, proof, [], {}⟩) = some ((), final) ∧
      final.proof = [] ∧
      ∀ middle : Bytes,
        let changed := proof.take (16 * final.read.scalars.length) ++ middle ++
          proof.drop (16 * final.read.scalars.length)
        Id.run (run (fun s ↦ pure (π s)) program ⟨⟨seed, [], none⟩, changed, [], {}⟩) =
          some ((), { final with proof := middle }) ∧
        Id.run (runProof (fun s ↦ pure (π s)) program seed changed) = middle.isEmpty := by
  rw [runProof_unfold] at accepted
  let initial : VerifierProgramState := ⟨⟨seed, [], none⟩, proof, [], {}⟩
  change (match Id.run (run (perm π) program initial) with
    | some (_, final) => final.proof.isEmpty | none => false) = true at accepted
  cases hrun : Id.run (run (perm π) program initial) with
  | none => simp [hrun] at accepted
  | some outcome =>
    obtain ⟨⟨⟩, final⟩ := outcome
    have empty : final.proof = [] := by simpa [hrun] using accepted
    obtain ⟨front, back, form, len, replay⟩ := run_middle π program initial final () hrun
    have split : proof = front ++ back := by simpa [initial, empty] using form
    have width : 16 * final.read.scalars.length = front.length := by simpa [initial] using len
    refine ⟨final, rfl, empty, fun middle ↦ ?_⟩
    have ht : proof.take (16 * final.read.scalars.length) = front := by rw [width, split]; simp
    have hd : proof.drop (16 * final.read.scalars.length) = back := by rw [width, split]; simp
    dsimp only
    rw [ht, hd]
    refine ⟨replay middle, ?_⟩
    rw [runProof_unfold, replay middle]

end LeanVM.Protocol.Compile

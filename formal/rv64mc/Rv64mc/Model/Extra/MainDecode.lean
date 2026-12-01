/-
  Rv64mc.Model.Extra.MainDecode

  `main`'s decoder (`guest/src/main.rs`, `main` and `Input`) as a state machine over the input words, against the
  end statement's `readInput` and `decodeInput`. A state (`St`) is one of `main`'s reads with what it has read so
  far; `step` makes the read `main` makes there, or aborts where `main` calls `halt(ABORT)` (a word, `n` words or a
  digest asked of a slice too short), and the last state (`St.done`) is `main`'s leftover check. `cont s` is what
  `readInput` has still to read in state `s`, and `run_cont` says that one `step` is one stage of it: an abort is
  where `cont` fails too.

  `Tracks words s rest` is the invariant a proof of `main` carries: `decodeInput words` is `cont s` on the words
  `rest` not yet read, nothing left over. It holds at the entry (`Tracks.start`), is kept by every step
  (`Tracks.next`), at an abort gives `decodeInput words = none` (`Tracks.abort`), and at the leftover check gives
  `decodeInput words` exactly (`Tracks.done_nil`, `Tracks.done_cons`). On a decodable input, what has been read
  is `decodeInput`'s (`Tracks.agrees`: at the `REJECT` after `Bytecode::new` the bytecode, at `verify_execution` the
  whole value), and every count `main` reserves for before reading its items is bounded by the words left
  (`Tracks.code_le`, `stream_le`, `phase_le`, `path_le`, `leaf_le`, `sib_le`). The machine run to the end is
  `decodeInput` (`guestDecode_eq`).

  ## Main definitions

  * `Head`, `Loop`, `St`, `cont`, `Out`, `step`, `Tracks`, `Agrees`, `guestDecode`

  ## Main results

  * `run_cont`, `Tracks.start`, `Tracks.next`, `Tracks.abort`, `Tracks.done_nil`, `Tracks.done_cons`,
    `Tracks.agrees`, `Tracks.code_le`, `Tracks.stream_le`, `Tracks.phase_le`, `Tracks.path_le`, `Tracks.leaf_le`,
    `Tracks.sib_le`, `guestDecode_eq`
-/

import Rv64mc.Model.Extra.Main

namespace Rv64mc.MainDecode

open RiscvZkvm.Rv64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier

/-- What `decodeInput` returns. -/
abbrev Decoded := List K × Digest × Proof

/-- `decodeInput`'s last step: the value, if nothing is left over. -/
def finish : Option (Decoded × List Word) → Option Decoded
  | some (v, []) => some v
  | _ => none

/-- The scalar `Input::scalar` reads from two words. -/
def scalarOf (c0 c1 : Word) : E := E.ofLimbs (BF64.ofBitVec c0) (BF64.ofBitVec c1)

/-- The digest `Input::digest` reads from four words. -/
def digestOf (w0 w1 w2 w3 : Word) : Digest := #v[⟨w0⟩, ⟨w1⟩, ⟨w2⟩, ⟨w3⟩]

/-- What is read before the openings. -/
structure Head where
  /-- The bytecode. -/
  bytecode : List K
  /-- The public input. -/
  publicInput : Digest
  /-- The stream. -/
  stream : List E

/-- The value with the openings `ops`. -/
def Head.value (h : Head) (ops : List (List Opening)) : Decoded :=
  (h.bytecode, h.publicInput, { stream := h.stream, openings := ops })

/-- Inside the openings' loops: the head; `phases` phases left after the current one, `acc` built; `paths` paths of
    the current phase left (after the current path, once its header is read), `pacc` built. -/
structure Loop where
  /-- What was read before the openings. -/
  head : Head
  /-- Phases left after the current one. -/
  phases : Nat
  /-- The phases built. -/
  acc : List (List Opening)
  /-- Paths of the current phase left. -/
  paths : Nat
  /-- The current phase's paths built. -/
  pacc : List Opening

/-- **`main`'s reads**, each with what was read before it. -/
inductive St where
  /-- The bytecode's count (`input.word()`). -/
  | count
  /-- The bytecode's `n` words (`input.words(n)`). -/
  | code (n : Nat)
  /-- The public input (`input.digest()`), after `Bytecode::new`. -/
  | pub (bc : List K)
  /-- The stream's count. -/
  | streamCount (bc : List K) (pi : Digest)
  /-- The stream's loop, `n` scalars left (`input.scalar()`), `acc` read. -/
  | stream (bc : List K) (pi : Digest) (n : Nat) (acc : List E)
  /-- The phases' count. -/
  | phaseCount (h : Head)
  /-- The phases' loop, `n` phases left, `acc` built; the next read is a phase's paths' count. -/
  | phase (h : Head) (n : Nat) (acc : List (List Opening))
  /-- The paths' loop, `q.paths` paths left; the next read is a path's `leaf_index` and `l`. -/
  | path (q : Loop)
  /-- A path's `l` leaf words (`input.words(l)`). -/
  | leaf (q : Loop) (idx l : Nat)
  /-- A path's siblings' count. -/
  | sibCount (q : Loop) (idx : Nat) (leaf : List K)
  /-- The siblings' loop, `h` digests left, `sacc` read. -/
  | sib (q : Loop) (idx : Nat) (leaf : List K) (h : Nat) (sacc : List Digest)
  /-- Everything read: the leftover check (`if !input.0.is_empty() { halt(ABORT) }`). -/
  | done (v : Decoded)

/-- The phases' loop, as `readInput` reads it: `n` phases, appended to `acc`. -/
def phasesK (h : Head) (n : Nat) (acc : List (List Opening)) : Reader Decoded := do
  let xs ← readMany (readList readOpening) n
  return h.value (acc ++ xs)

/-- The paths' loop: `q.paths` paths, appended to `q.pacc`, then the phases left. -/
def pathsK (q : Loop) : Reader Decoded := do
  let ys ← readMany readOpening q.paths
  phasesK q.head q.phases (q.acc ++ [q.pacc ++ ys])

/-- The path `idx`, `leaf` and the siblings `path` appended to the current phase's. -/
def Loop.push (q : Loop) (idx : Nat) (leaf : List K) (path : List Digest) : Loop :=
  { q with pacc := q.pacc ++ [{ leafIndex := idx, leaf := leaf, path := path }] }

/-- The siblings' loop: `h` digests, appended to `sacc`, then the paths left. -/
def sibsK (q : Loop) (idx : Nat) (leaf : List K) (h : Nat) (sacc : List Digest) : Reader Decoded := do
  let zs ← readMany readDigest h
  pathsK (q.push idx leaf (sacc ++ zs))

/-- The stream's loop: `n` scalars, appended to `acc`, then the openings. -/
def streamK (bc : List K) (pi : Digest) (n : Nat) (acc : List E) : Reader Decoded := do
  let xs ← readMany readScalar n
  let ops ← readList (readList readOpening)
  return Head.value ⟨bc, pi, acc ++ xs⟩ ops

/-- After the bytecode: the rest of `readInput`. -/
def pubK (bc : List K) : Reader Decoded := do
  let pi ← readDigest
  let st ← readList readScalar
  let ops ← readList (readList readOpening)
  return Head.value ⟨bc, pi, st⟩ ops

/-- **What `readInput` has still to read in each state.** -/
def cont : St → Reader Decoded
  | .count => readInput
  | .code n => do let bc ← readMany readK n; pubK bc
  | .pub bc => pubK bc
  | .streamCount bc pi => do let st ← readList readScalar; let ops ← readList (readList readOpening)
                             return Head.value ⟨bc, pi, st⟩ ops
  | .stream bc pi n acc => streamK bc pi n acc
  | .phaseCount h => do let ops ← readList (readList readOpening); return h.value ops
  | .phase h n acc => phasesK h n acc
  | .path q => pathsK q
  | .leaf q idx l => do let leaf ← readMany readK l; let path ← readList readDigest; pathsK (q.push idx leaf path)
  | .sibCount q idx leaf => do let path ← readList readDigest; pathsK (q.push idx leaf path)
  | .sib q idx leaf h sacc => sibsK q idx leaf h sacc
  | .done v => pure v

/-- What a step does: abort, go on to a state with the words left, or (at `St.done`) end. -/
inductive Out where
  /-- `halt(ABORT)`. -/
  | abort
  /-- The next state and the words left. -/
  | next (s : St) (rest : List Word)
  /-- The leftover check reached with this value. -/
  | stop (v : Decoded)

/-- **One read of `main`**: the words it takes, or an abort where the slice is too short. -/
def step : St → List Word → Out
  | .count, [] => .abort
  | .count, w :: r => .next (.code w.toNat) r
  | .code n, r => if n ≤ r.length then .next (.pub ((r.take n).map BF64.ofBitVec)) (r.drop n) else .abort
  | .pub bc, w0 :: w1 :: w2 :: w3 :: r => .next (.streamCount bc (digestOf w0 w1 w2 w3)) r
  | .pub _, _ => .abort
  | .streamCount _ _, [] => .abort
  | .streamCount bc pi, w :: r => .next (.stream bc pi w.toNat []) r
  | .stream bc pi 0 acc, r => .next (.phaseCount ⟨bc, pi, acc⟩) r
  | .stream bc pi (n + 1) acc, c0 :: c1 :: r => .next (.stream bc pi n (acc ++ [scalarOf c0 c1])) r
  | .stream _ _ (_ + 1) _, _ => .abort
  | .phaseCount _, [] => .abort
  | .phaseCount h, w :: r => .next (.phase h w.toNat []) r
  | .phase h 0 acc, r => .next (.done (h.value acc)) r
  | .phase _ (_ + 1) _, [] => .abort
  | .phase h (n + 1) acc, w :: r => .next (.path ⟨h, n, acc, w.toNat, []⟩) r
  | .path q, r =>
    match q.paths, r with
    | 0, r => .next (.phase q.head q.phases (q.acc ++ [q.pacc])) r
    | m + 1, i :: l :: r => .next (.leaf { q with paths := m } i.toNat l.toNat) r
    | _ + 1, _ => .abort
  | .leaf q idx l, r =>
    if l ≤ r.length then .next (.sibCount q idx ((r.take l).map BF64.ofBitVec)) (r.drop l) else .abort
  | .sibCount _ _ _, [] => .abort
  | .sibCount q idx leaf, w :: r => .next (.sib q idx leaf w.toNat []) r
  | .sib q idx leaf 0 sacc, r => .next (.path (q.push idx leaf sacc)) r
  | .sib q idx leaf (h + 1) sacc, w0 :: w1 :: w2 :: w3 :: r =>
    .next (.sib q idx leaf h (sacc ++ [digestOf w0 w1 w2 w3])) r
  | .sib _ _ _ (_ + 1) _, _ => .abort
  | .done v, _ => .stop v

/-! ## One step is one stage of `cont` -/

section Run

variable {α β : Type}

theorem readList_eq (item : Reader α) : readList item = readCount >>= fun n => readMany item n := rfl

theorem readMany_succ (item : Reader α) (n : Nat) :
    readMany item (n + 1) = item >>= fun x => readMany item n >>= fun xs => pure (x :: xs) := rfl

theorem readMany_zero' (item : Reader α) : readMany item 0 = pure [] := rfl

theorem run_bind_none {x : Reader α} {f : α → Reader β} {ws : List Word} (h : x.run ws = none) :
    (x >>= f).run ws = none := by
  rw [StateT.run_bind, h]; rfl

/-- `item` takes at least `c` words whenever it succeeds. -/
def Eats (c : Nat) (item : Reader α) : Prop :=
  ∀ ws a ws', item.run ws = some (a, ws') → ws'.length + c ≤ ws.length

theorem readMany_eats {c : Nat} {item : Reader α} (h : Eats c item) :
    ∀ n ws xs ws', (readMany item n).run ws = some (xs, ws') → ws'.length + c * n ≤ ws.length
  | 0, ws, xs, ws', e => by
    rw [readMany_zero'] at e
    obtain ⟨-, rfl⟩ := pure_run_inv e
    simp
  | n + 1, ws, xs, ws', e => by
    rw [readMany_succ] at e
    obtain ⟨x, ws1, h1, e⟩ := bind_run_inv e
    obtain ⟨ys, ws2, h2, e⟩ := bind_run_inv e
    obtain ⟨-, rfl⟩ := pure_run_inv e
    have := h _ _ _ h1
    have := readMany_eats h n _ _ _ h2
    rw [Nat.mul_succ]; omega

theorem readMany_none {c : Nat} {item : Reader α} (h : Eats c item) {n : Nat} {ws : List Word}
    (hl : ws.length < c * n) : (readMany item n).run ws = none := by
  cases e : (readMany item n).run ws with
  | none => rfl
  | some p => have := readMany_eats h n ws p.1 p.2 e; omega

theorem eats_bind {c d : Nat} {x : Reader α} {f : α → Reader β} (hx : Eats c x) (hf : ∀ a, Eats d (f a)) :
    Eats (c + d) (x >>= f) := by
  intro ws b ws' e
  obtain ⟨a, ws1, h1, h2⟩ := bind_run_inv e
  have := hx _ _ _ h1
  have := hf a _ _ _ h2
  omega

theorem eats_pure (a : α) : Eats 0 (pure a : Reader α) := by
  intro ws b ws' e
  obtain ⟨-, rfl⟩ := pure_run_inv e
  omega

theorem readCount_run (ws : List Word) :
    readCount.run ws = match ws with | w :: r => some (w.toNat, r) | [] => none := by
  cases ws <;> rfl

theorem readK_run (ws : List Word) :
    readK.run ws = match ws with | w :: r => some (BF64.ofBitVec w, r) | [] => none := by
  cases ws <;> rfl

theorem readScalar_run (ws : List Word) :
    readScalar.run ws = match ws with | c0 :: c1 :: r => some (scalarOf c0 c1, r) | _ => none := by
  rcases ws with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

theorem readDigest_run (ws : List Word) :
    readDigest.run ws =
      match ws with | w0 :: w1 :: w2 :: w3 :: r => some (digestOf w0 w1 w2 w3, r) | _ => none := by
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> rfl

theorem eats_readCount : Eats 1 readCount := by
  intro ws a ws' e; rw [readCount_run] at e; cases ws <;> simp_all

theorem eats_readK : Eats 1 readK := by
  intro ws a ws' e; rw [readK_run] at e; cases ws <;> simp_all

theorem eats_readScalar : Eats 2 readScalar := by
  intro ws a ws' e; rw [readScalar_run] at e; rcases ws with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all

theorem eats_readDigest : Eats 4 readDigest := by
  intro ws a ws' e; rw [readDigest_run] at e
  rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp_all

theorem eats_readList {c : Nat} {item : Reader α} (h : Eats c item) : Eats 1 (readList item) := by
  intro ws a ws' e
  rw [readList_eq] at e
  obtain ⟨n, ws1, h1, h2⟩ := bind_run_inv e
  have := eats_readCount _ _ _ h1
  have := readMany_eats h n _ _ _ h2
  omega

theorem eats_readOpening : Eats 3 readOpening := by
  unfold readOpening
  exact eats_bind eats_readCount fun _ => eats_bind (eats_readList eats_readK) fun _ =>
    eats_bind (eats_readList eats_readDigest) fun _ => eats_pure _

theorem cont_count : cont .count = readCount >>= fun n => cont (.code n) := by
  simp only [cont, readInput, readList_eq, pubK, Head.value, bind_assoc]

theorem cont_streamCount (bc : List K) (pi : Digest) :
    cont (.streamCount bc pi) = readCount >>= fun n => cont (.stream bc pi n []) := by
  simp only [cont, streamK, readList_eq, bind_assoc, List.nil_append]

theorem cont_stream_zero (bc : List K) (pi : Digest) (acc : List E) :
    cont (.stream bc pi 0 acc) = cont (.phaseCount ⟨bc, pi, acc⟩) := by
  simp only [cont, streamK, readMany_zero', pure_bind, List.append_nil]

theorem cont_stream_succ (bc : List K) (pi : Digest) (n : Nat) (acc : List E) :
    cont (.stream bc pi (n + 1) acc) = readScalar >>= fun x => cont (.stream bc pi n (acc ++ [x])) := by
  simp only [cont, streamK, readMany_succ, bind_assoc, pure_bind, List.append_assoc, List.singleton_append]

theorem cont_phaseCount (h : Head) : cont (.phaseCount h) = readCount >>= fun n => cont (.phase h n []) := by
  simp only [cont, phasesK, readList_eq, bind_assoc, List.nil_append]

theorem cont_phase_zero (h : Head) (acc : List (List Opening)) :
    cont (.phase h 0 acc) = cont (.done (h.value acc)) := by
  simp only [cont, phasesK, readMany_zero', pure_bind, List.append_nil]

theorem cont_phase_succ (h : Head) (n : Nat) (acc : List (List Opening)) :
    cont (.phase h (n + 1) acc) = readCount >>= fun m => cont (.path ⟨h, n, acc, m, []⟩) := by
  simp only [cont, phasesK, pathsK, readMany_succ, readList_eq, bind_assoc, pure_bind, List.append_assoc,
    List.singleton_append, List.nil_append]

theorem cont_path_zero (q : Loop) (hq : q.paths = 0) :
    cont (.path q) = cont (.phase q.head q.phases (q.acc ++ [q.pacc])) := by
  simp only [cont, pathsK, hq, readMany_zero', pure_bind, List.append_nil]

theorem cont_path_succ (q : Loop) (m : Nat) (hq : q.paths = m + 1) :
    cont (.path q) = readCount >>= fun i => readCount >>= fun l => cont (.leaf { q with paths := m } i l) := by
  simp only [cont, pathsK, hq, readOpening, readMany_succ, readList_eq, Loop.push, bind_assoc, pure_bind,
    List.append_assoc, List.singleton_append]

theorem cont_sibCount (q : Loop) (idx : Nat) (leaf : List K) :
    cont (.sibCount q idx leaf) = readCount >>= fun h => cont (.sib q idx leaf h []) := by
  simp only [cont, sibsK, readList_eq, bind_assoc, List.nil_append]

theorem cont_sib_zero (q : Loop) (idx : Nat) (leaf : List K) (sacc : List Digest) :
    cont (.sib q idx leaf 0 sacc) = cont (.path (q.push idx leaf sacc)) := by
  simp only [cont, sibsK, readMany_zero', pure_bind, List.append_nil]

theorem cont_sib_succ (q : Loop) (idx : Nat) (leaf : List K) (h : Nat) (sacc : List Digest) :
    cont (.sib q idx leaf (h + 1) sacc) = readDigest >>= fun d => cont (.sib q idx leaf h (sacc ++ [d])) := by
  simp only [cont, sibsK, readMany_succ, bind_assoc, pure_bind, List.append_assoc, List.singleton_append]

/-- **One step is one stage of `cont`**: `cont s` fails where `step` aborts, goes on as the next state's `cont` on
    the words left, and at `St.done` returns its value with nothing read. -/
theorem run_cont (s : St) (r : List Word) :
    (cont s).run r = match step s r with
      | .abort => none
      | .next s' r' => (cont s').run r'
      | .stop v => some (v, r) := by
  cases s with
  | count =>
    rw [cont_count]
    cases r with
    | nil => rfl
    | cons w r => exact bind_run_some (readCount_run (w :: r))
  | code n =>
    by_cases h : n ≤ r.length
    · simp only [step, h, ↓reduceIte]; exact bind_run_some (readMany_readK n r h)
    · simp only [step, h, ↓reduceIte]; exact run_bind_none (readMany_none eats_readK (by omega))
  | pub bc =>
    rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
    · exact run_bind_none (readDigest_run _)
    · exact run_bind_none (readDigest_run _)
    · exact run_bind_none (readDigest_run _)
    · exact run_bind_none (readDigest_run _)
    · exact bind_run_some (readDigest_run _)
  | streamCount bc pi =>
    rw [cont_streamCount]
    cases r with
    | nil => rfl
    | cons w r => exact bind_run_some (readCount_run (w :: r))
  | stream bc pi n acc =>
    cases n with
    | zero => rw [cont_stream_zero]; rfl
    | succ n =>
      rw [cont_stream_succ]
      rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩
      · exact run_bind_none (readScalar_run _)
      · exact run_bind_none (readScalar_run _)
      · exact bind_run_some (readScalar_run _)
  | phaseCount h =>
    rw [cont_phaseCount]
    cases r with
    | nil => rfl
    | cons w r => exact bind_run_some (readCount_run (w :: r))
  | phase h n acc =>
    cases n with
    | zero => rw [cont_phase_zero]; rfl
    | succ n =>
      rw [cont_phase_succ]
      cases r with
      | nil => rfl
      | cons w r => exact bind_run_some (readCount_run (w :: r))
  | path q =>
    obtain ⟨hd, ph, acc, m, pacc⟩ := q
    cases m with
    | zero => rw [cont_path_zero _ rfl]; rfl
    | succ m =>
      rw [cont_path_succ _ m rfl]
      rcases r with _ | ⟨i, _ | ⟨l, r⟩⟩
      · rfl
      · rw [bind_run_some (readCount_run [i])]; exact run_bind_none rfl
      · rw [bind_run_some (readCount_run (i :: l :: r)), bind_run_some (readCount_run (l :: r))]; rfl
  | leaf q idx l =>
    by_cases h : l ≤ r.length
    · simp only [step, h, ↓reduceIte]; exact bind_run_some (readMany_readK l r h)
    · simp only [step, h, ↓reduceIte]; exact run_bind_none (readMany_none eats_readK (by omega))
  | sibCount q idx leaf =>
    rw [cont_sibCount]
    cases r with
    | nil => rfl
    | cons w r => exact bind_run_some (readCount_run (w :: r))
  | sib q idx leaf h sacc =>
    cases h with
    | zero => rw [cont_sib_zero]; rfl
    | succ h =>
      rw [cont_sib_succ]
      rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      · exact run_bind_none (readDigest_run _)
      · exact run_bind_none (readDigest_run _)
      · exact run_bind_none (readDigest_run _)
      · exact run_bind_none (readDigest_run _)
      · exact bind_run_some (readDigest_run _)
  | done v => rfl

end Run

/-! ## What a step reads, and its measure -/

/-- What was read before the openings is `h`'s. -/
def Head.Of (h : Head) (v : Decoded) : Prop :=
  v.1 = h.bytecode ∧ v.2.1 = h.publicInput ∧ v.2.2.stream = h.stream

/-- **What a state has read is the value's**: the bytecode, the public input, a prefix of the stream, a prefix of
    the openings, as far as each is read; at `St.done`, the whole value. -/
def Agrees : St → Decoded → Prop
  | .count, _ | .code _, _ => True
  | .pub bc, v => v.1 = bc
  | .streamCount bc pi, v => v.1 = bc ∧ v.2.1 = pi
  | .stream bc pi _ acc, v => v.1 = bc ∧ v.2.1 = pi ∧ acc <+: v.2.2.stream
  | .phaseCount h, v => h.Of v
  | .phase h _ acc, v => h.Of v ∧ acc <+: v.2.2.openings
  | .path q, v | .leaf q _ _, v | .sibCount q _ _, v | .sib q _ _ _ _, v => q.head.Of v ∧ q.acc <+: v.2.2.openings
  | .done v', v => v = v'

/-- The measure: the words left, then the state's place in `main`. -/
def rank : St → Nat
  | .done _ => 0
  | .phase .. => 1
  | .path _ => 2
  | .sib .. => 3
  | .sibCount .. => 4
  | .leaf .. => 5
  | .phaseCount _ => 6
  | .stream .. => 7
  | .streamCount .. => 8
  | .pub _ => 9
  | .code _ => 10
  | .count => 11

theorem prefix_of_append {α : Type} {l l' t : List α} (h : l ++ l' <+: t) : l <+: t :=
  (List.prefix_append l l').trans h

/-- A step goes down the measure, and what the next state has read agrees with a value only if what this one has
    read does. -/
theorem step_next {s s' : St} {r r' : List Word} (e : step s r = .next s' r') :
    rank s' + 16 * r'.length < rank s + 16 * r.length ∧ ∀ v, Agrees s' v → Agrees s v := by
  cases s with
  | count =>
    cases r with
    | nil => cases e
    | cons w r => cases e; exact ⟨by simp only [rank, List.length_cons]; omega, fun _ _ => trivial⟩
  | code n =>
    by_cases h : n ≤ r.length
    · simp only [step, h, ↓reduceIte] at e; cases e
      exact ⟨by simp only [rank, List.length_drop]; omega, fun _ _ => trivial⟩
    · simp only [step, h, ↓reduceIte] at e; cases e
  | pub bc =>
    rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp only [step, reduceCtorEq] at e
    cases e; exact ⟨by simp only [rank, List.length_cons]; omega, fun _ h => h.1⟩
  | streamCount bc pi =>
    cases r with
    | nil => cases e
    | cons w r => cases e; exact ⟨by simp only [rank, List.length_cons]; omega, fun _ h => ⟨h.1, h.2.1⟩⟩
  | stream bc pi n acc =>
    cases n with
    | zero => cases e; exact ⟨by simp only [rank]; omega, fun _ h => ⟨h.1, h.2.1, h.2.2 ▸ List.prefix_refl _⟩⟩
    | succ n =>
      rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [step, reduceCtorEq] at e
      cases e
      exact ⟨by simp only [rank, List.length_cons]; omega, fun _ h => ⟨h.1, h.2.1, prefix_of_append h.2.2⟩⟩
  | phaseCount h =>
    cases r with
    | nil => cases e
    | cons w r => cases e; exact ⟨by simp only [rank, List.length_cons]; omega, fun _ h => h.1⟩
  | phase h n acc =>
    cases n with
    | zero =>
      cases e
      exact ⟨by simp only [rank]; omega, fun _ e => by subst e; exact ⟨⟨rfl, rfl, rfl⟩, List.prefix_refl _⟩⟩
    | succ n =>
      cases r with
      | nil => cases e
      | cons w r => cases e; exact ⟨by simp only [rank, List.length_cons]; omega, fun _ h => ⟨h.1, h.2⟩⟩
  | path q =>
    obtain ⟨hd, ph, acc, m, pacc⟩ := q
    cases m with
    | zero => cases e; exact ⟨by simp only [rank]; omega, fun _ h => ⟨h.1, prefix_of_append h.2⟩⟩
    | succ m =>
      rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp only [step, reduceCtorEq] at e
      cases e; exact ⟨by simp only [rank, List.length_cons]; omega, fun _ h => h⟩
  | leaf q idx l =>
    by_cases h : l ≤ r.length
    · simp only [step, h, ↓reduceIte] at e; cases e
      exact ⟨by simp only [rank, List.length_drop]; omega, fun _ h => h⟩
    · simp only [step, h, ↓reduceIte] at e; cases e
  | sibCount q idx leaf =>
    cases r with
    | nil => cases e
    | cons w r => cases e; exact ⟨by simp only [rank, List.length_cons]; omega, fun _ h => h⟩
  | sib q idx leaf h sacc =>
    cases h with
    | zero => cases e; exact ⟨by simp only [rank]; omega, fun _ h => h⟩
    | succ h =>
      rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp only [step, reduceCtorEq] at e
      cases e; exact ⟨by simp only [rank, List.length_cons]; omega, fun _ h => h⟩
  | done v => cases e

theorem step_stop {s : St} {r : List Word} {v : Decoded} (e : step s r = .stop v) : s = .done v := by
  cases s with
  | done v' => cases e; rfl
  | code n | leaf q idx l =>
    simp only [step] at e; split at e <;> cases e
  | path q =>
    obtain ⟨hd, ph, acc, m, pacc⟩ := q
    rcases m with _ | _ <;> rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> cases e
  | pub _ => rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases e
  | sib _ _ _ h _ => rcases h with _ | _ <;> rcases r with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> cases e
  | stream _ _ n _ => rcases n with _ | _ <;> rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> cases e
  | phase _ n _ => rcases n with _ | _ <;> cases r <;> cases e
  | count | streamCount _ _ | phaseCount _ | sibCount _ _ _ => cases r <;> cases e

theorem cont_agrees : ∀ (f : Nat) (s : St) (r : List Word) (v : Decoded) (r' : List Word),
    rank s + 16 * r.length < f → (cont s).run r = some (v, r') → Agrees s v
  | 0, _, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | f + 1, s, r, v, r', h, e => by
    rw [run_cont] at e
    cases es : step s r with
    | abort => rw [es] at e; cases e
    | next s1 r1 =>
      rw [es] at e
      have := step_next es
      exact this.2 v (cont_agrees f s1 r1 v r' (by omega) e)
    | stop v' =>
      rw [es] at e; cases e
      rw [step_stop es]; rfl

/-! ## The invariant -/

/-- **`main`'s decoder invariant**: in state `s`, with the words `rest` not yet read, `decodeInput words` is what
    `cont s` gives on `rest`, nothing left over. -/
def Tracks (words : List Word) (s : St) (rest : List Word) : Prop :=
  decodeInput words = finish ((cont s).run rest)

/-- At `main`'s entry nothing is read. -/
theorem Tracks.start (words : List Word) : Tracks words .count words := by
  unfold Tracks decodeInput finish cont; rfl

/-- **A step keeps the invariant.** -/
theorem Tracks.next {words : List Word} {s s' : St} {r r' : List Word} (h : Tracks words s r)
    (e : step s r = .next s' r') : Tracks words s' r' := by
  unfold Tracks at *; rw [h, run_cont, e]

/-- **An abort of `main` is on an input that does not decode.** -/
theorem Tracks.abort {words : List Word} {s : St} {r : List Word} (h : Tracks words s r)
    (e : step s r = .abort) : decodeInput words = none := by
  rw [h, run_cont, e]; rfl

/-- **The leftover check passed**: the input decodes to what was read. -/
theorem Tracks.done_nil {words : List Word} {v : Decoded} (h : Tracks words (.done v) []) :
    decodeInput words = some v := h

/-- **The leftover check failed**: the input does not decode. -/
theorem Tracks.done_cons {words : List Word} {v : Decoded} {w : Word} {r : List Word}
    (h : Tracks words (.done v) (w :: r)) : decodeInput words = none := h

theorem finish_some {x : Option (Decoded × List Word)} {v : Decoded} (h : finish x = some v) : x = some (v, []) := by
  match x, h with
  | some (_, []), h => cases h; rfl

/-- **On an input that decodes, what was read is `decodeInput`'s**: at the `REJECT` after `Bytecode::new` (`St.pub`)
    the bytecode, at the leftover check (`St.done`) the whole value. -/
theorem Tracks.agrees {words : List Word} {s : St} {r : List Word} {v : Decoded} (h : Tracks words s r)
    (hd : decodeInput words = some v) : Agrees s v :=
  cont_agrees _ s r v [] (Nat.lt_succ_self _) (finish_some (h ▸ hd))

/-- A count read before its items, against the words left on an input that decodes. -/
theorem Tracks.count_le {α : Type} {words : List Word} {s : St} {r : List Word} {c n : Nat} {item : Reader α}
    {g : List α → Reader Decoded} (hs : cont s = readMany item n >>= g) (hc : Eats c item)
    (h : Tracks words s r) (hd : decodeInput words ≠ none) : c * n ≤ r.length := by
  cases e : decodeInput words with
  | none => exact absurd e hd
  | some v =>
    have e2 := finish_some (h ▸ e)
    rw [hs] at e2
    obtain ⟨xs, r1, h1, -⟩ := bind_run_inv e2
    have := readMany_eats hc n r xs r1 h1
    omega

/-- **The bytecode's count** is at most the words left (`input.words(n)` aborts otherwise). -/
theorem Tracks.code_le {words : List Word} {n : Nat} {r : List Word} (h : Tracks words (.code n) r)
    (hd : decodeInput words ≠ none) : n ≤ r.length := by
  simpa using Tracks.count_le rfl eats_readK h hd

/-- **The stream's count**, before the stream's buffer is reserved: two words a scalar. -/
theorem Tracks.stream_le {words : List Word} {bc : List K} {pi : Digest} {n : Nat} {acc : List E}
    {r : List Word} (h : Tracks words (.stream bc pi n acc) r) (hd : decodeInput words ≠ none) :
    2 * n ≤ r.length :=
  Tracks.count_le rfl eats_readScalar h hd

/-- **The phases' count**, before the phases' buffer is reserved: at least one word a phase. -/
theorem Tracks.phase_le {words : List Word} {hh : Head} {n : Nat} {acc : List (List Opening)} {r : List Word}
    (h : Tracks words (.phase hh n acc) r) (hd : decodeInput words ≠ none) : n ≤ r.length := by
  simpa using Tracks.count_le rfl (eats_readList eats_readOpening) h hd

/-- **The paths' count**, before the paths' buffer is reserved: at least three words a path. -/
theorem Tracks.path_le {words : List Word} {q : Loop} {r : List Word} (h : Tracks words (.path q) r)
    (hd : decodeInput words ≠ none) : 3 * q.paths ≤ r.length :=
  Tracks.count_le rfl eats_readOpening h hd

/-- **The leaf's length**, before the leaf's buffer is allocated. -/
theorem Tracks.leaf_le {words : List Word} {q : Loop} {idx l : Nat} {r : List Word}
    (h : Tracks words (.leaf q idx l) r) (hd : decodeInput words ≠ none) : l ≤ r.length := by
  simpa using Tracks.count_le rfl eats_readK h hd

/-- **The siblings' count**, before the siblings' buffer is reserved: four words a digest. -/
theorem Tracks.sib_le {words : List Word} {q : Loop} {idx : Nat} {leaf : List K} {n : Nat} {sacc : List Digest}
    {r : List Word} (h : Tracks words (.sib q idx leaf n sacc) r) (hd : decodeInput words ≠ none) :
    4 * n ≤ r.length :=
  Tracks.count_le rfl eats_readDigest h hd

/-! ## The machine run to the end -/

/-- `main`'s decoder run for at most `f` steps: `none` at an abort, at a failed leftover check, or out of steps. -/
def run : Nat → St → List Word → Option Decoded
  | 0, _, _ => none
  | f + 1, s, r =>
    match step s r with
    | .abort => none
    | .next s' r' => run f s' r'
    | .stop v => match r with
      | [] => some v
      | _ :: _ => none

theorem run_eq : ∀ (f : Nat) (s : St) (r : List Word), rank s + 16 * r.length < f →
    run f s r = finish ((cont s).run r)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, s, r, h => by
    simp only [run]
    rw [run_cont]
    cases es : step s r with
    | abort => rfl
    | next s1 r1 => exact run_eq f s1 r1 (by have := (step_next es).1; omega)
    | stop v => cases r <;> rfl

/-- **`main`'s decoder**, run from its entry with enough steps. -/
def guestDecode (words : List Word) : Option Decoded := run (16 * words.length + 12) .count words

/-- **`main`'s decoder is `decodeInput`.** -/
theorem guestDecode_eq (words : List Word) : guestDecode words = decodeInput words :=
  (run_eq _ _ _ (by simp only [rank]; omega)).trans (Tracks.start words).symm

end Rv64mc.MainDecode

/-- info: 'Rv64mc.MainDecode.run_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.run_cont

/-- info: 'Rv64mc.MainDecode.Tracks.start' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.start

/-- info: 'Rv64mc.MainDecode.Tracks.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.next

/-- info: 'Rv64mc.MainDecode.Tracks.abort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.abort

/-- info: 'Rv64mc.MainDecode.Tracks.done_nil' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.done_nil

/-- info: 'Rv64mc.MainDecode.Tracks.done_cons' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.done_cons

/-- info: 'Rv64mc.MainDecode.Tracks.agrees' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.agrees

/-- info: 'Rv64mc.MainDecode.Tracks.code_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.code_le

/-- info: 'Rv64mc.MainDecode.Tracks.stream_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.stream_le

/-- info: 'Rv64mc.MainDecode.Tracks.phase_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.phase_le

/-- info: 'Rv64mc.MainDecode.Tracks.path_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.path_le

/-- info: 'Rv64mc.MainDecode.Tracks.leaf_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.leaf_le

/-- info: 'Rv64mc.MainDecode.Tracks.sib_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.Tracks.sib_le

/-- info: 'Rv64mc.MainDecode.guestDecode_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.MainDecode.guestDecode_eq

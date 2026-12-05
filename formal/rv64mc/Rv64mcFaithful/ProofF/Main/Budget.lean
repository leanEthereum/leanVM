/-
  Rv64mcFaithful.ProofF.Main.Budget

  **The budget facts of `main`'s parts** (`BoolVerdict` only: no safety part imports this module). The cuts of
  `Main/Cut.lean` carry the heap's top within `env.alloc.bottom + spent` (`HeapM`), `spent` a prefix of `decodeP`:
  `newSpent` after `Bytecode::new` (`M1`), plus the stream's buffer (`M2`), the outer vector and the phases built
  (`phasesSpent`, `M3P`), the current phase's paths' vector and the paths built (`pathsSpent`, `M3Q`), the current
  path's leaf (`M3L`) and siblings (`M3S`). This module proves what the parts need of those counts.

  * **`Bytecode::new`** (label 37, `newContract_image`'s `ContractH`): its peak `newP` and drift `newD` are within
    `newSpent` (`newP_le_newSpent`, `newD_le_newSpent`), there is `Room` for `newP` on the fresh heap whenever the
    bytecode's count is below `2^24` (`room_newP`), and a valid bytecode below `2^24` words has `k < 20`
    (`newK_lt`), which is `Bytecode::evaluate`'s allowance hypothesis (`k ≤ 23`).
  * **Each allocation within `decodeP`**: at the stream's buffer (label 86, `stream_le`), the outer vector (151,
    `phases_le`), a phase's paths' vector (187, `paths_le`), a leaf (217, `leaf_le`) and the siblings (254,
    `sibs_le`), the cut's `spent` plus the allocation is at most `decodeP words` on a decodable input, the counts read
    so far being `decodeInput`'s (`Tracks`). The same lemmas bound every cut's `spent` at its loop heads (`M2`,
    `M3P`, `M3Q`, `M3L`, `M3S`).
  * **The steps between cuts** are equalities of the spent counts (`phasesSpent_nil`, `pathsSpent_nil`,
    `pathsSpent_push`, `phasesSpent_snoc`), so the prefixes only grow, by the allocation made.
  * **At `walk`** (label 413): the whole decoding plus `verifyBound` is `decodeP words` (`decodeP_done`).
  * **At an allocation's `halt`** (`not_room_mono`): no `Room` above the cut's top for the allocation is no `Room`
    above the fresh heap for `decodeP words`, the `HeapStop` of `MainStopH`.

  ## Main results

  * `newD_none`, `newD_le_newP`, `newD_le_newSpent`, `newP_le_newSpent`, `room_newP`, `newK_lt`
  * `stream_le`, `phases_le`, `paths_le`, `leaf_le`, `sibs_le`, `decodeP_done`
  * `phasesSpent_nil`, `pathsSpent_nil`, `pathsSpent_push`, `phasesSpent_snoc`, `not_room_mono`
-/

import Rv64mcFaithful.ProofF.Main.Cut

namespace Rv64mc.ProofF.Main.Budget

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Main Rv64mc.ProofF.Main.Cut
open Rv64mc.ProofF.BytecodeNew (newP newD logLen)

/-! ## `Bytecode::new` -/

/-- A valid bytecode has `16 * 2^k` words, `k = newK` of its length. -/
theorem valid_len {ws : List Word} (hv : Model.validEncodingRust ws = true) : ws.length = 16 * 2 ^ newK ws.length :=
  (Rv64mc.Heap.BlockMembers.valid_length hv).1

theorem k_lt_of {nb : Nat} (hnb : nb = 16 * 2 ^ newK nb) (hl : nb < 2 ^ 24) : newK nb < 20 := by
  have h : 2 ^ newK nb < 2 ^ 20 := by omega
  exact (Nat.pow_lt_pow_iff_right (by omega)).1 h

/-- **`k < 20` for a bytecode `Bytecode::new` prepares from fewer than `2^24` words**: `Bytecode::evaluate`'s
allowance hypothesis `k ≤ 23`. -/
theorem newK_lt {ws : List Word} {b : Model.BytecodeRust} (h : Model.newRust ws = some b) (hl : ws.length < 2 ^ 24) :
    newK ws.length < 20 := by
  unfold Model.newRust at h
  split at h
  · rename_i hv; exact k_lt_of (valid_len hv) hl
  · cases h

/-- `Bytecode::new` rejects without a drift. -/
theorem newD_none {ws : List Word} (h : Model.newRust ws = none) : newD ws = 0 := by
  unfold Model.newRust at h
  unfold newD
  split at h
  · cases h
  · rename_i hv; simp [hv]

theorem newD_le_newP (ws : List Word) : newD ws ≤ newP ws := by
  unfold newD newP
  split <;> omega

/-- **`Bytecode::new`'s drift is within its share.** -/
theorem newD_le_newSpent (ws : List Word) : newD ws ≤ newSpent ws.length := by
  unfold newD newSpent newShare
  rw [show logLen ws = newK ws.length from rfl]
  split <;> omega

/-- **`Bytecode::new`'s peak is within its share** below `2^24` words (the IV preimage is below the blocks', `k < 20`,
`Budget.preimage_le`). -/
theorem newP_le_newSpent {ws : List Word} (hl : ws.length < 2 ^ 24) : newP ws ≤ newSpent ws.length := by
  unfold newP newSpent newShare
  split
  · rename_i hv
    have hk := k_lt_of (valid_len hv) hl
    have := preimage_le _ hk
    show max _ _ ≤ _
    rw [show logLen ws = newK ws.length from rfl]
    omega
  · omega

/-- **Room for `Bytecode::new`** on the fresh heap, on every count below `2^24` (`room_new`; nothing on an invalid
bytecode). -/
theorem room_newP {ae : AllocEnv} (hg : AllocEnv.Guest ae) {ws : List Word} (hl : ws.length < maxDecodeWords) :
    Room ae ae.bottom (newP ws) := by
  by_cases hv : Model.validEncodingRust ws = true
  · have hr := room_new hg (valid_len hv) hl
    have := newP_le_newSpent (ws := ws) (by unfold maxDecodeWords at hl; exact hl)
    unfold Room at hr ⊢
    unfold newSpent at this
    omega
  · have : newP ws = 0 := by unfold newP; simp [hv]
    obtain ⟨hb, ht⟩ := hg
    unfold Room minSize
    omega

/-! ## The decoded value from the decoder's state -/

theorem readMany_len {α : Type} {item : Reader α} :
    ∀ (n : Nat) {ws : List Word} {xs : List α} {ws' : List Word}, (readMany item n).run ws = some (xs, ws') →
      xs.length = n
  | 0, _, _, _, e => by
    rw [readMany_zero'] at e
    obtain ⟨rfl, -⟩ := pure_run_inv e
    rfl
  | n + 1, _, _, _, e => by
    rw [readMany_succ] at e
    obtain ⟨x, ws1, -, e⟩ := bind_run_inv e
    obtain ⟨ys, ws2, h2, e⟩ := bind_run_inv e
    obtain ⟨rfl, -⟩ := pure_run_inv e
    simp [readMany_len n h2]

theorem phasesK_run {h : Head} {n : Nat} {acc : List (List Opening)} {r r' : List Word} {v : Decoded}
    (e : (phasesK h n acc).run r = some (v, r')) :
    ∃ xs : List (List Opening), xs.length = n ∧ v = h.value (acc ++ xs) := by
  unfold phasesK at e
  obtain ⟨xs, r1, h1, e⟩ := bind_run_inv e
  obtain ⟨rfl, -⟩ := pure_run_inv e
  exact ⟨xs, readMany_len n h1, rfl⟩

theorem pathsK_run {q : Loop} {r r' : List Word} {v : Decoded} (e : (pathsK q).run r = some (v, r')) :
    ∃ (ys : List Opening) (xs : List (List Opening)), ys.length = q.paths ∧ xs.length = q.phases ∧
      v = q.head.value (q.acc ++ [q.pacc ++ ys] ++ xs) := by
  unfold pathsK at e
  obtain ⟨ys, r1, h1, e⟩ := bind_run_inv e
  obtain ⟨xs, hx, rfl⟩ := phasesK_run e
  exact ⟨ys, xs, readMany_len _ h1, hx, rfl⟩

/-- The decoder's continuation from state `s` on a decodable input. -/
theorem run_of_tracks {words : List Word} {s : St} {r : List Word} {v : Decoded} (h : Tracks words s r)
    (hd : decodeInput words = some v) : (cont s).run r = some (v, []) :=
  finish_some (h ▸ hd)

theorem shape_stream {words : List Word} {bc : List K} {pi : Digest} {n : Nat} {acc : List E} {r : List Word}
    {v : Decoded} (h : Tracks words (.stream bc pi n acc) r) (hd : decodeInput words = some v) :
    ∃ (xs : List E) (ops : List (List Opening)), xs.length = n ∧ v = Head.value ⟨bc, pi, acc ++ xs⟩ ops := by
  have e := run_of_tracks h hd
  simp only [cont, streamK] at e
  obtain ⟨xs, r1, h1, e⟩ := bind_run_inv e
  obtain ⟨ops, r2, -, e⟩ := bind_run_inv e
  obtain ⟨rfl, -⟩ := pure_run_inv e
  exact ⟨xs, ops, readMany_len n h1, rfl⟩

theorem shape_phase {words : List Word} {hh : Head} {n : Nat} {acc : List (List Opening)} {r : List Word}
    {v : Decoded} (h : Tracks words (.phase hh n acc) r) (hd : decodeInput words = some v) :
    ∃ xs : List (List Opening), xs.length = n ∧ v = hh.value (acc ++ xs) :=
  phasesK_run (run_of_tracks h hd)

theorem shape_path {words : List Word} {q : Loop} {r : List Word} {v : Decoded} (h : Tracks words (.path q) r)
    (hd : decodeInput words = some v) :
    ∃ (ys : List Opening) (xs : List (List Opening)), ys.length = q.paths ∧ xs.length = q.phases ∧
      v = q.head.value (q.acc ++ [q.pacc ++ ys] ++ xs) :=
  pathsK_run (run_of_tracks h hd)

theorem shape_leaf {words : List Word} {q : Loop} {idx l : Nat} {r : List Word} {v : Decoded}
    (h : Tracks words (.leaf q idx l) r) (hd : decodeInput words = some v) :
    ∃ (o : Opening) (ys : List Opening) (xs : List (List Opening)), o.leaf.length = l ∧ ys.length = q.paths ∧
      xs.length = q.phases ∧ v = q.head.value (q.acc ++ [q.pacc ++ o :: ys] ++ xs) := by
  have e := run_of_tracks h hd
  simp only [cont] at e
  obtain ⟨leaf, r1, h1, e⟩ := bind_run_inv e
  obtain ⟨path, r2, -, e⟩ := bind_run_inv e
  obtain ⟨ys, xs, hy, hx, rfl⟩ := pathsK_run e
  refine ⟨⟨idx, leaf, path⟩, ys, xs, readMany_len l h1, hy, hx, ?_⟩
  simp [Loop.push]

theorem shape_sib {words : List Word} {q : Loop} {idx : Nat} {leaf : List K} {n : Nat} {sacc : List Digest}
    {r : List Word} {v : Decoded} (h : Tracks words (.sib q idx leaf n sacc) r) (hd : decodeInput words = some v) :
    ∃ (zs : List Digest) (ys : List Opening) (xs : List (List Opening)), zs.length = n ∧ ys.length = q.paths ∧
      xs.length = q.phases ∧ v = q.head.value (q.acc ++ [q.pacc ++ ⟨idx, leaf, sacc ++ zs⟩ :: ys] ++ xs) := by
  have e := run_of_tracks h hd
  simp only [cont, sibsK] at e
  obtain ⟨zs, r1, h1, e⟩ := bind_run_inv e
  obtain ⟨ys, xs, hy, hx, rfl⟩ := pathsK_run e
  refine ⟨zs, ys, xs, readMany_len n h1, hy, hx, ?_⟩
  simp [Loop.push]

/-! ## `decodeP` from the decoded value -/

theorem valid_of_new {bc : List K} {b : Model.BytecodeRust} (h : newOf bc = some b) :
    bc.length = 16 * 2 ^ newK bc.length := by
  unfold newOf Model.newRust at h
  split at h
  · rename_i hv; have := valid_len hv; rwa [List.length_map] at this
  · cases h

/-- **`decodeP` of a decodable input** whose bytecode `Bytecode::new` prepares. -/
theorem decodeP_val {words : List Word} {hh : Head} {ops : List (List Opening)} {b : Model.BytecodeRust}
    (hd : decodeInput words = some (hh.value ops)) (hb : newOf hh.bytecode = some b) :
    decodeP words = newSpent hh.bytecode.length + decodeAllocs hh.stream.length (openingCounts ops) + verifyBound := by
  unfold decodeP
  rw [hd]
  simp only [Head.value]
  unfold mainPeak
  split
  · rfl
  · exact absurd (valid_of_new hb) ‹_›

/-- **The decoding allocated through the openings `acc` of `nph` phases, plus `walk`'s allowance, is the peak**
(label 413). -/
theorem decodeP_done {words : List Word} {hh : Head} {acc : List (List Opening)} {b : Model.BytecodeRust}
    (hd : decodeInput words = some (hh.value acc)) (hb : newOf hh.bytecode = some b) :
    phasesSpent hh acc.length acc + verifyBound = decodeP words := by
  rw [decodeP_val hd hb]
  unfold phasesSpent decodeAllocs openingCounts pathCounts
  simp only [List.length_map, List.map_map]
  omega

/-- `decodeP` inside the current phase: the paths spent so far, the current phase's paths left (`ys`) and the
later phases (`xs`). -/
theorem decodeP_paths {words : List Word} {q : Loop} {ys : List Opening} {xs : List (List Opening)}
    {b : Model.BytecodeRust} {nph npa : Nat}
    (hd : decodeInput words = some (q.head.value (q.acc ++ [q.pacc ++ ys] ++ xs))) (hb : newOf q.head.bytecode = some b)
    (hnph : q.acc.length + 1 + xs.length = nph) (hnpa : q.pacc.length + ys.length = npa) :
    decodeP words = pathsSpent q.head nph npa q + ((pathCounts ys).map fun c => pathBytes c.1 c.2).sum +
      ((xs.map pathCounts).map phaseBytes).sum + verifyBound := by
  rw [decodeP_val hd hb]
  subst hnph hnpa
  unfold pathsSpent phasesSpent decodeAllocs openingCounts phaseBytes pathCounts
  simp only [List.map_append, List.sum_append, List.length_append, List.length_map, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.zero_add]
  omega

/-! ## Each allocation within `decodeP` -/

/-- **The stream's buffer** (label 86, and `M2`'s budget): `Bytecode::new`'s share and the stream's buffer. -/
theorem stream_le {words : List Word} {bc : List K} {pi : Digest} {k : Nat} {acc : List E} {r : List Word}
    {b : Model.BytecodeRust} (h : Tracks words (.stream bc pi k acc) r) (hb : newOf bc = some b)
    (hd : decodeInput words ≠ none) :
    newSpent bc.length + vecBytes (acc.length + k) 16 ≤ decodeP words := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hd
  obtain ⟨xs, ops, hx, rfl⟩ := shape_stream h hv
  rw [decodeP_val hv hb]
  unfold decodeAllocs
  simp only [List.length_append, hx]
  omega

/-- **The outer vector** (label 151, and `M3P`'s budget): the phases built and the outer vector. -/
theorem phases_le {words : List Word} {hh : Head} {nph : Nat} {acc : List (List Opening)} {r : List Word}
    {b : Model.BytecodeRust} (h : Tracks words (.phase hh (nph - acc.length) acc) r) (hb : newOf hh.bytecode = some b)
    (hn : acc.length ≤ nph) (hd : decodeInput words ≠ none) :
    phasesSpent hh nph acc ≤ decodeP words := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hd
  obtain ⟨xs, hx, rfl⟩ := shape_phase h hv
  rw [decodeP_val hv hb]
  unfold phasesSpent decodeAllocs openingCounts
  simp only [List.map_append, List.sum_append, List.length_append, List.length_map, hx, List.map_map]
  have : acc.length + (nph - acc.length) = nph := by omega
  rw [this]
  simp only [Function.comp_def, pathCounts]
  omega

/-- **A phase's paths' vector** (label 187, and `M3Q`'s budget): the paths built and the paths' vector. -/
theorem paths_le {words : List Word} {hh : Head} {nph npa : Nat} {q : Loop} {r : List Word}
    {b : Model.BytecodeRust} (h : Tracks words (.path q) r) (hb : newOf hh.bytecode = some b) (hq : q.head = hh)
    (hnph : q.phases + 1 + q.acc.length = nph) (hnpa : q.paths + q.pacc.length = npa)
    (hd : decodeInput words ≠ none) :
    pathsSpent hh nph npa q ≤ decodeP words := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hd
  obtain ⟨ys, xs, hy, hx, rfl⟩ := shape_path h hv
  subst hq
  rw [decodeP_paths (nph := nph) (npa := npa) hv hb (by omega) (by omega)]
  omega

/-- **A leaf** (label 217, and `M3L`'s budget): the paths built and the current path's leaf. -/
theorem leaf_le {words : List Word} {hh : Head} {nph npa : Nat} {q : Loop} {idx l : Nat} {r : List Word}
    {b : Model.BytecodeRust} (h : Tracks words (.leaf q idx l) r) (hb : newOf hh.bytecode = some b)
    (hq : q.head = hh) (hnph : q.phases + 1 + q.acc.length = nph) (hnpa : q.paths + 1 + q.pacc.length = npa)
    (hd : decodeInput words ≠ none) :
    pathsSpent hh nph npa q + vecBytes l 8 ≤ decodeP words := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hd
  obtain ⟨o, ys, xs, hl, hy, hx, rfl⟩ := shape_leaf h hv
  subst hq
  rw [decodeP_paths (nph := nph) (npa := npa) hv hb (by omega) (by simp; omega)]
  simp only [pathCounts, List.map_cons, List.sum_cons, pathBytes, hl]
  omega

/-- **The siblings** (label 254, and `M3S`'s budget): the paths built, the current path's leaf and siblings. -/
theorem sibs_le {words : List Word} {hh : Head} {nph npa : Nat} {q : Loop} {idx : Nat} {leaf : List K} {hs : Nat}
    {sacc : List Digest} {r : List Word} {b : Model.BytecodeRust}
    (h : Tracks words (.sib q idx leaf (hs - sacc.length) sacc) r) (hb : newOf hh.bytecode = some b)
    (hq : q.head = hh) (hnph : q.phases + 1 + q.acc.length = nph) (hnpa : q.paths + 1 + q.pacc.length = npa)
    (hn : sacc.length ≤ hs) (hd : decodeInput words ≠ none) :
    pathsSpent hh nph npa q + vecBytes leaf.length 8 + vecBytes hs 32 ≤ decodeP words := by
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hd
  obtain ⟨zs, ys, xs, hz, hy, hx, rfl⟩ := shape_sib h hv
  subst hq
  rw [decodeP_paths (nph := nph) (npa := npa) hv hb (by omega) (by simp; omega)]
  simp only [pathCounts, List.map_cons, List.sum_cons, pathBytes, List.length_append, hz]
  have : sacc.length + (hs - sacc.length) = hs := by omega
  rw [this]
  omega

/-! ## The steps between cuts -/

theorem vecBytes_zero (s : Nat) : vecBytes 0 s = 0 := rfl

theorem vecBytes_pos {n s : Nat} (h : n ≠ 0) : vecBytes n s = alignSize (s * n) := by
  unfold vecBytes
  split
  · contradiction
  · rfl

/-- **From the stream to the phases** (label 151): the outer vector after the stream's buffer. -/
theorem phasesSpent_nil (hh : Head) (nph : Nat) :
    phasesSpent hh nph [] = newSpent hh.bytecode.length + vecBytes hh.stream.length 16 + vecBytes nph 24 := by
  simp [phasesSpent]

/-- **A phase's paths' vector** (label 187): no path built. -/
theorem pathsSpent_nil (hh : Head) (nph npa : Nat) (q : Loop) (hq : q.pacc = []) :
    pathsSpent hh nph npa q = phasesSpent hh nph q.acc + vecBytes npa 56 := by
  simp [pathsSpent, hq]

/-- **A path built** (labels 354 to 369): its leaf and siblings added. -/
theorem pathsSpent_push (hh : Head) (nph npa : Nat) (q : Loop) (idx : Nat) (leaf : List K) (path : List Digest) :
    pathsSpent hh nph npa (q.push idx leaf path) = pathsSpent hh nph npa q + pathBytes leaf.length path.length := by
  simp only [pathsSpent, Loop.push, pathCounts, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  omega

/-- **A phase built** (labels 384 to 394): the paths spent are the phase's bytes. -/
theorem phasesSpent_snoc (hh : Head) (nph : Nat) (q : Loop) :
    phasesSpent hh nph (q.acc ++ [q.pacc]) = pathsSpent hh nph q.pacc.length q := by
  simp only [phasesSpent, pathsSpent, phaseBytes, pathCounts, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, List.length_map]
  omega

/-- **An allocation's `halt`**: no `Room` for `P` above a top `τ` within `bottom + S` is no `Room` above the fresh
heap for any `Q ≥ S + P`. -/
theorem not_room_mono {ae : AllocEnv} {τ S P Q : Nat} (h : ¬ Room ae τ P) (hτ : τ ≤ ae.bottom + S)
    (hQ : S + P ≤ Q) : ¬ Room ae ae.bottom Q := fun hr => h (by unfold Room at hr ⊢; omega)

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Main.Budget.room_newP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room_newP

/-- info: 'Rv64mc.ProofF.Main.Budget.newP_le_newSpent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms newP_le_newSpent

/-- info: 'Rv64mc.ProofF.Main.Budget.newK_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms newK_lt

/-- info: 'Rv64mc.ProofF.Main.Budget.stream_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stream_le

/-- info: 'Rv64mc.ProofF.Main.Budget.phases_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms phases_le

/-- info: 'Rv64mc.ProofF.Main.Budget.paths_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paths_le

/-- info: 'Rv64mc.ProofF.Main.Budget.leaf_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms leaf_le

/-- info: 'Rv64mc.ProofF.Main.Budget.decodeP_done' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decodeP_done

/-- info: 'Rv64mc.ProofF.Main.Budget.sibs_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sibs_le

end Rv64mc.ProofF.Main.Budget

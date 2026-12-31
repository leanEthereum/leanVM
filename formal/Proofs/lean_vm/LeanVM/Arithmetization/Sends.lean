/-
  LeanVM.Arithmetization.Sends

  What a row of the ensemble sends, as `(channel name, message)` pairs, and the messages on each
  channel: the vocabulary the soundness and the completeness of the arithmetization share.
-/

module

public import LeanVM.Arithmetization.Completeness.Messages
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The sends of a row

A row sends its interactions as `(channel name, message)` pairs (`rowSends`): the state pull and
push, the bytecode pull and push, and per memory read a pull and a push (`sendsOf`), a gated read's
push carrying the gated counter (`gatedSends`). `chanOf n` keeps the messages on the channel named
`n`.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics
open Air.Flat (Component EnsembleWitness)

/-! ## Reading a word back as limbs -/

/-- The limbs read back at an address that holds a word are the word's. -/
theorem MemImage.limbsAt_eq_of_read {κ : ℕ} {L : MemoryImage κ} {a : K} {v : E}
    (h : L.read a = some v) : L.limbsAt a = #v[v.limb 0, v.limb 1, v.limb 2] := by
  unfold MemoryImage.limbsAt
  rw [h]

/-- The three limbs of `E.ofLimbs`, one by one. -/
theorem limb0_ofLimbs (c0 c1 c2 : K) : (E.ofLimbs c0 c1 c2).limb 0 = c0 := rfl

/-- The second limb of `E.ofLimbs`. -/
theorem limb1_ofLimbs (c0 c1 c2 : K) : (E.ofLimbs c0 c1 c2).limb 1 = c1 := rfl

/-- The third limb of `E.ofLimbs`. -/
theorem limb2_ofLimbs (c0 c1 c2 : K) : (E.ofLimbs c0 c1 c2).limb 2 = c2 := rfl

/-! ## The messages -/

/-- The array a memory message `(addr, count, v)` flattens to. -/
def memMsgOf (a c : K) (v : Vector K 3) : Array K := #[a, c, v[0], v[1], v[2]]

/-- The array a bytecode message `(pc, count, entry)` flattens to. -/
def bcMsgOf (pc c : K) (e : Vector K 13) : Array K :=
  #[pc, c, e[0], e[1], e[2], e[3], e[4], e[5], e[6], e[7], e[8], e[9], e[10], e[11], e[12]]

/-- What a row sends: the state pull `(pc, fp)` and push `next`, the bytecode pull of `e` at `pc`
with count `rbc` and the push with count `g·rbc`, then for each read `(addr, count, v)` the
memory pull and the memory push with count `g·count`, in the circuits' order. -/
def sendsOf (pc fp : K) (next : Registers K) (rbc : K) (e : Vector K 13)
    (reads : List (K × K × Vector K 3)) : List (String × Array K) :=
  [(StatePull.name, #[pc, fp]), (StatePush.name, #[next.pc, next.fp]),
    (BytecodePull.name, bcMsgOf pc rbc e), (BytecodePush.name, bcMsgOf pc (g * rbc) e)] ++
  reads.flatMap fun x ↦
    [(MemPull.name, memMsgOf x.1 x.2.1 x.2.2), (MemPush.name, memMsgOf x.1 (g * x.2.1) x.2.2)]

/-- What gated reads send: for each `(flag, addr, count, v)` the memory pull of `(addr, count, v)`
and the memory push of `(addr, gatedCount flag count, v)`, in the circuit's order. -/
def gatedSends (l : List (K × K × K × Vector K 3)) : List (String × Array K) :=
  l.flatMap fun y ↦
    [(MemPull.name, memMsgOf y.2.1 y.2.2.1 y.2.2.2),
      (MemPush.name, memMsgOf y.2.1 (gatedCount y.1 y.2.2.1) y.2.2.2)]

/-- What gated reads send, as `((channel name, message), multiplicity)`: a gated read's pull has
multiplicity its flag, its push `1`. -/
def gatedInteractions (l : List (K × K × K × Vector K 3)) : List ((String × Array K) × K) :=
  l.flatMap fun y ↦
    [((MemPull.name, memMsgOf y.2.1 y.2.2.1 y.2.2.2), y.1),
      ((MemPush.name, memMsgOf y.2.1 (gatedCount y.1 y.2.2.1) y.2.2.2), 1)]

theorem gatedInteractions_map_fst (l : List (K × K × K × Vector K 3)) :
    (gatedInteractions l).map (·.1) = gatedSends l := by
  simp only [gatedInteractions, gatedSends, List.map_flatMap]
  rfl

/-- What cancelled pairs send: for each `(addr, count, v)` the memory pull and the memory push of
the one tuple `(addr, count, v)`, a gated read at flag `0`. -/
def skipSends (l : List (K × K × Vector K 3)) : List (String × Array K) :=
  l.flatMap fun x ↦
    [(MemPull.name, memMsgOf x.1 x.2.1 x.2.2), (MemPush.name, memMsgOf x.1 x.2.1 x.2.2)]

/-- An opcode table's sends are those of its circuit's main at the row variable. -/
theorem rowSends_mk {Row : TypeMap} [ProvableType Row] (c : GeneralFormalCircuit K Row Registers)
    (env : Environment K) :
    rowSends (opcodeComponent c) env =
      (((c.main (varFromOffset Row 0)).operations (size Row)).interactionValues env).map
        (fun i ↦ (i.channel.name, i.msg)) := rfl

/-! ## The `KECCAK` row -/

/-- A `KECCAK` row's read `j < 26` as a gated read: its gate, its address, its count and its
limbs. -/
def keccakGatedRead (r : KeccakRow K) (j : Fin 26) : K × K × K × Vector K 3 :=
  (keccakGate id r j, keccakAddr id r j, r.cnt[j],
    #v[keccakLimb id r j 0, keccakLimb id r j 1, keccakLimb id r j 2])

private theorem finRange_26 : List.finRange 26 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14,
    15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] := rfl

/-- **The interactions of the `KECCAK` row circuit**, as `((channel name, message), multiplicity)`,
in closed form: the state step and the bytecode read, then its twenty-six gated reads. -/
theorem keccak_interactions (x : Var KeccakRow K) (env : Environment K) (n : ℕ) (r : KeccakRow K)
    (hx : eval env x = r) :
    (((keccakTable.main x).operations n).interactionValues env).map
      (fun i ↦ ((i.channel.name, i.msg), i.mult)) =
        (sendsOf r.pc r.fp ⟨g * r.pc, r.fp⟩ r.rbc r.entry []).map (·, 1) ++
          gatedInteractions ((List.finRange 26).map (keccakGatedRead r)) := by
  have hgate := eval_keccakGate env x
  have haddr := eval_keccakAddr env x
  have hlimb := eval_keccakLimb env x
  rw [hx] at hgate haddr hlimb
  subst hx
  obtain ⟨out, inw, lin, pc, fp, fword, om, ocap, oout, fill, cnt, rbc⟩ := x
  simp only [Operations.interactionValues, circuit_norm, keccakTable, keccakRead, memReadIf,
    bytecodeRead, AbstractInteraction.eval, Vector.toArray_map, regs_toArray,
    memMsg_toArray, bytecodeMsg_toArray, hgate, haddr, hlimb,
    -BitVec.reduceNeg]
  simp only [finRange_26, sendsOf, KeccakRow.entry, gatedInteractions, keccakGatedRead, memMsgOf,
    bcMsgOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, gatedCount, Fin.getElem_fin, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, Vector.getElem_map]
  rfl

/-- The sends of the `KECCAK` row circuit, in closed form. -/
theorem keccak_sends_gen (x : Var KeccakRow K) (env : Environment K) (n : ℕ) (r : KeccakRow K)
    (hx : eval env x = r) :
    (((keccakTable.main x).operations n).interactionValues env).map
      (fun i ↦ (i.channel.name, i.msg)) =
        sendsOf r.pc r.fp ⟨g * r.pc, r.fp⟩ r.rbc r.entry [] ++
          gatedSends ((List.finRange 26).map (keccakGatedRead r)) := by
  have h := congrArg (List.map Prod.fst) (keccak_interactions x env n r hx)
  rw [List.map_map, List.map_append, gatedInteractions_map_fst, List.map_map] at h
  exact h.trans (congrArg (· ++ _) (List.map_id _))

/-- The memory block's sends are those of `memTable`'s main at the row variable. -/
theorem rowSends_memComponent (κ : ℕ) (env : Environment K) :
    rowSends (memComponent κ) env =
      (((memTable.main (varFromOffset MemRow 0)).operations (size MemRow)).interactionValues
        env).map (fun i ↦ (i.channel.name, i.msg)) := rfl

/-- The bytecode block's sends are those of `bytecodeTable`'s main at the row variable. -/
theorem rowSends_bytecodeComponent (prog : LeanIsaProgram) (env : Environment K) :
    rowSends (bytecodeComponent prog) env =
      (((bytecodeTable.main (varFromOffset BytecodeRow 0)).operations (size BytecodeRow)).interactionValues
        env).map (fun i ↦ (i.channel.name, i.msg)) := rfl

/-! ## The channels of a row's sends -/

/-- Mapping the singletons of a list and then a function is mapping the composition. -/
theorem map_flatMap_singleton {α β γ : Type} (f : α → β) (h : β → γ) (l : List α) :
    (l.flatMap fun a ↦ [f a]).map h = l.map fun a ↦ h (f a) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A list of singletons is a map. -/
theorem flatMap_singleton_eq_map {α β : Type} (f : α → β) (l : List α) :
    (l.flatMap fun a ↦ [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- A row sends one state pull, `(pc, fp)`. -/
theorem sendsOf_statePull (pc fp : K) (next : Registers K) (rbc : K) (e : Vector K 13)
    (reads : List (K × K × Vector K 3)) :
    ((sendsOf pc fp next rbc e reads).filter (·.1 = StatePull.name)).map (·.2) =
      [#[pc, fp]] := by
  simp [sendsOf, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
    List.filter_flatMap]

/-- A row sends one state push, the successor. -/
theorem sendsOf_statePush (pc fp : K) (next : Registers K) (rbc : K) (e : Vector K 13)
    (reads : List (K × K × Vector K 3)) :
    ((sendsOf pc fp next rbc e reads).filter (·.1 = StatePush.name)).map (·.2) =
      [#[next.pc, next.fp]] := by
  simp [sendsOf, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
    List.filter_flatMap]

/-- A row sends one bytecode pull, the entry with the count `rbc`. -/
theorem sendsOf_bcPull (pc fp : K) (next : Registers K) (rbc : K) (e : Vector K 13)
    (reads : List (K × K × Vector K 3)) :
    ((sendsOf pc fp next rbc e reads).filter (·.1 = BytecodePull.name)).map (·.2) =
      [bcMsgOf pc rbc e] := by
  simp [sendsOf, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
    List.filter_flatMap]

/-- A row sends one bytecode push, the entry with the count `g · rbc`. -/
theorem sendsOf_bcPush (pc fp : K) (next : Registers K) (rbc : K) (e : Vector K 13)
    (reads : List (K × K × Vector K 3)) :
    ((sendsOf pc fp next rbc e reads).filter (·.1 = BytecodePush.name)).map (·.2) =
      [bcMsgOf pc (g * rbc) e] := by
  simp [sendsOf, StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
    List.filter_flatMap]

/-- A row sends a memory pull per read. -/
theorem sendsOf_memPull (pc fp : K) (next : Registers K) (rbc : K) (e : Vector K 13)
    (reads : List (K × K × Vector K 3)) :
    ((sendsOf pc fp next rbc e reads).filter (·.1 = MemPull.name)).map (·.2) =
      reads.map fun x ↦ memMsgOf x.1 x.2.1 x.2.2 := by
  simp only [sendsOf, List.filter_append, List.map_append, List.filter_flatMap]
  simp [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
    map_flatMap_singleton]

/-- A row sends a memory push per read, with the count `g · count`. -/
theorem sendsOf_memPush (pc fp : K) (next : Registers K) (rbc : K) (e : Vector K 13)
    (reads : List (K × K × Vector K 3)) :
    ((sendsOf pc fp next rbc e reads).filter (·.1 = MemPush.name)).map (·.2) =
      reads.map fun x ↦ memMsgOf x.1 (g * x.2.1) x.2.2 := by
  simp only [sendsOf, List.filter_append, List.map_append, List.filter_flatMap]
  simp [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
    map_flatMap_singleton]

/-- Cancelled pairs send nothing on a channel other than the memory pair. -/
theorem skipSends_filter_eq_nil (l : List (K × K × Vector K 3)) {n : String}
    (h1 : n ≠ MemPull.name) (h2 : n ≠ MemPush.name) :
    ((skipSends l).filter (·.1 = n)).map (·.2) = [] := by
  simp only [skipSends, List.filter_flatMap]
  simp [Ne.symm h1, Ne.symm h2]

/-- Cancelled pairs pull their tuples. -/
theorem skipSends_memPull (l : List (K × K × Vector K 3)) :
    ((skipSends l).filter (·.1 = MemPull.name)).map (·.2) =
      l.map fun x ↦ memMsgOf x.1 x.2.1 x.2.2 := by
  simp only [skipSends, List.filter_flatMap]
  simp [MemPull, MemPush, map_flatMap_singleton]

/-- … and push the same tuples. -/
theorem skipSends_memPush (l : List (K × K × Vector K 3)) :
    ((skipSends l).filter (·.1 = MemPush.name)).map (·.2) =
      l.map fun x ↦ memMsgOf x.1 x.2.1 x.2.2 := by
  simp only [skipSends, List.filter_flatMap]
  simp [MemPull, MemPush, map_flatMap_singleton]

/-- Gated reads send nothing on a channel other than the memory pair. -/
theorem gatedSends_filter_eq_nil (l : List (K × K × K × Vector K 3)) {n : String}
    (h1 : n ≠ MemPull.name) (h2 : n ≠ MemPush.name) :
    ((gatedSends l).filter (·.1 = n)).map (·.2) = [] := by
  simp only [gatedSends, List.filter_flatMap]
  simp [Ne.symm h1, Ne.symm h2]

/-- Gated reads pull their tuples. -/
theorem gatedSends_memPull (l : List (K × K × K × Vector K 3)) :
    ((gatedSends l).filter (·.1 = MemPull.name)).map (·.2) =
      l.map fun y ↦ memMsgOf y.2.1 y.2.2.1 y.2.2.2 := by
  simp only [gatedSends, List.filter_flatMap]
  simp [MemPull, MemPush, map_flatMap_singleton]

/-- … and push them with the gated counter. -/
theorem gatedSends_memPush (l : List (K × K × K × Vector K 3)) :
    ((gatedSends l).filter (·.1 = MemPush.name)).map (·.2) =
      l.map fun y ↦ memMsgOf y.2.1 (gatedCount y.1 y.2.2.1) y.2.2.2 := by
  simp only [gatedSends, List.filter_flatMap]
  simp [MemPull, MemPush, map_flatMap_singleton]

/-- A list of rows each sending `A r ++ C r` sends all the `A`s and then all the `C`s, up to
order. -/
theorem flatMap_append_perm {α : Type*} {β : Type*} (l : List α) (A C : α → List β) :
    (l.flatMap fun r ↦ A r ++ C r).Perm (l.flatMap A ++ l.flatMap C) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.append_assoc]
    refine List.Perm.append_left _ ?_
    refine (List.Perm.append_left _ ih).trans ?_
    simp only [← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

/-! ## The verifier's sends -/

/-- The limbs of the public input's word `x`: lanes `2x` and `2x + 1`, then zero. -/
def inputLimbs (io : PublicIO K) (x : Fin 2) : Vector K 3 :=
  #v[io.lanes[2 * x.val]'(by omega), io.lanes[2 * x.val + 1]'(by omega), 0]

/-- The verifier's two memory reads, as `(address, count, limbs)`: cell `g^x` at count `1`, of
the public input's word `x` (`sec:memchan`). -/
def inputReads (io : PublicIO K) : List (K × K × Vector K 3) :=
  (List.finRange 2).map fun x ↦ (addressOfIndex x.val, 1, inputLimbs io x)

/-- What the verifier sends: the push of the initial registers, the pull of the final ones, and
per input read its pull and its push, the count bumped by `g`. -/
def verifierSends (prog : LeanIsaProgram) (io : PublicIO K) : List (String × Array K) :=
  [(StatePush.name, #[1, 1]), (StatePull.name, #[prog.pcFinal, 1])] ++
    (inputReads io).flatMap fun r ↦
      [(MemPull.name, memMsgOf r.1 r.2.1 r.2.2), (MemPush.name, memMsgOf r.1 (g * r.2.1) r.2.2)]

/-- The sends of the verifier, a program of the ensemble rather than a table, over any prover
data. -/
theorem verifier_sends (prog : LeanIsaProgram) (io : PublicIO K) (data : ProverData K) :
    ((leanIsaVerifier prog).circuitOperations.interactionValues (.fromInput io data)).map
        (fun i ↦ (i.channel.name, i.msg)) = verifierSends prog io := by
  obtain ⟨⟨⟨l⟩, hl⟩⟩ := io
  match l, hl with
  | [a, b, c, d], _ =>
  simp only [Operations.interactionValues, circuit_norm, leanIsaVerifier, AbstractInteraction.eval,
    Vector.toArray_map, regs_toArray, memMsg_toArray, -BitVec.reduceNeg]
  simp [verifierSends, inputReads, inputLimbs, memMsgOf, List.finRange_succ, explicit_provable_type,
    ProvableStruct.structToElements, ProvableStruct.toComponents, toComponents,
    ProvableStruct.componentsToElements, components, ProvableStruct.components]

/-! ## What the bus carries -/

/-- The messages on a channel of a list of interactions, as the filter of their name and message
pairs. -/
theorem msgs_eq_sends (l : List (Interaction K)) (c : RawChannel K) :
    (l.filter (·.channel.name = c.name)).map (·.msg) =
      (((l.map fun i ↦ (i.channel.name, i.msg)).filter (·.1 = c.name)).map (·.2)) := by
  induction l with
  | nil => rfl
  | cons i l ih => by_cases h : i.channel.name = c.name <;> simp [h, ih]

/-- The messages a witness sends on a channel: the filter of the verifier's sends, then of the
sends of every row of every table. -/
theorem messagesOn_eq_sends {prog : LeanIsaProgram} {κ : ℕ}
    (w : EnsembleWitness (leanIsaEnsemble prog κ)) (c : RawChannel K) :
    messagesOn w c =
      (((verifierSends prog w.publicInput ++
        w.tables.flatMap fun t ↦ t.table.flatMap fun row ↦
          rowSends t.component (t.environment row)).filter (·.1 = c.name)).map (·.2)) := by
  unfold messagesOn
  rw [msgs_eq_sends]
  congr 2
  unfold EnsembleWitness.interactions
  rw [List.map_append, List.map_flatMap]
  congr 1
  · exact verifier_sends prog _ _
  · refine List.flatMap_congr fun t _ ↦ ?_
    unfold Air.Flat.Table.interactions
    rw [List.map_flatMap]
    refine List.flatMap_congr fun row _ ↦ ?_
    rw [Component.interactionsValues_eq]
    rfl

/-- The messages of the channel named `n` among a list of sends. -/
def chanOf (n : String) (l : List (String × Array K)) : List (Array K) :=
  (l.filter (·.1 = n)).map (·.2)

/-- The messages of a concatenation. -/
theorem chanOf_append (n : String) (l₁ l₂ : List (String × Array K)) :
    chanOf n (l₁ ++ l₂) = chanOf n l₁ ++ chanOf n l₂ := by
  simp only [chanOf, List.filter_append, List.map_append]

/-- The messages of a `flatMap`. -/
theorem chanOf_flatMap {α : Type} (n : String) (l : List α) (F : α → List (String × Array K)) :
    chanOf n (l.flatMap F) = l.flatMap fun a ↦ chanOf n (F a) := by
  simp only [chanOf, List.filter_flatMap, List.map_flatMap]

/-- A channel no send of the list names carries nothing. -/
theorem chanOf_eq_nil {n : String} {l : List (String × Array K)} (h : ∀ x ∈ l, x.1 ≠ n) :
    chanOf n l = [] := by
  unfold chanOf
  rw [List.filter_eq_nil_iff.mpr (fun x hx ↦ by simpa using h x hx)]
  rfl

/-! ## The verifier's messages, channel by channel -/

/-- The verifier pushes the state `(1, 1)` and no other. -/
theorem chanOf_verifier_statePush {prog : LeanIsaProgram} {io : PublicIO K} :
    chanOf StatePush.name (verifierSends prog io) = [#[1, 1]] := by
  simp [chanOf, verifierSends, inputReads, List.finRange_succ, StatePull, StatePush, MemPull,
    MemPush]

/-- The verifier pulls the final registers and no other state. -/
theorem chanOf_verifier_statePull {prog : LeanIsaProgram} {io : PublicIO K} :
    chanOf StatePull.name (verifierSends prog io) = [#[prog.pcFinal, 1]] := by
  simp [chanOf, verifierSends, inputReads, List.finRange_succ, StatePull, StatePush, MemPull,
    MemPush]

/-- The verifier pulls the public input's reads. -/
theorem chanOf_verifier_memPull {prog : LeanIsaProgram} {io : PublicIO K} :
    chanOf MemPull.name (verifierSends prog io) =
      (inputReads io).map fun r ↦ memMsgOf r.1 r.2.1 r.2.2 := by
  simp [chanOf, verifierSends, inputReads, List.finRange_succ, StatePull, StatePush, MemPull,
    MemPush]

/-- The verifier pushes the public input's reads back, their counts bumped by `g`. -/
theorem chanOf_verifier_memPush {prog : LeanIsaProgram} {io : PublicIO K} :
    chanOf MemPush.name (verifierSends prog io) =
      (inputReads io).map fun r ↦ memMsgOf r.1 (g * r.2.1) r.2.2 := by
  simp [chanOf, verifierSends, inputReads, List.finRange_succ, StatePull, StatePush, MemPull,
    MemPush]

/-- The verifier sends nothing on the bytecode pair. -/
theorem chanOf_verifier_eq_nil {prog : LeanIsaProgram} {io : PublicIO K} {n : String} (h1 : n ≠ StatePull.name)
    (h2 : n ≠ StatePush.name) (h3 : n ≠ MemPull.name) (h4 : n ≠ MemPush.name) :
    chanOf n (verifierSends prog io) = [] := by
  simp only [chanOf, verifierSends, inputReads]
  simp [List.finRange_succ, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]

end LeanVM.Arithmetization

end

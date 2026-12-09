/-
  LeanVM.Arithmetization.Soundness.Theorem

  Constraint soundness: a witness satisfying the constraint statement represents a valid execution.
-/

module

public import LeanVM.Arithmetization.Soundness.Bus
import LeanVM.Arithmetization.Soundness.MemChannel
import LeanVM.Arithmetization.Soundness.BytecodeChannel
import LeanVM.Arithmetization.Soundness.KeccakRow
public import LeanVM.Protocol.Extraction.Hinted
public import LeanVM.Arithmetization.Runs
import LeanVM.Parameters.Field
import Mathlib.Data.Nat.Init

@[expose] public section

/-!
# Constraint soundness

Specification Proposition 6.1 and the soundness direction of the constraint statement
(`SatisfiedBy`), `constraintSoundness`.

**The walk decomposition** (`exists_run_of_perm`). Edges that are steps of the machine, balanced
against a start and the final registers on the state pair, contain a run from the start to the
final registers, the walk from the start cut at its first visit of them; each of its steps is an
edge. The edges never used are closed walks, about which nothing is claimed.

**The rows are steps** (`opRecs_step`). For a row of the six tables, its constraints are
`SatisfiedBy.constraints`, its assumptions the `KECCAK` validity's (`assumptions_of_keccakValid`),
and the guarantees of its pulls the two lookup theorems (`mem_channel_sound`,
`bytecode_guarantee`): Clean's instantiated soundness
theorem (`Soundness.Rows`) makes the row execute an instruction its bytecode read encodes, the
program's at the row's counter (`opRecs_bc_sound`).

**The `KECCAK` table** (`keccakRowsHold`). A `KECCAK` row is bound to the image under the flags its
flag word is (`keccak_row_bound`); the program holds that `KECCAK` at its counter; and the table's
validity (`KeccakTableValid`) gives its words, its index `g^p` and its previous words, the output
words of the row before it. Row by row, its input is the state `keccakRow?` forms from its cells,
the previous row's output and the hinted value its lanes carry (`keccakRow?_of_row`), so the table
holds (`KeccakRowsHold`). The run's `KECCAK` steps are rows
of the table, distinct as the run's states are; the table's other rows are closed walks'.

## Wrong readings excluded

* The trace's `KECCAK` table is the witness's, its every row, not only the run's steps: a continued
  step's previous state is the row before it in the table, whatever that row is.
* The run is extracted, not assumed: no hypothesis names a run, a step count or a reachable state.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open Air.Flat (Component EnsembleWitness)

/-- **Specification Proposition 6.1, the walk decomposition**: edges that are steps, balanced against a start `s` and the final registers, contain a
run from `s` to the final registers, the walk from `s` cut at its first visit of them; each step
of the run is an edge. -/
theorem exists_run_of_perm {α : Type*} {prog : LeanIsaProgram} {κ : ℕ} {L :
    MemoryImage κ}
    (src dst : α → Registers K) (E : List α)
    (hE : ∀ e ∈ E, step prog L (src e) = some (dst e))
    (s : Registers K) (hbal : (s :: E.map dst).Perm (Registers.final prog :: E.map src)) :
    ∃ n, run prog L n s = some (Registers.final prog) ∧
      ∀ k < n, ∃ e ∈ E, run prog L k s = some (src e) ∧
        run prog L (k + 1) s = some (dst e) := by
  induction hlen : E.length using Nat.strong_induction_on generalizing E s with
  | _ len ih =>
    by_cases hs : s = Registers.final prog
    · exact ⟨0, by rw [hs]; rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    have hmem : s ∈ E.map src := by
      have := hbal.subset List.mem_cons_self
      rcases List.mem_cons.mp this with h | h
      · exact absurd h hs
      · exact h
    obtain ⟨e, he, hse⟩ := List.mem_map.mp hmem
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
    have hbal' : (dst e :: (l₁ ++ l₂).map dst).Perm (Registers.final prog :: (l₁ ++ l₂).map src) := by
      have h1 : (s :: (l₁ ++ e :: l₂).map dst).Perm (s :: dst e :: (l₁ ++ l₂).map dst) := by
        refine List.Perm.cons _ ?_
        rw [List.map_append, List.map_cons, List.map_append]
        exact List.perm_middle
      have h2 : (Registers.final prog :: (l₁ ++ e :: l₂).map src).Perm
          (s :: Registers.final prog :: (l₁ ++ l₂).map src) := by
        rw [List.map_append, List.map_cons, hse, List.map_append]
        exact (List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _)
      exact (h1.symm.trans (hbal.trans h2)).cons_inv
    have hE' : ∀ e' ∈ l₁ ++ l₂, step prog L (src e') = some (dst e') :=
      fun e' he' ↦ hE e' (by
        rcases List.mem_append.mp he' with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    obtain ⟨n, hn, hsteps⟩ := ih (l₁ ++ l₂).length (by simp at hlen ⊢; omega) (l₁ ++ l₂) hE'
      (dst e) hbal' rfl
    have hstep := hE e he
    rw [hse] at hstep
    have hrun : ∀ k, run prog L (k + 1) s = run prog L k (dst e) := fun k ↦ by
      rw [run_succ_of_ne_final hs, hstep]; rfl
    refine ⟨n + 1, by rw [hrun]; exact hn, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · exact ⟨e, he, by rw [hse]; rfl, by rw [hrun]; rfl⟩
    · obtain ⟨e', he', h1, h2⟩ := hsteps k (by omega)
      refine ⟨e', ?_, by rw [hrun]; exact h1, by rw [hrun]; exact h2⟩
      rcases List.mem_append.mp he' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

variable {prog : LeanIsaProgram} {κ : ℕ} {input : PublicInput}
  {w : EnsembleWitness (leanIsaEnsemble prog κ)}

/-! ## The rows are steps -/

/-- The interactions of a row of a witness's table are interactions of the witness. -/
theorem eval_mem_interactions {t : Air.Flat.Table K} (ht : t ∈ w.tables) {row : Array K}
    (hrow : row ∈ t.table) {a : AbstractInteraction K}
    (ha : a ∈ t.component.operations.interactions) :
    a.eval (t.environment row) ∈ w.interactions := by
  unfold EnsembleWitness.interactions
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
  unfold Air.Flat.Table.interactions
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map_of_mem ha⟩

/-- The pulls of a row of the six tables have their guarantees: the memory reads are the image's
words and the bytecode entry decodes. -/
theorem opRecs_guarantees (h : SatisfiedByB prog input w) (hA : w.Assumptions)
    {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) {p : Air.Flat.Table K × Array K} (hp : p ∈ opPairs w) :
    p.1.component.operations.FullGuarantees (p.1.environment p.2) := by
  obtain ⟨ht, hrow⟩ := mem_opPairs hp
  have ht' := List.mem_of_mem_take ht
  have hdata := environment_data ht' p.2
  intro a ha
  have hmem := eval_mem_interactions ht' hrow ha
  rcases (hf p hp).2.2.2.2.1 a ha with hc | hc | hc
  · obtain ⟨ch, mult, msg, ag⟩ := a
    dsimp only at hc
    subst hc
    intro _ hmult
    rw [hdata]
    exact mem_channel_sound h hA _ hmem rfl hmult _
      (by rw [ProvableType.toElements_fromElements]; rfl)
  · obtain ⟨ch, mult, msg, ag⟩ := a
    dsimp only at hc
    subst hc
    intro _ _
    rw [hdata]
    exact bytecode_guarantee h _ hmem rfl _
      (by rw [ProvableType.toElements_fromElements]; rfl)
  · exact fun _ ↦ hc _ _ _

/-- **Every row of the six tables is a step of the program** over the image the data names, from
its pulled state to its pushed state; its counter is a slot `g^k` of the program, and unless the
program holds a `JUMP` there the successor is the fall-through. -/
theorem opRecs_step (h : SatisfiedByB prog input w) (hA : w.Assumptions)
    {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) {p : Air.Flat.Table K × Array K} (hp : p ∈ opPairs w) :
    step prog (imageOf w.data).2 (f p).src = some (f p).next ∧
      ∃ k : Fin (2 ^ prog.logSize), (f p).pc = addressOfIndex k ∧
        ((prog.instructions k).opcode ≠ .jump → (f p).next = ⟨g * (f p).pc, (f p).fp⟩) := by
  obtain ⟨ht, hrow⟩ := mem_opPairs hp
  have ht' := List.mem_of_mem_take ht
  have ha := p.1.circuitAssumptions_of_assumptions (hA p.1 ht') p.2 hrow
  have hc := h.constraints p.1 ht' p.2 hrow
  obtain ⟨ins, he, hexec, hnj⟩ := (hf p hp).2.2.2.2.2.1 ha hc (opRecs_guarantees h hA hf hp)
  obtain ⟨k, hpc, hek⟩ := opRecs_bc_sound h hf hp
  have hins : prog.instructions k = ins := entry_injective (hek.symm.trans he)
  refine ⟨?_, k, hpc, fun hj ↦ hnj (hins ▸ hj)⟩
  have hfetch : prog.fetch (f p).src.pc = some ins := by
    rw [show (f p).src.pc = (f p).pc from rfl, hpc, LeanIsaProgram.fetch_gpow, hins]
  rw [step_of_fetch_eq_some hfetch]
  exact hexec

/-! ## The state pair -/

/-- A state message as an array. -/
def regsArr (r : Registers K) : Array K := #[r.pc, r.fp]

/-- The state of a state message, `0` for a missing coordinate. -/
def arrRegs (a : Array K) : Registers K := ⟨a.getD 0 0, a.getD 1 0⟩

/-- Reading a state message back gives the state. -/
theorem arrRegs_regsArr (r : Registers K) : arrRegs (regsArr r) = r := rfl

/-- A row's state pull. -/
theorem RowRec.chanOf_statePull (x : RowRec) : chanOf StatePull.name x.sends = [regsArr x.src] :=
  (RowRec.chanOf_sends_of_ne _ (by simp [StatePull, MemPull]) (by simp [StatePull, MemPush])).trans
    (sendsOf_statePull _ _ _ _ _ _)

/-- A row's state push. -/
theorem RowRec.chanOf_statePush (x : RowRec) : chanOf StatePush.name x.sends = [regsArr x.next] :=
  (RowRec.chanOf_sends_of_ne _ (by simp [StatePush, MemPull]) (by simp [StatePush, MemPush])).trans
    (sendsOf_statePush _ _ _ _ _ _)

/-- **The states a satisfying witness pushes**: the verifier's `(1, 1)` and the rows'
successors. -/
theorem statePush_eq (h : SatisfiedByB prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) :
    messagesOn w StatePush.toRaw =
      regsArr Registers.initial :: (opPairs w).map fun p ↦ regsArr (f p).next := by
  obtain ⟨mfin, bfin, hall⟩ := allSends_eq h hf
  rw [messagesOn_eq_chanOf, hall]
  simp only [Channel.toRaw_name]
  rw [chanOf_verifier_statePush,
    chanOf_memSeed_eq_nil _ _ (by simp [StatePush, MemPull]) (by simp [StatePush, MemPush]),
    chanOf_bcSeed_eq_nil _ (by simp [StatePush, BytecodePull]) (by simp [StatePush, BytecodePush])]
  simp only [RowRec.chanOf_statePush, List.append_nil, flatMap_singleton_eq_map']
  rfl

/-- **The states a satisfying witness pulls**: the verifier's final registers and the rows'
states. -/
theorem statePull_eq (h : SatisfiedByB prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) :
    messagesOn w StatePull.toRaw =
      regsArr (Registers.final prog) :: (opPairs w).map fun p ↦ regsArr (f p).src := by
  obtain ⟨mfin, bfin, hall⟩ := allSends_eq h hf
  rw [messagesOn_eq_chanOf, hall]
  simp only [Channel.toRaw_name]
  rw [chanOf_verifier_statePull,
    chanOf_memSeed_eq_nil _ _ (by simp [StatePull, MemPull]) (by simp [StatePull, MemPush]),
    chanOf_bcSeed_eq_nil _ (by simp [StatePull, BytecodePull]) (by simp [StatePull, BytecodePush])]
  simp only [RowRec.chanOf_statePull, List.append_nil, flatMap_singleton_eq_map']
  rfl

/-! ## The run -/

/-- **The walk of a satisfying witness**: records for its rows and a run from the initial to the
final registers over the image the data names, each of whose steps is a row. -/
theorem exists_walk (h : SatisfiedByB prog input w) (hA : w.Assumptions) :
    ∃ f, OpRecs w f ∧ ∃ n, run prog (imageOf w.data).2 n Registers.initial =
        some (Registers.final prog) ∧
      ∀ k < n, ∃ p ∈ opPairs w, run prog (imageOf w.data).2 k Registers.initial = some (f p).src ∧
        run prog (imageOf w.data).2 (k + 1) Registers.initial = some (f p).next := by
  obtain ⟨f, hf⟩ := exists_opRecs w
  refine ⟨f, hf, ?_⟩
  have hb := h.state_balanced
  unfold BalancedPair at hb
  rw [statePush_eq h hf, statePull_eq h hf] at hb
  have hperm := hb.map arrRegs
  simp only [List.map_cons, List.map_map, Function.comp_def, arrRegs_regsArr] at hperm
  exact exists_run_of_perm (fun p ↦ (f p).src) (fun p ↦ (f p).next) (opPairs w)
    (fun p hp ↦ (opRecs_step h hA hf hp).1) Registers.initial hperm

/-- **Specification Proposition 6.1**: a balanced state channel over rows that are steps contains a
run from `(1, 1)` to `(g^(N_prog - 1), 1)`, cut at its first visit of the final state; the remaining
rows are closed walks. -/
theorem exists_run_of_balanced (h : SatisfiedBy prog input w) :
    ∃ n, run prog (imageOf w.data).2 n Registers.initial = some (Registers.final prog) := by
  obtain ⟨-, -, n, hn, -⟩ := exists_walk h.toB (assumptions_of_keccakValid h.keccak_valid)
  exact ⟨n, hn⟩

/-! ## The `KECCAK` table -/

/-- The `KECCAK` table is the fifth of the six. -/
theorem keccak_mem_take : tableAt w 5 ∈ w.tables.take 6 := by
  have hlen : w.tables.length = 8 := w.same_length.symm
  rw [List.mem_iff_getElem]
  exact ⟨5, by rw [List.length_take, hlen]; decide, by simp [tableAt]⟩

/-- A row of the `KECCAK` table is a row of `opPairs`. -/
theorem keccak_mem_opPairs {row : Array K} (hrow : row ∈ keccakRows w) :
    (tableAt w 5, row) ∈ opPairs w :=
  List.mem_flatMap.mpr ⟨_, keccak_mem_take, List.mem_map_of_mem hrow⟩

/-- The typed reading of a `KECCAK` row is its component's row input. -/
theorem keccakRowAt_eq_rowInput (row : Array K) :
    (opcodeComponent keccakTable).rowInput ((tableAt w 5).environment row) = keccakRowAt w row := by
  have hd : (tableAt w 5).data = w.data := w.same_data _ (List.mem_of_mem_take keccak_mem_take)
  simp only [Air.Flat.Table.environment, hd]
  rfl

/-- **What a row of the `KECCAK` table binds**: its flag word is a combination `f`'s and it is
bound to the image under it, and the program holds the `KECCAK` of its operands, immediate and
flags at its counter `g^k`. -/
theorem keccak_row_facts (h : SatisfiedByB prog input w) (hA : w.Assumptions) {row : Array K}
    (hrow : row ∈ keccakRows w) :
    ∃ (f : KeccakFlags) (k : Fin (2 ^ prog.logSize)),
      KeccakBindings (imageOf w.data).2 (keccakRowAt w row) f ∧
      (keccakRowAt w row).fword = keccakFlagWord f ∧
      (keccakRowAt w row).pc = addressOfIndex k ∧
      prog.instructions k = .keccak (keccakRowAt w row).om (keccakRowAt w row).orun
        (keccakRowAt w row).ob8 (keccakRowAt w row).otok (keccakRowAt w row).oout
        (keccakRowAt w row).imm f := by
  obtain ⟨F, hF⟩ := exists_opRecs w
  have hp := keccak_mem_opPairs hrow
  have hc5 : (tableAt w 5).component = opcodeComponent keccakTable := tableAt_component w 5
  have hc := h.constraints _ (List.mem_of_mem_take keccak_mem_take) row hrow
  have ha := (tableAt w 5).circuitAssumptions_of_assumptions
    (hA _ (List.mem_of_mem_take keccak_mem_take)) row hrow
  have hg := opRecs_guarantees h hA hF hp
  simp only at hg
  rw [hc5] at hc hg ha
  have hb := keccak_row_bound _ ha hc hg
  rw [keccakRowAt_eq_rowInput, environment_data (List.mem_of_mem_take keccak_mem_take) row] at hb
  obtain ⟨f, hfl, hbind⟩ := hb
  obtain ⟨k, hpc, he⟩ := opRecs_bc_sound h hF hp
  -- The record's bytecode pull is the row's.
  have hbc := ((hF _ hp).1 BytecodePull.name).symm
  simp only [hc5] at hbc
  rw [keccak_sends_eq, keccakRowAt_eq_rowInput, RowRec.chanOf_bcPull, RowRec.chanOf_bcPull,
    List.singleton_inj] at hbc
  have hbc' := bcMsgOfTriple_injective (a₁ := ((F _).pc, (F _).rbc, (F _).e))
    (a₂ := ((keccakRecOf (keccakRowAt w row)).pc, (keccakRecOf (keccakRowAt w row)).rbc,
      (keccakRecOf (keccakRowAt w row)).e)) hbc
  simp only [Prod.mk.injEq] at hbc'
  obtain ⟨hpc', -, he'⟩ := hbc'
  have hent := keccakRecOf_e (keccakRowAt w row) f hfl
  refine ⟨f, k, hbind, hfl, ?_, entry_injective (he.symm.trans (he'.trans hent))⟩
  exact (show (keccakRowAt w row).pc = (keccakRecOf (keccakRowAt w row)).pc from rfl).trans
    (hpc'.symm.trans hpc)

/-- A table of rows each holding at its position after the state `S p`, leaving `S (p + 1)`,
holds. -/
theorem keccakRowsHold_of {read : K → Option E} {S : ℕ → KeccakState} :
    ∀ (l : List (Registers K × Vector UInt8 18)) (q : ℕ),
      (∀ p (hp : p < l.length),
        keccakRow? prog read (q + p) (S (q + p)) l[p].2 l[p].1 = some (S (q + p + 1))) →
      KeccakRowsHold prog read q (S q) l
  | [], _, _ => trivial
  | (r, v) :: rs, q, h => by
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    show match keccakRow? prog read q (S q) v r with
      | some output => KeccakRowsHold prog read (q + 1) output rs
      | none => False
    rw [h0]
    exact keccakRowsHold_of rs (q + 1) fun p hp ↦ by
      have := h (p + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 p] using this

/-- A bit of a flag word, read as `hintedOffset` reads it, is its `wordBit`. -/
theorem shiftBit_eq_wordBit (x : UInt64) {k : ℕ} (hk : k < 64) :
    ((x >>> k.toUInt64) &&& 1 == 1) = wordBit x.toNat k := by
  have hk64 : (k.toUInt64).toNat = k := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)]
  have hb : (x >>> k.toUInt64 &&& 1).toNat = x.toNat / 2 ^ k % 2 := by
    rw [UInt64.toNat_and, UInt64.toNat_shiftRight, hk64, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow, UInt64.toNat_one, Nat.and_one_is_mod]
  unfold wordBit
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, hb, UInt64.toNat_one]

/-- **The hinted value of a row** read off its flag word and lanes (`hintedValueOf`) is the one
its flags name (`keccakHint`). -/
theorem hintedValueOf_eq (f : KeccakFlags) (L : KeccakState) :
    Extraction.hintedValueOf (keccakFlagWord f).lane (Keccak.lane L) = keccakHint f.toKeccakFlagBits L := by
  have hoff : Extraction.hintedOffset (keccakFlagWord f).lane = hintOffset f.toKeccakFlagBits := by
    simp only [Extraction.hintedOffset, hintOffset, keccakFlagDig, keccakFlagStart, keccakFlagNodeR,
      shiftBit_eq_wordBit _ (show 20 < 64 by decide), shiftBit_eq_wordBit _ (show 8 < 64 by decide),
      shiftBit_eq_wordBit _ (show 11 < 64 by decide), wordBit_keccakFlagWord f (show 20 < 30 by decide),
      wordBit_keccakFlagWord f (show 8 < 30 by decide), wordBit_keccakFlagWord f (show 11 < 30 by decide),
      keccakFlagBit]
  unfold Extraction.hintedValueOf keccakHint stateBytesAt
  rw [hoff]
  rfl

/-- The output words of the zero state are zero. -/
theorem outputWordK_zero (w : ℕ) : outputWordK zeroState w = 0 := by
  have hw : ∀ (ws : List Window) (acc : UInt64), acc = 0 →
      ws.foldl (fun acc w ↦
        let bits := Keccak.lane zeroState w.slot >>> w.fromBit.toUInt64
        let bits := if w.len < 64 then bits &&& (((1 : UInt64) <<< w.len.toUInt64) - 1) else bits
        acc ^^^ (bits <<< w.toBit.toUInt64)) acc = 0 := by
    intro ws
    induction ws with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc h
      refine ih _ ?_
      have : Keccak.lane zeroState x.slot = 0 := by
        rcases Nat.lt_or_ge x.slot 25 with hs | hs <;>
          simp [Keccak.lane, zeroState, Array.getD, hs]
      simp [h, this]
  unfold outputWordK outputWords
  rw [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge w keccakOutputWords with hw' | hw'
  · rw [List.getElem?_map, List.getElem?_range hw']
    exact congrArg K.ofLane (hw _ 0 rfl)
  · rw [List.getElem?_eq_none (by simpa using hw')]
    rfl

/-- The hinted value of a row of the witness's `KECCAK` table: the one its flag word names, read off
its lanes. -/
def rowHint (r : KeccakRow K) : Vector UInt8 18 :=
  Extraction.hintedValueOf r.fword.lane (Keccak.lane r.lanes)

/-- The previous words a row reads are its previous words in the table. -/
theorem prevWords_index {p : ℕ} (hp : p < (keccakRows w).length) (hv : KeccakTableValid w) :
    ∀ j (hj : j < 29), (keccakRowAt w (keccakRows w)[p]).prev[j] = prevWordK
      (if p = 0 then zeroState else keccakF1600 (keccakRowAt w ((keccakRows w).getD (p - 1) #[])).lanes) j := by
  intro j hj
  have e : (keccakRowAt w (keccakRows w)[p]).prev[j] = if h : p = 0 then 0 else
      (keccakRowAt w ((keccakRows w)[p - 1]'(by omega))).outCol (keccakPrevWords.getD j 0) :=
    (hv p hp).2.2 ⟨j, hj⟩
  rw [e]
  rcases Nat.eq_zero_or_pos p with rfl | hpos
  · simp [prevWordK, outputWordK_zero]
  · simp only [show p ≠ 0 by omega, ↓reduceDIte, ↓reduceIte]
    have hg : (keccakRows w).getD (p - 1) #[] = (keccakRows w)[p - 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [hg]
    have hk : keccakPrevWords.getD j 0 < 35 := by
      have : ∀ j < 29, keccakPrevWords.getD j 0 < 35 := by decide
      exact this j hj
    simp only [KeccakRow.outCol, hk, ↓reduceDIte, prevWordK]
    exact ((hv (p - 1) (by omega)).1.1 ⟨_, hk⟩)

/-- **The witness's `KECCAK` table holds**, its first row after the zero state, each row with the
hinted value its lanes carry. -/
theorem keccakRowsHold (h : SatisfiedBy prog input w) :
    KeccakRowsHold prog (imageOf w.data).2.read 0 zeroState
      ((keccakRows w).map fun row ↦
        (⟨(keccakRowAt w row).pc, (keccakRowAt w row).fp⟩, rowHint (keccakRowAt w row))) := by
  have hA := assumptions_of_keccakValid h.keccak_valid
  let S : ℕ → KeccakState := fun p ↦
    if p = 0 then zeroState else keccakF1600 (keccakRowAt w ((keccakRows w).getD (p - 1) #[])).lanes
  have hS0 : S 0 = zeroState := rfl
  rw [← hS0]
  refine keccakRowsHold_of _ 0 fun p hp ↦ ?_
  rw [List.length_map] at hp
  simp only [Nat.zero_add, List.getElem_map]
  have hrow : (keccakRows w)[p] ∈ keccakRows w := List.getElem_mem hp
  obtain ⟨f, k, hb, hfl, hpc, hins⟩ := keccak_row_facts h.toB hA hrow
  obtain ⟨hv, hidx, -⟩ := h.keccak_valid p hp
  have hhint : rowHint (keccakRowAt w (keccakRows w)[p]) =
      keccakHint f.toKeccakFlagBits (keccakRowAt w (keccakRows w)[p]).lanes := by
    rw [rowHint, hfl, hintedValueOf_eq]
  rw [hhint, keccakRow?_of_row hb hfl hpc hins hv (prevWords_index hp h.keccak_valid) hidx]
  simp only [S, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hp, Option.getD_some]

/-! ## The run's `KECCAK` steps -/

/-- The first coordinate of an instruction's bus entry is its opcode's code. -/
theorem busEntry_zero (ins : LeanIsaInstruction) : (busEntry ins)[0] = ins.opcode.busCode := by
  cases ins <;> rfl

/-- A run step at which the program holds a `KECCAK` is a row of the `KECCAK` table, its registers
the row's counter and frame pointer. -/
theorem keccak_step_row (h : SatisfiedByB prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) {p : Air.Flat.Table K × Array K} (hp : p ∈ opPairs w) {ins : LeanIsaInstruction}
    (hfetch : prog.fetch (f p).src.pc = some ins) (hk : ins.opcode = .keccak) :
    p.2 ∈ keccakRows w ∧ (f p).src = ⟨(keccakRowAt w p.2).pc, (keccakRowAt w p.2).fp⟩ := by
  obtain ⟨k, hpc, he⟩ := opRecs_bc_sound h hf hp
  have hins : prog.instructions k = ins := by
    rw [show (f p).src.pc = (f p).pc from rfl, hpc, LeanIsaProgram.fetch_gpow] at hfetch
    exact Option.some.inj hfetch
  have h5 : p.1 = tableAt w 5 := (hf p hp).2.2.2.2.2.2 (by rw [he, hins, busEntry_zero, hk])
  obtain ⟨t, row⟩ := p
  simp only at h5 ⊢
  subst h5
  refine ⟨(mem_opPairs hp).2, ?_⟩
  have hs := ((hf _ hp).1 StatePull.name).symm
  simp only at hs
  have hc5 : (tableAt w 5).component = opcodeComponent keccakTable := tableAt_component w 5
  rw [hc5, keccak_sends_eq, keccakRowAt_eq_rowInput, RowRec.chanOf_statePull,
    RowRec.chanOf_statePull, List.singleton_inj] at hs
  have := congrArg arrRegs hs
  simp only [arrRegs_regsArr] at this
  exact this.trans rfl

/-! ## Constraint soundness -/

/-- **Constraint soundness**. A witness satisfying the constraint statement on `input` represents a
valid execution of the program on `input`: the trace is the image the data names, the run the
state channel's balance contains, each of whose steps is a row of the witness, and the witness's
`KECCAK` table, its rows' counters and frame pointers in order, each with the hinted value its flag
word and lanes name (`hintedValueOf`). -/
theorem constraintSoundness (h : SatisfiedBy prog input w) :
    ∃ t, AssignmentRepresents w t ∧ ValidExecution prog input t ∧
      t.keccakRows = (keccakRows w).map fun row ↦
        (⟨(keccakRowAt w row).pc, (keccakRowAt w row).fp⟩,
          Extraction.hintedValueOf (keccakRowAt w row).fword.lane
            (Keccak.lane (keccakRowAt w row).lanes)) := by
  have hA := assumptions_of_keccakValid h.keccak_valid
  obtain ⟨f, hf, n, hn, hsteps⟩ := exists_walk h.toB hA
  let T : List (Registers K × Vector UInt8 18) :=
    (keccakRows w).map fun row ↦
      (⟨(keccakRowAt w row).pc, (keccakRowAt w row).fp⟩, rowHint (keccakRowAt w row))
  let t : Execution prog := ⟨(imageOf w.data).1, (imageOf w.data).2, n, T⟩
  have hT : T.map (·.1) =
      (keccakRows w).map fun row ↦ ⟨(keccakRowAt w row).pc, (keccakRowAt w row).fp⟩ := by
    simp [T, List.map_map, Function.comp_def]
  have hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog) := hn
  -- The run's `KECCAK` steps are rows of the table, each once.
  obtain ⟨hnd, hmem⟩ := keccakStepsInRun_facts n Registers.initial hn
  have hsub : keccakStepsInRun prog (imageOf w.data).2 n Registers.initial ⊆ T.map (·.1) := by
    intro s hs
    obtain ⟨k, hk, hrk, ins, hfetch, hkec⟩ := hmem s hs
    obtain ⟨p, hp, h1, -⟩ := hsteps k hk
    rw [hrk] at h1
    obtain rfl := Option.some.inj h1
    obtain ⟨hrow, heq⟩ := keccak_step_row h.toB hf hp hfetch hkec
    rw [heq, hT]
    exact List.mem_map_of_mem hrow
  obtain ⟨l, hlL, hlT⟩ := List.subperm_of_subset hnd hsub
  obtain ⟨others, hT'⟩ := hlT.exists_perm_append
  have hperm : (keccakStepsInRun prog (imageOf w.data).2 n Registers.initial ++ others).Perm
      (T.map (·.1)) :=
    (hlL.symm.append_right others).trans hT'.symm
  have hlen : T.length ≤ 2 ^ 30 := by
    rw [List.length_map]
    exact h.caps.heights _ (List.mem_of_mem_take keccak_mem_take)
  refine ⟨t, ⟨rfl, fun _ _ ↦ rfl, ?_, hT⟩,
    ⟨⟨h.caps.minLogMem_le, h.caps.le_maxLogMem, h.word0_eq, h.word1_eq⟩, hn,
      ⟨others, hperm⟩, hlen, keccakRowsHold h⟩, rfl⟩
  intro k hk
  have hlen' : t.regs.length = n + 1 := Execution.regs_length hv
  have e : ∀ j (hj : j < t.regs.length), t.regs[j] = stateAt t j := fun j hj ↦ by
    rw [List.getElem_of_eq (regs_eq_map hv) hj]
    simp
  obtain ⟨p, hp, h1, h2⟩ := hsteps k (by omega)
  have s1 : stateAt t k = (f p).src := by simp only [stateAt, t, h1, Option.getD_some]
  have s2 : stateAt t (k + 1) = (f p).next := by simp only [stateAt, t, h2, Option.getD_some]
  rw [e k (by omega), e (k + 1) hk, s1, s2]
  obtain ⟨ht, hrow⟩ := mem_opPairs hp
  refine ⟨p.1, List.mem_of_mem_take ht, p.2, hrow, ?_, ?_⟩
  · rw [rowMessagesOn_eq_rowSends, Channel.toRaw_name]
    exact ((hf p hp).1 StatePull.name).trans (RowRec.chanOf_statePull _)
  · rw [rowMessagesOn_eq_rowSends, Channel.toRaw_name]
    exact ((hf p hp).1 StatePush.name).trans (RowRec.chanOf_statePush _)

end LeanVM.Arithmetization

end

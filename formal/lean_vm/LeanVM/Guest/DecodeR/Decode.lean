module

public import LeanVM.Guest.DecodeR.Tables
public import LeanVM.Guest.Fast.Decode

/-!
# The fast decoder

`End.decode` (`Guest/EndFinal.lean`, by `Fast.decode_eq_numbered` its restated form) replays the
run checking every step, over a fuel of `2^128`, reads the memory and the bytecode by binary
search, and indexes the entries in a sorted map. `decodeR` computes the same decoding, on a valid
execution, with its tables in the dictionary (`DecodeR/Tables.lean`):

* the lane table of the first `2^max(κ, logSize)` powers of `g` (`Ram.powTableD`): the memory
  read (`rdR`), the fetch (`fetchR`) and the logarithm (`dlR`, a fallback `dl₀` past the table);
* **the replay, unchecked** (`replayR`): exactly the execution's `S` steps from the initial state,
  each step only following a `JUMP` (`stepR`); a valid execution's steps all succeed, so each is
  `step`'s (`stepR_eq`);
* **the entries, filed as the run goes** (`fileR`): each state, under the key of each function
  entered at its pc whose precondition holds (`preTestWith` at the table's logarithm), its frame,
  unless the key has one (the precondition tested only then, `emGet_fileIf`); the frame map reads
  the map (`framesR`).

**`decodeR_eq`**: on a valid execution of the guest, `decodeR` is `End.decode`, for any fallback
logarithm (`DiscreteLogSpec dl₀`) and any dictionary whose two tables are empty.
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Located
open LeanVM.Guest.Fast LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Ram

attribute [local instance] lexOrd

@[expose] public section

/-! ## The algorithm -/

/-- Function `j`'s precondition at the frame `fp` (`preTest`), by the table's logarithm. -/
noncomputable def preR (dl₀ : K → Option ℕ) (d : Dict) {κ : ℕ} (L : MemoryImage κ) (j : ℕ)
    (fp : K) : Bool :=
  preTestWith (dlR d dl₀) (rdR d L) j fp

/-- **State `r` filed**: under the key of each function entered at its pc, unless the key has a
frame, its frame if the function's precondition holds there (`fileState`). -/
noncomputable def fileR (dl₀ : K → Option ℕ) {κ : ℕ} (L : MemoryImage κ) (d : Dict)
    (r : Registers K) : Dict :=
  (pcTable.getD (laneCode r.pc) []).foldl (fun d j ↦
    let k := entryKey (rdR d L) r j
    if (emGet d k).isSome then d else if preR dl₀ d L j r.fp then emSet d k r.fp else d) d

/-- **One step, unchecked**: a taken `JUMP` moves to its words `(d, f)`, any other instruction to
the next; nothing is checked. -/
def stepR (d : Dict) (prog : LeanIsaProgram) {κ : ℕ} (L : MemoryImage κ) (r : Registers K) :
    Registers K :=
  match fetchR d prog r.pc with
  | some (.jump oc od of) =>
    if (rdR d L (r.fp * oc)).getD 0 = 0 then r.next
    else ⟨((rdR d L (r.fp * od)).getD 0).limb 0, ((rdR d L (r.fp * of)).getD 0).limb 0⟩
  | _ => r.next

/-- **The replay**: `n` unchecked steps from `r`, each state filed before its step, the last too. -/
noncomputable def replayR (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) : ℕ → Dict → Registers K → Dict
  | 0, d, r => fileR dl₀ L d r
  | n + 1, d, r =>
    let d := fileR dl₀ L d r
    replayR dl₀ prog L n d (stepR d prog L r)

/-- **The frame map off the entry map** (`frameVFastN`). -/
noncomputable def framesR (d : Dict) {κ : ℕ} (L : MemoryImage κ) : NFrames :=
  fun j args rets ↦ match emGet d (callKey (canonIndex j) args rets) with
    | some fp => fun v ↦ wordWith (rdR d L) fp ((certOf (canonIndex j)).locs.getD v.idx 0)
    | none => fun _ ↦ 0

/-- **The fast decoder**, of a dictionary `d`, a memory `L` and a step count `S`: the lane table,
the replay of `S` steps filing the entries, then `End.decode`'s readers (`decode_eq_numbered`) at
the table's read, frame map and logarithm (the fallback `dl₀` past the table). -/
noncomputable def decodeR (d : Dict) (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) (S : ℕ) : Node.Decoding :=
  let d := powTableD tagLanes d (2 ^ max κ prog.logSize) 0 1
  let d := replayR dl₀ prog L S d Registers.initial
  let rd := rdR d L
  let σ := End.mainValWith rd
  ⟨B1.Main.decSeed σ, B1.Main.decStmt σ rd, decWitN σ rd (framesR d L) (cursorLenWith (dlR d dl₀))⟩

/-! ## The lane table survives -/

theorem powsOK_fileR {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (dl₀ : K → Option ℕ)
    {κ : ℕ} (L : MemoryImage κ) (r : Registers K) :
    PowsOK (DecodeR.fileR dl₀ L d r) tagLanes N := by
  unfold DecodeR.fileR
  generalize pcTable.getD (laneCode r.pc) [] = js
  induction js generalizing d with
  | nil => exact hd
  | cons j js ih =>
    rw [List.foldl_cons]
    exact ih (powsOK_fileIf hd _ _ _)

theorem powsOK_replayR (dl₀ : K → Option ℕ) (prog : LeanIsaProgram) {κ : ℕ}
    (L : MemoryImage κ) {N : ℕ} : ∀ (n : ℕ) {d : Dict} (r : Registers K),
      PowsOK d tagLanes N → PowsOK (DecodeR.replayR dl₀ prog L n d r) tagLanes N
  | 0, _, _, hd => powsOK_fileR hd dl₀ L _
  | n + 1, _, _, hd => powsOK_replayR dl₀ prog L n _ (powsOK_fileR hd dl₀ L _)

/-! ## On a valid execution, the replay files the run's states -/

theorem nFns_lt : nFns < 2 ^ 64 := by
  unfold nFns
  omega

theorem canonIndex_lt (j : ℕ) : canonIndex j < nFns := by
  unfold canonIndex isFunctionIndex nFns
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · omega

theorem findSome?_cons_or {α β : Type} (f : α → Option β) (a : α) (l : List α) :
    (a :: l).findSome? f = (f a).or (l.findSome? f) := by
  rw [List.findSome?_cons]
  cases f a <;> rfl

theorem ite_or_ite {α : Type} (a b : Bool) (x : α) :
    (if a = true then some x else none).or (if b = true then some x else none) =
      if (a || b) = true then some x else none := by
  cases a <;> cases b <;> rfl

/-- **A step that succeeds goes where the unchecked step goes**: a `JUMP` to its words `(d, f)`
when its condition word is nonzero, every other instruction to the next slot. -/
theorem executeWith_next {read : K → Option E} {r r' : Registers K} {ins : LeanIsaInstruction}
    (h : executeWith read r ins = some r') :
    r' = match ins with
      | .jump oc od of => if (read (r.fp * oc)).getD 0 = 0 then r.next
        else ⟨((read (r.fp * od)).getD 0).limb 0, ((read (r.fp * of)).getD 0).limb 0⟩
      | _ => r.next := by
  cases ins <;> rw [executeWith] at h <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    exact h.symm
  · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    exact h.symm
  · obtain ⟨_, _, _, _, h⟩ := h
    exact h.symm
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := h
    exact h.symm
  · obtain ⟨c, hc, d, hd, f, hf, _, _, h⟩ := h
    dsimp only
    rw [hc, hd, hf, ← h]
    rfl
  · obtain ⟨_, _, _, _, _, _, h⟩ := h
    exact h.symm

section Valid

variable {N : ℕ} {dl₀ : K → Option ℕ} {prog : LeanIsaProgram} {κ : ℕ} {L : MemoryImage κ}

/-- On a valid step, the unchecked step is the step. -/
theorem stepR_eq (hN : N ≤ 2 ^ 64 - 1) {d : Dict} (hd : PowsOK d tagLanes N) (hκ : 2 ^ κ ≤ N)
    (hp : 2 ^ prog.logSize ≤ N) {r r' : Registers K} (h : step prog L r = some r') :
    stepR d prog L r = r' := by
  obtain ⟨ins, hf, hx⟩ := Option.bind_eq_some_iff.mp h
  have hn := executeWith_next (read := L.read) hx
  unfold stepR
  rw [fetchR_eq hd hN hp, hf, rdR_eq hd hN hκ]
  cases ins <;> exact hn.symm

/-- **Filing a state is `fileState`**: the entry map gains what the state files (`stateHit`). -/
theorem emGet_fileR (hN : N ≤ 2 ^ 64 - 1) (hdl : DiscreteLogSpec dl₀) {d : Dict}
    (hd : PowsOK d tagLanes N) (hκ : 2 ^ κ ≤ N) (r : Registers K) {k : CallKey} (hk : KeyOk k) :
    emGet (fileR dl₀ L d r) k = (emGet d k).or (stateHit (preTest L.read) L.read r k) := by
  unfold fileR stateHit
  have hjs : ∀ j ∈ pcTable.getD (laneCode r.pc) [], j < 2 ^ 64 :=
    fun j hj ↦ (mem_pcTable.mp hj).1.trans nFns_lt
  generalize pcTable.getD (laneCode r.pc) [] = js at hjs
  induction js generalizing d with
  | nil => simp
  | cons j js ih =>
    have hpre : preR dl₀ d L = preTest L.read := by
      unfold preR
      rw [rdR_eq hd hN hκ, preTestWith_eq (dlR_spec hd hN hdl)]
    rw [List.foldl_cons]
    dsimp only
    rw [hpre, rdR_eq hd hN hκ,
      ih (powsOK_fileIf hd _ _ _) fun j hj ↦ hjs j (List.mem_cons_of_mem _ hj),
      emGet_fileIf d (show KeyOk (entryKey L.read r j) from
        keyOk_callKey (hjs j List.mem_cons_self) _ _) hk, Option.or_assoc, ite_or_ite,
      List.any_cons]

/-- **The replay files the run's states**: from a state the run takes `S` steps to halt from, the
entry map gains what each state of the checked replay (`statesIn`) files, in order. -/
theorem emGet_replayR (hN : N ≤ 2 ^ 64 - 1) (hdl : DiscreteLogSpec dl₀) (hκ : 2 ^ κ ≤ N)
    (hp : 2 ^ prog.logSize ≤ N) {k : CallKey} (hk : KeyOk k) :
    ∀ (S : ℕ) {d : Dict} {r : Registers K} {fuel : ℕ}, PowsOK d tagLanes N →
      run prog L S r = some (Registers.final prog) → S ≤ fuel →
      emGet (replayR dl₀ prog L S d r) k = (emGet d k).or
        ((statesIn (powIndex κ) (powIndex prog.logSize) prog L fuel r).findSome?
          fun s ↦ stateHit (preTest L.read) L.read s k)
  | 0, d, r, fuel, hd, hrun, _ => by
    obtain rfl : r = Registers.final prog := Option.some.inj hrun
    have hs : statesIn (powIndex κ) (powIndex prog.logSize) prog L fuel (Registers.final prog) =
        [Registers.final prog] := by
      cases fuel <;> simp [statesIn]
    rw [hs, replayR, emGet_fileR hN hdl hd hκ _ hk, findSome?_cons_or, List.findSome?_nil,
      Option.or_none]
  | S + 1, d, r, fuel, hd, hrun, hS => by
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hne := ne_final_of_run_succ hrun
    rw [run_succ_of_ne_final hne] at hrun
    obtain ⟨r', hr', hrun'⟩ := Option.bind_eq_some_iff.mp hrun
    have hd' := powsOK_fileR hd dl₀ L r
    rw [replayR, stepR_eq hN hd' hκ hp hr',
      emGet_replayR hN hdl hκ hp hk S (fuel := fuel) hd' hrun' (by omega),
      emGet_fileR hN hdl hd hκ _ hk, statesIn, ite_eq_right hne,
      Protocol.Halting.stepIn_powIndex (lt_64_of_pow_le hκ hN), hr', findSome?_cons_or,
      Option.or_assoc]

end Valid

/-! ## The fast decoder is the decoder -/

/-- The lane table of the first `N ≤ 2^64 − 1` powers, from a dictionary whose two tables are
empty: it holds them, and the entry map stays empty. -/
theorem powTable_ok {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries) {N : ℕ}
    (hN : N ≤ 2 ^ 64 - 1) :
    PowsOK (powTableD tagLanes d N 0 1) tagLanes N ∧
      Fresh (powTableD tagLanes d N 0 1) tagEntries := by
  have h := powsOK_powTableD (t := tagLanes) (by decide) N (powsOK_zero hl) (by omega)
  rw [Nat.zero_add, show addressOfIndex 0 = 1 from pow_zero _] at h
  exact ⟨h, fun k ↦
    (get_powTableD_of_ne (by decide) (by decide) (by decide) k N d 0 1).trans (he k)⟩

/-- **On a valid execution of the guest, the fast decoder is `End.decode`**, for any fallback
logarithm and any dictionary whose two tables are empty. -/
theorem decodeR_eq {d : Dict} (hl : Fresh d tagLanes) (he : Fresh d tagEntries)
    {dl₀ : K → Option ℕ} (hdl : DiscreteLogSpec dl₀) {input : PublicInput}
    {t : Execution guestProgram} (hv : ValidExecution guestProgram input t) :
    decodeR d dl₀ guestProgram t.memory t.stepCount = End.decode t.memory := by
  have hκ30 : t.logMemorySize ≤ 30 := hv.1.2.1
  have hℓ : guestProgram.logSize = 19 := guest_logSize
  generalize hm : max t.logMemorySize guestProgram.logSize = m
  have hm63 : m ≤ 63 := by omega
  have hN : 2 ^ m ≤ 2 ^ 64 - 1 :=
    (Nat.pow_le_pow_right (by omega) hm63).trans (by norm_num)
  have hκN : 2 ^ t.logMemorySize ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have hpN : 2 ^ guestProgram.logSize ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨h0, he0⟩ := powTable_ok hl he hN
  generalize hd : replayR dl₀ guestProgram t.memory t.stepCount
    (powTableD tagLanes d (2 ^ m) 0 1) Registers.initial = d'
  have hdF : PowsOK d' tagLanes (2 ^ m) := hd ▸ powsOK_replayR dl₀ _ _ _ _ h0
  have hrd := rdR_eq hdF hN hκN t.memory
  have hκ64 : t.logMemorySize < 64 := by omega
  have hframes : framesR d' t.memory =
      frameVFastN (preTest (readTable (powTable t.logMemorySize) t.memory))
        (statesTable (powTable t.logMemorySize) (powTable guestProgram.logSize) guestProgram
          t.memory replayFuel ⟨addressOfIndex 0, 1⟩)
        (readTable (powTable t.logMemorySize) t.memory) := by
    funext j args rets
    have hk := keyOk_callKey ((canonIndex_lt j).trans nFns_lt) args rets
    have hre := emGet_replayR hN hdl hκN hpN hk t.stepCount h0 hv.2
      (steps_lt_replayFuel hv.2).le
    rw [hd, emGet_fresh he0, Option.none_or] at hre
    rw [readTable_powTable hκ64, statesTable_eq hκ64, show (⟨addressOfIndex 0, 1⟩ : Registers K) =
      Registers.initial from congrArg (Registers.mk · 1) (pow_zero _)]
    unfold framesR frameVFastN entryTable
    rw [hrd, hre, get?_entryTable_foldl, SortedMap.get?_empty, Option.none_or]
    generalize List.findSome? _ _ = o
    cases o <;> rfl
  rw [Fast.decode_eq_numbered (dlR_spec hdF hN hdl), decodeR, hm, hd]
  simp only [hframes, hrd, readTable_powTable hκ64]

end

end LeanVM.Guest.DecodeR

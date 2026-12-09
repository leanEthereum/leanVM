/-
  LeanVM.Guest.FreeHinted

  On the guest's honest advice every `KECCAK` taking a hinted value finds one, on any run
  (`freeHinted_guest`): the hints at its own pc end with a `keccakFree` hint, and every entry of a
  hinted value's stream gives a value.
-/

module

public import LeanVM.Guest.FreeMachine
public import LeanVM.Guest.HonestFree
public import LeanVM.Guest.Executor
public import LeanVM.Guest.Compiled
public import LeanVM.Guest.Mode.Hints
public import LeanVM.Guest.Data.Functions
import LeanVM.Guest.FreeValue
import LeanVM.Guest.EndExecY
import LeanVM.Guest.Mode.HintsCtx
import LeanVM.Guest.Bytecode
import LeanVM.Guest.FunctionTable
import LeanVM.Prover.ExecuteSound
import all LeanVM.Guest.Data.Functions
import all Statement.Data.AdviceHints

/-!
# The hinted values are there

A `KECCAK` taking a hinted value (`flags.free`) reads the entry the last `keccakFree` hint popped. In the guest
the hints at such a `KECCAK`'s own pc end with a `keccakFree` hint, of `sp_ctr` for an encoding's counter
(`insFreeOk`, one kernel walk of the code beside the advice's hints, `free_walk`), so after its hints the entry at
its stream's cursor is pending, whatever ran before. Every entry of a stream of `freeStreams` gives a value: a
value's cells (`valueCells`) its `18` bytes, a counter's cells its `4`, a missing entry zeros (`streamEntry_dec`,
from `honestPushes_freeDec`). So each such `KECCAK` of any run finds a value (`freeHinted_guest`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest LeanVM.Guest.Hints
open LeanVM.Prover.Exec (Ctx Hint hintedValue kHint hintedValue_isSome OpOf)

@[expose] public section

/-! ## Hinted values -/

/-- A value given at `n` bytes is given at more. -/
theorem hintedValue_isSome_mono {a b : E} {n m : ℕ} (h : (hintedValue a b n).isSome = true) (hnm : n ≤ m) :
    (hintedValue a b m).isSome = true := by
  rw [hintedValue_isSome] at h ⊢
  intro x hx
  refine h x ?_
  rw [show m = n + (m - n) by omega, ← List.drop_drop] at hx
  exact List.mem_of_mem_drop hx

/-- Zero words give a value at any length. -/
theorem hintedValue_zero (n : ℕ) : (hintedValue 0 0 n).isSome = true := by
  rw [hintedValue_isSome]
  have h : ∀ x ∈ E.toBytes 0 ++ E.toBytes 0, x = 0 := by decide
  exact fun x hx ↦ h x (List.mem_of_mem_drop hx)

/-- The bytes a hinted value of stream `S` takes: `4` for an encoding's counter (`sp_ctr`), else `18`. -/
def freeLen (S : String) : ℕ := if S = "sp_ctr" then 4 else 18

theorem freeLen_le (S : String) : freeLen S ≤ 18 := by unfold freeLen; split <;> omega

/-! ## The honest pushes on the hinted values' streams -/

/-- Every push of `l` on a stream of `freeStreams` gives a value of its stream's bytes (`freeLen`). -/
def FreeDec (l : List (String × Entry)) : Prop :=
  ∀ q ∈ l, freeStreams.contains q.1 = true →
    (hintedValue (q.2.getD 0 0) (q.2.getD 1 0) (freeLen q.1)).isSome = true

variable {l l' : List (String × Entry)}

theorem NoFree.freeDec (h : NoFree l) : FreeDec l := fun q hq h' => by rw [h q hq] at h'; cases h'

theorem FreeDec.append (h : FreeDec l) (h' : FreeDec l') : FreeDec (l ++ l') := fun q hq => by
  rcases List.mem_append.mp hq with hq | hq
  · exact h q hq
  · exact h' q hq

theorem FreeDec.flatMap {α : Type} {f : α → List (String × Entry)} {xs : List α} (h : ∀ x ∈ xs, FreeDec (f x)) :
    FreeDec (xs.flatMap f) := fun q hq => by
  obtain ⟨x, hx, hq⟩ := List.mem_flatMap.mp hq
  exact h x hx q hq

theorem FreeDec.cons {n : String} {e : Entry} (h : freeStreams.contains n = false) (hl : FreeDec l) :
    FreeDec ((n, e) :: l) := fun q hq hf => by
  rcases List.mem_cons.mp hq with rfl | hq
  · exact (not_free h hf).elim
  · exact hl q hq hf

/-- A value's cells on a stream other than `sp_ctr` give a value. -/
theorem freeDec_value (S : String) (hS : S ≠ "sp_ctr") (v : HashSig.Digest) :
    (hintedValue ((valueCells v).getD 0 0) ((valueCells v).getD 1 0) (freeLen S)).isSome = true := by
  rw [show freeLen S = 18 by simp [freeLen, hS]]
  have h := ProverGuest.hintedValue_valueCells v
  simp only [valueCells] at h ⊢
  rw [h]
  rfl

/-- A counter's cells give a value of `4` bytes. -/
theorem freeDec_ctr (c : BitVec (8 * 4)) :
    (hintedValue ((cellsOfBytes (HashSig.bigEndianBytes 4 c ++ List.replicate 28 0)).getD 0 0)
      ((cellsOfBytes (HashSig.bigEndianBytes 4 c ++ List.replicate 28 0)).getD 1 0) (freeLen "sp_ctr")).isSome =
      true := by
  have hlen : (HashSig.bigEndianBytes 4 c ++ List.replicate 28 0).length = 32 := by
    simp [HashSig.bigEndianBytes]
  have hc : cellsOfBytes (HashSig.bigEndianBytes 4 c ++ List.replicate 28 0) =
      [Prover.cellOfBytes (HashSig.bigEndianBytes 4 c ++ List.replicate 28 0),
        Prover.cellOfBytes ((HashSig.bigEndianBytes 4 c ++ List.replicate 28 0).drop 16)] := by
    simp only [cellsOfBytes, Prover.cellsOfBytes, hlen]
    rfl
  have hz : ∀ x ∈ (HashSig.bigEndianBytes 4 c ++ List.replicate 28 0).drop 4, x = 0 := by
    intro x hx
    rw [List.drop_append_of_le_length (by simp [HashSig.bigEndianBytes])] at hx
    simpa [HashSig.bigEndianBytes] using hx
  rw [hc, List.getD_cons_zero, List.getD_cons_succ, List.getD_cons_zero, show freeLen "sp_ctr" = 4 by simp [freeLen],
    ProverGuest.hintedValue_cells hlen hz]
  rfl

theorem xmssHints_freeDec (pk : LeanXmss.PublicKeyFields) (m : HashSig.Message) (σ : LeanXmss.SignatureFields) :
    FreeDec (xmssHints pk m σ) := by
  unfold Prover.xmssHints
  dsimp only
  refine FreeDec.append (FreeDec.append (fun q hq hf => ?_) (fun q hq _ => ?_)) (fun q hq _ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_free (by decide) hf).elim
    · exact (not_free (by decide) hf).elim
    · exact (not_free (by decide) hf).elim
    · exact (not_free (by decide) hf).elim
    · exact freeDec_value "lx_rand" (by decide) _
    · exact (not_free (by decide) hf).elim
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact freeDec_value "wots_chain" (by decide) _
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact freeDec_value "lx_sib" (by decide) _

theorem sphincsLayer_freeDec (pS : HashSig.PublicParameter) (idx : Sphincs.Index) (σ : Sphincs.SignatureFields)
    (layer : Sphincs.Layer) (d : HashSig.Digest) : FreeDec (sphincsLayer pS idx σ layer d).1 := by
  unfold Prover.sphincsLayer
  dsimp only
  refine FreeDec.append (FreeDec.append (fun q hq hf => ?_) (fun q hq _ => ?_)) (fun q hq _ => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact freeDec_ctr _
    · exact (not_free (by decide) hf).elim
    · exact (not_free (by decide) hf).elim
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact freeDec_value "wots_chain" (by decide) _
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact freeDec_value "sp_sib" (by decide) _

/-- A walk of layers keeps its pushes' free entries giving values, each layer's doing. -/
theorem foldl_freeDec {β γ : Type} (g : β → γ → List (String × Entry) × γ) (hg : ∀ b c, FreeDec (g b c).1) :
    ∀ (bs : List β) (acc : List (String × Entry) × γ), FreeDec acc.1 →
      FreeDec (bs.foldl (fun acc b => ((acc.1 ++ (g b acc.2).1), (g b acc.2).2)) acc).1
  | [], _, h => h
  | b :: bs, acc, h => foldl_freeDec g hg bs _ (h.append (hg b acc.2))

theorem sphincsHints_freeDec (pk : Sphincs.PublicKeyFields) (m : HashSig.Message) (σ : Sphincs.SignatureFields) :
    FreeDec (sphincsHints pk m σ) := by
  unfold Prover.sphincsHints
  dsimp only
  refine FreeDec.append (FreeDec.append (FreeDec.append (NoFree.freeDec fun q hq => ?_) ?_)
    (NoFree.freeDec fun q hq => ?_)) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact nf (by decide)
  · refine FreeDec.flatMap fun c _ q hq _ => ?_
    simp only [List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨_, -, rfl⟩
    · exact freeDec_value "sp_fors" (by decide) _
    · exact freeDec_value "sp_fors" (by decide) _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq; exact nf (by decide)
  · exact foldl_freeDec _ (fun b c => sphincsLayer_freeDec _ _ _ b c) _ _ (fun _ h => by cases h)

/-- **Every honest push on a stream of `freeStreams` gives a value** of its stream's bytes. -/
theorem honestPushes_freeDec (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    FreeDec (honestPushes bytecode iv s w) := by
  unfold honestPushes
  refine FreeDec.append (FreeDec.append (FreeDec.append (FreeDec.append (FreeDec.append (FreeDec.append
    (FreeDec.append (FreeDec.append (FreeDec.append (NoFree.freeDec ?_) (listPushes_noFree (by decide) _).freeDec)
    (listPushes_noFree (by decide) _).freeDec) (NoFree.freeDec ?_)) ?_) ?_) ?_) ?_) ?_) (NoFree.freeDec ?_)
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact nf (by decide)
  · intro q hq
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hq
    exact nf (by decide)
  · exact FreeDec.flatMap fun ⟨_, _⟩ _ => FreeDec.cons (by decide) (xmssHints_freeDec _ _ _)
  · exact FreeDec.flatMap fun ⟨_, _⟩ _ => FreeDec.cons (by decide) (sphincsHints_freeDec _ _ _)
  · refine NoFree.freeDec (NoFree.flatMap fun ⟨⟨_, _⟩, _⟩ _ => ?_)
    refine NoFree.append (NoFree.append (NoFree.append (NoFree.cons (by decide) (childSlotPushes_noFree _))
      (childSlotPushes_noFree _)) (fun q hq => ?_)) (childHints_noFree _ _ _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact nf (by decide)
  · split
    · exact NoFree.freeDec fun q hq => by rw [List.mem_singleton.mp hq]; exact nf (by decide)
    · exact (batchPushes_noFree _).freeDec
  · cases w.daMatrix with
    | none => exact fun _ h => by cases h
    | some c => exact (daHints_noFree _ _).freeDec
  · intro q hq
    rw [List.mem_singleton.mp hq]; exact nf (by decide)

/-! ## The executor's streams -/

/-- A stream no honest push is on is missing from the executor's streams. -/
theorem streams_none {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {C : Ctx}
    (hC : Ctx.of guestProgram (honestAdvice iv s w) = .ok C) {S : String}
    (hS : ¬ ∃ p ∈ honestPushes bytecodeShape iv s w, p.1 = S) : C.streams[S]? = none := by
  simp only [Ctx.of, Prover.Exec.bind_ok, Prover.Exec.pure_ok] at hC
  obtain ⟨ops, -, rfl⟩ := hC
  refine Std.HashMap.getElem?_ofList_of_contains_eq_false ?_
  rw [Bool.eq_false_iff]
  intro hm
  rw [List.contains_iff_mem] at hm
  simp only [honestAdvice, honestStreams, group, List.map_map, List.mem_map, Function.comp_def] at hm
  obtain ⟨n, hn, hnS⟩ := hm
  obtain ⟨-, hmem⟩ := names_spec (honestPushes bytecodeShape iv s w) [] List.nodup_nil
  rcases (hmem n).mp hn with h | h
  · cases h
  · exact hS (by simpa [hnS] using h)

/-- **Every entry of a hinted value's stream gives a value** of its stream's bytes, on the honest advice; past the
stream's end the zeros do. -/
theorem streamEntry_dec {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {C : Ctx}
    (hC : Ctx.of guestProgram (honestAdvice iv s w) = .ok C) {S : String} (hS : freeStreams.contains S = true)
    (i : ℕ) :
    (hintedValue ((streamEntry C S i).getD 0 0) ((streamEntry C S i).getD 1 0) (freeLen S)).isSome = true := by
  have hnil : ((([] : List E)).getD 0 0) = 0 ∧ (([] : List E).getD 1 0) = 0 := ⟨rfl, rfl⟩
  by_cases hP : ∃ p ∈ honestPushes bytecodeShape iv s w, p.1 = S
  · unfold streamEntry
    rw [streams_guest hC hP, Option.getD_some, List.getElem?_toArray]
    cases he : (((honestPushes bytecodeShape iv s w).filter (·.1 == S)).map (·.2))[i]? with
    | none =>
      rw [Option.getD_none, hnil.1, hnil.2]
      exact hintedValue_zero _
    | some e =>
      rw [Option.getD_some]
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? he)
      obtain ⟨hmem, hqS⟩ := List.mem_filter.mp hq
      have hqS' : q.1 = S := by simpa using hqS
      have := honestPushes_freeDec _ _ _ _ q hmem (hqS' ▸ hS)
      rwa [hqS'] at this
  · have hnone : C.streams[S]? = none := streams_none hC hP
    unfold streamEntry
    rw [hnone]
    exact hintedValue_zero _

/-! ## The static check -/

/-- **The hints a `KECCAK` taking a hinted value needs at its own pc**: the last a `keccakFree` hint, of `sp_ctr`
under `enc`. -/
def freeHintsOk (f : KeccakFlags) (hs : List Hint) : Bool :=
  match hs.getLast? with
  | some (.keccakFree S) => !f.enc || S == "sp_ctr"
  | _ => false

/-- An instruction with the hints at its pc: a `KECCAK` taking a hinted value has its hint there. -/
def insFreeOk (hs : List Hint) : OffsetInstruction → Bool
  | .keccak _ _ _ _ _ _ _ _ _ _ _ f => !f.free || freeHintsOk f hs
  | _ => true

/-- The distance from pc `q + 1` to the next entry's pc, `0` past the last. -/
def gapAfter (q : ℕ) : List (ℕ × List Hint) → ℕ
  | [] => 0
  | (q', _) :: _ => q' - (q + 1)

/-- **One instruction of the walk**, then the walk `k` on: `d` instructions before the pc of the next entry of the
advice's hints `hs` (a distance the kernel keeps a literal, where a pc would grow a sum). -/
def freeStepC (ins : OffsetInstruction) (k : ℕ → List (ℕ × List Hint) → Bool) : ℕ → List (ℕ × List Hint) → Bool
  | _, [] => insFreeOk [] ins && k 0 []
  | 0, (q, hs) :: rest => insFreeOk hs ins && k (gapAfter q rest) rest
  | d + 1, hs => insFreeOk [] ins && k d hs

/-- The walk along a chunk of code, then `k` on, on the recursor. -/
noncomputable def freeChunkC (c : List OffsetInstruction) (k : ℕ → List (ℕ × List Hint) → Bool) :
    ℕ → List (ℕ × List Hint) → Bool :=
  List.rec (motive := fun _ ↦ ℕ → List (ℕ × List Hint) → Bool) k (fun ins _ ih ↦ freeStepC ins ih) c

/-- The walk along chunks of code, on the recursor. -/
noncomputable def freeAllC (cs : List (List OffsetInstruction)) : ℕ → List (ℕ × List Hint) → Bool :=
  List.rec (motive := fun _ ↦ ℕ → List (ℕ × List Hint) → Bool) (fun _ _ ↦ true) (fun c _ ih ↦ freeChunkC c ih) cs

/-- The distance from pc `0` to the first entry's pc. -/
def gapInit : List (ℕ × List Hint) → ℕ
  | [] => 0
  | (q, _) :: _ => q

/-- A state of the walk at pc `pc`: the entries' pcs increasing, the next `d` past `pc`. -/
def GapOk (pc d : ℕ) (hs : List (ℕ × List Hint)) : Prop :=
  Mode.pcsIncr hs = true ∧ ∀ q l rest, hs = (q, l) :: rest → q = pc + d

/-- The first entry of increasing pcs comes before the rest. -/
theorem pcsIncr_lt {q : ℕ} {hs : List Hint} : ∀ {rest : List (ℕ × List Hint)},
    Mode.pcsIncr ((q, hs) :: rest) = true → ∀ y ∈ rest, q < y.1
  | [], _, _, hy => absurd hy List.not_mem_nil
  | b :: rest, h, y, hy => by
    simp only [Mode.pcsIncr, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact lt_trans h.1 (pcsIncr_lt h.2 y hy)

theorem pcsIncr_tail {a : ℕ × List Hint} : ∀ {rest : List (ℕ × List Hint)},
    Mode.pcsIncr (a :: rest) = true → Mode.pcsIncr rest = true
  | [], _ => rfl
  | _ :: _, h => by simp only [Mode.pcsIncr, Bool.and_eq_true] at h; exact h.2

theorem hintsAt_cons_ne {q x : ℕ} {hs : List Hint} {rest : List (ℕ × List Hint)} (h : q ≠ x) :
    Mode.hintsAt ((q, hs) :: rest) x = Mode.hintsAt rest x := by
  have hb : (q == x) = false := by simpa using h
  simp [Mode.hintsAt, hb]

theorem hintsAt_cons_eq {q : ℕ} {hs : List Hint} {rest : List (ℕ × List Hint)} :
    Mode.hintsAt ((q, hs) :: rest) q = hs := by
  simp [Mode.hintsAt]

/-- Increasing pcs all past `x` hold no hints at `x`. -/
theorem hintsAt_of_lt {x : ℕ} : ∀ {rest : List (ℕ × List Hint)}, (∀ y ∈ rest, x < y.1) → Mode.hintsAt rest x = []
  | [], _ => rfl
  | (q, hs) :: rest, h => by
    rw [hintsAt_cons_ne (by have := h (q, hs) List.mem_cons_self; simp at this; omega)]
    exact hintsAt_of_lt fun y hy ↦ h y (List.mem_cons_of_mem _ hy)

/-- **One step of the walk**: the instruction meets the check at its hints, and the walk goes on from a state at
the next pc whose entries hold the same hints past this one. -/
theorem freeStepC_spec {ins : OffsetInstruction} {k : ℕ → List (ℕ × List Hint) → Bool} {pc d : ℕ}
    {hs : List (ℕ × List Hint)} (h : freeStepC ins k d hs = true) (hI : GapOk pc d hs) :
    insFreeOk (Mode.hintsAt hs pc) ins = true ∧ ∃ d' hs', k d' hs' = true ∧ GapOk (pc + 1) d' hs' ∧
      ∀ x, pc < x → Mode.hintsAt hs' x = Mode.hintsAt hs x := by
  obtain ⟨hinc, hgap⟩ := hI
  cases hs with
  | nil =>
    simp only [freeStepC, Bool.and_eq_true] at h
    exact ⟨h.1, 0, [], h.2, ⟨rfl, fun _ _ _ h ↦ by cases h⟩, fun _ _ ↦ rfl⟩
  | cons a rest =>
    obtain ⟨q, l⟩ := a
    have hq := hgap q l rest rfl
    cases d with
    | zero =>
      simp only [freeStepC, Bool.and_eq_true] at h
      simp only [Nat.add_zero] at hq
      subst hq
      refine ⟨by rw [hintsAt_cons_eq]; exact h.1, _, rest, h.2,
        ⟨pcsIncr_tail hinc, fun q' l' rest' hr ↦ ?_⟩, fun x hx ↦ ?_⟩
      · subst hr
        have := pcsIncr_lt hinc (q', l') List.mem_cons_self
        simp only [gapAfter] at this ⊢
        omega
      · rw [hintsAt_cons_ne (by omega)]
    | succ d =>
      simp only [freeStepC, Bool.and_eq_true] at h
      refine ⟨?_, d, _, h.2, ⟨hinc, fun q' l' rest' hr ↦ ?_⟩, fun _ _ ↦ rfl⟩
      · rw [hintsAt_cons_ne (by omega), hintsAt_of_lt fun y hy ↦ by
          have := pcsIncr_lt hinc y hy; omega]
        exact h.1
      · simp only [List.cons.injEq, Prod.mk.injEq] at hr
        obtain ⟨⟨rfl, -⟩, -⟩ := hr
        omega

/-- **The walk along a chunk**: each instruction meets the check at its pc's hints, and the walk goes on past the
chunk. -/
theorem freeChunkC_spec {k : ℕ → List (ℕ × List Hint) → Bool} :
    ∀ (c : List OffsetInstruction) (pc d : ℕ) (hs : List (ℕ × List Hint)), freeChunkC c k d hs = true →
      GapOk pc d hs → (∀ i, insFreeOk (Mode.hintsAt hs (pc + i)) (c.getD i .padding) = true) ∧
        ∃ d' hs', k d' hs' = true ∧ GapOk (pc + c.length) d' hs' ∧
          ∀ x, pc + c.length ≤ x → Mode.hintsAt hs' x = Mode.hintsAt hs x
  | [], pc, d, hs, h, hI => ⟨fun _ ↦ rfl, d, hs, h, hI, fun _ _ ↦ rfl⟩
  | ins :: c, pc, d, hs, h, hI => by
    change freeStepC ins (freeChunkC c k) d hs = true at h
    obtain ⟨hok, d1, hs1, h1, hI1, hk1⟩ := freeStepC_spec h hI
    obtain ⟨hall, d2, hs2, h2, hI2, hk2⟩ := freeChunkC_spec c (pc + 1) d1 hs1 h1 hI1
    refine ⟨fun i ↦ ?_, d2, hs2, h2, by rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]; exact hI2,
      fun x hx ↦ ?_⟩
    · cases i with
      | zero => simpa using hok
      | succ i =>
        have := hall i
        rw [hk1 _ (by omega), show pc + 1 + i = pc + (i + 1) by omega] at this
        simpa using this
    · simp only [List.length_cons] at hx
      rw [hk2 x (by omega), hk1 x (by omega)]

/-- **The walk along chunks**: each instruction of their code joined meets the check at its pc's hints. -/
theorem freeAllC_spec : ∀ (cs : List (List OffsetInstruction)) (pc d : ℕ) (hs : List (ℕ × List Hint)),
    freeAllC cs d hs = true → GapOk pc d hs →
      ∀ i, insFreeOk (Mode.hintsAt hs (pc + i)) (cs.flatten.getD i .padding) = true
  | [], _, _, _, _, _, i => rfl
  | c :: cs, pc, d, hs, h, hI, i => by
    change freeChunkC c (freeAllC cs) d hs = true at h
    obtain ⟨hall, d', hs', h', hI', hk⟩ := freeChunkC_spec c pc d hs h hI
    rw [List.flatten_cons]
    by_cases hic : i < c.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hic, ← List.getD_eq_getElem?_getD]
      exact hall i
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD]
      have := freeAllC_spec cs (pc + c.length) d' hs' h' hI' (i - c.length)
      rwa [hk _ (by omega), show pc + c.length + (i - c.length) = pc + i by omega] at this

/-- **The guest's check**: one kernel walk of its functions' chunks beside the advice's hints. -/
theorem free_walk :
    freeAllC (Data.functions.flatMap (·.chunks)) (gapInit Data.adviceHints) Data.adviceHints = true := by
  decide +kernel

/-- The walk starts at pc `0`. -/
theorem gapOk_init {hs : List (ℕ × List Hint)} (h : Mode.pcsIncr hs = true) : GapOk 0 (gapInit hs) hs := by
  refine ⟨h, fun q l rest hr ↦ ?_⟩
  subst hr
  simp [gapInit]

/-- **Every slot of the guest program meets the check at its hints.** -/
theorem insFreeOk_guest (pc : ℕ) :
    insFreeOk (Mode.hintsAt Data.adviceHints pc) (instructionAtPc Data.functions pc) = true := by
  rw [← getD_flatten_chunks functions_consecutive functions_wellChunked pc]
  simpa using freeAllC_spec _ 0 _ _ free_walk (gapOk_init Mode.adviceHints_incr) pc

/-- **The hints at a `KECCAK` taking a hinted value** end with a `keccakFree` hint, of `sp_ctr` under `enc`, on
an advice with the guest's hints. -/
theorem free_hints {adv : Prover.Exec.Advice} {C : Ctx} (hC : Ctx.of guestProgram adv = .ok C)
    (ha : adv.hints = Data.adviceHints) {pc : ℕ} {ins : Array ℕ} {tok out : ℕ} {imm : K} {f : KeccakFlags}
    (hop : C.ops[pc]? = some (.keccak ins tok out imm f)) (hf : f.free = true) :
    ∃ l S, (C.hints[pc]?).getD [] = l ++ [.keccakFree S] ∧ (f.enc = true → S = "sp_ctr") := by
  obtain ⟨hsize, hdec⟩ := Prover.Exec.ctx_of_spec hC
  obtain ⟨hpc, hop'⟩ := Array.getElem?_eq_some_iff.mp hop
  have hpc2 : pc < 2 ^ guestProgram.logSize := hsize ▸ hpc
  have hO := hdec pc hpc2 hpc
  rw [hop'] at hO
  have key : ∀ (P : LeanIsaProgram), P = assemble Data.functions 19 (by decide) → ∀ i : Fin (2 ^ P.logSize),
      P.instructions i = (instructionAtPc Data.functions i.val).toLeanIsaInstruction := by
    intro P hP i; subst hP; rfl
  have hI := key _ guestProgram_eq ⟨pc, hpc2⟩
  rw [hI] at hO
  have hok := insFreeOk_guest pc
  rw [← ha, ← Mode.ctx_hints hC (ha ▸ Mode.adviceHints_incr) hpc2] at hok
  generalize (C.hints[pc]?).getD [] = hs at hok ⊢
  generalize instructionAtPc Data.functions pc = oi at hok hO
  cases oi with
  | keccak m0 m1 m2 m3 m4 m5 run b8 tok' out' imm' f' =>
    obtain ⟨-, rfl, -⟩ := hO
    simp only [insFreeOk, hf, Bool.not_true, Bool.false_or] at hok
    unfold freeHintsOk at hok
    split at hok
    · rename_i S hlast
      obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hlast
      refine ⟨l, S, hl, fun he ↦ ?_⟩
      simpa [he] using hok
    · cases hok
  | _ => exact hO.elim

/-! ## Each `KECCAK` taking a hinted value finds one -/

/-- **The entry pending at a `KECCAK` taking a hinted value**, after the hints at its pc on any machine: the last
of them a `keccakFree` hint, of a stream `S` of `freeStreams` (`sp_ctr` under `enc`), its entry the one before the
cursor of `S` they leave. -/
theorem freeHintsAt_free {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {C : Ctx}
    (hC : Ctx.of guestProgram (honestAdvice iv s w) = .ok C) {pc : ℕ} {ins : Array ℕ} {tok out : ℕ} {imm : K}
    {f : KeccakFlags} (hop : C.ops[pc]? = some (.keccak ins tok out imm f)) (hf : f.free = true) (m : FreeM) :
    ∃ S, ((C.hints[pc]?).getD []).getLast? = some (.keccakFree S) ∧ freeStreams.contains S = true ∧
      (f.enc = true → S = "sp_ctr") ∧
      (freeHintsAt C pc m).2 = some ((streamEntry C S ((freeHintsAt C pc m).1 S - 1)).getD 0 0,
        (streamEntry C S ((freeHintsAt C pc m).1 S - 1)).getD 1 0) := by
  obtain ⟨l, S, hl, henc⟩ := free_hints hC rfl hop hf
  have hS : freeStreams.contains S = true := by
    have := hints_adv hC rfl pc (.keccakFree S) (by rw [hl]; exact List.mem_append_right _ List.mem_cons_self)
    simpa [advHintOk] using this
  refine ⟨S, by rw [hl]; exact List.getLast?_concat, hS, henc, ?_⟩
  unfold freeHintsAt pcHints
  rw [hl, List.foldl_append]
  simp [freeHint, freeBump]

/-- **On the guest's honest advice, each `KECCAK` taking a hinted value finds an entry pending that gives one**,
on a run on any pcs: the hints at its pc end with a `keccakFree` hint, whose entry gives a value. -/
theorem freeHinted_guest {iv : Digest256} {s : NodeStatement} {w : NodeWitness} {C : Ctx}
    (hC : Ctx.of guestProgram (honestAdvice iv s w) = .ok C) (pcs : List ℕ) : FreeHinted C pcs := by
  intro k pc ins tok out imm f _ hop hf
  obtain ⟨S, -, hS, henc, hfree⟩ := freeHintsAt_free hC hop hf (freeRun C FreeM.init (pcs.take k))
  rw [hfree]
  have hd := streamEntry_dec hC hS ((freeHintsAt C pc (freeRun C FreeM.init (pcs.take k))).1 S - 1)
  simp only [kHint, Option.bind_some]
  cases he : f.enc
  · exact hintedValue_isSome_mono hd (freeLen_le S)
  · obtain rfl := henc he
    simpa [freeLen] using hd

end

end LeanVM.Guest.EndExec

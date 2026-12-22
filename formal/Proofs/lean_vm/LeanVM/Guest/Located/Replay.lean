/-
  LeanVM.Guest.Located.Replay

  The frame map of a valid execution, by replaying its run: a call's valuation is that of the
  first frame at which the run entered the callee on the call's words.
-/

module

import LeanVM.Protocol.Extraction.Run
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.Located.Basic
public import LeanVM.Guest.PlaceCode
public import LeanVM.Guest.Compiled.DecoderTables
public import LeanVM.Guest.DecoderTables.GuestTablesCheck
public import LeanVM.Protocol.Extraction.Extractor
import LeanVM.Semantics.Lemmas
import Clean.Circuit.Basic
import Mathlib.Data.List.GetD
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The replayed frame map

The back end locates every call of `main`'s body at a frame the run from `(g^0, 1)` entered the
callee at, its precondition holding there and its argument and return words the call's
(`World.Entered`). The frame map `replayFrameV L` finds such a frame by replaying the run: it
steps the machine from `(g^0, 1)` (`statesIn`, reading the memory and
the bytecode through the indices of their addresses, `Extraction.powIndex`), and gives a call `f args rets` the valuation
by places (`placeWith`, the back end's places of `f`'s values, `DecoderTables.guestPlaces`) of the
first state that is the entry of function `f`, whose self test passes at the state's frame
(`selfTest`, decided) and whose frame's argument and return words are `args` and `rets`
(`enteredTest`). It chooses nothing: every test is decided by evaluation. The functions' entries,
argument and return counts and registered flags are the decoder's literal tables
(`DecoderTables.guestEntries`, `guestArgCounts`, `guestRetCounts`, `guestRegistered`).

* `statesIn`: the run's states; `mem_statesIn`, `run_of_mem_statesIn`: they are the states the run
  reaches, within the fuel. `steps_lt_replayFuel`: a halting run from `(g^0, 1)` takes fewer
  than `2^128` steps (it never repeats a state, `run_injective`), so the replay
  with `replayFuel = 2^128` sees every state of a valid execution.
* `selfTest_iff`: the decided test is the back end's precondition `World.Pre` but for the jump
  table, which the run writes first, and what callers are asked for (`guestUc`), which reads only
  the argument words, so it carries over between frames of one call.
* **`unfoldsV_replay`** (`Located/ReplayUnfolds.lean`, after the kernel's checks of the windows,
  which give the jump table): on a valid execution, the located relation `RLg` unfolds along the
  replayed frame map: the frame the replay finds is one the run entered, so the callee's contract
  (`End.globSpec`) gives its body there.
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.DecoderTables
open LeanVM.Guest.B1 LeanVM.Extraction LeanVM.Protocol.Halting

@[expose] public section

/-! ## The memory, read through an index -/

/-- The word at address `a`, its index looked up in `idx`. -/
def readIn (idx : Std.HashMap UInt64 ℕ) {κ : ℕ} (L : MemoryImage κ) (a : K) : Option E :=
  (gLogIn idx κ a).map L

/-- Through the index of the `2^κ` addresses, `κ < 64`, the read is the memory's. -/
theorem readIn_powIndex {κ : ℕ} (hκ : κ < 64) (L : MemoryImage κ) :
    readIn (powIndex κ) L = L.read :=
  funext fun a ↦ by rw [readIn, gLogIn_powIndex hκ]; rfl

/-- The word in cell `o` of the frame `fp`, read with `rd`, `0` if none (`Compiler.wd`). -/
def wordWith (rd : K → Option E) (fp : K) (o : ℕ) : E := (rd (fp * addressOfIndex o)).getD 0

/-- The `n` words of the frame `fp` from cell `o`, read with `rd` (`Compiler.frameWords`). -/
def wordsWith (rd : K → Option E) (fp : K) (o n : ℕ) : List E := (List.range n).map fun i ↦ wordWith rd fp (o + i)

/-! ## The run, replayed -/

section Replay

variable {memIdx codeIdx : Std.HashMap UInt64 ℕ} {prog : Semantics.LeanIsaProgram} {κ : ℕ} {L : MemoryImage κ}

/-- **The states of the run from `r`**, stepped through the indices: `r`, then, unless `r` is the
final state, the states from its step, for `fuel` steps at most. -/
def statesIn (memIdx codeIdx : Std.HashMap UInt64 ℕ) (prog : Semantics.LeanIsaProgram) {κ : ℕ} (L : MemoryImage κ)
    : ℕ → Registers K → List (Registers K)
  | 0, r => [r]
  | n + 1, r => r :: if r = Registers.final prog then [] else
      match stepIn memIdx codeIdx prog L r with
      | some r' => statesIn memIdx codeIdx prog L n r'
      | none => []

/-- A state the run reaches within the fuel is replayed. -/
theorem mem_statesIn (hS : ∀ r, stepIn memIdx codeIdx prog L r = step prog L r) :
    ∀ {n fuel : ℕ} {r s : Registers K}, run prog L n r = some s → n ≤ fuel →
      s ∈ statesIn memIdx codeIdx prog L fuel r
  | 0, fuel, r, s, h, _ => by
    obtain rfl : r = s := Option.some.inj h
    cases fuel <;> simp [statesIn]
  | n + 1, 0, _, _, _, hn => absurd hn (by omega)
  | n + 1, fuel + 1, r, s, h, hn => by
    have hne := ne_final_of_run_succ h
    rw [run_succ_of_ne_final hne] at h
    obtain ⟨r', hr', h'⟩ := Option.bind_eq_some_iff.mp h
    rw [statesIn, ite_eq_right hne, hS, hr']
    exact List.mem_cons_of_mem _ (mem_statesIn hS h' (by omega))

/-- A replayed state is one the run reaches. -/
theorem run_of_mem_statesIn (hS : ∀ r, stepIn memIdx codeIdx prog L r = step prog L r) :
    ∀ {fuel : ℕ} {r s : Registers K}, s ∈ statesIn memIdx codeIdx prog L fuel r →
      ∃ n, run prog L n r = some s
  | 0, r, s, h => ⟨0, by simp [statesIn] at h; rw [h]; rfl⟩
  | fuel + 1, r, s, h => by
    rw [statesIn] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, rfl⟩
    · by_cases hf : r = Registers.final prog
      · rw [ite_eq_left hf] at h; simp at h
      · rw [ite_eq_right hf, hS] at h
        rcases hr : step prog L r with _ | r'
        · rw [hr] at h; simp at h
        · rw [hr] at h
          obtain ⟨n, hn⟩ := run_of_mem_statesIn hS h
          exact ⟨n + 1, by rw [run_succ_of_ne_final hf, hr]; exact hn⟩

/-- A run halting after `T` steps reaches its states in at most `T`. -/
theorem run_le_of_halts {T n : ℕ} {r s : Registers K}
    (hT : run prog L T r = some (Registers.final prog)) (hn : run prog L n r = some s) : n ≤ T := by
  by_contra hlt
  obtain ⟨d, rfl⟩ : ∃ d, n = T + (d + 1) := ⟨n - T - 1, by omega⟩
  rw [run_add, hT] at hn
  simp [run_succ_of_eq rfl] at hn

/-- From a state the halting run reaches after `n` steps, it halts after `T - n` more. -/
theorem safe_of_halts {T n : ℕ} {r s : Registers K}
    (hT : run prog L T r = some (Registers.final prog)) (hn : run prog L n r = some s) :
    Safe prog L (T - n) s := by
  have hle := run_le_of_halts hT hn
  have h := hT
  rw [show T = n + (T - n) by omega, run_add, hn] at h
  exact h

/-- **The fuel of the replay**: `2^128`, more than the machine's states `(pc, fp)`. -/
def replayFuel : ℕ := 2 ^ 128

/-- The code of a state below `2^128`: its two registers' lanes. -/
def regsCode (r : Registers K) : ℕ := r.pc.lane.toNat * 2 ^ 64 + r.fp.lane.toNat

theorem regsCode_lt (r : Registers K) : regsCode r < replayFuel := by
  have h1 : r.pc.lane.toNat < 18446744073709551616 := UInt64.toNat_lt_size _
  have h2 : r.fp.lane.toNat < 18446744073709551616 := UInt64.toNat_lt_size _
  unfold regsCode replayFuel
  rw [show (2 : ℕ) ^ 128 = 18446744073709551616 * 18446744073709551616 by norm_num,
    show (2 : ℕ) ^ 64 = 18446744073709551616 by norm_num]
  omega

theorem regsCode_injective : Function.Injective regsCode := by
  intro r r' h
  have h1 : r.fp.lane.toNat < 18446744073709551616 := UInt64.toNat_lt_size _
  have h2 : r'.fp.lane.toNat < 18446744073709551616 := UInt64.toNat_lt_size _
  unfold regsCode at h
  rw [show (2 : ℕ) ^ 64 = 18446744073709551616 by norm_num] at h
  have hp : r.pc.lane.toNat = r'.pc.lane.toNat := by omega
  have hf : r.fp.lane.toNat = r'.fp.lane.toNat := by omega
  exact regs_ext (K.lane_injective (UInt64.toNat_inj.mp hp)) (K.lane_injective (UInt64.toNat_inj.mp hf))

/-- **A halting run from `(g^0, 1)` takes fewer than `2^128` steps**: it never repeats a state
(`run_injective`), and there are at most `2^128` states. -/
theorem steps_lt_replayFuel {T : ℕ} (hv : run prog L T Registers.initial = some (Registers.final prog)) :
    T < replayFuel := by
  have hsome : ∀ i ≤ T, ∃ r, run prog L i Registers.initial = some r := by
    intro i hi
    rcases hi.lt_or_eq with hi | rfl
    · obtain ⟨r, hr, -⟩ := run_intermediate hv hi
      exact ⟨r, hr⟩
    · exact ⟨_, hv⟩
  let code : Fin (T + 1) → Fin replayFuel := fun i ↦
    ⟨((run prog L i Registers.initial).map regsCode).getD 0, by
      obtain ⟨r, hr⟩ := hsome i (by omega)
      rw [hr]
      exact regsCode_lt r⟩
  have hinj : Function.Injective code := by
    intro i j hij
    obtain ⟨r, hr⟩ := hsome i (by omega)
    obtain ⟨r', hr'⟩ := hsome j (by omega)
    have hc : regsCode r = regsCode r' := by
      have := congrArg Fin.val hij
      simp only [code, hr, hr', Option.map_some, Option.getD_some] at this
      exact this
    obtain rfl := regsCode_injective hc
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact run_injective hv hlt (by omega) hr hr'
    · exact run_injective hv hlt (by omega) hr' hr
  have := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_fin] at this
  omega

end Replay

/-! ## The self test, decided -/

/-- **Function `j`'s self test at frame `fp`**: `j` is a callee (`2 ≤ j < nFns`), and if it is a
registered loop helper (`guestRegistered`), its frame holds its own pointer in the cell past its
arguments. The back end's precondition `World.Pre` but for the jump table, which the run writes
first, and what its callers are asked for (`guestUc`), which reads only the argument words. -/
def selfTest (rd : K → Option E) (j : ℕ) (fp : K) : Bool :=
  decide (2 ≤ j) && decide (j < nFns) &&
    if guestRegistered.getD j 0 = 1 then decide (wordWith rd fp (2 + guestArgCounts.getD j 0) = ofK fp)
    else true

/-- A passing self test names a function `2 ≤ j < nFns`. -/
theorem selfTest_range {rd : K → Option E} {j : ℕ} {fp : K} (h : selfTest rd j fp = true) :
    2 ≤ j ∧ j < nFns := by
  simp only [selfTest, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

section Tests

variable {κ : ℕ} {L : MemoryImage κ} {fp : K}

/-- **The decided test is the back end's self pointer**, for a function `1 ≤ j < nFns`. -/
theorem selfTest_iff {j : ℕ} (h1 : 1 ≤ j) (h2 : j < nFns) :
    selfTest L.read j fp = true ↔ 2 ≤ j ∧ ((guestW L).registered j →
      Compiler.wd L fp (2 + (coreOf j).params.length) = ofK fp) := by
  have hg : guestRegistered.getD j 0 = 1 ↔
      (Compiler.isLoopName (infoOf j).1 && (infoOf j).2.2.2.1.1) = true := by
    rw [← guestRegistered_eq j h1 h2, beq_iff_eq]
  have hr := Compiled.registered_tfOf (placed := Compiled.Cpl.guestPlaced) (slots := Compiled.GuestPiece.slotsG) (L := L) h1 h2
  rw [← hg] at hr
  unfold selfTest
  rw [guestArgCounts_coreOf h2]
  by_cases hx : guestRegistered.getD j 0 = 1
  · have hreg : (guestW L).registered j := hr.mpr hx
    rw [ite_eq_left hx]
    simp only [Bool.and_eq_true, decide_eq_true_eq, h2, and_true]
    exact ⟨fun ⟨a, b⟩ => ⟨a, fun _ => b⟩, fun ⟨a, b⟩ => ⟨a, b hreg⟩⟩
  · have hreg : ¬ (guestW L).registered j := fun h => hx (hr.mp h)
    rw [ite_eq_right hx]
    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, h2, and_true]
    exact ⟨fun a => ⟨a, fun h => absurd h hreg⟩, fun ⟨a, _⟩ => a⟩

end Tests

/-! ## The replayed frame map -/

/-- **Function `j` was entered at the state `r` on the words `args`, `rets`**, decided: `r` is at
`j`'s entry, `j` is `f`, its self test passes at `r`'s frame, and the frame's argument and return
words are `args` and `rets`. -/
def enteredTest (rd : K → Option E) (f : FnId) (args rets : List E) (r : Registers K)
    (j : ℕ) : Bool :=
  decide (r.pc = addressOfIndex (guestEntries.getD j 0)) && decide (j = f) && selfTest rd j r.fp &&
    decide (wordsWith rd r.fp 2 (guestArgCounts.getD j 0) = args) &&
    decide (wordsWith rd r.fp (2 + guestArgCounts.getD j 0) (guestRetCounts.getD j 0) = rets)

/-- **The first frame of `states` at which function `f` was entered on `args`, `rets`**. -/
def firstEntered (states : List (Registers K)) (rd : K → Option E) (f : FnId)
    (args rets : List E) : Option K :=
  states.findSome? fun r ↦ if (List.range nFns).any (enteredTest rd f args rets r) then some r.fp else none

/-- The frame map of the states `states`, read with `rd`: a call's valuation is that by the
callee's places (`guestPlaces`) of the first frame of `states` its callee was entered at on the
call's words. -/
def frameVWith (states : List (Registers K)) (rd : K → Option E) : FrameMap :=
  fun f args rets ↦ match firstEntered states rd f args rets with
    | some fp => fun v ↦ placeWith rd fp ((guestPlaces.getD f #[]).getD v.idx 0)
    | none => fun _ ↦ 0

/-- **The replayed frame map of the memory `L`**: the run from `(g^0, 1)` replayed through the
indices of the addresses, a call's valuation that of the first frame the run entered its callee
at on the call's words. -/
noncomputable def replayFrameV {κ : ℕ} (L : MemoryImage κ) : FrameMap :=
  frameVWith (statesIn (powIndex κ) (powIndex guestProgram.logSize) guestProgram L replayFuel
    ⟨addressOfIndex 0, 1⟩) (readIn (powIndex κ) L)

/-- **The places of the guest's values, decoded from the table**: on every value of function `j`'s
parameters and body, its code in function `j`'s row of `guestPlaces` (by the value's index), read
by `placeWith`, is the guest world's valuation by places. -/
def PlacesAgree : Prop :=
  ∀ j, 1 ≤ j → j < nFns → ∀ {κ : ℕ} (L : MemoryImage κ) (fp : K),
    ∀ v ∈ (coreOf j).params ++ Stmt.valsList (coreOf j).body,
      placeWith L.read fp ((guestPlaces.getD j #[]).getD v.idx 0) = (guestW L).vf j fp v

end
end LeanVM.Guest.Located

/-
  LeanVM.Guest.B1.Main.RawLeanPcsAt

  `main`'s raw leanPCS statement's loop (`main_loop5`) on the honest run: complete placed within its words from
  `verify_lean_pcs_statement`'s completeness, and the honest pushes' entries its trees pop.
-/

module

public import LeanVM.Guest.B1.Main.RawLeanPcsData
public import LeanVM.Guest.B1.LeanPcs.InterfaceC
public import LeanVM.Guest.B1.Main.SlotLoopAt
public import LeanVM.Guest.Hints
import LeanVM.Guest.B1.Main.RawAt
import LeanVM.Guest.B1.Main.ClaimParse
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Data.List.GetD

/-!
# The raw leanPCS statement's loop

`main_loop5` (`lpLoop`) is complete from the counter `1` on the raw statement's data (`rawP_completeAtTBR`), each
statement's call from `verify_lean_pcs_statement`'s completeness (`rawLeanPcsGoalsTBR_of_complete`), and its valid
trees pop the honest pushes' raw leanPCS segment, stream by stream (`lpFrom_pops_honest`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Digest (claimCells slotCells markE)
open LeanVM.Node (OpenedLeanPcsClaim leanPcsStatementCells_zero)
open LeanVM.Guest.B1 (CompleteAtDTBR Returns)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ)

/-- **Each raw statement's `verify_lean_pcs_statement` call complete within `Bp j`, by a tree
satisfying `Pps rd j` on the memory `rd`.** -/
def RawLeanPcsGoalsTBR {nrp P nrx nrs tb sq : ℕ} {Lin : Layout} (D : RawPData nrp P nrx nrs tb sq Lin)
    (Pps : Reader → ℕ → Tree → Prop) (Bp : ℕ → ℕ) : Prop :=
  ∀ j < nrp, CompleteAtDTBR fs cert 16 fn_idx% «verify_lean_pcs_statement» Lin
    [gen ^ (tb + slotCells * D.slot j), gen ^ sq * gen ^ winTabAt] (Returns [])
    (fun rd => Pps rd j) (Bp j)

/-- **`main`'s raw leanPCS statement's loop is complete within its words, its trees exposed**: from the
counter `1` on the raw statement's data, each statement's `verify_lean_pcs_statement` by a tree
satisfying predicates of the memory. -/
theorem rawP_completeAtTBR {Bp : ℕ → ℕ} {nrp P nrx nrs tb sq : ℕ} {Lin : Layout}
    {Pps : Reader → ℕ → Tree → Prop} (D : RawPData nrp P nrx nrs tb sq Lin) (hnrp : nrp < 2 ^ 34)
    (hP : slotCells * P ≤ 2 ^ 23) (hG : RawLeanPcsGoalsTBR fs cert D Pps Bp) (h0 : nrp ≠ 0) :
    CompleteAtDTBR fs cert 23 fn_idx% «main_loop5» Lin
      [1, gen ^ nrp, gen ^ (slotCells * (P - 1)), markE * gen ^ (nrx + nrs), gen ^ tb,
        gen ^ sq * gen ^ winTabAt]
      (Returns []) (fun rd => LpFrom D.slot (Pps rd) nrp 0) (lpLoop.B fs Bp nrp) := by
  have hz : ∀ j < nrp, ∀ rd, MemL rd Lin → ∀ i, i = 3 ∨ i = 4 →
      LoadHolds rd (gen ^ (tb + slotCells * D.slot j)) i 0 := fun j hj rd hM i hi => by
    have hl := leanPcsStatementCells_length (D.st j)
    have hi5 : i < (LeanVM.Guest.Prover.leanPcsStatementCells (D.st j)).length := by
      rw [hl]; rcases hi with rfl | rfl <;> decide
    have h := D.cells rd hM j hj i hi5
    rwa [← List.getD_eq_getElem _ 0 hi5, leanPcsStatementCells_zero (D.st j) hi] at h
  have h := slot_completeAtTBR fs cert lp_is (Bc := Bp) (Lin := Lin) (P := P) (k := nrx + nrs) (tb := tb)
    (ex := []) (tabs := gen ^ sq * gen ^ winTabAt) (slot := D.slot) (Ps := Pps) rfl hnrp hP D.slot_lt
    (fun j hj rd hM => ⟨hz j hj rd hM 3 (Or.inl rfl), hz j hj rd hM 4 (Or.inr rfl), D.mark rd hM j hj⟩)
    (fun j hj => D.regSlot j hj)
    (fun j hj => (hG j hj).lowMono (by omega)) 0 (by omega)
  rw [slotArgs, pow_zero, Nat.sub_zero] at h
  exact h

/-! ## Each statement's call from `verify_lean_pcs_statement`'s completeness -/

variable {fs cert}

/-- **Each raw statement's call from `verify_lean_pcs_statement`'s completeness**: by a tree of `T`
on the statement's claims, at most `maxRawLeanPcsClaims` of them, popping its hints, exact at every node,
within `B` words. -/
theorem rawLeanPcsGoalsTBR_of_complete {hints : List OpenedLeanPcsClaim → List Pop}
    {T : List OpenedLeanPcsClaim → Tree → Prop} {B : List OpenedLeanPcsClaim → ℕ}
    (hLeanPcsC : LeanPcs.LeanPcsCompleteW fs cert hints T B) {nrp P nrx nrs tb sq : ℕ} {Lin : Layout}
    (D : RawPData nrp P nrx nrs tb sq Lin)
    (hlen : ∀ j < nrp, (D.wj j).length ≤ LeanVM.Node.maxRawLeanPcsClaims) :
    RawLeanPcsGoalsTBR fs cert D
      (fun rd j t => (T (D.wj j) t ∧ SameStreams (t.pops coreProgram rd) (hints (D.wj j))) ∧
        t.Every (ExactAt coreProgram rd))
      (fun j => B (D.wj j)) := by
  intro j hj
  have h := hLeanPcsC (D.st j) (D.wj j) (D.statement j hj) (hlen j hj) (D.verify j hj) sq (tb + slotCells * D.slot j)
    [(sq, expTabAllWords), (tb + slotCells * D.slot j, LeanPcs.leanPcsWritten (D.st j))]
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [LeanPcs.leanPcsCallArgs, VerifySub.ptr, VerifySub.ptr, ← gen_pow_eq_ofK, ← gen_pow_eq_ofK] at h
  refine h.linMono (fun rd hM q hq => ?_) fun i hi => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp only <;> rw [← gen_pow_eq_ofK]
    · exact D.exp rd hM
    · exact fun k hk => by
        simp only [LeanPcs.leanPcsWritten, List.getElem_take]
        exact D.cells rd hM j hj k (by simp only [LeanPcs.leanPcsWritten, List.length_take] at hk; omega)
  · obtain ⟨q, hq, h1, h2⟩ := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> simp only at h1 h2
    · have := D.regExp (i - sq) (by omega)
      rwa [show sq + (i - sq) = i by omega] at this
    · rw [LeanPcs.length_leanPcsWritten] at h2
      have := D.regSlot j hj (i - (tb + slotCells * D.slot j)) (by simp only [slotCells] at h1 h2 ⊢; omega)
      rwa [show tb + slotCells * D.slot j + (i - (tb + slotCells * D.slot j)) = i by omega] at this

/-! ## Against the honest pushes -/

/-- **The raw leanPCS statement's entries are the honest pushes' raw leanPCS segment**, stream by
stream: statement `j + i`'s slot is the `i`-th of `slots`, its call's entries agree with the hints
of the `i`-th of `raws`. -/
theorem rawP_pushes_sameStreams {slot : ℕ → ℕ} {pp : ℕ → List Pop} :
    ∀ (raws : List (LeanPcs.Statement × List OpenedLeanPcsClaim)) (slots : List ℕ) (j : ℕ),
      raws.length ≤ slots.length →
      (∀ i, i < raws.length → slot (j + i) = slots.getD i 0) →
      (∀ i (hi : i < raws.length), SameStreams (pp (j + i)) (Hints.leanPcsStatementHints raws[i].2)) →
      SameStreams ((List.range' j raws.length).flatMap fun i =>
          ("lean_pcs_raw_index", [gen ^ (slotCells * slot i)]) :: pp i)
        ((raws.zip slots).flatMap fun (raw, slot) ↦
          ("lean_pcs_raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.leanPcsStatementHints raw.2)
  | [], _, _, _, _, _ => SameStreams.refl _
  | _ :: _, [], _, hl, _, _ => absurd hl (by simp)
  | r :: raws, s0 :: slots, j, hl, hs, hp => by
    rw [List.length_cons, List.range'_succ, List.flatMap_cons, List.zip_cons_cons, List.flatMap_cons]
    have e0 : slot j = s0 := hs 0 (by simp)
    have p0 : SameStreams (pp j) (Hints.leanPcsStatementHints r.2) := hp 0 (by simp)
    refine SameStreams.append ?_ (rawP_pushes_sameStreams raws slots (j + 1) (by simpa using hl)
      (fun i hi => ?_) fun i hi => ?_)
    · show SameStreams (("lean_pcs_raw_index", [gen ^ (slotCells * slot j)]) :: pp j)
        (("lean_pcs_raw_index", [Hints.count (Prover.slotCells * s0)]) :: Hints.leanPcsStatementHints r.2)
      rw [e0, gen_pow_count']
      exact (SameStreams.refl [_]).append p0
    · have := hs (i + 1) (by simpa using hi)
      rwa [List.getD_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this
    · have := hp (i + 1) (by simpa using hi)
      rwa [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this

/-- **From the counter `1`, a valid tree of `LpFrom` pops the honest pushes' raw leanPCS segment**,
stream by stream: statement `i`'s slot the `i`-th of `slots`, its `verify_lean_pcs_statement` tree
popping the hints of the `i`-th of `raws`. -/
theorem lpFrom_pops_honest {rd : Reader} {slot : ℕ → ℕ} {Pps : ℕ → Tree → Prop}
    (raws : List (LeanPcs.Statement × List OpenedLeanPcsClaim)) (slots : List ℕ)
    (hlen : raws.length ≤ slots.length)
    (hslot : ∀ i, i < raws.length → slot i = slots.getD i 0)
    (hpp : ∀ i (hi : i < raws.length), ∀ t, Pps i t →
      SameStreams (t.pops coreProgram rd) (Hints.leanPcsStatementHints raws[i].2))
    {rest : List E} (h34 : raws.length < 2 ^ 34) (hn : rest.getD 0 0 = gen ^ raws.length) {t : Tree}
    {rets : List E} (hv : t.Valid coreProgram rd (1 :: rest) rets) (hT : LpFrom slot Pps raws.length 0 t) :
    SameStreams (t.pops coreProgram rd)
      ((raws.zip slots).flatMap fun (raw, slot) ↦
        ("lean_pcs_raw_index", [Hints.count (Prover.slotCells * slot)]) :: Hints.leanPcsStatementHints raw.2) := by
  have hv' : t.Valid coreProgram rd (gen ^ 0 :: rest) rets := by rw [pow_zero]; exact hv
  refine (slotFrom_popsS lp_is (pc := fun i => (raws[i]?.map fun r => Hints.leanPcsStatementHints r.2).getD [])
    (fun i hi t ht => ?_) h34 hn raws.length 0 t rets (by omega) hv' hT).trans
    (rawP_pushes_sameStreams raws slots 0 hlen (fun i hi => by rw [Nat.zero_add]; exact hslot i hi)
      fun i hi => ?_)
  · simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact hpp i hi t ht
  · simp only [Nat.zero_add, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact SameStreams.refl _

end
end LeanVM.Guest.B1.Main

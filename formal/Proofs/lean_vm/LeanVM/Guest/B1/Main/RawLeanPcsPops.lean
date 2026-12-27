/-
  LeanVM.Guest.B1.Main.RawLeanPcsPops

  The entries every valid tree of `main`'s raw leanPCS statement's loop (`main_loop5`) pops: per statement, its slot (`lean_pcs_raw_index`), then its `verify_lean_pcs_statement` call's.
-/

module

public import LeanVM.Guest.B1.Main.RawLeanPcsAt
public import LeanVM.Guest.B1.Main.SpliceS
public import LeanVM.Guest.Hints
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop5
import LeanVM.Guest.B1.Digest.ValidPops
import LeanVM.Guest.B1.Main.RawAt
import LeanVM.Guest.B1.Digest.Chain
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.B1.Common.MutePops
import LeanVM.Core.Value.FieldBits
import Mathlib.Data.List.GetD

/-!
# The raw leanPCS statement's loop's pops

* `lp_popS`, `lp_chk`: `main_loop5`'s body's skeleton of entries, and its counter, successor and guard, by the kernel;
* `lpFrom_popsS`: a valid tree of `LpFrom` (`main_loop5` from statement `j` to the count `nrp`) pops each statement's slot, then its `verify_lean_pcs_statement` call's entries, in order;
* `rawP_pushes_sameStreams`: those entries against the honest pushes' raw leanPCS segment, statement `i`'s slot the `i`-th direct slot and its call's entries its hints;
* `lpFrom_pops_honest`: from the counter `1`, a valid tree of `LpFrom` pops that segment, stream by stream.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Node (OpenedLeanPcsClaim)
open LeanVM.Guest.B1.Digest (valid_holds genMulOk genMul_sound isAddAt add_sound atomsIn atoms_of_flat
  holdsList_flat)

@[expose] public section

/-- `main_loop5`'s counter, its successor and its guard, checked by evaluation. -/
theorem lp_chk : lpPre.all Digest.Stmt.flat = true ∧
    genMulOk (atomsIn lpPre) (.n (val% «main_loop5» "s6#4")) (.n (val% «main_loop5» "xp")) = true ∧
    genMulOk (atomsIn lpPre) (.n (val% «main_loop5» "s6#1")) (.n (val% «main_loop5» "xp")) = true ∧
    (atomsIn lpPre).any (isAddAt (.n (val% «main_loop5» "s6#2")) (.n (val% «main_loop5» "s6#1"))
      (.n (val% «main_loop5» "bound"))) = true := by
  decide +kernel

/-- `main_loop5`'s body pops the statement's slot, then its two calls' entries. -/
theorem lp_popS : (lpPre ++ [lpTail]).filterMap Stmt.popS =
    [some ("lean_pcs_raw_index", .stack [.n (val% «main_loop5» "off_hint")]), none, none] := by decide +kernel

/-- **A valid tree of `LpFrom` pops each statement's slot, then its `verify_lean_pcs_statement` entries, in order**, `verify_lean_pcs_statement`'s trees popping `pp` stream by stream. -/
theorem lpFrom_popsS {rd : Reader} {slot : ℕ → ℕ} {Pps : ℕ → Tree → Prop} {pp : ℕ → List Pop} {nrp : ℕ}
    (hpp : ∀ j < nrp, ∀ t, Pps j t → SameStreams (t.pops coreProgram rd) (pp j))
    {rest : List E} (h34 : nrp < 2 ^ 34) (hn : rest.getD 0 0 = gen ^ nrp) :
    ∀ m j (t : Tree) (rets : List E), j + m = nrp → t.Valid coreProgram rd (gen ^ j :: rest) rets →
      LpFrom slot Pps m j t → SameStreams (t.pops coreProgram rd)
        ((List.range' j m).flatMap fun i => ("lean_pcs_raw_index", [gen ^ (B1.Digest.slotCells * slot i)]) :: pp i) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ h; exact h.elim
  | succ m ih =>
  intro j t rets hjm hv hL
  obtain ⟨σ, bufs, ks, rfl, hoff, hK⟩ := hL
  obtain ⟨fn0, hf0, hp0, hb⟩ := valid_holds hv
  rw [lp_idx] at hf0
  obtain rfl := Option.some.inj hf0
  obtain ⟨fn', hf', -, es', vs, hw, -, -, hkv⟩ := hv
  rw [lp_idx] at hf'
  obtain rfl := Option.some.inj hf'
  have hw' : walk σ (fn% «main_loop5»).body = .ret (lpEvs σ) [] := lp_walk σ
  rw [hw'] at hw
  cases hw
  rw [lp_calls σ] at hkv
  -- the valuation
  have hpar : ((List.range 6).map V.n).map σ = gen ^ j :: rest := by rw [← lp_params]; exact hp0
  have pr : ∀ i (hi : i < 6), σ (.n i) = (gen ^ j :: rest).getD i 0 := by
    intro i hi
    rw [← hpar, List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  have hrest : ((List.range 6).map V.n).tail.map σ = rest := by
    have := congrArg List.tail hpar
    rwa [← List.map_tail] at this
  have h0 : σ (.n (val% «main_loop5» "xp")) = gen ^ j := pr 0 (by omega)
  have h1 : σ (.n (val% «main_loop5» "bound")) = gen ^ nrp := (pr 1 (by omega)).trans hn
  rw [lp_body, holdsList_append] at hb
  obtain ⟨hflat, hg4, hg1, ha2⟩ := lp_chk
  obtain ⟨hall, -⟩ := holdsList_flat _ hflat _ _ hb
  have hat := atoms_of_flat hall
  have hnext : σ (.n (val% «main_loop5» "s6#4")) = gen ^ (j + 1) := by rw [genMul_sound hg4 hat, h0, pow_succ]
  have hguard : σ (.n (val% «main_loop5» "s6#2")) = gen ^ (j + 1) + gen ^ nrp := by
    rw [add_sound ha2 hat, genMul_sound hg1 hat, h0, h1, pow_succ]
  -- the callees
  obtain ⟨kv, kt, rfl⟩ : ∃ kv kt, ks = [kv, kt] := by
    have := kidsValid_len hkv
    simp only [lpCallList, List.length_cons, List.length_nil] at this
    match ks, this with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  obtain ⟨-, -, -, hvt, -⟩ := hkv
  obtain ⟨hTv, hTt, -⟩ := hK
  have pv' := hpp j (by omega) kv (hTv rfl)
  have pt : SameStreams (kt.pops coreProgram rd)
      ((List.range' (j + 1) m).flatMap fun i => ("lean_pcs_raw_index", [gen ^ (B1.Digest.slotCells * slot i)]) :: pp i) := by
    by_cases h0' : σ (.n (val% «main_loop5» "s6#2")) = 0
    · have hjm' : j + 1 = nrp := by
        rw [hguard] at h0'
        exact Digest.gen_pow_inj' (by omega) h34 (e_add_eq_zero_iff.mp h0')
      rw [show m = 0 by omega, List.range'_zero, List.flatMap_nil]
      have : (decide (σ (.n (val% «main_loop5» "s6#2")) ≠ 0)) = false := by simpa using h0'
      simp only [this, Bool.false_eq_true, ↓reduceIte] at hvt
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvt
      exact SameStreams.refl _
    · have ht : (decide (σ (.n (val% «main_loop5» "s6#2")) ≠ 0)) = true := by simpa using h0'
      simp only [ht, ↓reduceIte] at hvt
      rw [show lpTailArgs.map σ = σ (.n (val% «main_loop5» "s6#4")) :: ((List.range 6).map V.n).tail.map σ from rfl,
        hnext, hrest] at hvt
      exact ih (j + 1) kt [] (by omega) hvt (hTt ht)
  rw [Tree.pops_node lp_idx hw', lpEvs, splice_straight _ lpPre_straight, lp_popS]
  simp only [spliceS, Tree.popsKids, List.headD_cons, List.tail_cons, Dest.words, List.map_cons, List.map_nil,
    List.append_nil, hoff]
  rw [List.range'_succ, List.flatMap_cons, List.cons_append]
  exact (SameStreams.refl [_]).append (pv'.append pt)

/-! ## Against the honest pushes -/

/-- **The raw leanPCS statement's entries are the honest pushes' raw leanPCS segment**, stream by stream: statement `j + i`'s slot is the `i`-th of `slots`, its call's entries agree with the hints of the `i`-th of `raws`. -/
theorem rawP_pushes_sameStreams {slot : ℕ → ℕ} {pp : ℕ → List Pop} :
    ∀ (raws : List (LeanPcs.Statement × List OpenedLeanPcsClaim)) (slots : List ℕ) (j : ℕ),
      raws.length ≤ slots.length →
      (∀ i, i < raws.length → slot (j + i) = slots.getD i 0) →
      (∀ i (hi : i < raws.length), SameStreams (pp (j + i)) (Hints.leanPcsStatementHints raws[i].2)) →
      SameStreams ((List.range' j raws.length).flatMap fun i => ("lean_pcs_raw_index", [gen ^ (B1.Digest.slotCells * slot i)]) :: pp i)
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
    · show SameStreams (("lean_pcs_raw_index", [gen ^ (B1.Digest.slotCells * slot j)]) :: pp j)
        (("lean_pcs_raw_index", [Hints.count (Prover.slotCells * s0)]) :: Hints.leanPcsStatementHints r.2)
      rw [e0, gen_pow_count']
      exact (SameStreams.refl [_]).append p0
    · have := hs (i + 1) (by simpa using hi)
      rwa [List.getD_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this
    · have := hp (i + 1) (by simpa using hi)
      rwa [List.getElem_cons_succ, ← Nat.add_assoc, Nat.add_right_comm] at this

/-- **From the counter `1`, a valid tree of `LpFrom` pops the honest pushes' raw leanPCS segment**, stream by stream: statement `i`'s slot the `i`-th of `slots`, its `verify_lean_pcs_statement` tree popping the hints of the `i`-th of `raws`. -/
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
  refine (lpFrom_popsS (pp := fun i => (raws[i]?.map fun r => Hints.leanPcsStatementHints r.2).getD [])
    (fun i hi t ht => ?_) h34 hn raws.length 0 t rets (by omega) hv' hT).trans
    (rawP_pushes_sameStreams raws slots 0 hlen (fun i hi => by rw [Nat.zero_add]; exact hslot i hi)
      fun i hi => ?_)
  · simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact hpp i hi t ht
  · simp only [Nat.zero_add, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    exact SameStreams.refl _

end
end LeanVM.Guest.B1.Main

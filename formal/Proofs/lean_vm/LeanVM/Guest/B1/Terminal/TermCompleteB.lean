/-
  LeanVM.Guest.B1.Terminal.TermCompleteB

  **`check_opening_terminal` is complete, placed, within a bound** (`CompleteAtB`): its frame, its
  three buffers (`103` words) and its callees' bounds, before the memory.
-/

module

public import LeanVM.Guest.B1.Terminal.KidsDepB
import LeanVM.Guest.B1.Ring.CompleteB
public import LeanVM.Core.Memory.LoopPre
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.LitRef
public import LeanVM.Guest.B1.Terminal.TermKids
public import LeanVM.Guest.B1.Eq.RsPlaced
import LeanVM.Guest.B1.Terminal.EqPrefixIn
import LeanVM.Guest.B1.Terminal.HoldsOf
import LeanVM.Guest.B1.Eq.EqPrefix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-!
## What the terminal's completeness proofs read from `TermPre` on one memory holding the caller's  words.
-/

/-!
# `check_opening_terminal`, its data fixed

The honest direction of `MeaningTerminal` (`check_opening_terminal_completeAtBWE`) has these
hypotheses:

* `hpre`: `TermPre` (what `verify_sub` establishes, soundness's precondition) on every memory
  holding the caller's words `Lin` (defined below `2^κ`);
* `hreg`: the words it reads lie in `Lin` (`TermRegion`: the bus point, the tables' point of
  `nc` words, `g^nc` being its argument `g_zc_n`, the base `kappa_base`, the columns' offsets, the
  nibble shares at `g_squares·g^34`, the outputs' and the ring switch's points, the coefficients,
  the terminal point and its complements);
* `hbus`: the bus point has at most `34` coordinates, so its prefix chain (`|bus.point| + 1` words)
  fits the guest's `35`-word buffer (`TermPre` allows `40`);
* `hfin`: the WHIR terminal equation `(inner + basis(x))·residual = target`, `MeaningTerminal`'s
  conclusion;
* `6 ≤ κ`: the memory is defined below `64`, where `eq_prefix_chain`'s range checks read.

The data that do not depend on the memory (the tables' point `chis`, the lengths) come from one
memory holding `Lin`, as do the facts about them the callees' completeness and the honest buffers
(`termOwn`) need; without such a memory the statement is empty.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding gpow
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

theorem readsAt_transfer {rd rd' : Reader} {L : Main.Layout} (h : MemL rd L) (h' : MemL rd' L)
    {b : ℕ} {xs : List E} (hr : ReadsAt rd (ofK (addressOfIndex b)) xs)
    (hreg : ∀ k < xs.length, RegionL L (b + k)) : ReadsAt rd' (ofK (addressOfIndex b)) xs :=
        fun k hk =>
  ⟨(hr k hk).1, by
    rw [Main.addr_ofK, ← Main.memL_agree h h' _ (hreg k hk), ← Main.addr_ofK]; exact (hr k hk).2⟩

end
end LeanVM.Guest.B1.VerifySub

/-!
# `check_opening_terminal`, within a bound

`check_opening_terminal` is complete, placed (the honest
direction of `MeaningTerminal`, its hypotheses above), with the size at most

  `fs fn_idx% «check_opening_terminal» + 103 + 3·Beqc
    + (fs fn_idx% «selector_tables» + 512) + N_COMMITTED_COLS·Bcs + (fs fn_idx% «ring_switch_weight» + termRswChain + Brs)`

(`completeAt_flatDepRBPR`, the callees within `termBs`, `termKids_completeB`). The pure callees'
words are fs-generic hypotheses, in the forms the words certificates give at `Deployed.fs`:

* `hEqc`: `eq_prefix_chain` within `Beqc` (`TotalLe`, constant), three calls;
* `hCsF`: each `column_selector__L{κ}`, `κ < 32`, has its frame within `Bcs` (it has no buffer and
  no callee: `cs_completeAtB`), one call per committed column;
* `hrs`: `rs_eq_run`'s callees' words and its own on at most `34` coordinates within `Brs` (`RsBound`; it has no words
  certificate), through `ring_switch_weight` (`rsw_completeAtB`, its bound's chain term `64·(τ + 7) ≤ termRswChain` a slack);
* `selector_tables` within its frame and buffer (`selector_tables_completeAtB`: `512`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding gpow
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## The callees within their bounds -/

/-- **A prefix chain, complete, placed, within `Beqc`**, `eq_prefix_chain`'s
words at most `Beqc`. -/
theorem eqc_kid_completeB (κ : ℕ) (hκ : 6 ≤ κ) {b ba bb : ℕ} {s : E} {as bs : List E} {cg : E}
    {L : Main.Layout} (hn : as.length ≤ 40) (hbs : bs.length = as.length) (hcg : cg = gen ^ as.length)
    (hrd : ∀ rd, LowDef κ rd → MemL rd L → ReadsAt rd (ofK (addressOfIndex ba)) as ∧ ReadsAt rd (ofK (addressOfIndex bb)) bs)
    (hR : ∀ i, (ba ≤ i ∧ i < ba + as.length) ∨ (bb ≤ i ∧ i < bb + as.length) → RegionL L i)
    {Beqc : ℕ} (hEqc : TotalLe coreProgram fs fn_idx% «eq_prefix_chain» fun _ => Beqc) :
    CompleteAtB fs cert κ fn_idx% «eq_prefix_chain» ((b, eqPrefixW s as bs) :: L)
      [ofK (addressOfIndex b), s, ofK (addressOfIndex ba), ofK (addressOfIndex bb), cg]
          (Returns []) Beqc := by
  refine (completeAtDTB_of_relIn eqc_pure List.mem_cons_self
    (fun rd t rets' hn hv hb => hEqc rd t _ rets' hn hv hb) fun rd hl hm => ?_).toCompleteAtB
  have hm0 : ReadsAt rd (ofK (addressOfIndex b)) (eqPrefixW s as bs) := hm (b, _) List.mem_cons_self
  have hmL : MemL rd L := fun q hq => hm q (List.mem_cons_of_mem _ hq)
  obtain ⟨ha, hb⟩ := hrd rd hl hmL
  subst hcg
  refine eqc_relIn hn (fun i hi => ?_) ((eq_prefix_chain_holds rd _ _).mpr
    ⟨rfl, low_rc hκ hl hn, as.length, by omega, rfl, as, bs, rfl, hbs, ha, hb, fun j hj => ?_⟩)
  · rcases hi with hi | hi
    · exact regionL_head hi.1 (by rw [eqChain_length]; omega)
    · exact regionL_cons _ (hR i hi)
  · have := hm0 j (by rw [eqChain_length]; omega)
    simpa [eqPrefixW] using this

/-- **`ring_switch_weight`'s chain under the terminal**: at most `64·(count + 1)` words, `count = τ + 7 ≤ 34`, what
the terminal's bounds restate as `lit% termRswChain`. -/
def termRswChain : ℕ := 64 * 35

/-- **The terminal's callees' bounds**: the three prefix chains `Beqc`,
`selector_tables` its frame and buffers, each column selector `Bcs`,
`ring_switch_weight` its frame, its chain (`64·35`) and `rs_eq_run`'s `Brs`. -/
def termBs (fs : FnId → ℕ) (Beqc Bcs Brs : ℕ) : List ℕ :=
  [Beqc, Beqc, fs fn_idx% «selector_tables» + 512] ++
    List.replicate Tables.nCommittedCols Bcs ++ [fs fn_idx% «ring_switch_weight» + lit% termRswChain + Brs, Beqc]

theorem termBs_sum (fs : FnId → ℕ) (Beqc Bcs Brs : ℕ) :
    (termBs fs Beqc Bcs Brs).sum = 3 * Beqc +
      (fs fn_idx% «selector_tables» + 512) + Tables.nCommittedCols * Bcs +
        (fs fn_idx% «ring_switch_weight» + lit% termRswChain + Brs) := by
  simp only [termBs, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
    smul_eq_mul]
  omega

/-- **The terminal's callees are complete, placed, within `termBs`.** -/
theorem termKids_completeB (κ : ℕ) (hκ : 6 ≤ κ) (Lin : Main.Layout) (D : TermData) (b0 : ℕ)
    (hreg : ∀ i, TermRegion D.B D.zs.length D.chis.length D.τ D.ood.length i → RegionL Lin i)
    (hzl : D.zs.length ≤ 34) (hcl : D.chis.length ≤ 34) (hxl : D.x.length ≤ 32)
    (hτ : D.τ + 6 ≤ 34) (hrl : D.ringPoint.length = D.τ + 6)
    (hcf : D.coeffs.length = 64) (hgmu : D.gmu = gen ^ D.zs.length)
    (hgz : D.gzcn = gen ^ D.chis.length) (hgtau : D.gtau = gen ^ D.τ)
    (hKC : ∀ c < Tables.nCommittedCols, D.KC.getD c 0 < 32)
    (hOF : ∀ c < Tables.nCommittedCols, D.OF.getD c 0 < 2 ^ 32 ∧ 2 ^ D.KC.getD c 0 ∣ D.OF.getD c 0)
    (hrd : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd (ofK (addressOfIndex D.B.zeta)) D.zs ∧
      ReadsAt rd (ofK (addressOfIndex D.B.chi)) D.chis ∧
      ReadsAt rd (ofK (addressOfIndex D.B.pt1)) (p1Of D.x))
    (hodl : D.ood.length ≤ 32) (hgm : D.gm = gen ^ D.ood.length)
    (hrdO : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd (ofK (addressOfIndex D.B.oz)) D.ood)
    {Beqc Bcs Brs : ℕ} (hEqc : TotalLe coreProgram fs fn_idx% «eq_prefix_chain» fun _ => Beqc)
    (hCsF : ∀ κ' < 32, fs (Tables.lName columnSelectorS κ') ≤ Bcs)
    (hrs : RsBound fs Brs) :
    KidsDepB fs cert κ (termKids Lin D b0) (termBs fs Beqc Bcs Brs) := by
  have hpl : (p1Of D.x).length = 40 := p1Of_length (by simp only [termPointCap]; omega)
  have hpt : (padPoint D.x).length = 40 := padPoint_length (by simp only [termPointCap]; omega)
  have hw64 : slotW = gen ^ 6 := word_two_pow (a := 6) (by decide)
  unfold termKids termBs
  refine KidsDepB.append (KidsDepB.append ?_ ?_) ?_
  · refine ⟨fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩, fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩,
      fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩, trivial⟩
    · exact eqc_kid_completeB κ hκ (by omega) (by simp; omega) hgmu
        (fun rd hl hm => ⟨(hrd rd hl hm).1, readsAt_take (hrd rd hl hm).2.2 _⟩)
        (fun i hi => hreg i (by rcases hi with hi | hi <;> term_region)) hEqc
    · exact eqc_kid_completeB κ hκ (by omega) (by simp; omega) hgz
        (fun rd hl hm => ⟨(hrd rd hl hm).2.1, readsAt_take (hrd rd hl hm).2.2 _⟩)
        (fun i hi => hreg i (by rcases hi with hi | hi <;> term_region)) hEqc
    · exact ((Tables.selector_tables_completeAtB fs cert κ _ _ _ _ (by simp [pt32]; omega)
        (by simp [pt132]; omega)).toCompleteAtB).mono le_rfl (by simp)
  · have h : KidsDepB fs cert κ ((List.range Tables.nCommittedCols).map (selKid D))
        (List.replicate ((List.range Tables.nCommittedCols).map (selKid D)).length Bcs) := by
      refine kidsDepB_replicate fun k hk pv => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hk
      rw [List.mem_range] at hc
      refine ⟨fun ht => ?_, fun _ => (hrs.1 _).trans (hCsF _ (hKC c hc))⟩
      have hst : Tables.stOut D.B.pt D.B.pt1 (pt32 D.x) (pt132 D.x) (stRes pv).1 (stRes pv).2 :=
        @of_decide_eq_true _ (Classical.propDecidable _) ht
      obtain ⟨ese, h1, h2⟩ := hst
      have hL : (selKid D c pv).Lin =
          csLin D.B.pt D.B.pt1 ese (D.B.gsq + 34) (pt32 D.x) (pt132 D.x) := by
        show @ite _ _ (Classical.propDecidable _) _ _ = _
        rw [@ite_pos' _ _ (Classical.propDecidable _) _ _ ⟨ese, h1, h2⟩, h2]; rfl
      have ha : (selKid D c pv).args = [gen ^ D.OF.getD c 0, ofK (addressOfIndex ese), ofK
          (addressOfIndex (D.B.gsq + 34))] := by
        show [_, (stRes pv).1.getD 0 0, _] = _
        rw [h1]; rfl
      rw [hL, ha]
      exact (cs_completeAtB κ (by omega) (hKC c hc) (hOF c hc).1 (hOF c hc).2
        (by simp [pt32]; omega) (by simp [pt132]; omega)).mono le_rfl (hCsF _ (hKC c hc))
    rwa [List.length_map, List.length_range] at h
  · refine ⟨fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩,
      fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩, trivial⟩
    · have e2 : D.gtau * slotW = gen ^ (D.τ + 6) := by rw [hgtau, hw64, ← pow_add]
      show CompleteAtB fs cert κ fn_idx% «ring_switch_weight» _
        [ofK (addressOfIndex D.B.zv), ofK (addressOfIndex D.B.pt1), ofK (addressOfIndex D.B.ct),
          D.gtau * slotW] _ _
      rw [e2]
      exact (rsw_completeAtB κ (by omega) hrl (by simp; omega) hcf hrs).mono le_rfl
        (by omega)
    · exact eqc_kid_completeB κ hκ (by omega) (by simp; omega) hgm
        (fun rd hl hm => ⟨hrdO rd hl hm, readsAt_take (hrd rd hl hm).2.2 _⟩)
        (fun i hi => hreg i (by rcases hi with hi | hi <;> term_region)) hEqc

/-! ## The terminal -/

/-- The terminal's bound. -/
def termBound (fs : FnId → ℕ) (Beqc Bcs Brs : ℕ) : ℕ :=
  fs fn_idx% «check_opening_terminal» + 103 + 3 * Beqc +
    (fs fn_idx% «selector_tables» + 512) + Tables.nCommittedCols * Bcs +
      (fs fn_idx% «ring_switch_weight» + lit% termRswChain + Brs)

end
end LeanVM.Guest.B1.VerifySub

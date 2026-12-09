/-
  LeanVM.Guest.B1.Terminal.TermCompleteB

  **`check_opening_terminal` is complete, placed, within a bound** (`CompleteAtB`): its frame, its
  five buffers (`177` words) and its 101 callees' bounds, before the memory.
-/

module

public import LeanVM.Guest.B1.Terminal.KidsDepB
import LeanVM.Guest.B1.Ring.CompleteB
public import LeanVM.Guest.Memory.LoopPre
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
memory holding `Lin`, as do the facts about them the callees' completeness and the
honest buffers (`termOwn`) need (`TermFacts`); without such a memory the statement is empty.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding gpow
open LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

theorem readsAt_transfer {rd rd' : Reader} {L : Main.Layout} (h : MemL rd L) (h' : MemL rd' L)
    {b : ℕ} {xs : List E} (hr : ReadsAt rd (ofK (addressOfIndex b)) xs)
    (hreg : ∀ k < xs.length, RegionL L (b + k)) : ReadsAt rd' (ofK (addressOfIndex b)) xs :=
        fun k hk =>
  ⟨(hr k hk).1, by
    rw [Main.addr_ofK, ← Main.memL_agree h h' _ (hreg k hk), ← Main.addr_ofK]; exact (hr k hk).2⟩

/-- **The facts about the terminal's data** its callees' completeness (`termKids_completeB`,
`termKids_regions`, `termKids_mem`) and its honest buffers read. -/
structure TermFacts (κ : ℕ) (Lin : Main.Layout) (D : TermData) : Prop where
  own : List.Forall₂ (fun c s => c.length ≤ s) (termOwn D) [35, 35, 35, 41, 31]
  reg : ∀ i, TermRegion D.B D.zs.length D.chis.length D.τ D.ood.length i → RegionL Lin i
  zl : D.zs.length ≤ 34
  cl : D.chis.length ≤ 34
  xl : D.x.length ≤ 32
  τl : D.τ + 6 ≤ 34
  ol : D.outPt.length = D.τ + 6
  rl : D.ringPoint.length = D.τ + 6
  cf : D.coeffs.length = 64
  gmu : D.gmu = gen ^ D.zs.length
  gz : D.gzcn = gen ^ D.chis.length
  glm : D.glm = gen ^ D.m
  gtau : D.gtau = gen ^ D.τ
  m1 : 1 ≤ D.m
  m : D.m ≤ 32
  KC : ∀ c < Tables.nCommittedCols, D.KC.getD c 0 < 31
  OF : ∀ c < Tables.nCommittedCols, D.OF.getD c 0 < 2 ^ 32 ∧ 2 ^ D.KC.getD c 0 ∣ D.OF.getD c 0
  rd : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd (ofK (addressOfIndex D.B.zeta)) D.zs ∧
    ReadsAt rd (ofK (addressOfIndex D.B.chi)) D.chis ∧
    ReadsAt rd (ofK (addressOfIndex D.B.zv)) D.outPt ∧ ReadsAt rd (ofK (addressOfIndex D.B.pt1)) (p1Of D.x)
  odl : D.ood.length ≤ 30
  gm : D.gm = gen ^ D.ood.length
  rdO : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd (ofK (addressOfIndex D.B.oz)) D.ood
  mem : ∀ b0 outs rd, LowDef κ rd → MemL rd (bufL b0 [35, 35, 35, 41, 31] (termOwn D)) → MemL rd Lin →
    MemL rd (outsL (kidsAt (termKids Lin D b0) [] outs) outs) →
    MemL rd (Kid.lins (kidsAt (termKids Lin D b0) [] outs))

end
end LeanVM.Guest.B1.VerifySub

/-!
# `check_opening_terminal`, within a bound

`check_opening_terminal` is complete, placed (the honest
direction of `MeaningTerminal`, its hypotheses above), with the size at most

  `fs fn_idx% «check_opening_terminal» + 177 + 4·Beqc + (32·K15 + fs "check_opening_terminal_loop0")
    + (fs fn_idx% «selector_tables» + 512) + 94·Bcs + (fs fn_idx% «ring_switch_weight» + termRswChain + Brs)`

(`completeAt_flatDepRBPR`, the callees within `termBs`, `termKids_completeB`). The pure callees'
words are fs-generic hypotheses, in the forms the words certificates give at `B2C.fs`:

* `hEqc`: `eq_prefix_chain` within `Beqc` (`TotalLe`, constant; its certificate: `184`), four calls;
* `hL15`: `check_opening_terminal_loop0`'s run within `K15` per unit of its end's exponent and its
  one phantom frame (`TotalLeOn … LoopPre`, as `Count.wSKt_totalLeOn`; its certificate: `19`); its
  end is `g^m`, `m ≤ 32`, so `32·K15` and its frame (its frame alone when skipped, `m = 1`);
* `hCsF`: each `column_selector__L{κ}`, `κ < 31`, has its frame within `Bcs` (it has no buffer and
  no callee: `cs_completeAtB`), `94` calls;
* `hrs`: `rs_eq_run`'s callees' words and its own on at most `34` coordinates within `Brs` (`RsBound`; it has no words
  certificate), through `ring_switch_weight` (`rsw_completeAtB`, its bound's chain term `64·(τ + 7) ≤ termRswChain` a slack);
* `selector_tables` within its frame and buffer (`selector_tables_completeAtB`: `512`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol
open LeanVM.Protocol.Verifier hiding gpow
open LeanVM.Guest.Memory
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
    CompleteAtB fs cert κ fn_idx% «eq_prefix_chain» ((b, eqChain s as bs) :: L)
      [ofK (addressOfIndex b), s, ofK (addressOfIndex ba), ofK (addressOfIndex bb), cg]
          (Returns []) Beqc := by
  refine (completeAtDTB_of_relIn eqc_pure List.mem_cons_self
    (fun rd t rets' hn hv hb => hEqc rd t _ rets' hn hv hb) fun rd hl hm => ?_).toCompleteAtB
  have hm0 : ReadsAt rd (ofK (addressOfIndex b)) (eqChain s as bs) := hm (b, _) List.mem_cons_self
  have hmL : MemL rd L := fun q hq => hm q (List.mem_cons_of_mem _ hq)
  obtain ⟨ha, hb⟩ := hrd rd hl hmL
  subst hcg
  refine eqc_relIn hn (fun i hi => ?_) ((eq_prefix_chain_holds rd _ _).mpr
    ⟨rfl, low_rc hκ hl hn, as.length, by omega, rfl, as, bs, rfl, hbs, ha, hb, fun j hj => ?_⟩)
  · rcases hi with hi | hi
    · exact regionL_head hi.1 (by rw [eqChain_length]; omega)
    · exact regionL_cons _ (hR i hi)
  · have := hm0 j (by rw [eqChain_length]; omega)
    simpa [eqChain] using this

/-- **The public input's chain's loop, complete, placed, within `m·K15` and its frame**,
`check_opening_terminal_loop0`'s run's words at most `K15` per unit of its
end's exponent and its
one phantom frame. -/
theorem l15_kid_completeB (κ : ℕ) {b bp m : ℕ} {rm glm : E} {ps : List E} {L : Main.Layout}
    (hm2 : 2 ≤ m) (hmo : m < 2 ^ 64 - 1) (hglm : glm = gen ^ m) (hps : m ≤ ps.length)
    (hrd : ∀ rd, LowDef κ rd → MemL rd L → ReadsAt rd (ofK (addressOfIndex bp)) ps)
    (hR : ∀ i, bp ≤ i ∧ i < bp + m → RegionL L i) {K15 : ℕ}
    (hL15 : TotalLeOn coreProgram fs fn_idx% «check_opening_terminal_loop0» LoopPre
      fun a => logG (a.getD 1 0) * K15 + fs fn_idx% «check_opening_terminal_loop0») :
    CompleteAtB fs cert κ fn_idx% «check_opening_terminal_loop0» ((b, piW rm ps m) :: L)
      [word 2 0, glm, ofK (addressOfIndex b), ofK (addressOfIndex bp)] (Returns [])
      (m * K15 + fs fn_idx% «check_opening_terminal_loop0») := by
  have hpre : LoopPre [word 2 0, glm, ofK (addressOfIndex b), ofK (addressOfIndex bp)] :=
    ⟨1, m, by show word 2 0 = _; rw [word_gen, ← gen_pow_eq_ofK, pow_one],
      by show glm = _; rw [hglm, gen_pow_eq_ofK], by omega, hmo⟩
  have hlog : logG glm = m := by rw [hglm, gen_pow_eq_ofK, logG_spec hmo]
  refine (completeAtDTB_of_relIn (B := m * K15 + fs fn_idx% «check_opening_terminal_loop0») l15_pure
      List.mem_cons_self
    (fun rd t rets' hn hv hb => le_of_le_of_eq (hL15 rd t _ rets' hn hpre hv hb)
      (by show logG glm * K15 + fs fn_idx% «check_opening_terminal_loop0» = m * K15 + fs
            fn_idx% «check_opening_terminal_loop0»; rw [hlog]))
    fun rd hl hm => ?_).toCompleteAtB
  have hm0 : ReadsAt rd (ofK (addressOfIndex b)) (piW rm ps m) := hm (b, _) List.mem_cons_self
  have hmL : MemL rd L := fun q hq => hm q (List.mem_cons_of_mem _ hq)
  have hstep : ∀ k, 1 ≤ k → k < m →
      (piW rm ps m).getD (k + 1) 0 = (piW rm ps m).getD k 0 * (ps.take m).getD k 0 := by
    intro k hk1 hkm
    have e : (ps.take m).getD k 0 = ps.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, hkm]
    rw [piW_getD (by omega), piW_getD (by omega), ite_neg' (by omega), ite_neg' (by omega),
      Finset.prod_Ico_succ_top (by omega), e, mul_assoc]
  have h := l15_relIn (piW_length rm ps m) (by simp; omega) hm0 (readsAt_take (hrd rd hl hmL) m) hstep
    (R := RegionL ((b, piW rm ps m) :: L)) (fun i hi => by
      rcases hi with hi | hi
      · exact regionL_head hi.1 (by rw [piW_length]; omega)
      · exact regionL_cons _ (hR i hi)) (m - 2) 1 (by omega) le_rfl
  rw [← hglm, pow_one, ← word_gen] at h
  exact h

/-- **`ring_switch_weight`'s chain under the terminal**: at most `64·(count + 1)` words, `count = τ + 7 ≤ 34`, what
the terminal's bounds restate as `lit% termRswChain`. -/
def termRswChain : ℕ := 64 * 35

/-- **The terminal's callees' bounds**: the four prefix chains `Beqc`,
`check_opening_terminal_loop0` `32·K15` and its frame (its frame alone when skipped),
`selector_tables` its frame and buffers, each column selector `Bcs`,
`ring_switch_weight` its frame, its chain (`64·35`) and `rs_eq_run`'s `Brs`. -/
def termBs (fs : FnId → ℕ) (Beqc K15 Bcs Brs : ℕ) : List ℕ :=
  [Beqc, Beqc, (32 * K15 + fs fn_idx% «check_opening_terminal_loop0»), fs fn_idx% «selector_tables» + 512] ++
    List.replicate Tables.nCommittedCols Bcs ++ [Beqc, fs fn_idx% «ring_switch_weight» + lit% termRswChain + Brs, Beqc]

theorem termBs_sum (fs : FnId → ℕ) (Beqc K15 Bcs Brs : ℕ) :
    (termBs fs Beqc K15 Bcs Brs).sum = 4 * Beqc + (32 * K15 + fs
        fn_idx% «check_opening_terminal_loop0») +
      (fs fn_idx% «selector_tables» + 512) + 94 * Bcs + (fs fn_idx% «ring_switch_weight» + lit% termRswChain + Brs) := by
  simp only [termBs, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
    smul_eq_mul, Tables.nCommittedCols]
  omega

/-- **The terminal's callees are complete, placed, within `termBs`.** -/
theorem termKids_completeB (κ : ℕ) (hκ : 6 ≤ κ) (Lin : Main.Layout) (D : TermData) (b0 : ℕ)
    (hreg : ∀ i, TermRegion D.B D.zs.length D.chis.length D.τ D.ood.length i → RegionL Lin i)
    (hzl : D.zs.length ≤ 34) (hcl : D.chis.length ≤ 34) (hxl : D.x.length ≤ 32)
    (hτ : D.τ + 6 ≤ 34) (hol : D.outPt.length = D.τ + 6) (hrl : D.ringPoint.length = D.τ + 6)
    (hcf : D.coeffs.length = 64) (hgmu : D.gmu = gen ^ D.zs.length)
    (hgz : D.gzcn = gen ^ D.chis.length) (hglm : D.glm = gen ^ D.m) (hgtau : D.gtau = gen ^ D.τ)
    (_hm1 : 1 ≤ D.m) (hm : D.m ≤ 32) (hKC : ∀ c < Tables.nCommittedCols, D.KC.getD c 0 < 31)
    (hOF : ∀ c < Tables.nCommittedCols, D.OF.getD c 0 < 2 ^ 32 ∧ 2 ^ D.KC.getD c 0 ∣ D.OF.getD c 0)
    (hrd : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd (ofK (addressOfIndex D.B.zeta)) D.zs ∧
      ReadsAt rd (ofK (addressOfIndex D.B.chi)) D.chis ∧ ReadsAt rd (ofK (addressOfIndex D.B.zv))
          D.outPt ∧
      ReadsAt rd (ofK (addressOfIndex D.B.pt1)) (p1Of D.x))
    (hodl : D.ood.length ≤ 30) (hgm : D.gm = gen ^ D.ood.length)
    (hrdO : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd (ofK (addressOfIndex D.B.oz)) D.ood)
    {Beqc K15 Bcs Brs : ℕ} (hEqc : TotalLe coreProgram fs fn_idx% «eq_prefix_chain» fun _ => Beqc)
    (hL15 : TotalLeOn coreProgram fs fn_idx% «check_opening_terminal_loop0» LoopPre
      fun a => logG (a.getD 1 0) * K15 + fs fn_idx% «check_opening_terminal_loop0»)
    (hCsF : ∀ κ' < 31, fs (Tables.lName columnSelectorS κ') ≤ Bcs)
    (hrs : RsBound fs Brs) :
    KidsDepB fs cert κ (termKids Lin D b0) (termBs fs Beqc K15 Bcs Brs) := by
  have hpl : (p1Of D.x).length = 40 := p1Of_length (by simp only [termPointCap]; omega)
  have hpt : (padPoint D.x).length = 40 := padPoint_length (by simp only [termPointCap]; omega)
  have hw64 : word 64 0 = gen ^ 6 := word_two_pow (a := 6) (by decide)
  unfold termKids termBs
  refine KidsDepB.append (KidsDepB.append ?_ ?_) ?_
  · refine ⟨fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩, fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩,
      fun pv => ⟨fun ht => ?_, fun _ => (hrs.1 _).trans (Nat.le_add_left _ _)⟩,
      fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩, trivial⟩
    · exact eqc_kid_completeB κ hκ (by omega) (by simp; omega) hgmu
        (fun rd hl hm => ⟨(hrd rd hl hm).1, readsAt_take (hrd rd hl hm).2.2.2 _⟩)
        (fun i hi => hreg i (by rcases hi with hi | hi <;> term_region)) hEqc
    · exact eqc_kid_completeB κ hκ (by omega) (by simp; omega) hgz
        (fun rd hl hm => ⟨(hrd rd hl hm).2.1, readsAt_take (hrd rd hl hm).2.2.2 _⟩)
        (fun i hi => hreg i (by rcases hi with hi | hi <;> term_region)) hEqc
    · have hne : word 2 0 + D.glm ≠ 0 := by simpa using ht
      have hm2 : 2 ≤ D.m := by
        by_contra h
        apply hne
        rw [hglm, show D.m = 1 by omega, word_gen, pow_one]
        exact e_add_self _
      exact (l15_kid_completeB κ hm2 (by omega) hglm (by omega)
        (fun rd hl hm => (hrd rd hl hm).2.2.2)
        (fun i hi => hreg i (by term_region)) hL15).mono le_rfl
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) _)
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
      fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩,
      fun pv => ⟨fun _ => ?_, fun h => by simp at h⟩, trivial⟩
    · have e : D.gtau * word 64 0 = gen ^ D.outPt.length := by rw [hgtau, hw64, ← pow_add, hol]
      show CompleteAtB fs cert κ fn_idx% «eq_prefix_chain» _
        [ofK (addressOfIndex (b0 + 105)), word 1 0, ofK (addressOfIndex D.B.zv), ofK
            (addressOfIndex D.B.pt1),
          D.gtau * word 64 0] (Returns []) _
      exact eqc_kid_completeB κ hκ (by omega) (by simp; omega) e
        (fun rd hl hm => ⟨(hrd rd hl hm).2.2.1, readsAt_take (hrd rd hl hm).2.2.2 _⟩)
        (fun i hi => hreg i (by rcases hi with hi | hi <;> term_region)) hEqc
    · have e1 : ofK (addressOfIndex D.B.zv) * word 549755813888 0 = ofK (addressOfIndex (D.B.zv +
        39)) := by
        rw [show (549755813888 : ℕ) = 2 ^ 39 by norm_num, word_two_pow (by decide), ofK_addr_mul_gen_pow]
      have e2 : D.gtau * word 64 0 = gen ^ (D.τ + 6) := by rw [hgtau, hw64, ← pow_add]
      show CompleteAtB fs cert κ fn_idx% «ring_switch_weight» _
        [ofK (addressOfIndex D.B.zv) * word 549755813888 0, ofK (addressOfIndex D.B.pt1), ofK
            (addressOfIndex D.B.ct),
          D.gtau * word 64 0] _ _
      rw [e1, e2]
      exact (rsw_completeAtB κ (by omega) hrl (by simp; omega) hcf hrs).mono le_rfl
        (by omega)
    · exact eqc_kid_completeB κ hκ (by omega) (by simp; omega) hgm
        (fun rd hl hm => ⟨hrdO rd hl hm, readsAt_take (hrd rd hl hm).2.2.2 _⟩)
        (fun i hi => hreg i (by rcases hi with hi | hi <;> term_region)) hEqc

/-! ## The terminal -/

/-- The terminal's bound. -/
def termBound (fs : FnId → ℕ) (Beqc K15 Bcs Brs : ℕ) : ℕ :=
  fs fn_idx% «check_opening_terminal» + 177 + 4 * Beqc + (32 * K15 + fs
      fn_idx% «check_opening_terminal_loop0») +
    (fs fn_idx% «selector_tables» + 512) + 94 * Bcs + (fs fn_idx% «ring_switch_weight» + lit% termRswChain + Brs)

end
end LeanVM.Guest.B1.VerifySub

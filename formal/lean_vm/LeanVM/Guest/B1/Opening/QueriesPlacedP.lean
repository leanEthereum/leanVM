/-
  LeanVM.Guest.B1.Opening.QueriesPlacedP

  The loops of `opening_queries`, placed with their pops (`RelAtInP`): an iteration's frame holds
  its paths' runs, which the next iteration reads.
-/

module

import LeanVM.Guest.B1.Opening.QueriesPlaced5
public import LeanVM.Guest.B1.Opening.Level0Placed
public import LeanVM.Guest.B1.Main.RelAtInP
public import LeanVM.Guest.B1.Main.RelAtInE
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Value.FieldBits
public import LeanVM.Guest.B1.Opening.QueriesPlaced1
public import LeanVM.Guest.B1.Opening.QueriesPlacedD1
public import LeanVM.Guest.B1.Opening.QueriesMain
import LeanVM.Guest.B1.Opening.QueriesPlaced2
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring

/-!
# The loops, placed with their pops

An iteration's body is a run (`Run`) and its next call; its frame's own data is its walks' runs,
and the next iteration's region is this one's and those runs.

Every node satisfies a node predicate `Qn` given at each node from its honest data (`OqQ`).

* `relAtInCP_of_run`: a loop helper's iteration from its body's run (`relAtInPE_of_walk_loop`);
* `oqLoop_relAtInP_of_iter`: a loop from its iterations, iteration `j` loading from `Rj j`, its
  frames from `fp`, its last call's tail frame after them, then `d` words of callees an
  iteration;
* `oqIter0_relAtInCP`, `oqLoop0_relAtInP`: the deeper loop, a position an iteration;
* `oqIter1_relAtInCP`, `oqLoop1_relAtInP`: the level-0 loop, two positions an iteration, their
  rows' frames at the cursor.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {rd : Reader} {σ : Val}

/-! ## Guards -/

theorem gen_pow_guard {j N : ℕ} (hN : N < ordG) (hj : j + 1 ≤ N) :
    IsInK (gen ^ j * gen + gen ^ N) ∧ (gen ^ j * gen + gen ^ N ≠ 0 ↔ j + 1 < N) := by
  rw [← pow_succ]
  refine ⟨isInK_add (by rw [gen_pow_eq_ofK]; exact ofK_isInK _)
    (by rw [gen_pow_eq_ofK]; exact ofK_isInK _), ⟨fun h ↦ ?_, fun h he ↦ ?_⟩⟩
  · rcases Nat.lt_or_ge (j + 1) N with h' | h'
    · exact h'
    · exact absurd (by rw [show j + 1 = N by omega]; exact e_add_self _) h
  · have := gen_pow_inj (lt_of_lt_of_le (by omega) (le_of_lt hN)) hN (e_add_eq_zero_iff.mp he)
    omega

theorem one_add_gen_pow {N : ℕ} (hN : N + 1 < ordG) : (1 + gen ^ N ≠ 0 ↔ N ≠ 0) := by
  constructor
  · intro h hN0
    subst hN0
    exact h (by rw [pow_zero]; exact e_add_self 1)
  · intro hN0 h
    have h' : gen ^ 0 = gen ^ N := by rw [pow_zero]; exact e_add_eq_zero_iff.mp h
    have := gen_pow_inj (a := 0) (b := N) (by decide) (lt_trans (Nat.lt_succ_self N) hN) h'
    omega

/-! ## A position's region -/

theorem PosOk.mono {R R' : ℕ → Prop} {s : Oq} {cd n : ℕ} {queries tabs cap flags link : E}
    {lo : ℕ} {rounds : List FoldRound} {slot tie : ℕ} {w pw : QW} {ra prev bp : E}
    (H : PosOk rd R s cd n queries tabs cap flags link lo rounds slot tie w pw ra prev bp)
    (hR : ∀ i, R i → R' i) :
    PosOk rd R' s cd n queries tabs cap flags link lo rounds slot tie w pw ra prev bp :=
  { H with
    rq := fun off ho ↦ (H.rq off ho).mono hR
    rw := fun i hi ↦ (H.rw i hi).mono hR
    rl := ⟨H.rl.1.mono hR, H.rl.2.mono hR⟩
    rc := fun ht ↦ ⟨(H.rc ht).1.mono hR, (H.rc ht).2.1.mono hR, (H.rc ht).2.2.mono hR⟩
    rp := fun ht off ho ↦ (H.rp ht off ho).mono hR
    rt := fun e he ↦ (H.rt e he).mono hR }

/-! ## An iteration from its run -/

/-- A conditional call's events have no part its three events lack. -/
theorem filterMap_callIf {β : Type} {F : Ev → Option β} (h1 : ∀ c, F (.inK c) = none)
    (h2 : ∀ f a, F (.skip f a) = none) (h3 : ∀ f a r, F (.call f a r) = none) (σ : Val) (c : V)
    (f : FnId) (args : List V) :
    [Ev.inK c, if σ c = 0 then .skip f args else .call f args []].filterMap F = [] := by
  by_cases h : σ c = 0 <;> simp [h, h1, h2, h3]

theorem calls_callIf (σ : Val) (c : V) (f : FnId) (args : List V) :
    calls [Ev.inK c, if σ c = 0 then .skip f args else .call f args []] =
      [⟨f, args, [], decide (σ c ≠ 0)⟩] := by
  by_cases h : σ c = 0
  · rw [ite_pos' h, decide_eq_false (not_not.mpr h)]; rfl
  · rw [ite_neg' h, decide_eq_true h]; rfl

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A node predicate at `opening_queries`' nodes, from their honest data**: at the function's nodes; at a level-0
iteration's (`base = 1`) on a path holding on a memory, its two walks' values; at a deeper iteration's (`base = 0`),
its walk's values and its row's cells; at `opening_first`'s on a path holding on a memory, its walk's values; at a
level-0 row's and rows', their rows and leaf digests. -/
structure OqQ (Qn : FnId → Val → Prop) (s : Oq) (name loop first : FnId) : Prop where
  main : ∀ σ, Qn name σ
  loop1 : s.base = 1 → ∀ (rd : Reader) (σ : Val) (fl : Fn) (es : List Ev) (vs : List V) (WA WB : WV),
    coreProgram.find? loop = some fl → walk σ fl.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) →
    WA.s = s → WA.w.2.2.length = s.pd → WA.At σ true oqAa oqAa 26 (oqBd s oqAa + 4) (oqPv s oqAa) →
    WB.s = s → WB.w.2.2.length = s.pd → WB.At σ false (oqAb s) (oqAbt s) 28 (oqBd s oqAa + 4) (.n oqAa) →
    Qn loop σ
  loop0 : s.base = 0 → ∀ (σ : Val) (W : WV), W.s = s → W.w.2.2.length = s.pd → W.w.2.1.length = 2 * s.I →
    W.At σ true (oqA0 s) (oqA0 s) (oqDig s oqB0) (oqBd s (oqA0 s) + 4) (oqPv s (oqA0 s)) →
    (∀ j < s.I, σ (.n (oqB0 + j)) = E.ofLimbs (W.w.2.1.getD (2 * j) 0) (W.w.2.1.getD (2 * j + 1) 0)) →
    Qn loop σ
  first : s.base = 1 → ∀ (rd : Reader) (σ : Val) (ff : Fn) (es : List Ev) (vs : List V) (W : WV),
    coreProgram.find? first = some ff → walk σ ff.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) →
    W.s = s → W.w.2.2.length = s.pd → W.At σ true oqAf oqAf 15 (oqBd s oqAf + 4) (oqPv s oqAf) → Qn first σ
  row : ∀ z < l0Zeros, ∀ (τ : Val) (R : List K), l0Row z 2 τ = R →
    (τ (.n (l0Dig (l0K1 z 2))), τ (.n (l0Dig (l0K1 z 2) + 1))) = digestHalves (merkleLeafDigest R) →
    Qn (level0RowFns.getD z 1) τ
  rows : ∀ z < l0Zeros, ∀ (τ : Val) (R0 R1 : List K), l0Row z 3 τ = R0 →
    (τ (.n (l0Dig (l0K1 z 3))), τ (.n (l0Dig (l0K1 z 3) + 1))) = digestHalves (merkleLeafDigest R0) →
    l0Row z (l0B1 z) τ = R1 →
    (τ (.n (l0Dig (l0K1 z (l0B1 z)))), τ (.n (l0Dig (l0K1 z (l0B1 z)) + 1))) =
      digestHalves (merkleLeafDigest R1) → Qn (level0RowsFns.getD z 1) τ

/-- The predicate holding everywhere holds at `opening_queries`' nodes. -/
theorem oqQ_true {s : Oq} {name loop first : FnId} : OqQ (fun _ _ ↦ True) s name loop first := by
  constructor <;> intros <;> trivial

/-- **A loop helper's iteration, placed, from its body's run**: the body a run, its next call and
its return; no `HeapBuf`; its loads in the region `R` and the runs `Own` of its frame; its other
callees placed at the cursor; the next iteration's region within `R` and `Own`. -/
theorem relAtInCP_of_run (hP : coreProgram.Wf) {Qn : FnId → Val → Prop} {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hlp : coreProgram.loop f = true) {R Own Rt : ℕ → Prop}
    {A : List Stmt} {c : V} {nargs : List V}
    (hbody : fn.body = A ++ ([.callIf c f nargs] ++ [.ret []])) {es0 : List Ev}
    {pss : List (List Pop)} {ps0 : List Pop}
    (hrun : Run rd σ (InR fun i ↦ R i ∨ Own i) A es0 pss ps0) {args : List E}
    (hp : fn.params.map σ = args) (hK : IsInK (σ c)) {cs : List Call} (hcalls : calls es0 = cs)
    (hal : allocs σ es0 = []) (hald : allocDsts es0 = []) {fp cur Bt m N : ℕ}
    (haddr : ∀ q ∈ addrs es0, σ q.1 = ofK (Parameters.addressOfIndex (fp + cert f q.2)))
    (hown : ∀ i, Own i → ∃ q ∈ runs es0, fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2)
    (hk : ∀ R' : ℕ → Prop, (∀ i, R i ∨ Own i → R' i) →
      KidsFromInPE coreProgram fs cert rd σ Qn R' (fun _ ↦ False) cs pss cur N (fun _ ↦ False))
    (hRt : ∀ i, Rt i → R i ∨ Own i) {kn : List Pop}
    (htail : if σ c ≠ 0 then
        RelAtInCPE coreProgram fs cert rd Qn Rt (fun _ ↦ False) (fp + fs f) (cur + N) Bt m f
          (nargs.map σ) [] kn
      else Bt = fs (tailKey f) ∧ m = 0 ∧ kn = [])
    (hq : ∀ es vs, walk σ fn.body = .ret es vs → (∀ e ∈ es, e.Holds rd σ) → Qn f σ) :
    RelAtInCPE coreProgram fs cert rd Qn R (fun _ ↦ False) fp cur (fs f + Bt) (N + m) f args []
      (ps0 ++ kn) := by
  let T : List Ev := [Ev.inK c, if σ c = 0 then .skip f nargs else .call f nargs []]
  have full := hrun.append (Run.callIf hK f nargs kn)
  have hw : walk σ fn.body = .ret (es0 ++ T) [] := by
    rw [hbody, ← List.append_assoc]; exact full.ret []
  have eal : allocs σ (es0 ++ T) = [] := by
    show (es0 ++ T).filterMap (Ev.alloc? σ) = []
    rw [List.filterMap_append, show es0.filterMap (Ev.alloc? σ) = [] from hal,
      filterMap_callIf (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  have eald : allocDsts (es0 ++ T) = [] := by
    show (es0 ++ T).filterMap Ev.allocDst? = []
    rw [List.filterMap_append, show es0.filterMap Ev.allocDst? = [] from hald,
      filterMap_callIf (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    rfl
  have eaddr : addrs (es0 ++ T) = addrs es0 := by
    show (es0 ++ T).filterMap Ev.addr? = es0.filterMap Ev.addr?
    rw [List.filterMap_append,
      filterMap_callIf (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl), List.append_nil]
  have eruns : runs (es0 ++ T) = runs es0 := by
    show (es0 ++ T).filterMap Ev.run? = es0.filterMap Ev.run?
    rw [List.filterMap_append,
      filterMap_callIf (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl), List.append_nil]
  have hc : calls (es0 ++ T) = cs ++ [⟨f, nargs, [], decide (σ c ≠ 0)⟩] := by
    rw [calls_append', hcalls, calls_callIf]
  have hownD : ∀ bufs i, Own i → ownData cert fp cur f bufs (es0 ++ T) i :=
    fun _ i hi ↦ Or.inr (by rw [eruns]; exact hown i hi)
  have h := relAtInPE_of_walk_loop (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (Q := Qn) hP (R := R) (D := fun _ ↦ False) (Dk := fun _ ↦ False) (Rt := Rt) (Dt := fun _ ↦ False)
    (fp := fp) (c := cur) (Bt := Bt) (m := m) (N := N) (pss := pss) (pt := kn)
    hf hlp hp hw rfl full.holds hc ?_ (by rw [eald, eal]; rfl)
    (fun q hq ↦ haddr q (by rwa [eaddr] at hq))
    (by rw [eal, List.sum_nil, Nat.add_zero]
        exact hk _ fun i hi ↦ hi.elim Or.inl fun h ↦ Or.inr (hownD _ i h))
    (fun i hi ↦ (hRt i hi).elim Or.inl fun h ↦ Or.inr (Or.inl (hownD _ i h)))
    (fun A hA ↦ ?_) (fun _ h ↦ h.elim) full.pops (hq _ _ hw full.holds)
  · simpa [eal] using h
  · rw [eal, List.sum_nil, Nat.add_zero]
    by_cases ht : σ c ≠ 0
    · rw [ite_pos' ht] at htail
      simp only [decide_eq_true ht, ↓reduceIte, List.map_nil]
      exact htail
    · rw [ite_neg' ht] at htail
      simp only [decide_eq_false ht, Bool.false_eq_true, ↓reduceIte]
      exact htail
  · obtain ⟨p, off, ⟨i, hi, hRi⟩, rfl⟩ := full.loads A hA
    exact ⟨i, hi, hRi.elim (fun h ↦ Or.inr (Or.inl h)) fun h ↦ Or.inl (hownD _ i h)⟩

/-! ## A loop from its iterations -/

/-- **A loop of `opening_queries`, placed, with its pops**, from its iterations: entered at `g^0`,
its frames at `fp`, its last call's tail frame after them, then `d` words of callees an iteration;
iteration `j` loads from `Rj j` and pops `it j` before its tail's entries. -/
theorem oqLoop_relAtInP_of_iter (fs : FnId → ℕ) (cert : FnId → V → ℕ) {Qn : FnId → Val → Prop}
    {loop : FnId}
    {Rj : ℕ → ℕ → Prop} {fp N : ℕ} (hN : N < ordG) (hN0 : 0 < N) {rest : List E} (d : ℕ)
    (it : ℕ → List Pop)
    (hit : ∀ {Bt m : ℕ} {kn : List Pop}, ∀ j < N, IsInK (gen ^ j * gen + gen ^ N) →
      (if gen ^ j * gen + gen ^ N ≠ 0 then
        RelAtInCPE coreProgram fs cert rd Qn (Rj (j + 1)) (fun _ => False)
          (fp + j * fs loop + fs loop) (fp + (N * fs loop + fs (tailKey loop)) + j * d + d) Bt m
          loop (gen ^ j * gen :: gen ^ N :: rest) [] kn
      else Bt = fs (tailKey loop) ∧ m = 0 ∧ kn = []) →
      RelAtInCPE coreProgram fs cert rd Qn (Rj j) (fun _ => False) (fp + j * fs loop)
        (fp + (N * fs loop + fs (tailKey loop)) + j * d) (fs loop + Bt) (d + m) loop
        (gen ^ j :: gen ^ N :: rest) [] (it j ++ kn)) :
    RelAtInPE coreProgram fs cert rd Qn (Rj 0) (fun _ => False) fp
      (N * fs loop + fs (tailKey loop) + N * d) loop
      (gen ^ 0 :: gen ^ N :: rest) [] ((List.range N).flatMap it) := by
  set B := N * fs loop + fs (tailKey loop) with hB
  suffices h : ∀ n j, j + n + 1 = N → RelAtInCPE coreProgram fs cert rd Qn (Rj j) (fun _ => False)
      (fp + j * fs loop) (fp + B + j * d) ((N - j) * fs loop + fs (tailKey loop)) ((N - j) * d) loop
      (gen ^ j :: gen ^ N :: rest) [] ((List.range' j (n + 1)).flatMap it) by
    have := h (N - 1) 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero, show N - 1 + 1 = N by omega,
      ← List.range_eq_range'] at this
    exact this.relAtInPE
  intro n
  induction n with
  | zero =>
    intro j hj
    obtain ⟨hK, hne⟩ := gen_pow_guard (j := j) hN (by omega)
    have := hit (Bt := fs (tailKey loop)) (m := 0) (kn := []) j (by omega) hK
      (by
        split
        · next h => exact absurd (hne.mp h) (by omega)
        · exact ⟨rfl, rfl, rfl⟩)
    rw [show (N - j) * fs loop + fs (tailKey loop) = fs loop + fs (tailKey loop) by
        rw [show N - j = 1 by omega, Nat.one_mul],
      show (N - j) * d = d + 0 by rw [show N - j = 1 by omega, Nat.one_mul, Nat.add_zero],
      show (List.range' j (0 + 1)).flatMap it = it j ++ [] by simp]
    exact this
  | succ n ih =>
    intro j hj
    obtain ⟨hK, hne⟩ := gen_pow_guard (j := j) hN (by omega)
    have ht := ih (j + 1) (by omega)
    rw [show fp + (j + 1) * fs loop = fp + j * fs loop + fs loop by ring,
      show fp + B + (j + 1) * d = fp + B + j * d + d by ring, pow_succ] at ht
    have := hit (Bt := (N - (j + 1)) * fs loop + fs (tailKey loop)) (m := (N - (j + 1)) * d) j
      (by omega) hK
      (by
        split
        · exact ht
        · next h => exact absurd (hne.mpr (by omega)) h)
    rw [show (N - j) * fs loop + fs (tailKey loop) =
        fs loop + ((N - (j + 1)) * fs loop + fs (tailKey loop)) by
        rw [show N - j = N - (j + 1) + 1 by omega]; ring,
      show (N - j) * d = d + (N - (j + 1)) * d by
        rw [show N - j = N - (j + 1) + 1 by omega]; ring,
      List.range'_succ, List.flatMap_cons]
    exact this

/-- A frame run's words: `L` from the cell of `r` in the frame at `fp`. -/
def runCells (cert : FnId → V → ℕ) (f : FnId) (fp : ℕ) (r : V) (L : ℕ) (i : ℕ) : Prop :=
  fp + cert f r ≤ i ∧ i < fp + cert f r + L

theorem inR_runCells {f : FnId} {fp : ℕ} {r : V} {L off : ℕ} (h : off < L) :
    InR (runCells cert f fp r L) (ofK (Parameters.addressOfIndex (fp + cert f r))) off :=
  inR_ofK ⟨by omega, by omega⟩

/-! ## The deeper loop -/

theorem oqNextT_eq (g : ℕ) (name : FnId) :
    oqNextT g name = [.callIf (.n (g + 2)) name (oqNextArgs g)] ++ [.ret []] := rfl

/-- **A deeper iteration, placed, with its pops**: the position's slot, row and siblings, then its
tail's `kn` (`[]` after the last). Its run is at its frame's cell of the leaf's digest; the next
iteration loads from the region and that run. -/
theorem oqIter0_relAtInCP (hP : coreProgram.Wf) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {s : Oq}
    (hs : s.RowShape) (hb0 : s.base = 0) (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24)
    {loop : FnId} {fl : Fn} (hfl : coreProgram.find? loop = some fl)
    (hpl : fl.params = oqLoopParams) (hbl : fl.body = oqLoop0T s loop)
    (hlp : coreProgram.loop loop = true) {Qn : FnId → Val → Prop} {name first : FnId}
    (hQ : OqQ Qn s name loop first) {κ : ℕ} (hl : LowDef κ rd) (hκ : 8 ≤ κ) {n cd : ℕ}
    (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) {R Rt : ℕ → Prop} {fp c Bt m j : ℕ}
    {N links queries zeros coefs tabs cap flags : E} {rounds : List FoldRound} {slot tie : ℕ}
    {w pw : QW} {prev bp : E}
    (H : PosOk rd R s cd n queries tabs cap flags (links * gen ^ j) 0 rounds slot tie w pw
      (ofK (Parameters.addressOfIndex (fp + cert loop (.n (oqDig s oqB0))))) prev bp)
    (hrl : rounds.length = s.folds) (hrow : w.2.1.length = rowLen s.base s.folds)
    (hR : RoundsAt rd coefs rounds) (hRc : ∀ l < 2 * s.folds, InR R coefs l)
    (hRt : ∀ i, Rt i → R i ∨
      runCells cert loop fp (.n (oqDig s oqB0)) (4 * s.pd + oqNpw s + 3) i)
    (hK : IsInK (gen ^ j * gen + N)) {kn : List Pop}
    (htail : if gen ^ j * gen + N ≠ 0 then
      RelAtInCPE coreProgram fs cert rd Qn Rt (fun _ => False) (fp + fs loop) c Bt m loop
        [gen ^ j * gen, N, links, queries, gen ^ (n - 1), zeros, coefs, tabs, cap, flags] [] kn
      else Bt = fs (tailKey loop) ∧ m = 0 ∧ kn = []) :
    RelAtInCPE coreProgram fs cert rd Qn R (fun _ => False) fp c (fs loop + Bt) m loop
      [gen ^ j, N, links, queries, gen ^ (n - 1), zeros, coefs, tabs, cap, flags] []
      (("merkle_slots", [gen ^ slot, gen ^ tie]) :: oqRowE s w.2.1 :: oqSibsE s.pd w.2.2 ++ kn) := by
  set ra := ofK (Parameters.addressOfIndex (fp + cert loop (.n (oqDig s oqB0)))) with hra
  set Own := runCells cert loop fp (.n (oqDig s oqB0)) (4 * s.pd + oqNpw s + 3) with hOwn
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, ∀ v : V, σ v = oqIter0F s
      [gen ^ j, N, links, queries, gen ^ (n - 1), zeros, coefs, tabs, cap, flags]
      (slotV rd queries n slot tie) (oqD0 s rounds w)
      (posWV rd s cd tabs cap flags tie w pw ra prev bp) v.idx := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨hpar, hrun, hcalls, hal, hald, haddrs, hruns, hraσ, g2, g4, hat, hrowv⟩ :=
    oqIter0_run hs hb0 hpd hpd24 hl hκ hn hcd H hrl hrow hR hRc Own
      (fun off ho ↦ inR_runCells ho) hσ
  have hq : Qn loop σ := hQ.loop0 hb0 σ _ rfl H.sibs_len
    (by show w.2.1.length = 2 * s.I; rw [hrow, rowLen, ite_neg' (by omega)]; rfl) hat hrowv
  have hbody : fl.body = oqLoop0A s ++ ([.callIf (.n (oqEnd s (oqA0 s) true + 2)) loop
      (oqNextArgs (oqEnd s (oqA0 s) true))] ++ [.ret []]) := by
    rw [hbl, oqLoop0T, oqNextT_eq]
  have hnargs : (oqNextArgs (oqEnd s (oqA0 s) true)).map σ =
      [gen ^ j * gen, N, links, queries, gen ^ (n - 1), zeros, coefs, tabs, cap, flags] := by
    have hp := hpar
    simp only [oqLoopParams, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hp
    obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
    simp only [oqNextArgs, List.range, List.range.loop, List.map_cons, List.map_nil, g4, h1, h2,
      h3, h4, h5, h6, h7, h8, h9]
  have h := relAtInCP_of_run (fs := fs) (cert := cert) hP hfl hlp hbody hrun (hpl ▸ hpar)
    (by rw [g2]; exact hK) hcalls hal hald (fp := fp) (cur := c) (Bt := Bt) (m := m) (N := 0)
    (Rt := Rt) (kn := kn)
    (fun q hq ↦ by
      rw [haddrs, List.mem_singleton] at hq
      subst hq
      exact hraσ)
    (fun i hi ↦ ⟨_, by rw [hruns]; exact List.mem_singleton_self _, hi.1, hi.2⟩)
    (fun _ _ ↦ ⟨rfl, fun _ h ↦ h⟩) hRt
    (by rw [g2, hnargs, Nat.add_zero]; exact htail) fun _ _ _ _ ↦ hq
  simpa using h

/-- **The deeper loop, placed, with its pops**: entered at `g^0`, its frames at `fp`, its last
call's tail frame after them; iteration `j` opens position `j`, its link `links·g^j`, its run in
its frame, and loads from `Rj j`, the next from that and the run. -/
theorem oqLoop0_relAtInP (hP : coreProgram.Wf) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {s : Oq}
    (hs : s.RowShape) (hb0 : s.base = 0) (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24)
    {loop : FnId} {fl : Fn} (hfl : coreProgram.find? loop = some fl)
    (hpl : fl.params = oqLoopParams) (hbl : fl.body = oqLoop0T s loop)
    (hlp : coreProgram.loop loop = true) {Qn : FnId → Val → Prop} {name first : FnId}
    (hQ : OqQ Qn s name loop first) {κ : ℕ} (hl : LowDef κ rd) (hκ : 8 ≤ κ) {n cd : ℕ}
    (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) {Rj : ℕ → ℕ → Prop} {fp N : ℕ} (hN : N < ordG)
    (hN0 : 0 < N) {links queries zeros coefs tabs cap flags : E} {rounds : List FoldRound}
    {slot tie : ℕ → ℕ} {W pw : ℕ → QW} {prev bp : ℕ → E}
    (H : ∀ j < N, PosOk rd (Rj j) s cd n queries tabs cap flags (links * gen ^ j) 0 rounds
      (slot j) (tie j) (W j) (pw j)
      (ofK (Parameters.addressOfIndex
        (fp + j * fs loop + cert loop (.n (oqDig s oqB0))))) (prev j) (bp j))
    (hrl : rounds.length = s.folds) (hrow : ∀ j < N, (W j).2.1.length = rowLen s.base s.folds)
    (hR : RoundsAt rd coefs rounds) (hRc : ∀ j < N, ∀ l < 2 * s.folds, InR (Rj j) coefs l)
    (hRj : ∀ j i, Rj (j + 1) i → Rj j i ∨
      runCells cert loop (fp + j * fs loop) (.n (oqDig s oqB0)) (4 * s.pd + oqNpw s + 3) i) :
    RelAtInPE coreProgram fs cert rd Qn (Rj 0) (fun _ => False) fp
      (N * fs loop + fs (tailKey loop) + N * 0) loop
      [gen ^ 0, gen ^ N, links, queries, gen ^ (n - 1), zeros, coefs, tabs, cap, flags] []
      ((List.range N).flatMap fun j ↦
        ("merkle_slots", [gen ^ slot j, gen ^ tie j]) :: oqRowE s (W j).2.1 ::
          oqSibsE s.pd (W j).2.2) :=
  oqLoop_relAtInP_of_iter fs cert hN hN0 0 _ fun j hj hK htail ↦
    oqIter0_relAtInCP hP fs cert hs hb0 hpd hpd24 hfl hpl hbl hlp hQ hl hκ hn hcd (H j hj) hrl
      (hrow j hj) hR (hRc j hj) (hRj j) hK (by simpa using htail)

/-! ## The level-0 loop -/

theorem getElem!_eq_getD {l : List FnId} {z : ℕ} (hz : z < l.length) : l[z]! = l.getD z 1 := by
  rw [getElem!_pos l z hz, List.getD_eq_getElem _ _ hz]

/-- **A level-0 iteration, placed, with its pops**: its two slots, its two rows (`l0RowPop`), its
two paths' siblings, then its tail's `kn`; its rows' frame at the cursor. Its runs are at its
frame's cells of the two leaf digests; the second path reads the first's run, the next iteration
both. -/
theorem oqIter1_relAtInCP (hP : coreProgram.Wf) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {s : Oq}
    (hb1 : s.base = 1) (hf6 : s.folds = 6) (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24)
    {loop : FnId} {fl : Fn} (hfl : coreProgram.find? loop = some fl)
    (hpl : fl.params = oqLoopParams) (hbl : fl.body = oqLoop1T s level0RowsFns loop)
    (hlp : coreProgram.loop loop = true) {Qn : FnId → Val → Prop} {name first : FnId}
    (hQ : OqQ Qn s name loop first) {κ : ℕ} (hl : LowDef κ rd) (hκ : 8 ≤ κ) {n cd : ℕ}
    (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) {R Rt : ℕ → Prop} {fp c Bt m j z : ℕ} (hz : z < l0Zeros)
    {N links queries coefs tabs cap flags : E} {rounds : List FoldRound}
    {slotA tieA slotB tieB : ℕ} {wA pwA wB : QW} {prevA bpA bpB : E}
    (HA : PosOk rd R s cd n queries tabs cap flags (links * gen ^ j * gen ^ j) 0 rounds slotA
      tieA wA pwA (ofK (Parameters.addressOfIndex (fp + cert loop (.n 26)))) prevA bpA)
    (HB : PosOk rd (fun i ↦ R i ∨ (runCells cert loop fp (.n 26) (4 * s.pd + oqNpw s + 3) i ∨
        runCells cert loop fp (.n 28) (4 * s.pd + oqNpw s + 3) i)) s cd n queries tabs cap flags
      (links * gen ^ j * gen ^ j) 1 rounds slotB tieB wB wA
      (ofK (Parameters.addressOfIndex (fp + cert loop (.n 28))))
      (ofK (Parameters.addressOfIndex (fp + cert loop (.n 26)))) bpB)
    (hrl : rounds.length = s.folds) (hrowA : wA.2.1.length = 64) (hrowB : wB.2.1.length = 64)
    (hzA : wA.2.1.take z = List.replicate z 0) (hzB : wB.2.1.take z = List.replicate z 0)
    (hR : RoundsAt rd coefs rounds) (hRc : ∀ l < 12, InR R coefs l)
    (hRt : ∀ i, Rt i → R i ∨ (runCells cert loop fp (.n 26) (4 * s.pd + oqNpw s + 3) i ∨
      runCells cert loop fp (.n 28) (4 * s.pd + oqNpw s + 3) i))
    (hK : IsInK (gen ^ j * gen + N)) {kn : List Pop}
    (htail : if gen ^ j * gen + N ≠ 0 then
      RelAtInCPE coreProgram fs cert rd Qn Rt (fun _ => False) (fp + fs loop)
        (c + fs (level0RowsFns.getD z 1)) Bt m loop
        [gen ^ j * gen, N, links, queries, gen ^ (n - 1), gen ^ z, coefs, tabs, cap, flags] [] kn
      else Bt = fs (tailKey loop) ∧ m = 0 ∧ kn = []) :
    RelAtInCPE coreProgram fs cert rd Qn R (fun _ => False) fp c (fs loop + Bt)
      (fs (level0RowsFns.getD z 1) + m) loop
      [gen ^ j, N, links, queries, gen ^ (n - 1), gen ^ z, coefs, tabs, cap, flags] []
      ([("merkle_slots", [gen ^ slotA, gen ^ tieA]), ("merkle_slots", [gen ^ slotB, gen ^ tieB])] ++
        [l0RowPop z wA.2.1, l0RowPop z wB.2.1] ++ oqSibsE s.pd wA.2.2 ++ oqSibsE s.pd wB.2.2 ++
        kn) := by
  set raA := ofK (Parameters.addressOfIndex (fp + cert loop (.n 26))) with hraA
  set raB := ofK (Parameters.addressOfIndex (fp + cert loop (.n 28))) with hraB
  set Own : ℕ → Prop := fun i ↦ runCells cert loop fp (.n 26) (4 * s.pd + oqNpw s + 3) i ∨
    runCells cert loop fp (.n 28) (4 * s.pd + oqNpw s + 3) i with hOwn
  have hlen : level0RowsFns.length = 32 := rfl
  have hz' : z < level0RowsFns.length := by rw [hlen]; exact hz
  obtain ⟨σ, hσ⟩ : ∃ σ : Val, ∀ v : V, σ v = oqIter1F s
      [gen ^ j, N, links, queries, gen ^ (n - 1), gen ^ z, coefs, tabs, cap, flags]
      (slotV rd queries n slotA tieA) (slotV rd queries n slotB tieB)
      [(digestHalves (merkleLeafDigest wA.2.1)).1, (digestHalves (merkleLeafDigest wA.2.1)).2,
        (digestHalves (merkleLeafDigest wB.2.1)).1, (digestHalves (merkleLeafDigest wB.2.1)).2]
      (posWV rd s cd tabs cap flags tieA wA pwA raA prevA bpA)
      (posWV rd s cd tabs cap flags tieB wB wA raB raA bpB) v.idx := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨hpar, hrun, hcalls, hal, hald, haddrs, hruns, hraAσ, hraBσ, hcargs, hcrets, g2, g4, hatA, hatB⟩ :=
    oqIter1_run (rows := level0RowsFns) hpd hpd24 hl hκ hn hcd hz' (by rw [hlen]; norm_num) HA HB
      (fun off ho ↦ (inR_runCells ho).mono fun _ ↦ Or.inl)
      (fun off ho ↦ (inR_runCells ho).mono fun _ ↦ Or.inr)
      [l0RowPop z wA.2.1, l0RowPop z wB.2.1] hσ
  have hbody : fl.body = oqLoop1A s level0RowsFns ++
      ([.callIf (.n (oqEnd s (oqAbt s) false + 2)) loop (oqNextArgs (oqEnd s (oqAbt s) false))] ++
        [.ret []]) := by
    rw [hbl, oqLoop1T, oqNextT_eq]
  have hnargs : (oqNextArgs (oqEnd s (oqAbt s) false)).map σ =
      [gen ^ j * gen, N, links, queries, gen ^ (n - 1), gen ^ z, coefs, tabs, cap, flags] := by
    have hp := hpar
    simp only [oqLoopParams, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.cons.injEq, and_true] at hp
    obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hp
    simp only [oqNextArgs, List.range, List.range.loop, List.map_cons, List.map_nil, g4, h1, h2,
      h3, h4, h5, h6, h7, h8, h9]
  -- the rows' arm
  have h6 : rounds.length = 6 := hrl.trans hf6
  have hfoldA : qwFold s.base rounds wA = foldRowE (lanesOf 1 wA.2.1) (eOfNat wA.1) rounds := by
    rw [qwFold, hb1, foldRow_eq]; rfl
  have hfoldB : qwFold s.base rounds wB = foldRowE (lanesOf 1 wB.2.1) (eOfNat wB.1) rounds := by
    rw [qwFold, hb1, foldRow_eq]; rfl
  have hrows : ∀ R' : ℕ → Prop, (∀ i, R i ∨ Own i → R' i) →
      RelAtInPE coreProgram fs cert rd Qn R' (fun _ ↦ False) c (fs (level0RowsFns.getD z 1))
        (level0RowsFns.getD z 1) [coefs, queries * gen ^ slotA, queries * gen ^ slotB]
        [(digestHalves (merkleLeafDigest wA.2.1)).1, (digestHalves (merkleLeafDigest wA.2.1)).2,
          (digestHalves (merkleLeafDigest wB.2.1)).1, (digestHalves (merkleLeafDigest wB.2.1)).2]
        [l0RowPop z wA.2.1, l0RowPop z wB.2.1] := fun R' hR' ↦
    l0Rows_relAtInP (fs := fs) (cert := cert) (R := R') hl.free_eq hP l0RunOk hz (l0Fns_all z hz) hrowA hzA
      hrowB hzB hR h6 (fun off ho ↦ (hRc off ho).mono fun i hi ↦ hR' i (Or.inl hi))
      (x0 := eOfNat wA.1) (x1 := eOfNat wB.1)
      (by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact HA.pos)
      (by rw [loadHolds_mul_gen_pow, Nat.add_comm, ← hfoldA]; exact HA.fold)
      (by rw [loadHolds_mul_gen_pow, Nat.add_zero]; exact HB.pos)
      (by rw [loadHolds_mul_gen_pow, Nat.add_comm, ← hfoldB]; exact HB.fold)
      (fun off ho ↦ by
        have h : InR R queries (slotA + off) := by
          rcases ho with rfl | rfl
          · exact HA.rq _ (Or.inl rfl)
          · rw [Nat.add_comm]; exact HA.rq _ (Or.inr (Or.inr (Or.inr rfl)))
        exact (inR_mul_gen h).mono fun i hi ↦ hR' i (Or.inl hi))
      (fun off ho ↦ by
        have h : InR (fun i ↦ R i ∨ Own i) queries (slotB + off) := by
          rcases ho with rfl | rfl
          · exact HB.rq _ (Or.inl rfl)
          · rw [Nat.add_comm]; exact HB.rq _ (Or.inr (Or.inr (Or.inr rfl)))
        exact (inR_mul_gen h).mono hR') (fun τ ↦ hQ.rows z hz τ _ _) c
  have h := relAtInCP_of_run (fs := fs) (cert := cert) hP hfl hlp hbody hrun (hpl ▸ hpar)
    (by rw [g2]; exact hK) hcalls hal hald (fp := fp) (cur := c) (Bt := Bt) (m := m)
    (N := fs (level0RowsFns.getD z 1)) (Rt := Rt) (kn := kn)
    (fun q hq ↦ by
      rw [haddrs] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact hraAσ
      · exact hraBσ)
    (fun i hi ↦ by
      rw [hruns]
      rcases hi with hi | hi
      · exact ⟨_, List.mem_cons_self, hi.1, hi.2⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hi.1, hi.2⟩)
    (fun R' hR' ↦ kidsFromInPE_one (fun i hi ↦ hi) rfl (by
      show RelAtInPE coreProgram fs cert rd Qn R' (fun _ ↦ False) c _ level0RowsFns[z]! _ _ _
      rw [hcargs, hcrets, getElem!_eq_getD hz']
      exact hrows R' hR'))
    hRt (by rw [g2, hnargs]; exact htail)
    (fun _ _ hw hes ↦ hQ.loop1 hb1 rd σ fl _ _ _ _ hfl hw hes rfl HA.sibs_len hatA rfl HB.sibs_len hatB)
  simpa using h

/-- **The level-0 loop, placed, with its pops**: entered at `g^0`, its frames at `fp`, its last
call's tail frame and its iterations' rows' frames after them; iteration `i` opens the positions
`a i` and `b i`, its link `links·g^i·g^i`, their runs in its frame, and loads from `Rj i`, the
next from that and the two runs. -/
theorem oqLoop1_relAtInP (hP : coreProgram.Wf) (fs : FnId → ℕ) (cert : FnId → V → ℕ) {s : Oq}
    (hb1 : s.base = 1) (hf6 : s.folds = 6) (hpd : s.pd = 6 * oqNpw s) (hpd24 : s.pd ≤ 24)
    {loop : FnId} {fl : Fn} (hfl : coreProgram.find? loop = some fl)
    (hpl : fl.params = oqLoopParams) (hbl : fl.body = oqLoop1T s level0RowsFns loop)
    (hlp : coreProgram.loop loop = true) {Qn : FnId → Val → Prop} {name first : FnId}
    (hQ : OqQ Qn s name loop first) {κ : ℕ} (hl : LowDef κ rd) (hκ : 8 ≤ κ) {n cd : ℕ}
    (hn : n ≤ 2 ^ κ) (hcd : cd ≤ 8) {Rj : ℕ → ℕ → Prop} {fp N z : ℕ} (hz : z < l0Zeros)
    (hN : N < ordG) (hN0 : 0 < N) {links queries coefs tabs cap flags : E}
    {rounds : List FoldRound} {slotA tieA slotB tieB : ℕ → ℕ} {wA pwA wB : ℕ → QW}
    {prevA bpA bpB : ℕ → E}
    (HA : ∀ j < N, PosOk rd (Rj j) s cd n queries tabs cap flags (links * gen ^ j * gen ^ j) 0
      rounds (slotA j) (tieA j) (wA j) (pwA j)
      (ofK (Parameters.addressOfIndex (fp + j * fs loop + cert loop (.n 26)))) (prevA j) (bpA j))
    (HB : ∀ j < N, PosOk rd (fun i ↦ Rj j i ∨
        (runCells cert loop (fp + j * fs loop) (.n 26) (4 * s.pd + oqNpw s + 3) i ∨
          runCells cert loop (fp + j * fs loop) (.n 28) (4 * s.pd + oqNpw s + 3) i))
      s cd n queries tabs cap flags (links * gen ^ j * gen ^ j) 1 rounds (slotB j) (tieB j) (wB j)
      (wA j) (ofK (Parameters.addressOfIndex (fp + j * fs loop + cert loop (.n 28))))
      (ofK (Parameters.addressOfIndex (fp + j * fs loop + cert loop (.n 26)))) (bpB j))
    (hrl : rounds.length = s.folds)
    (hrow : ∀ j < N, (wA j).2.1.length = 64 ∧ (wB j).2.1.length = 64 ∧
      (wA j).2.1.take z = List.replicate z 0 ∧ (wB j).2.1.take z = List.replicate z 0)
    (hR : RoundsAt rd coefs rounds) (hRc : ∀ j < N, ∀ l < 12, InR (Rj j) coefs l)
    (hRj : ∀ j i, Rj (j + 1) i → Rj j i ∨
      (runCells cert loop (fp + j * fs loop) (.n 26) (4 * s.pd + oqNpw s + 3) i ∨
        runCells cert loop (fp + j * fs loop) (.n 28) (4 * s.pd + oqNpw s + 3) i)) :
    RelAtInPE coreProgram fs cert rd Qn (Rj 0) (fun _ => False) fp
      (N * fs loop + fs (tailKey loop) + N * fs (level0RowsFns.getD z 1)) loop
      [gen ^ 0, gen ^ N, links, queries, gen ^ (n - 1), gen ^ z, coefs, tabs, cap, flags] []
      ((List.range N).flatMap fun j ↦
        [("merkle_slots", [gen ^ slotA j, gen ^ tieA j]),
          ("merkle_slots", [gen ^ slotB j, gen ^ tieB j])] ++
        [l0RowPop z (wA j).2.1, l0RowPop z (wB j).2.1] ++ oqSibsE s.pd (wA j).2.2 ++
        oqSibsE s.pd (wB j).2.2) :=
  oqLoop_relAtInP_of_iter fs cert hN hN0 (fs (level0RowsFns.getD z 1)) _ fun j hj hK htail ↦
    oqIter1_relAtInCP hP fs cert hb1 hf6 hpd hpd24 hfl hpl hbl hlp hQ hl hκ hn hcd hz (HA j hj)
      (HB j hj) hrl (hrow j hj).1 (hrow j hj).2.1 (hrow j hj).2.2.1 (hrow j hj).2.2.2 hR
      (hRc j hj) (hRj j) hK htail

end
end LeanVM.Guest.B1

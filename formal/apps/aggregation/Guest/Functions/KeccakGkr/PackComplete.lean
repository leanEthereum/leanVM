/-
  Guest.Functions.KeccakGkr.PackComplete

  The pack rounds' loops of `keccak_layer`, completely: a round, and each loop's block on its
  honest valuation.
-/

module

public import Guest.Functions.KeccakGkr.PackLoop
public import Guest.Functions.KeccakGkr.LayerCBlock
public import Guest.Functions.ForwardEval.Eval
import Guest.StmtsAppend
import Guest.Functions.KeccakGkr.FsComplete
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The pack rounds' loops, completely

`packRound_complete`: a round (`packRoundT`) on a valuation satisfying its equations
(`ForwardEval.Good`), its coordinate and words in memory, its capacity values `S`'s, its zero cells zero
and its challenge's slot (a store) holding the honest challenge, holds, and its challenge, its
next claim and its output run are `eqRound`'s. `pack8Block_complete`: from an honest iteration of
the eight-round loop at `x` (`Pack8Hon`: the record's pointer naming `S` in memory, the next
record holding the address `tN` of the last run, where the frame holds it) and an oracle giving
`tN` to the address, the honest valuation (`ForwardEval.ev` of `pack8Pre` on `[x, N, rec, pp, pt, tabs]`)
makes every atom of the block hold; `packRemBlock_complete` likewise for the remainder loop
(`PackRemHon`).
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol Common.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript
open LeanVM.Guest.Functions.ForwardEval
open Common

@[expose] public section

variable {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

/-! ## Small facts -/

theorem readsAt_pairs_get {p : E} {ms : List (E × E)} (h : ReadsAt rd p (ms.flatMap fun m ↦ [m.1, m.2]))
    {k : ℕ} (hk : k < ms.length) :
    LoadHolds rd p (2 * k) (ms.getD k (0, 0)).1 ∧ LoadHolds rd p (2 * k + 1) (ms.getD k (0, 0)).2 := by
  have hl : (ms.flatMap fun m ↦ [m.1, m.2]).length = 2 * ms.length := by
    induction ms with
    | nil => rfl
    | cons m ms ih => simp [List.flatMap_cons]; omega
  obtain ⟨e1, e2⟩ := flatPairs_get' ms k hk
  rw [List.getD_eq_getElem _ _ hk]
  refine ⟨?_, ?_⟩
  · have := h (2 * k) (by omega)
    rwa [← List.getD_eq_getElem _ 0, e1] at this
  · have := h (2 * k + 1) (by omega)
    rwa [← List.getD_eq_getElem _ 0, e2] at this
where
  flatPairs_get' : ∀ (ms : List (E × E)) (k : ℕ) (hk : k < ms.length),
      (ms.flatMap fun m ↦ [m.1, m.2]).getD (2 * k) 0 = ms[k].1 ∧
        (ms.flatMap fun m ↦ [m.1, m.2]).getD (2 * k + 1) 0 = ms[k].2
    | [], _, hk => absurd hk (by simp)
    | m :: ms, 0, _ => by simp
    | m :: ms, k + 1, hk => by
      have := flatPairs_get' ms k (by simpa using hk)
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.getD_cons_succ, List.getD_cons_succ,
        List.getD_cons_succ, List.getD_cons_succ]
      exact this

/-- **An address naming `S`'s run** (`fs_ptr`): with the run's values `S`'s cells, an
`addr` of them holds. -/
theorem frameAddr_of_stateAt {p : V} {run : List V} {T : KeccakState} (hl : run.length = 13)
    (hS : StateAt rd (σ p) T)
    (hc : ∀ k (hk : k < 13), σ (run[k]'(by omega)) = cellsOfState T false ⟨k, hk⟩) :
    (Atom.frameAddr p run).Holds rd σ :=
  ⟨hS.1, fun k hk v hv ↦ by rw [hS.2 k (by omega) v ⟨hS.1, hv⟩, hc k (by omega)]⟩

theorem runOf_cells {o : ℕ} {T : KeccakState} (h : RunOf σ (vRun o 13) T) :
    ∀ k (hk : k < 13), σ ((vRun o 13)[k]'(by simp; omega)) = cellsOfState T false ⟨k, hk⟩ :=
  fun k hk ↦ by
    have := h k hk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some] at this

/-! ## The honest chain of rounds -/

/-- The honest chain of rounds on the coordinates `R`, the words `G1`, `G2`: the normalized claim
and the state before round `k`. -/
def eqChain (R G1 G2 : ℕ → E) (claim : E) (S0 : KeccakState) : ℕ → E × KeccakState
  | 0 => (claim, S0)
  | k + 1 => ((eqRound ⟨(eqChain R G1 G2 claim S0 k).2, []⟩ (G1 k) (G2 k) (R k)
      (eqChain R G1 G2 claim S0 k).1).2.1,
    (eqRound ⟨(eqChain R G1 G2 claim S0 k).2, []⟩ (G1 k) (G2 k) (R k)
      (eqChain R G1 G2 claim S0 k).1).2.2.state)

/-- Round `k`'s challenge. -/
def eqChainCh (R G1 G2 : ℕ → E) (claim : E) (S0 : KeccakState) (k : ℕ) : E :=
  (eqRound ⟨(eqChain R G1 G2 claim S0 k).2, []⟩ (G1 k) (G2 k) (R k)
    (eqChain R G1 G2 claim S0 k).1).1

/-- **`packRunF` runs the chain.** -/
theorem packRunF_eqChain (R G1 G2 : ℕ → E) (claim : E) (S0 : KeccakState) (n : ℕ) :
    packRunF ((List.range' 0 n).map R) ((List.range' 0 n).map fun q ↦ (G1 q, G2 q)) claim
      ⟨S0, []⟩ = (((eqChain R G1 G2 claim S0 n).1, (List.range' 0 n).map
        (eqChainCh R G1 G2 claim S0)), ⟨(eqChain R G1 G2 claim S0 n).2, []⟩) := by
  obtain ⟨S', h, hS'⟩ := packRunF_chain R G1 G2 (eqChainCh R G1 G2 claim S0)
    (fun k ↦ (eqChain R G1 G2 claim S0 k).1) (fun k T ↦ T = (eqChain R G1 G2 claim S0 k).2)
    n 0 S0 rfl fun q _ T hT ↦ by
      subst hT
      exact ⟨rfl, rfl, rfl, rfl⟩
  simp only [Nat.zero_add] at h hS'
  rw [show (eqChain R G1 G2 claim S0 0).1 = claim from rfl] at h
  rw [h, hS']

/-! ## A round, completely -/

theorem packRound_mem {pp cu pt : V} {q b c : ℕ} {pre : List Stmt} {cap : List V} {z : ℕ}
    {cl : V} :
    (∀ s ∈ fsNextT cu (2 * q) (b + 1), s ∈ packRoundT pp cu pt q b c pre cap z cl) ∧
    (∀ s ∈ fsNextT cu (2 * q + 1) (b + 4), s ∈ packRoundT pp cu pt q b c pre cap z cl) ∧
    (∀ s ∈ pre, s ∈ packRoundT pp cu pt q b c pre cap z cl) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩ <;>
    simp only [packRoundT, List.mem_append]
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
  · exact Or.inl (Or.inl (Or.inr hs))

/-- **A round, completely**: on a valuation satisfying the round's equations, its `pre` holding,
its coordinate and two words in memory (not stores), its capacity values `T`'s, its zero cells
zero and its challenge's slot (a store) holding the honest challenge, every atom of the round
holds, and its challenge, next claim and output run are `eqRound`'s. -/
theorem packRound_complete {pp cu pt : V} {q b c : ℕ} {pre : List Stmt} {cap : List V} {z : ℕ}
    {cl : V} (hbc : b + 7 ≤ c)
    (hg : ∀ s ∈ packRoundT pp cu pt q b c pre cap z cl, GoodS rd S w σ s)
    (hpre : ∀ a, Stmt.atom a ∈ pre → a.Holds rd σ) (hz : ∀ j < 4, σ (.n (z + j)) = 0)
    {T : KeccakState} (hcap : CapV σ cap T)
    (s1 : Atom.load (.n b) pp q ∉ S) (s2 : Atom.load (.n (b + 1)) cu (2 * q) ∉ S)
    (s3 : Atom.load (.n (b + 4)) cu (2 * q + 1) ∉ S) (s4 : Atom.load (.n c) pt q ∈ S)
    {r g1 g2 : E} (lr : LoadHolds rd (σ pp) q r) (lg1 : LoadHolds rd (σ cu) (2 * q) g1)
    (lg2 : LoadHolds rd (σ cu) (2 * q + 1) g2)
    (lch : LoadHolds rd (σ pt) q (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).1) :
    (∀ a, Stmt.atom a ∈ packRoundT pp cu pt q b c pre cap z cl → a.Holds rd σ) ∧
      σ (.n c) = (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).1 ∧
      σ (.n (c + 19)) = (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).2.1 ∧
      RunOf σ (vRun c 13) (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).2.2.state := by
  obtain ⟨m1, m2, m3⟩ := packRound_mem (pp := pp) (cu := cu) (pt := pt) (q := q) (b := b)
    (c := c) (pre := pre) (cap := cap) (z := z) (cl := cl)
  have g0 : Good rd S w σ (.load (.n b) pp q) := hg (.atom (.load (.n b) pp q)) (by simp [packRoundT])
  obtain ⟨e1, -, H1⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ hg s (m1 s hs)) s2 lg1
  obtain ⟨e2, -, H2⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ hg s (m2 s hs)) s3 lg2
  have H1' := ((holdsList_atoms (fsNextT_atoms cu (2 * q) (b + 1)) True (fun _ ↦ False)).1
    (H1 trivial)).1
  have H2' := ((holdsList_atoms (fsNextT_atoms cu (2 * q + 1) (b + 4)) True (fun _ ↦ False)).1
    (H2 trivial)).1
  -- the permutation
  have hcl : cap.length = 5 := hcap.length
  have gk : Good rd S w σ (.keccak (rate2 b z ++ cap ++ zeroSlots z) (vRun c 13) fsFlags) :=
    hg (.atom (.keccak (rate2 b z ++ cap ++ zeroSlots z) (vRun c 13) fsFlags))
      (by simp [packRoundT, permA])
  have hk := keccakA_complete (by simp [rate2, rateIns, hcl]) (by simp) gk
    ⟨hz 0 (by omega), hz 1 (by omega)⟩
  -- the challenge's value
  have v13 : σ (.n c) = (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).1 := by
    have p1 : FsPackOk σ (.n (b + 1)) (b + 1 + 1) dsObserve := (fsNextT_facts (rd := rd) (σ := σ) H1').2
    have p2 : FsPackOk σ (.n (b + 4)) (b + 4 + 1) dsObserve := (fsNextT_facts (rd := rd) (σ := σ) H2').2
    obtain ⟨q1, -, -⟩ := sq2_run (b := b) (z := z) (c := c) p1 p2 hz hcap hk
    rw [q1, e1, e2]
    rfl
  -- every atom
  have H : ∀ a, Stmt.atom a ∈ packRoundT pp cu pt q b c pre cap z cl → a.Holds rd σ := by
    intro a ha
    simp only [packRoundT, List.mem_append] at ha
    rcases ha with (((((ha | ha) | ha) | ha) | ha) | ha)
    · simp only [List.mem_singleton, Stmt.atom.injEq] at ha
      subst ha
      exact holds_read s1 g0 lr
    · exact H1' a ha
    · exact H2' a ha
    · exact hpre a ha
    · simp only [permA, List.mem_singleton, Stmt.atom.injEq] at ha
      subst ha
      exact hk
    · have gt : ∀ x, Stmt.atom x ∈ [Stmt.atom (.load (.n c) pt q),
          .atom (.add (.n (c + 13)) (.n b) (.n c)),
          .atom (.mul (.n (c + 14)) (.n (c + 13)) (.n (b + 1))),
          .atom (.add (.n (c + 15)) cl (.n (c + 14))),
          .atom (.mul (.n (c + 16)) (.n c) (.n c)),
          .atom (.add (.n (c + 17)) (.n b) (.n (c + 16))),
          .atom (.mul (.n (c + 18)) (.n (c + 17)) (.n (b + 4))),
          .atom (.add (.n (c + 19)) (.n (c + 15)) (.n (c + 18)))] → Good rd S w σ x :=
        fun x hx ↦ hg (.atom x) (by simp only [packRoundT, List.mem_append]; exact Or.inr hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact holds_store s4 (gt _ (by simp)) (by rw [v13]; exact lch)
      · exact holds_of_pure rfl (gt _ (by simp))
      · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
      · exact holds_of_pure rfl (gt _ (by simp))
      · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
      · exact holds_of_pure rfl (gt _ (by simp))
      · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
      · exact holds_of_pure rfl (gt _ (by simp))
  refine ⟨H, v13, ?_⟩
  obtain ⟨-, -, -, -, F⟩ := packRound_run H
  obtain ⟨-, f2, f3, -⟩ := F hz T hcap
  have er : σ (.n b) = r := loadHolds_unique (H (.load (.n b) pp q) (by simp [packRoundT])) lr
  rw [er, e1, e2] at f2 f3
  exact ⟨f2, f3⟩

/-! ## The eight-round loop's block -/

/-- **An honest iteration of the eight-round loop at `x`** (`Pack8Step`, honestly): the record
`rec·x` holds a pointer `t` naming `T` in memory, a cursor and a claim; the coordinates and the
words are in memory; the challenges are stored at `pt·x⁸`; the next record holds the address
`tN` of the last round's run, where the memory holds the state after, the cursor `16` words on
and the claim after. -/
def Pack8Hon (rd : Reader) (rec pp pt x tN : E) : Prop :=
  ∃ (t cur claim : E) (T : KeccakState) (rs : List E) (ms : List (E × E)),
    RoundRec rd (rec * x) 0 t cur claim ∧ PtrAt rd t T ∧ rs.length = 8 ∧ ms.length = 8 ∧
      ReadsAt rd (pp * x ^ 8) rs ∧ ReadsAt rd cur (ms.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (pt * x ^ 8) (packRunF rs ms claim ⟨T, []⟩).1.2 ∧
      StateAt rd tN (packRunF rs ms claim ⟨T, []⟩).2.state ∧
      RoundRec rd (rec * x) 1 tN (cur * gen ^ 16) (packRunF rs ms claim ⟨T, []⟩).1.1

/-- The eight-round loop's stores: the challenges, the next record. -/
def pack8S : List Atom :=
  ((List.range 8).map fun q ↦ Atom.load (.n (pkC q)) (.n 14) q) ++
    [.load (.n 244) (.n 6) 1, .load (.n 246) (.n 6) 12, .load (.n 243) (.n 6) 23]

theorem pack8_chk : ForwardEval.chk 6 pack8Pre = some 252 := by decide +kernel

theorem pack8_stores : storesOf 6 pack8Pre = pack8S := by decide +kernel

theorem pack8S_round : ∀ q < 8, Atom.load (.n (pkB q)) (.n 10) q ∉ pack8S ∧
    Atom.load (.n (pkB q + 1)) (.n 16) (2 * q) ∉ pack8S ∧
    Atom.load (.n (pkB q + 4)) (.n 16) (2 * q + 1) ∉ pack8S ∧
    Atom.load (.n (pkC q)) (.n 14) q ∈ pack8S ∧ pkB q + 7 ≤ pkC q := by decide +kernel

theorem pack8S_head : ∀ j < 5, Atom.load (.n (25 + j)) (.n 15) (8 + j) ∉ pack8S := by decide +kernel

theorem pk8_mem_roundS {q : ℕ} (hq : q < 8) : ∀ s ∈ pkRound q, s ∈ pack8Pre := fun _ ha ↦
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatten.2 ⟨pkRound q, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, ha⟩))

theorem list_eq_range' {α : Type} (d : α) {l : List α} {n : ℕ} (hl : l.length = n) :
    l = (List.range' 0 n).map fun q ↦ l.getD q d := by
  subst hl
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getElem?_eq_getElem h1]

set_option maxRecDepth 20000 in
/-- **The eight-round loop's block, completely**: an honest iteration at `x`, and an oracle giving
the next record's address `tN`, make every atom of the block's honest valuation hold. -/
theorem pack8Block_complete {x N rec pp pt tb tN : E} (w : ℕ → E) (hw : w 244 = tN)
    (hs : Pack8Hon rd rec pp pt x tN) :
    ∃ σ : Val, [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        [x, N, rec, pp, pt, tb] ∧
      (∀ a, Stmt.atom a ∈ pack8Pre → a.Holds rd σ) ∧
      σ (.n 6) = rec * x ∧ σ (.n 10) = pp * x ^ 8 ∧ σ (.n 14) = pt * x ^ 8 ∧
      LoadHolds rd (rec * x) 0 (σ (.n 15)) ∧ LoadHolds rd (rec * x) 11 (σ (.n 16)) ∧
      σ (.n 244) = tN ∧ σ (.n 249) = x * gen + N ∧ σ (.n 251) = x * gen := by
  obtain ⟨t, cur, claim, T, rs, ms, ⟨L0, L11, L22⟩, hpa, hrl, hml, hrs, hms, hchs, hst,
    ⟨L1, L12, L23⟩⟩ := hs
  simp only [krCap, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd] at L11 L22 L12 L23
  set R : ℕ → E := fun q ↦ rs.getD q 0
  set G1 : ℕ → E := fun q ↦ (ms.getD q (0, 0)).1
  set G2 : ℕ → E := fun q ↦ (ms.getD q (0, 0)).2
  have hrs' : rs = (List.range' 0 8).map R := list_eq_range' 0 hrl
  have hms' : ms = (List.range' 0 8).map fun q ↦ (G1 q, G2 q) := list_eq_range' (0, 0) hml
  have hrun : packRunF rs ms claim ⟨T, []⟩ = (((eqChain R G1 G2 claim T 8).1,
      (List.range' 0 8).map (eqChainCh R G1 G2 claim T)), ⟨(eqChain R G1 G2 claim T 8).2, []⟩) := by
    rw [hrs', hms']; exact packRunF_eqChain R G1 G2 claim T 8
  rw [hrun] at hchs hst L23
  -- the honest valuation
  set l : List E := [x, N, rec, pp, pt, tb] with hl
  have g := (ev_spec rd w pack8Pre l pack8_chk).2.2
  have pq : ∀ i (hi : i < 6), Val.ofArgs (ev rd w l pack8Pre) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd w (l := l) pack8_chk (by simpa [hl] using hi)
  rw [show l.length = 6 from rfl, pack8_stores] at g
  generalize Val.ofArgs (ev rd w l pack8Pre) = σ at g pq
  have p0 : σ (.n 0) = x := pq 0 (by norm_num)
  have p1 : σ (.n 1) = N := pq 1 (by norm_num)
  have p2 : σ (.n 2) = rec := pq 2 (by norm_num)
  have p3 : σ (.n 3) = pp := pq 3 (by norm_num)
  have p4 : σ (.n 4) = pt := pq 4 (by norm_num)
  have p5 : σ (.n 5) = tb := pq 5 (by norm_num)
  have gH : ∀ a, Stmt.atom a ∈ pk8Head → Good rd pack8S w σ a := fun a ha ↦
    g _ (List.mem_append_left _ (List.mem_append_left _ ha))
  have gT : ∀ a, Stmt.atom a ∈ pk8Tail → Good rd pack8S w σ a := fun a ha ↦
    g _ (List.mem_append_right _ ha)
  -- the head
  have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e7 : σ (.n 7) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e8 : σ (.n 8) = σ (.n 7) * σ (.n 7) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e9 : σ (.n 9) = σ (.n 8) * σ (.n 8) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e10 : σ (.n 10) = σ (.n 3) * σ (.n 9) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e11 : σ (.n 11) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e12 : σ (.n 12) = σ (.n 11) * σ (.n 11) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e13 : σ (.n 13) = σ (.n 12) * σ (.n 12) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e14 : σ (.n 14) = σ (.n 4) * σ (.n 13) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have v6 : σ (.n 6) = rec * x := by rw [e6, p2, p0]
  have v10 : σ (.n 10) = pp * x ^ 8 := by rw [e10, p3, gen_pow_eight_of _ _ _ _ e7 e8 e9, p0]
  have v14 : σ (.n 14) = pt * x ^ 8 := by rw [e14, p4, gen_pow_eight_of _ _ _ _ e11 e12 e13, p0]
  have v15 : σ (.n 15) = t := load_val (gH (.load (.n 15) (.n 6) 0) (by simp [pk8Head]))
    (by decide) (by rw [v6]; exact L0)
  have v16 : σ (.n 16) = cur := load_val (gH (.load (.n 16) (.n 6) 11) (by simp [pk8Head]))
    (by decide) (by rw [v6]; exact L11)
  have v17 : σ (.n 17) = claim := load_val (gH (.load (.n 17) (.n 6) 22) (by simp [pk8Head]))
    (by decide) (by rw [v6]; exact L22)
  -- the first round's loads and padding run
  have g0 : ∀ s ∈ pkPre 0, GoodS rd pack8S w σ s := fun s hs ↦
    g s (pk8_mem_roundS (q := 0) (by norm_num) s (packRound_mem.2.2 s hs))
  have hload : ∀ j < 5, LoadHolds rd (σ (.n 15)) (8 + j) ((capOf T).getD j 0) := by
    intro j hj; rw [v15]; exact hpa j hj
  have ecap : ∀ j < 5, σ (.n (25 + j)) = (capOf T).getD j 0 := fun j hj ↦
    load_val (w := w) (g0 (.atom (.load (.n (25 + j)) (.n 15) (8 + j)))
      (by interval_cases j <;> simp [pkPre, stLoadT])) (pack8S_head j hj) (hload j hj)
  have hz : ∀ j < 4, σ (.n (31 + j)) = 0 := by
    intro j hj
    have := g0 (.atom (.const (.n (31 + j)) 0)) (by interval_cases j <;> simp [pkPre, padRunT])
    simpa [GoodS, Good] using this
  have gP : ∀ a, Stmt.atom a ∈ pkPre 0 → Good rd pack8S w σ a := fun a ha ↦ g0 (.atom a) ha
  have hpre : ∀ k < 8, ∀ a, Stmt.atom a ∈ pkPre k → a.Holds rd σ := by
    intro k _ a ha
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pkPre, ↓reduceIte, stLoadT, padRunT, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact holds_read (pack8S_head 0 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 0 (by norm_num))
      · exact holds_read (pack8S_head 1 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 1 (by norm_num))
      · exact holds_read (pack8S_head 2 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 2 (by norm_num))
      · exact holds_read (pack8S_head 3 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 3 (by norm_num))
      · exact holds_read (pack8S_head 4 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 4 (by norm_num))
      all_goals exact holds_of_pure rfl (gP _ (by simp [pkPre, padRunT]))
    · simp [pkPre, show k ≠ 0 by omega] at ha
  -- the rounds
  have key : ∀ k ≤ 8, CapV σ (pkCap k) (eqChain R G1 G2 claim T k).2 ∧
      σ (.n (pkCl k)) = (eqChain R G1 G2 claim T k).1 ∧
      (0 < k → RunOf σ (vRun (pkC (k - 1)) 13) (eqChain R G1 G2 claim T k).2) ∧
      ∀ q < k, ∀ a, Stmt.atom a ∈ pkRound q → a.Holds rd σ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, by simp [pkCl, v17, eqChain], fun h ↦ absurd h (by omega),
        fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
      show (vRun 25 5).map σ = capOf T
      apply List.ext_getElem (by simp [capOf])
      intro j h1 h2
      have hj : j < 5 := by simpa using h1
      simp only [List.getElem_map, getElem_vRun]
      rw [ecap j hj, List.getD_eq_getElem _ _ h2]
    | succ k ih =>
      obtain ⟨ec, el, -, hr⟩ := ih (by omega)
      have hk8 : k < 8 := by omega
      obtain ⟨n1, n2, n3, n4, hbc⟩ := pack8S_round k hk8
      obtain ⟨lg1, lg2⟩ := readsAt_pairs_get hms (by omega : k < ms.length)
      have lr : LoadHolds rd (σ (.n 10)) k (R k) := by
        rw [v10]; show LoadHolds rd _ k (rs.getD k 0)
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hrs k (by omega)
      have lch : LoadHolds rd (σ (.n 14)) k (eqRound ⟨(eqChain R G1 G2 claim T k).2, []⟩ (G1 k)
          (G2 k) (R k) (σ (.n (pkCl k)))).1 := by
        rw [el, v14]
        have := hchs k (by simp; omega)
        simpa [eqChainCh, List.getElem_range'] using this
      obtain ⟨Hk, -, ecl, erun⟩ := packRound_complete (rd := rd) (S := pack8S) (w := w) (σ := σ)
        (pp := .n 10) (cu := .n 16) (pt := .n 14) (q := k) (b := pkB k) (c := pkC k)
        (pre := pkPre k) (cap := pkCap k) (z := 31) (cl := .n (pkCl k)) hbc
        (fun s hs ↦ g s (pk8_mem_roundS hk8 s hs)) (hpre k hk8) hz ec n1 n2 n3 n4 lr
        (by rw [v16]; exact lg1) (by rw [v16]; exact lg2) lch
      rw [el] at ecl erun
      refine ⟨?_, ?_, fun _ ↦ by simp only [Nat.add_one_sub_one]; exact erun, ?_⟩
      · simp only [pkCap, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
        exact (runOf_vRun erun).2.2
      · rw [pkCl_succ]; exact ecl
      · intro q hq a ha
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
        · exact hr q hq a ha
        · exact Hk a ha
  obtain ⟨-, kl, kr, kq⟩ := key 8 le_rfl
  replace kr := kr (by norm_num)
  rw [show pkCl 8 = 243 from rfl] at kl
  rw [show pkC (8 - 1) = 224 from rfl] at kr
  -- the tail
  have e244 : σ (.n 244) = tN := by
    have := gT (.frameAddr (.n 244) (vRun 224 13)) (by simp [pk8Tail, addrT])
    simpa [Good, hw] using this
  have e245 : σ (.n 245) = word 65536 0 := gT (.const (.n 245) (word 65536 0)) (by simp [pk8Tail])
  have e246 : σ (.n 246) = σ (.n 16) * σ (.n 245) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  have v246 : σ (.n 246) = cur * gen ^ 16 := by
    rw [e246, e245, v16, show (65536 : ℕ) = 2 ^ 16 from rfl, word_two_pow (by decide)]
  have e247 : σ (.n 247) = word 2 0 := gT (.const (.n 247) (word 2 0)) (by simp [pk8Tail])
  have e248 : σ (.n 248) = σ (.n 0) * σ (.n 247) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  have e249 : σ (.n 249) = σ (.n 248) + σ (.n 1) := gT (.add (.n 249) (.n 248) (.n 1)) (by simp [pk8Tail])
  have e250 : σ (.n 250) = word 2 0 := gT (.const (.n 250) (word 2 0)) (by simp [pk8Tail])
  have e251 : σ (.n 251) = σ (.n 0) * σ (.n 250) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  refine ⟨σ, by rw [p0, p1, p2, p3, p4, p5], ?_, v6, v10, v14, by rw [v15]; exact L0,
    by rw [v16]; exact L11, e244, by rw [e249, e248, e247, p0, p1, word_gen],
    by rw [e251, e250, p0, word_gen]⟩
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · rcases List.mem_append.1 ha with ha | ha
    · have hm := ha
      simp only [pk8Head, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_mul (by decide) (gH _ hm)
      · exact holds_read (by decide) (gH _ hm) (by rw [v6]; exact L0)
      · exact holds_read (by decide) (gH _ hm) (by rw [v6]; exact L11)
      · exact holds_read (by decide) (gH _ hm) (by rw [v6]; exact L22)
    · obtain ⟨_, hm, ha⟩ := List.mem_flatten.1 ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact kq q (List.mem_range.1 hq) a ha
  · have hm := ha
    simp only [pk8Tail, addrT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frameAddr_of_stateAt (by simp) (by rw [e244]; exact hst) (runOf_cells kr)
    · exact holds_store (by decide) (gT _ hm) (by rw [v6, e244]; exact L1)
    · exact e245
    · exact holds_mul (by decide) (gT _ hm)
    · exact holds_store (by decide) (gT _ hm) (by rw [v6, v246]; exact L12)
    · exact holds_store (by decide) (gT _ hm) (by rw [v6, kl]; exact L23)
    · exact e247
    · exact holds_mul (by decide) (gT _ hm)
    · exact e249
    · exact e250
    · exact holds_mul (by decide) (gT _ hm)

/-! ## The remainder loop's block -/

/-- **An honest iteration of the remainder loop at `x`** (`PackRemStep`, honestly): one round on
the record `rec·x`, the coordinate at `pp·x`, the challenge stored at `pt·x`, the next record
holding the address `tN` of the round's run, where the memory holds the state after. -/
def PackRemHon (rd : Reader) (rec pp pt x tN : E) : Prop :=
  ∃ (t cur claim : E) (T : KeccakState) (r g1 g2 : E),
    RoundRec rd (rec * x) 0 t cur claim ∧ PtrAt rd t T ∧ LoadHolds rd (pp * x) 0 r ∧
      LoadHolds rd cur 0 g1 ∧ LoadHolds rd cur 1 g2 ∧
      LoadHolds rd (pt * x) 0 (eqRound ⟨T, []⟩ g1 g2 r claim).1 ∧
      StateAt rd tN (eqRound ⟨T, []⟩ g1 g2 r claim).2.2.state ∧
      RoundRec rd (rec * x) 1 tN (cur * gen ^ 2) (eqRound ⟨T, []⟩ g1 g2 r claim).2.1

/-- The remainder loop's stores: the challenge, the next record. -/
def packRemS : List Atom :=
  [.load (.n 27) (.n 40) 0, .load (.n 42) (.n 6) 1, .load (.n 44) (.n 6) 12,
    .load (.n 51) (.n 6) 23]

theorem packRem_chk : ForwardEval.chk 6 packRemPre = some 57 := by decide +kernel

theorem packRem_stores : storesOf 6 packRemPre = packRemS := by decide +kernel

theorem packRemS_head : ∀ j < 5, Atom.load (.n (17 + j)) (.n 9) (8 + j) ∉ packRemS := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- **The remainder loop's block, completely**: an honest iteration at `x`, and an oracle giving
the next record's address `tN`, make every atom of the block's honest valuation hold. -/
theorem packRemBlock_complete {x N rec pp tb pt tN : E} (w : ℕ → E) (hw : w 42 = tN)
    (hs : PackRemHon rd rec pp pt x tN) :
    ∃ σ : Val, [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] =
        [x, N, rec, pp, tb, pt] ∧
      (∀ a, Stmt.atom a ∈ packRemPre → a.Holds rd σ) ∧
      σ (.n 6) = rec * x ∧ σ (.n 7) = pp * x ∧ σ (.n 40) = pt * x ∧
      LoadHolds rd (rec * x) 0 (σ (.n 9)) ∧ LoadHolds rd (rec * x) 11 (σ (.n 10)) ∧
      σ (.n 42) = tN ∧ σ (.n 54) = x * gen + N ∧ σ (.n 56) = x * gen := by
  obtain ⟨t, cur, claim, T, r, g1, g2, ⟨L0, L11, L22⟩, hpa, lr, lg1, lg2, lch, hst,
    ⟨L1, L12, L23⟩⟩ := hs
  simp only [krCap, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd] at L11 L22 L12 L23
  -- the honest valuation
  set l : List E := [x, N, rec, pp, tb, pt] with hl
  have g := (ev_spec rd w packRemPre l packRem_chk).2.2
  have pq : ∀ i (hi : i < 6), Val.ofArgs (ev rd w l packRemPre) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd w (l := l) packRem_chk (by simpa [hl] using hi)
  rw [show l.length = 6 from rfl, packRem_stores] at g
  generalize Val.ofArgs (ev rd w l packRemPre) = σ at g pq
  have p0 : σ (.n 0) = x := pq 0 (by norm_num)
  have p1 : σ (.n 1) = N := pq 1 (by norm_num)
  have p2 : σ (.n 2) = rec := pq 2 (by norm_num)
  have p3 : σ (.n 3) = pp := pq 3 (by norm_num)
  have p4 : σ (.n 4) = tb := pq 4 (by norm_num)
  have p5 : σ (.n 5) = pt := pq 5 (by norm_num)
  have gA : ∀ a, Stmt.atom a ∈ packRemPre → Good rd packRemS w σ a := fun a ha ↦ g _ ha
  have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e7 : σ (.n 7) = σ (.n 3) * σ (.n 0) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have v6 : σ (.n 6) = rec * x := by rw [e6, p2, p0]
  have v7 : σ (.n 7) = pp * x := by rw [e7, p3, p0]
  have v8 : σ (.n 8) = r := load_val (gA (.load (.n 8) (.n 7) 0) (by simp [packRemPre]))
    (by decide) (by rw [v7]; exact lr)
  have v9 : σ (.n 9) = t := load_val (gA (.load (.n 9) (.n 6) 0) (by simp [packRemPre]))
    (by decide) (by rw [v6]; exact L0)
  have v10 : σ (.n 10) = cur := load_val (gA (.load (.n 10) (.n 6) 11) (by simp [packRemPre]))
    (by decide) (by rw [v6]; exact L11)
  have m1 : ∀ s ∈ fsNextT (.n 10) 0 11, s ∈ packRemPre := fun s hs ↦ by
    simp only [packRemPre, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))
  have m2 : ∀ s ∈ fsNextT (.n 10) 1 14, s ∈ packRemPre := fun s hs ↦ by
    simp only [packRemPre, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
  obtain ⟨v11, -, -⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ g s (m1 s hs))
    (by decide) (by rw [v10]; exact lg1)
  obtain ⟨v14, -, -⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ g s (m2 s hs))
    (by decide) (by rw [v10]; exact lg2)
  have pk1 : FsPackOk σ (.n (10 + 1)) (10 + 1 + 1) dsObserve :=
    fsPack_vals_of_good fun s hs ↦ g s (m1 s (List.mem_cons_of_mem _ hs))
  have pk2 : FsPackOk σ (.n (10 + 4)) (10 + 4 + 1) dsObserve :=
    fsPack_vals_of_good fun s hs ↦ g s (m2 s (List.mem_cons_of_mem _ hs))
  have hload : ∀ j < 5, LoadHolds rd (σ (.n 9)) (8 + j) ((capOf T).getD j 0) := by
    intro j hj; rw [v9]; exact hpa j hj
  have ecap : ∀ j < 5, σ (.n (17 + j)) = (capOf T).getD j 0 := fun j hj ↦
    load_val (w := w) (gA (.load (.n (17 + j)) (.n 9) (8 + j))
      (by interval_cases j <;> simp [packRemPre, stLoadT])) (packRemS_head j hj) (hload j hj)
  have hcap : CapV σ (vRun 17 5) T := by
    show (vRun 17 5).map σ = capOf T
    apply List.ext_getElem (by simp [capOf])
    intro j h1 h2
    have hj : j < 5 := by simpa using h1
    simp only [List.getElem_map, getElem_vRun]
    rw [ecap j hj, List.getD_eq_getElem _ _ h2]
  have hz : ∀ j < 4, σ (.n (23 + j)) = 0 := by
    intro j hj
    have := gA (.const (.n (23 + j)) 0) (by interval_cases j <;> simp [packRemPre, padRunT])
    simpa [Good] using this
  have gk : Good rd packRemS w σ (.keccak (rate2 10 23 ++ vRun 17 5 ++ zeroSlots 23) (vRun 27 13)
      fsFlags) := gA _ (by simp [packRemPre, permA, rate2])
  have hk := keccakA_complete (by simp [rate2, rateIns]) (by simp) gk
    ⟨hz 0 (by omega), hz 1 (by omega)⟩
  obtain ⟨q1, q2, -⟩ := sq2_run (b := 10) (z := 23) (c := 27) pk1 pk2 hz hcap hk
  rw [show (10 + 1 : ℕ) = 11 from rfl, show (10 + 4 : ℕ) = 14 from rfl, v11, v14] at q1 q2
  -- the round's arithmetic and the next record
  have e40 : σ (.n 40) = σ (.n 5) * σ (.n 0) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have v40 : σ (.n 40) = pt * x := by rw [e40, p5, p0]
  have e41 : σ (.n 41) = σ (.n 8) + σ (.n 27) := gA (.add (.n 41) (.n 8) (.n 27)) (by simp [packRemPre])
  have e42 : σ (.n 42) = tN := by
    have := gA (.frameAddr (.n 42) (vRun 27 13)) (by simp [packRemPre, addrT])
    simpa [Good, hw] using this
  have e43 : σ (.n 43) = word 4 0 := gA (.const (.n 43) (word 4 0)) (by simp [packRemPre])
  have e44 : σ (.n 44) = σ (.n 10) * σ (.n 43) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have v44 : σ (.n 44) = cur * gen ^ 2 := by
    rw [e44, e43, v10, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide)]
  have v45 : σ (.n 45) = claim := load_val (gA (.load (.n 45) (.n 6) 22) (by simp [packRemPre]))
    (by decide) (by rw [v6]; exact L22)
  have e46 : σ (.n 46) = σ (.n 41) * σ (.n 11) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e47 : σ (.n 47) = σ (.n 45) + σ (.n 46) := gA (.add (.n 47) (.n 45) (.n 46)) (by simp [packRemPre])
  have e48 : σ (.n 48) = σ (.n 27) * σ (.n 27) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e49 : σ (.n 49) = σ (.n 8) + σ (.n 48) := gA (.add (.n 49) (.n 8) (.n 48)) (by simp [packRemPre])
  have e50 : σ (.n 50) = σ (.n 49) * σ (.n 14) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e51 : σ (.n 51) = σ (.n 47) + σ (.n 50) := gA (.add (.n 51) (.n 47) (.n 50)) (by simp [packRemPre])
  have v51 : σ (.n 51) = (eqRound ⟨T, []⟩ g1 g2 r claim).2.1 := by
    rw [e51, e50, e49, e48, e47, e46, e41, v45, v8, v11, v14, q1]
    rfl
  have e52 : σ (.n 52) = word 2 0 := gA (.const (.n 52) (word 2 0)) (by simp [packRemPre])
  have e53 : σ (.n 53) = σ (.n 0) * σ (.n 52) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e54 : σ (.n 54) = σ (.n 53) + σ (.n 1) := gA (.add (.n 54) (.n 53) (.n 1)) (by simp [packRemPre])
  have e55 : σ (.n 55) = word 2 0 := gA (.const (.n 55) (word 2 0)) (by simp [packRemPre])
  have e56 : σ (.n 56) = σ (.n 0) * σ (.n 55) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  refine ⟨σ, by rw [p0, p1, p2, p3, p4, p5], ?_, v6, v7, v40, by rw [v9]; exact L0,
    by rw [v10]; exact L11, e42, by rw [e54, e53, e52, p0, p1, word_gen],
    by rw [e56, e55, p0, word_gen]⟩
  intro a ha
  have hm := ha
  simp only [packRemPre, fsNextT, fsPackT, stLoadT, padRunT, permA, addrT, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact holds_of_pure (by decide) (gA _ hm)
  · exact holds_read (by decide) (gA _ hm) (by rw [v7]; exact lr)
  · exact holds_read (by decide) (gA _ hm) (by rw [v6]; exact L0)
  · exact holds_read (by decide) (gA _ hm) (by rw [v6]; exact L11)
  · exact holds_read (by decide) (gA _ hm) (by rw [v10]; exact lg1)
  · exact holds_read (by decide) (gA _ hm) (by rw [v10]; exact lg2)
  · exact holds_read (packRemS_head 0 (by norm_num)) (gA _ hm) (hload 0 (by norm_num))
  · exact holds_read (packRemS_head 1 (by norm_num)) (gA _ hm) (hload 1 (by norm_num))
  · exact holds_read (packRemS_head 2 (by norm_num)) (gA _ hm) (hload 2 (by norm_num))
  · exact holds_read (packRemS_head 3 (by norm_num)) (gA _ hm) (hload 3 (by norm_num))
  · exact holds_read (packRemS_head 4 (by norm_num)) (gA _ hm) (hload 4 (by norm_num))
  · exact hk
  · exact holds_store (by decide) (gA _ hm) (by rw [v40, q1]; exact lch)
  · exact frameAddr_of_stateAt (by simp) (by rw [e42]; exact hst) (runOf_cells q2)
  · exact holds_store (by decide) (gA _ hm) (by rw [v6, e42]; exact L1)
  · exact holds_store (by decide) (gA _ hm) (by rw [v6, v44]; exact L12)
  · exact holds_read (by decide) (gA _ hm) (by rw [v6]; exact L22)
  · exact holds_store (by decide) (gA _ hm) (by rw [v6, v51]; exact L23)

end
end LeanVM.Guest.Functions.VerifySub

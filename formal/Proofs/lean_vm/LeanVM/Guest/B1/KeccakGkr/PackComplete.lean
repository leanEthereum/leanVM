/-
  LeanVM.Guest.B1.KeccakGkr.PackComplete

  The pack rounds' loops of `keccak_layer`, completely: a round, and each loop's block on its
  honest valuation.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.PackLoop
public import LeanVM.Guest.B1.KeccakGkr.LayerCBlock
public import LeanVM.Guest.B1.Fwd.Eval
import LeanVM.Guest.LitRef
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.FsComplete
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The pack rounds' loops, completely

`packRound_complete`: a round (`packRoundT`) on a valuation satisfying its equations
(`Fwd.Good`), its coordinate and words in memory, its capacity values `S`'s, its zero cells zero
and its challenge's slot (a store) holding the honest challenge, holds, and its challenge, its
next claim and its output run are `eqRound`'s. `pack8Block_complete`: from an honest iteration of
the eight-round loop at `x` (`Pack8Hon`: the record's pointer naming `S` in memory, the next
record holding the address `tN` of the last run, where the frame holds it) and an oracle giving
`tN` to the address, the honest valuation (`Fwd.ev` of `pack8Pre` on `[x, N, rec, pp, pt, tabs]`)
makes every atom of the block hold; `packRemBlock_complete` likewise for the remainder loop
(`PackRemHon`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Value.Keccak (cellsOfState)
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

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

theorem runOf_cells {o : ℕ} {T : KeccakState} (h : RunOf σ (vRun o 12) T) :
    ∀ k (hk : k < 13), σ ((vRun o 12)[k]'(by simp; omega)) = cellsOfState T false ⟨k, hk⟩ :=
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
    (∀ s ∈ fsNextT cu (2 * q + 1) (b + 10), s ∈ packRoundT pp cu pt q b c pre cap z cl) ∧
    (∀ s ∈ pre, s ∈ packRoundT pp cu pt q b c pre cap z cl) ∧
    (∀ s ∈ challengeT (.n c) (.n (c + 1)) (c + 12), s ∈ packRoundT pp cu pt q b c pre cap z cl) := by
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩ <;>
    simp only [packRoundT, List.mem_append]
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hs)))
  · exact Or.inl (Or.inr hs)

/-- **A round, completely**: on a valuation satisfying the round's equations, its `pre` holding,
its coordinate and two words in memory (not stores), its capacity values `T`'s, the padding run's
zero and its challenge's slot (a store) holding the honest challenge, every atom of the round
holds, and its challenge, next claim and output run are `eqRound`'s. -/
theorem packRound_complete {pp cu pt : V} {q b c : ℕ} {pre : List Stmt} {cap : List V} {z : ℕ}
    {cl : V} (hbc : b + 18 < c)
    (hg : ∀ s ∈ packRoundT pp cu pt q b c pre cap z cl, GoodS rd S w σ s)
    (hpre : ∀ a, Stmt.atom a ∈ pre → a.Holds rd σ) (hz : σ (.n z) = 0)
    {T : KeccakState} (hcap : CapV σ cap T)
    (s1 : Atom.load (.n b) pp q ∉ S) (s2 : Atom.load (.n (b + 1)) cu (2 * q) ∉ S)
    (s3 : Atom.load (.n (b + 10)) cu (2 * q + 1) ∉ S) (s4 : Atom.load (.n (c + 14)) pt q ∈ S)
    {r g1 g2 : E} (lr : LoadHolds rd (σ pp) q r) (lg1 : LoadHolds rd (σ cu) (2 * q) g1)
    (lg2 : LoadHolds rd (σ cu) (2 * q + 1) g2)
    (lch : LoadHolds rd (σ pt) q (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).1) :
    (∀ a, Stmt.atom a ∈ packRoundT pp cu pt q b c pre cap z cl → a.Holds rd σ) ∧
      σ (.n (c + 14)) = (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).1 ∧
      σ (.n (c + 21)) = (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).2.1 ∧
      RunOf σ (vRun c 12) (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).2.2.state := by
  obtain ⟨m1, m2, m3, m4⟩ := packRound_mem (pp := pp) (cu := cu) (pt := pt) (q := q) (b := b)
    (c := c) (pre := pre) (cap := cap) (z := z) (cl := cl)
  have g0 : Good rd S w σ (.load (.n b) pp q) := hg (.atom (.load (.n b) pp q)) (by simp [packRoundT])
  obtain ⟨e1, -, H1⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ hg s (m1 s hs)) s2 lg1
  obtain ⟨e2, -, H2⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ hg s (m2 s hs)) s3 lg2
  have H1' := ((holdsList_atoms (fsNextT_atoms cu (2 * q) (b + 1)) True (fun _ ↦ False)).1
    (H1 trivial)).1
  have H2' := ((holdsList_atoms (fsNextT_atoms cu (2 * q + 1) (b + 10)) True (fun _ ↦ False)).1
    (H2 trivial)).1
  -- the words the permutation reads are `KECCAK` cells
  have c1 := fsPack_cells_limb2 (x := .n (b + 1)) (b := b + 2) (t := dsObserve) (by simp)
    fun s hs ↦ hg s (m1 s (List.mem_cons_of_mem _ hs))
  have c2 := fsPack_cells_limb2 (x := .n (b + 10)) (b := b + 11) (t := dsObserve) (by simp)
    fun s hs ↦ hg s (m2 s (List.mem_cons_of_mem _ hs))
  have hins : ∀ v ∈ rate2 b z, (σ v).limb 2 = 0 := by
    intro v hv
    rcases mem_rateIns hv with h | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      exacts [c1.1, c1.2, c2.1, c2.2]
    · exact zero_limb2 hz
  -- the permutation
  have gk : Good rd S w σ (.keccak (rate2 b z ++ cap) (vRun c 12) fsFlags) :=
    hg (.atom (.keccak (rate2 b z ++ cap) (vRun c 12) fsFlags))
      (by simp [packRoundT, permA])
  have hk := keccakA_complete (by simp [rate2, rateIns, hcap.length]) (by simp) gk
    (cells0_of (by simp [rate2, rateIns]) hins hcap)
  -- `challenge_from_state`
  have gc : ∀ x, Stmt.atom x ∈ challengeT (.n c) (.n (c + 1)) (c + 12) → Good rd S w σ x :=
    fun x hx ↦ hg (.atom x) (m4 _ hx)
  have HC : ∀ a, Stmt.atom a ∈ challengeT (.n c) (.n (c + 1)) (c + 12) → a.Holds rd σ := by
    intro a ha
    simp only [challengeT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl
    · exact holds_of_pure rfl (gc _ (by simp [challengeT]))
    · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gc _ (by simp [challengeT]))
    · exact holds_of_pure rfl (gc _ (by simp [challengeT]))
  -- the challenge's value
  have v15 : σ (.n (c + 14)) = (eqRound ⟨T, []⟩ g1 g2 r (σ cl)).1 := by
    have p1 : FsPackOk σ (.n (b + 1)) (b + 1 + 1) dsObserve := (fsNextT_facts (rd := rd) (σ := σ) H1').2
    have p2 : FsPackOk σ (.n (b + 10)) (b + 10 + 1) dsObserve := (fsNextT_facts (rd := rd) (σ := σ) H2').2
    obtain ⟨q1, -, -⟩ := sq2_run (b := b) (z := z) (c := c) p1 p2 hz hcap hk (challengeT_facts HC)
    rw [show c + 14 = c + 12 + 2 by omega, q1, e1, e2]
    rfl
  -- every atom
  have H : ∀ a, Stmt.atom a ∈ packRoundT pp cu pt q b c pre cap z cl → a.Holds rd σ := by
    intro a ha
    simp only [packRoundT, List.mem_append] at ha
    rcases ha with ((((((ha | ha) | ha) | ha) | ha) | ha) | ha)
    · simp only [List.mem_singleton, Stmt.atom.injEq] at ha
      subst ha
      exact VerifySub.holds_read s1 g0 lr
    · exact H1' a ha
    · exact H2' a ha
    · exact hpre a ha
    · simp only [permA, List.mem_singleton, Stmt.atom.injEq] at ha
      subst ha
      exact hk
    · exact HC a ha
    · have gt : ∀ x, Stmt.atom x ∈ [Stmt.atom (.load (.n (c + 14)) pt q),
          .atom (.add (.n (c + 15)) (.n b) (.n (c + 14))),
          .atom (.mul (.n (c + 16)) (.n (c + 15)) (.n (b + 1))),
          .atom (.add (.n (c + 17)) cl (.n (c + 16))),
          .atom (.mul (.n (c + 18)) (.n (c + 14)) (.n (c + 14))),
          .atom (.add (.n (c + 19)) (.n b) (.n (c + 18))),
          .atom (.mul (.n (c + 20)) (.n (c + 19)) (.n (b + 10))),
          .atom (.add (.n (c + 21)) (.n (c + 17)) (.n (c + 20)))] → Good rd S w σ x :=
        fun x hx ↦ hg (.atom x) (by simp only [packRoundT, List.mem_append]; exact Or.inr hx)
      simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VerifySub.holds_store s4 (gt _ (by simp)) (by rw [v15]; exact lch)
      · exact holds_of_pure rfl (gt _ (by simp))
      · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
      · exact holds_of_pure rfl (gt _ (by simp))
      · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
      · exact holds_of_pure rfl (gt _ (by simp))
      · exact holds_mul ⟨idx_lt (by omega), idx_lt (by omega)⟩ (gt _ (by simp))
      · exact holds_of_pure rfl (gt _ (by simp))
  refine ⟨H, v15, ?_⟩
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
  ((List.range 8).map fun q ↦ Atom.load (.n (pkC q + 14)) (.n 13) q) ++
    [.load (.n 353) (.n 5) 1, .load (.n 355) (.n 5) 12, .load (.n 352) (.n 5) 23]

theorem pack8_chk : Fwd.chk 5 pack8Pre = some 361 := by decide +kernel

theorem pack8_stores : storesOf 5 pack8Pre = pack8S := by decide +kernel

theorem pack8S_round : ∀ q < 8, Atom.load (.n (pkB q)) (.n 9) q ∉ pack8S ∧
    Atom.load (.n (pkB q + 1)) (.n 15) (2 * q) ∉ pack8S ∧
    Atom.load (.n (pkB q + 10)) (.n 15) (2 * q + 1) ∉ pack8S ∧
    Atom.load (.n (pkC q + 14)) (.n 13) q ∈ pack8S ∧ pkB q + 18 < pkC q := by decide +kernel

theorem pack8S_head : ∀ j < 5, Atom.load (.n (36 + j)) (.n 14) (8 + j) ∉ pack8S := by decide +kernel

theorem pk8_mem_roundS {q : ℕ} (hq : q < 8) : ∀ s ∈ pkRound q, s ∈ pack8Pre := fun _ ha ↦
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatten.2 ⟨pkRound q, List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩, ha⟩))

theorem list_eq_range' {α : Type} (d : α) {l : List α} {n : ℕ} (hl : l.length = n) :
    l = (List.range' 0 n).map fun q ↦ l.getD q d := by
  subst hl
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [List.getElem?_eq_getElem h1]

/-- **The eight-round loop's block, completely**: an honest iteration at `x`, and an oracle giving
the next record's address `tN`, make every atom of the block's honest valuation hold. -/
theorem pack8Block_complete {x N rec pp pt tN : E} (w : ℕ → E) (hw : w 353 = tN)
    (hs : Pack8Hon rd rec pp pt x tN) :
    ∃ σ : Val, [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] = [x, N, rec, pp, pt] ∧
      (∀ a, Stmt.atom a ∈ pack8Pre → a.Holds rd σ) ∧
      σ (.n 5) = rec * x ∧ σ (.n 9) = pp * x ^ 8 ∧ σ (.n 13) = pt * x ^ 8 ∧
      LoadHolds rd (rec * x) 0 (σ (.n 14)) ∧ LoadHolds rd (rec * x) 11 (σ (.n 15)) ∧
      σ (.n 353) = tN ∧ σ (.n 358) = x * gen + N ∧ σ (.n 360) = x * gen := by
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
  set l : List E := [x, N, rec, pp, pt] with hl
  have g := (ev_spec rd w pack8Pre l pack8_chk).2.2
  have pq : ∀ i (hi : i < 5), Val.ofArgs (ev rd w l pack8Pre) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd w (l := l) pack8_chk (by simpa [hl] using hi)
  rw [show l.length = 5 from rfl, pack8_stores] at g
  generalize Val.ofArgs (ev rd w l pack8Pre) = σ at g pq
  have p0 : σ (.n 0) = x := pq 0 (by norm_num)
  have p1 : σ (.n 1) = N := pq 1 (by norm_num)
  have p2 : σ (.n 2) = rec := pq 2 (by norm_num)
  have p3 : σ (.n 3) = pp := pq 3 (by norm_num)
  have p4 : σ (.n 4) = pt := pq 4 (by norm_num)
  have gH : ∀ a, Stmt.atom a ∈ pk8Head → Good rd pack8S w σ a := fun a ha ↦
    g _ (List.mem_append_left _ (List.mem_append_left _ ha))
  have gT : ∀ a, Stmt.atom a ∈ pk8Tail → Good rd pack8S w σ a := fun a ha ↦
    g _ (List.mem_append_right _ ha)
  -- the head
  have e5 : σ (.n 5) = σ (.n 2) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e7 : σ (.n 7) = σ (.n 6) * σ (.n 6) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e8 : σ (.n 8) = σ (.n 7) * σ (.n 7) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e9 : σ (.n 9) = σ (.n 3) * σ (.n 8) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e10 : σ (.n 10) = σ (.n 0) * σ (.n 0) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e11 : σ (.n 11) = σ (.n 10) * σ (.n 10) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e12 : σ (.n 12) = σ (.n 11) * σ (.n 11) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have e13 : σ (.n 13) = σ (.n 4) * σ (.n 12) := good_mul (by decide) (gH _ (by simp [pk8Head]))
  have v5 : σ (.n 5) = rec * x := by rw [e5, p2, p0]
  have v9 : σ (.n 9) = pp * x ^ 8 := by rw [e9, p3, gen_pow_eight_of _ _ _ _ e6 e7 e8, p0]
  have v13 : σ (.n 13) = pt * x ^ 8 := by rw [e13, p4, gen_pow_eight_of _ _ _ _ e10 e11 e12, p0]
  have v14 : σ (.n 14) = t := load_val (gH (.load (.n 14) (.n 5) 0) (by simp [pk8Head]))
    (by decide) (by rw [v5]; exact L0)
  have v15 : σ (.n 15) = cur := load_val (gH (.load (.n 15) (.n 5) 11) (by simp [pk8Head]))
    (by decide) (by rw [v5]; exact L11)
  have v16 : σ (.n 16) = claim := load_val (gH (.load (.n 16) (.n 5) 22) (by simp [pk8Head]))
    (by decide) (by rw [v5]; exact L22)
  -- the first round's loads and padding run
  have g0 : ∀ s ∈ pkPre 0, GoodS rd pack8S w σ s := fun s hs ↦
    g s (pk8_mem_roundS (q := 0) (by norm_num) s (packRound_mem.2.2.1 s hs))
  have hload : ∀ j < 5, LoadHolds rd (σ (.n 14)) (8 + j) ((capOf T).getD j 0) := by
    intro j hj; rw [v14]; exact hpa j hj
  have ecap : ∀ j < 5, σ (.n (36 + j)) = (capOf T).getD j 0 := fun j hj ↦
    load_val (w := w) (g0 (.atom (.load (.n (36 + j)) (.n 14) (8 + j)))
      (by interval_cases j <;> simp [pkPre, stLoadT])) (pack8S_head j hj) (hload j hj)
  have hz : σ (.n 41) = 0 := by
    simpa [GoodS, Good] using g0 (.atom (.const (.n 41) 0)) (by simp [pkPre, padRunT])
  have gP : ∀ a, Stmt.atom a ∈ pkPre 0 → Good rd pack8S w σ a := fun a ha ↦ g0 (.atom a) ha
  have hpre : ∀ k < 8, ∀ a, Stmt.atom a ∈ pkPre k → a.Holds rd σ := by
    intro k _ a ha
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pkPre, ↓reduceIte, stLoadT, padRunT, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact VerifySub.holds_read (pack8S_head 0 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 0 (by norm_num))
      · exact VerifySub.holds_read (pack8S_head 1 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 1 (by norm_num))
      · exact VerifySub.holds_read (pack8S_head 2 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 2 (by norm_num))
      · exact VerifySub.holds_read (pack8S_head 3 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 3 (by norm_num))
      · exact VerifySub.holds_read (pack8S_head 4 (by norm_num)) (gP _ (by simp [pkPre, stLoadT])) (hload 4 (by norm_num))
      all_goals exact holds_of_pure rfl (gP _ (by simp [pkPre, padRunT]))
    · simp [pkPre, show k ≠ 0 by omega] at ha
  -- the rounds
  have key : ∀ k ≤ 8, CapV σ (pkCap k) (eqChain R G1 G2 claim T k).2 ∧
      σ (.n (pkCl k)) = (eqChain R G1 G2 claim T k).1 ∧
      (0 < k → RunOf σ (vRun (pkC (k - 1)) 12) (eqChain R G1 G2 claim T k).2) ∧
      ∀ q < k, ∀ a, Stmt.atom a ∈ pkRound q → a.Holds rd σ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, by simp [pkCl, v16, eqChain], fun h ↦ absurd h (by omega),
        fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
      show (vRun 36 4).map σ = capOf T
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
      have lr : LoadHolds rd (σ (.n 9)) k (R k) := by
        rw [v9]; show LoadHolds rd _ k (rs.getD k 0)
        rw [List.getD_eq_getElem _ _ (by omega)]; exact hrs k (by omega)
      have lch : LoadHolds rd (σ (.n 13)) k (eqRound ⟨(eqChain R G1 G2 claim T k).2, []⟩ (G1 k)
          (G2 k) (R k) (σ (.n (pkCl k)))).1 := by
        rw [el, v13]
        have := hchs k (by simp; omega)
        simpa [eqChainCh, List.getElem_range'] using this
      obtain ⟨Hk, -, ecl, erun⟩ := packRound_complete (rd := rd) (S := pack8S) (w := w) (σ := σ)
        (pp := .n 9) (cu := .n 15) (pt := .n 13) (q := k) (b := pkB k) (c := pkC k)
        (pre := pkPre k) (cap := pkCap k) (z := 41) (cl := .n (pkCl k)) hbc
        (fun s hs ↦ g s (pk8_mem_roundS hk8 s hs)) (hpre k hk8) hz ec n1 n2 n3 n4 lr
        (by rw [v15]; exact lg1) (by rw [v15]; exact lg2) lch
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
  rw [show pkCl 8 = 352 from rfl] at kl
  rw [show pkC (8 - 1) = lit% pkRunV from rfl] at kr
  -- the tail
  have e353 : σ (.n 353) = tN := by
    have := gT (.frameAddr (.n 353) (vRun lit% pkRunV 12)) (by simp [pk8Tail, addrT])
    simpa [Good, hw] using this
  have e354 : σ (.n 354) = word 65536 0 := gT (.const (.n 354) (word 65536 0)) (by simp [pk8Tail])
  have e355 : σ (.n 355) = σ (.n 15) * σ (.n 354) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  have v365 : σ (.n 355) = cur * gen ^ 16 := by
    rw [e355, e354, v15, show (65536 : ℕ) = 2 ^ 16 from rfl, word_two_pow (by decide)]
  have e356 : σ (.n 356) = word 2 0 := gT (.const (.n 356) (word 2 0)) (by simp [pk8Tail])
  have e357 : σ (.n 357) = σ (.n 0) * σ (.n 356) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  have e358 : σ (.n 358) = σ (.n 357) + σ (.n 1) := gT (.add (.n 358) (.n 357) (.n 1)) (by simp [pk8Tail])
  have e359 : σ (.n 359) = word 2 0 := gT (.const (.n 359) (word 2 0)) (by simp [pk8Tail])
  have e360 : σ (.n 360) = σ (.n 0) * σ (.n 359) := good_mul (by decide) (gT _ (by simp [pk8Tail]))
  refine ⟨σ, by rw [p0, p1, p2, p3, p4], ?_, v5, v9, v13, by rw [v14]; exact L0,
    by rw [v15]; exact L11, e353, by rw [e358, e357, e356, p0, p1, word_gen],
    by rw [e360, e359, p0, word_gen]⟩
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
      · exact VerifySub.holds_read (by decide) (gH _ hm) (by rw [v5]; exact L0)
      · exact VerifySub.holds_read (by decide) (gH _ hm) (by rw [v5]; exact L11)
      · exact VerifySub.holds_read (by decide) (gH _ hm) (by rw [v5]; exact L22)
    · obtain ⟨_, hm, ha⟩ := List.mem_flatten.1 ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
      exact kq q (List.mem_range.1 hq) a ha
  · have hm := ha
    simp only [pk8Tail, addrT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact frameAddr_of_stateAt (by simp) (by rw [e353]; exact hst) (runOf_cells kr)
    · exact VerifySub.holds_store (by decide) (gT _ hm) (by rw [v5, e353]; exact L1)
    · exact e354
    · exact holds_mul (by decide) (gT _ hm)
    · exact VerifySub.holds_store (by decide) (gT _ hm) (by rw [v5, v365]; exact L12)
    · exact VerifySub.holds_store (by decide) (gT _ hm) (by rw [v5, kl]; exact L23)
    · exact e356
    · exact holds_mul (by decide) (gT _ hm)
    · exact e358
    · exact e359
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
  [.load (.n 50) (.n 51) 0, .load (.n 53) (.n 5) 1, .load (.n 55) (.n 5) 12,
    .load (.n 62) (.n 5) 23]

theorem packRem_chk : Fwd.chk 5 packRemPre = some 68 := by decide +kernel

theorem packRem_stores : storesOf 5 packRemPre = packRemS := by decide +kernel

theorem packRemS_head : ∀ j < 5, Atom.load (.n (28 + j)) (.n 8) (8 + j) ∉ packRemS := by
  decide +kernel

/-- **The remainder loop's block, completely**: an honest iteration at `x`, and an oracle giving
the next record's address `tN`, make every atom of the block's honest valuation hold. -/
theorem packRemBlock_complete {x N rec pp pt tN : E} (w : ℕ → E) (hw : w 53 = tN)
    (hs : PackRemHon rd rec pp pt x tN) :
    ∃ σ : Val, [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4)] = [x, N, rec, pp, pt] ∧
      (∀ a, Stmt.atom a ∈ packRemPre → a.Holds rd σ) ∧
      σ (.n 5) = rec * x ∧ σ (.n 6) = pp * x ∧ σ (.n 51) = pt * x ∧
      LoadHolds rd (rec * x) 0 (σ (.n 8)) ∧ LoadHolds rd (rec * x) 11 (σ (.n 9)) ∧
      σ (.n 53) = tN ∧ σ (.n 65) = x * gen + N ∧ σ (.n 67) = x * gen := by
  obtain ⟨t, cur, claim, T, r, g1, g2, ⟨L0, L11, L22⟩, hpa, lr, lg1, lg2, lch, hst,
    ⟨L1, L12, L23⟩⟩ := hs
  simp only [krCap, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd] at L11 L22 L12 L23
  -- the honest valuation
  set l : List E := [x, N, rec, pp, pt] with hl
  have g := (ev_spec rd w packRemPre l packRem_chk).2.2
  have pq : ∀ i (hi : i < 5), Val.ofArgs (ev rd w l packRemPre) (.n i) = l.getD i 0 :=
    fun i hi ↦ ev_params rd w (l := l) packRem_chk (by simpa [hl] using hi)
  rw [show l.length = 5 from rfl, packRem_stores] at g
  generalize Val.ofArgs (ev rd w l packRemPre) = σ at g pq
  have p0 : σ (.n 0) = x := pq 0 (by norm_num)
  have p1 : σ (.n 1) = N := pq 1 (by norm_num)
  have p2 : σ (.n 2) = rec := pq 2 (by norm_num)
  have p3 : σ (.n 3) = pp := pq 3 (by norm_num)
  have p4 : σ (.n 4) = pt := pq 4 (by norm_num)
  have gA : ∀ a, Stmt.atom a ∈ packRemPre → Good rd packRemS w σ a := fun a ha ↦ g _ ha
  have e5 : σ (.n 5) = σ (.n 2) * σ (.n 0) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e6 : σ (.n 6) = σ (.n 3) * σ (.n 0) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have v5 : σ (.n 5) = rec * x := by rw [e5, p2, p0]
  have v6 : σ (.n 6) = pp * x := by rw [e6, p3, p0]
  have v7 : σ (.n 7) = r := load_val (gA (.load (.n 7) (.n 6) 0) (by simp [packRemPre]))
    (by decide) (by rw [v6]; exact lr)
  have v8 : σ (.n 8) = t := load_val (gA (.load (.n 8) (.n 5) 0) (by simp [packRemPre]))
    (by decide) (by rw [v5]; exact L0)
  have v9 : σ (.n 9) = cur := load_val (gA (.load (.n 9) (.n 5) 11) (by simp [packRemPre]))
    (by decide) (by rw [v5]; exact L11)
  have m1 : ∀ s ∈ fsNextT (.n 9) 0 10, s ∈ packRemPre := fun s hs ↦ by
    simp only [packRemPre, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs))))))
  have m2 : ∀ s ∈ fsNextT (.n 9) 1 19, s ∈ packRemPre := fun s hs ↦ by
    simp only [packRemPre, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hs)))))
  have mc : ∀ s ∈ challengeT (.n lit% remRunV) (.n 37) 48, s ∈ packRemPre := fun s hs ↦ by
    simp only [packRemPre, List.mem_append]; exact Or.inl (Or.inr hs)
  obtain ⟨v10, -, H1⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ g s (m1 s hs))
    (by decide) (by rw [v9]; exact lg1)
  obtain ⟨v19, -, H2⟩ := fsNext_complete (C := fun _ _ _ ↦ True) (fun s hs ↦ g s (m2 s hs))
    (by decide) (by rw [v9]; exact lg2)
  have H1' := ((holdsList_atoms (fsNextT_atoms (.n 9) 0 10) True (fun _ ↦ False)).1 (H1 trivial)).1
  have H2' := ((holdsList_atoms (fsNextT_atoms (.n 9) 1 19) True (fun _ ↦ False)).1 (H2 trivial)).1
  have pk1 : FsPackOk σ (.n (9 + 1)) (9 + 1 + 1) dsObserve := (fsNextT_facts (rd := rd) (σ := σ) H1').2
  have pk2 : FsPackOk σ (.n (9 + 10)) (9 + 10 + 1) dsObserve := (fsNextT_facts (rd := rd) (σ := σ) H2').2
  have c1 := fsPack_cells_limb2 (x := .n 10) (b := 11) (t := dsObserve) (by simp)
    fun s hs ↦ g s (m1 s (List.mem_cons_of_mem _ hs))
  have c2 := fsPack_cells_limb2 (x := .n 19) (b := 20) (t := dsObserve) (by simp)
    fun s hs ↦ g s (m2 s (List.mem_cons_of_mem _ hs))
  have hload : ∀ j < 5, LoadHolds rd (σ (.n 8)) (8 + j) ((capOf T).getD j 0) := by
    intro j hj; rw [v8]; exact hpa j hj
  have ecap : ∀ j < 5, σ (.n (28 + j)) = (capOf T).getD j 0 := fun j hj ↦
    load_val (w := w) (gA (.load (.n (28 + j)) (.n 8) (8 + j))
      (by interval_cases j <;> simp [packRemPre, stLoadT])) (packRemS_head j hj) (hload j hj)
  have hcap : CapV σ (vRun 28 4) T := by
    show (vRun 28 4).map σ = capOf T
    apply List.ext_getElem (by simp [capOf])
    intro j h1 h2
    have hj : j < 5 := by simpa using h1
    simp only [List.getElem_map, getElem_vRun]
    rw [ecap j hj, List.getD_eq_getElem _ _ h2]
  have hz : σ (.n 33) = 0 := gA (.const (.n 33) 0) (by simp [packRemPre, padRunT])
  have hins : ∀ v ∈ rate2 9 33, (σ v).limb 2 = 0 := by
    intro v hv
    rcases mem_rateIns hv with h | rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      exacts [c1.1, c1.2, c2.1, c2.2]
    · exact zero_limb2 hz
  have gk : Good rd packRemS w σ (.keccak (rate2 9 33 ++ vRun 28 4) (vRun lit% remRunV 12)
      fsFlags) := gA _ (by simp [packRemPre, permA])
  have hk := keccakA_complete (by simp [rate2, rateIns]) (by simp) gk
    (cells0_of (by simp [rate2, rateIns]) hins hcap)
  have HC : ∀ a, Stmt.atom a ∈ challengeT (.n lit% remRunV) (.n 37) 48 → a.Holds rd σ := by
    intro a ha
    have hm := mc _ ha
    simp only [challengeT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl <;> exact holds_of_pure (by decide) (gA _ hm)
  obtain ⟨q1, q2, -⟩ := sq2_run (b := 9) (z := 33) (c := lit% remRunV) pk1 pk2 hz hcap hk (challengeT_facts HC)
  rw [show (9 + 1 : ℕ) = 10 from rfl, show (9 + 10 : ℕ) = 19 from rfl, v10, v19] at q1 q2
  replace q1 : σ (.n 50) = _ := q1
  -- the round's arithmetic and the next record
  have e51 : σ (.n 51) = σ (.n 4) * σ (.n 0) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have v54 : σ (.n 51) = pt * x := by rw [e51, p4, p0]
  have e52 : σ (.n 52) = σ (.n 7) + σ (.n 50) := gA (.add (.n 52) (.n 7) (.n 50)) (by simp [packRemPre])
  have e53 : σ (.n 53) = tN := by
    have := gA (.frameAddr (.n 53) (vRun lit% remRunV 12)) (by simp [packRemPre, addrT])
    simpa [Good, hw] using this
  have e54 : σ (.n 54) = word 4 0 := gA (.const (.n 54) (word 4 0)) (by simp [packRemPre])
  have e55 : σ (.n 55) = σ (.n 9) * σ (.n 54) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have v58 : σ (.n 55) = cur * gen ^ 2 := by
    rw [e55, e54, v9, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide)]
  have v59 : σ (.n 56) = claim := load_val (gA (.load (.n 56) (.n 5) 22) (by simp [packRemPre]))
    (by decide) (by rw [v5]; exact L22)
  have e57 : σ (.n 57) = σ (.n 52) * σ (.n 10) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e58 : σ (.n 58) = σ (.n 56) + σ (.n 57) := gA (.add (.n 58) (.n 56) (.n 57)) (by simp [packRemPre])
  have e59 : σ (.n 59) = σ (.n 50) * σ (.n 50) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e60 : σ (.n 60) = σ (.n 7) + σ (.n 59) := gA (.add (.n 60) (.n 7) (.n 59)) (by simp [packRemPre])
  have e61 : σ (.n 61) = σ (.n 60) * σ (.n 19) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e62 : σ (.n 62) = σ (.n 58) + σ (.n 61) := gA (.add (.n 62) (.n 58) (.n 61)) (by simp [packRemPre])
  have v65 : σ (.n 62) = (eqRound ⟨T, []⟩ g1 g2 r claim).2.1 := by
    rw [e62, e61, e60, e59, e58, e57, e52, v59, v7, v10, v19, q1]
    rfl
  have e63 : σ (.n 63) = word 2 0 := gA (.const (.n 63) (word 2 0)) (by simp [packRemPre])
  have e64 : σ (.n 64) = σ (.n 0) * σ (.n 63) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  have e65 : σ (.n 65) = σ (.n 64) + σ (.n 1) := gA (.add (.n 65) (.n 64) (.n 1)) (by simp [packRemPre])
  have e66 : σ (.n 66) = word 2 0 := gA (.const (.n 66) (word 2 0)) (by simp [packRemPre])
  have e67 : σ (.n 67) = σ (.n 0) * σ (.n 66) := good_mul (by decide) (gA _ (by simp [packRemPre]))
  refine ⟨σ, by rw [p0, p1, p2, p3, p4], ?_, v5, v6, v54, by rw [v8]; exact L0,
    by rw [v9]; exact L11, e53, by rw [e65, e64, e63, p0, p1, word_gen],
    by rw [e67, e66, p0, word_gen]⟩
  intro a ha
  have hm := ha
  simp only [packRemPre, List.mem_append] at ha
  rcases ha with (((((((ha | ha) | ha) | ha) | ha) | ha) | ha) | ha)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact holds_mul (by decide) (gA _ hm)
    · exact holds_mul (by decide) (gA _ hm)
    · exact VerifySub.holds_read (by decide) (gA _ hm) (by rw [v6]; exact lr)
    · exact VerifySub.holds_read (by decide) (gA _ hm) (by rw [v5]; exact L0)
    · exact VerifySub.holds_read (by decide) (gA _ hm) (by rw [v5]; exact L11)
  · exact H1' a ha
  · exact H2' a ha
  · simp only [stLoadT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact VerifySub.holds_read (packRemS_head 0 (by norm_num)) (gA _ hm) (hload 0 (by norm_num))
    · exact VerifySub.holds_read (packRemS_head 1 (by norm_num)) (gA _ hm) (hload 1 (by norm_num))
    · exact VerifySub.holds_read (packRemS_head 2 (by norm_num)) (gA _ hm) (hload 2 (by norm_num))
    · exact VerifySub.holds_read (packRemS_head 3 (by norm_num)) (gA _ hm) (hload 3 (by norm_num))
    · exact VerifySub.holds_read (packRemS_head 4 (by norm_num)) (gA _ hm) (hload 4 (by norm_num))
  · simp only [padRunT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact holds_of_pure rfl (gA _ hm)
  · simp only [permA, List.mem_singleton, Stmt.atom.injEq] at ha
    subst ha
    exact hk
  · exact HC a ha
  · simp only [addrT, List.mem_cons, List.not_mem_nil, or_false, Stmt.atom.injEq] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try exact holds_of_pure (by decide) (gA _ hm)
    · exact VerifySub.holds_store (by decide) (gA _ hm) (by rw [v54, q1]; exact lch)
    · exact frameAddr_of_stateAt (by simp) (by rw [e53]; exact hst) (runOf_cells q2)
    · exact VerifySub.holds_store (by decide) (gA _ hm) (by rw [v5, e53]; exact L1)
    · exact VerifySub.holds_store (by decide) (gA _ hm) (by rw [v5, v58]; exact L12)
    · exact VerifySub.holds_read (by decide) (gA _ hm) (by rw [v5]; exact L22)
    · exact VerifySub.holds_store (by decide) (gA _ hm) (by rw [v5, v65]; exact L23)

end
end LeanVM.Guest.B1.VerifySub

/-
  LeanVM.Guest.B1.KeccakGkr.LayerLoopsK

  `keccak_layer`'s two loops complete by trees whose permutations write the Spec's words.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerPlaced
public import LeanVM.Guest.B1.KeccakGkr.LayerChainK
public import LeanVM.Guest.B1.KeccakGkr.VkKD
public import LeanVM.Guest.B1.KeccakGkr.Reout
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.Straight
import LeanVM.Guest.CoreLemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-!
# The layer's loops, their words the Spec's

`layerKids_complete` (`LayerPlaced.lean`) builds the pack rounds' loops' trees from their relations: their
permutations' second cells hold words nobody chose. Their bodies read those cells nowhere (`pack8U`, `remU`), so
`Tree.reout` re-chooses them in every iteration as the Spec's (`packNu`): iteration `j` of the eight-round loop, at
the counter `g^j`, permutes from the Spec's sponge after the first `8 j` pack rounds (`LayerData.packSt`); iteration
`i` of the one-round loop from the sponge after the first `8 ⌊y/8⌋ + i`. Their challenge cells hold the pack
challenges (the memory's), which are those sponges' challenges (`LayerData.chs_eq`), and the words they absorb are
the round messages (the memory's), so the chains write their sponges' words (`pack8_kd`, `packRem_kd`) at every
iteration (`pack8_every`, `packRem_every`). `layerKids_completeK`: `layerKids_complete` by trees of `exKT`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## A chain's Spec words from its states -/

theorem chainSpecWords_eq (σ : Val) : ∀ (S : KeccakState) (ps : List PermSpec),
    chainSpecWords σ S ps = (ps.zip (chainOuts S (ps.map (PermSpec.pend σ)))).flatMap
      fun x => [(x.1.c, challengeOf x.2), (x.1.d, powCell x.2)]
  | _, [] => rfl
  | S, p :: ps => by
    rw [chainSpecWords, List.map_cons, chainOuts, List.zip_cons_cons, List.flatMap_cons,
      chainSpecWords_eq _ (p.out σ S) ps]
    rfl

/-- **A chain's challenge cells pin its words**: its second cells re-chosen (`u`), its challenge cells holding
their states' challenges. -/
theorem pin_of_zip {σ : Val} {S : KeccakState} {ps : List PermSpec} {u : List V} (hd : ∀ p ∈ ps, p.d ∈ u)
    (hc : ∀ x ∈ ps.zip (chainOuts S (ps.map (PermSpec.pend σ))), σ x.1.c = challengeOf x.2) :
    ∀ q ∈ specWords σ (fun _ ↦ S) [ps], q.1 ∉ u → σ q.1 = q.2 := by
  simp only [specWords, specWordsFrom, List.append_nil]
  rw [chainSpecWords_eq]
  intro q hq hu
  obtain ⟨x, hx, hq⟩ := List.mem_flatMap.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hc x hx
  · exact absurd (hd _ (List.of_mem_zip hx).1) hu

theorem chainOuts_take (S : KeccakState) : ∀ (A : List (List (E × ℕ))) (n : ℕ),
    chainOuts S (A.take n) = (chainOuts S A).take n
  | [], _ => by simp [chainOuts]
  | _ :: _, 0 => rfl
  | P :: A, n + 1 => by
    rw [List.take_succ_cons, chainOuts, chainOuts, List.take_succ_cons, chainOuts_take _ A n]

/-! ## The pack rounds' sponges -/

namespace LayerData

variable (D : LayerData) (first : ℕ)

/-- The state after the first `k` pack rounds. -/
noncomputable def packSt (k : ℕ) : KeccakState := chainLast (D.nonceSt first) ((D.packMsgs.take k).map pair2)

variable {D first}

/-- **The `n` pack rounds from round `k`** write the pack rounds' states `k ..`. -/
theorem packSt_outs {k : ℕ} (hk : k ≤ D.packMsgs.length) (n : ℕ) :
    chainOuts (D.packSt first k) (((D.packMsgs.drop k).take n).map pair2) =
      ((D.packOuts first).drop k).take n := by
  have h := chainOuts_append (D.nonceSt first) ((D.packMsgs.take k).map pair2) ((D.packMsgs.drop k).map pair2)
  rw [← List.map_append, List.take_append_drop] at h
  rw [List.map_take, chainOuts_take, packSt, packOuts, h, List.drop_left' (by
    rw [chainOuts_length, List.length_map, List.length_take]; omega)]

theorem chs_at (hpm : D.packMsgs.length = D.y) {k : ℕ} (hk : k < D.y) :
    (D.chs first).getD k 0 = challengeOf ((D.packOuts first).getD k default) := by
  have hl : k < (D.packOuts first).length := by rw [packOuts, chainOuts_length, List.length_map, hpm]; exact hk
  rw [chs_eq hpm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
  rfl

end LayerData

/-! ## The eight-round loop's iteration -/

/-- Round `q`'s permutation in the eight-round loop. -/
def pk8P (q : ℕ) : PermSpec :=
  ⟨[(.n (pkB q + 2), .n (pkB q + 3), 1), (.n (pkB q + 5), .n (pkB q + 6), 1)], [.n 26, .n 26, .n 26, .n 27, .n 26],
    .n (pkTok q), .n (pkC q), .n (pkC q + 1), .n (pkC q + 2)⟩

/-- The eight-round loop's values its body reads only as its permutations' outputs: the second cells. -/
def pack8U (first : ℕ) (g : FnId) : List V :=
  if g = packLoopName first then (List.range 8).map fun q ↦ .n (pkC q + 1) else []

theorem kChains_pack8 {first : ℕ} (hf : first < 2) :
    kChains (packLoopName first) = [(List.range 8).map pk8P] ∧ kExt (packLoopName first) = [] := by
  interval_cases first <;> decide +kernel

theorem pack8U_outOnly {first : ℕ} (hf : first < 2) :
    ∀ g fn, coreProgram.find? g = some fn → outOnly (pack8U first g) fn = true := by
  intro g fn hfg
  unfold pack8U
  split_ifs with hg
  · subst hg
    obtain ⟨fn', hf', hb, hp⟩ := find_pack8 hf
    rw [hf', Option.some.injEq] at hfg
    subst hfg
    unfold outOnly
    rw [hb, hp]
    interval_cases first <;> decide +kernel
  · exact outOnly_nil fn

theorem pack8_dataOk {first : ℕ} (hf : first < 2) :
    dataOk (kChains (packLoopName first)) (pack8U first (packLoopName first)) = true := by
  interval_cases first <;> decide +kernel

/-- The eight-round loop's tail call. -/
def pack8Call (name : FnId) : Stmt := .callIf (.n 161) name [.n 163, .n 1, .n 2, .n 3, .n 4, .n 5]

theorem pack8T_eq (name : FnId) : pack8T name = (pack8Pre ++ [pack8Call name]) ++ [.ret []] := by
  simp [pack8T, pack8Call]

theorem pack8Pre_straight : pack8Pre.all Stmt.straight = true := by decide +kernel

theorem pack8Pre_callS : pack8Pre.filterMap Stmt.callS = [] := by decide +kernel

theorem pack8_straight (name : FnId) : (pack8Pre ++ [pack8Call name]).all Stmt.straight = true := by
  rw [List.all_append, pack8Pre_straight]
  rfl

/-- **What an iteration of the eight-round loop gives**: its cursor in the record, the words its rounds absorb,
the challenges they store, its guard and next counter. -/
theorem pack8_facts {name : FnId} {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (pack8T name) = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    LoadHolds rd (σ (.n 2) * σ (.n 0)) 11 (σ (.n 16)) ∧
      (∀ q < 8, LoadHolds rd (σ (.n 16)) (2 * q) (σ (.n (pkB q + 2))) ∧
        LoadHolds rd (σ (.n 16)) (2 * q + 1) (σ (.n (pkB q + 5))) ∧
        LoadHolds rd (σ (.n 4) * σ (.n 0) ^ 8) q (σ (.n (pkC q)))) ∧
      σ (.n 161) = σ (.n 0) * gen + σ (.n 1) ∧ σ (.n 163) = σ (.n 0) * gen := by
  have hbody : Stmt.HoldsList (fun _ _ _ => True) rd σ (pack8T name) False (fun _ => True) :=
    holdsList_of_walk _ (by rw [hw]; exact ⟨fun e he => ⟨hes e he, fun _ _ _ _ => trivial⟩, trivial⟩)
  rw [pack8T, holdsList_append] at hbody
  obtain ⟨H, -⟩ := (holdsList_atoms (allAtoms_of_all pack8Pre_atoms) _ _).1 hbody
  have HH : ∀ a, Stmt.atom a ∈ pk8Head → a.Holds rd σ := fun a ha ↦
    H a (List.mem_append_left _ (List.mem_append_left _ ha))
  have HT : ∀ a, Stmt.atom a ∈ pk8Tail → a.Holds rd σ := fun a ha ↦
    H a (List.mem_append_right _ ha)
  have HR : ∀ q < 8, ∀ a, Stmt.atom a ∈ pkRound q → a.Holds rd σ := fun q hq a ha ↦
    H a (pk8_mem_round hq ha)
  simp only [pk8Head, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Atom.Holds,
    Stmt.atom.injEq, forall_eq] at HH
  obtain ⟨e6, -, -, -, -, e11, e12, e13, e14, -, L16, -⟩ := HH
  simp only [pk8Tail, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, Atom.Holds,
    Stmt.atom.injEq, forall_eq] at HT
  obtain ⟨-, -, -, -, -, e159, e160, e161, e162, e163⟩ := HT
  have hz : ∀ v ∈ [26, 27], σ (.n v) = 0 := by
    intro v hv
    have := HR 0 (by omega) (.const (.n v) (word 0 0)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> simp [pkRound, packRoundT, pkPre, padRunT])
    simpa [Atom.Holds, word_zero] using this
  have hx12 : σ (.n 13) = σ (.n 0) ^ 8 := gen_pow_eight_of _ _ _ _ e11 e12 e13
  refine ⟨by rw [← e6]; exact L16, fun q hq ↦ ?_, by rw [e161, e160, e159, word_gen],
    by rw [e163, e162, word_gen]⟩
  have m1 : ∀ a, Stmt.atom a ∈ fsNextT (.n 16) (2 * q) (pkB q + 1) → a.Holds rd σ := fun a ha ↦
    HR q hq a (by simp only [pkRound, packRoundT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inl
      (Or.inr ha)))))
  have m2 : ∀ a, Stmt.atom a ∈ fsNextT (.n 16) (2 * q + 1) (pkB q + 4) → a.Holds rd σ := fun a ha ↦
    HR q hq a (by simp only [pkRound, packRoundT, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr ha))))
  obtain ⟨l1, p1⟩ := fsNextT_facts m1
  obtain ⟨l2, p2⟩ := fsNextT_facts m2
  have l3 := (packRound_facts (HR q hq) (hz 26 (by simp)) (hz 27 (by simp))).2.2.2.1
  rw [e14, hx12] at l3
  refine ⟨?_, ?_, l3⟩
  · have e : σ (.n (pkB q + 2)) = σ (.n (pkB q + 1)) := p1.1
    rw [e]; exact l1
  · have e : σ (.n (pkB q + 5)) = σ (.n (pkB q + 4)) := p2.1
    rw [e]; exact l2

/-- The Spec's words of the eight-round loop's permutations, on a node: iteration `j` (the counter `g^j`) from the
sponge after the first `8 j` pack rounds. -/
noncomputable def pack8Nu (D : LayerData) (first : ℕ) (g : FnId) (σ : Val) : V → E :=
  specOut σ (fun _ ↦ D.packSt first (8 * Memory.logG (σ (.n 0)))) (kChains g)

theorem pk8P_pend (σ : Val) (q : ℕ) :
    (pk8P q).pend σ = pair2 (σ (.n (pkB q + 2)), σ (.n (pkB q + 5))) := rfl

theorem pair2_getD_take {ms : List (E × E)} {k n q : ℕ} (hq : q < n) (hk : k + n ≤ ms.length) :
    ((ms.drop k).take n).map pair2 = (List.range n).map fun i ↦ pair2 (ms.getD (k + i) (0, 0)) := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]

/-- **An iteration's chain writes its sponge's words** once re-chosen: at the counter `g^j`, from the Spec's sponge
after the first `8 j` pack rounds. -/
theorem pack8_cd {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    {rec cur pt : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first))
    {j : ℕ} (hj : j < D.y / 8) {σ : Val} {es : List Memory.Ev} {vs : List V} (h0 : σ (.n 0) = gen ^ j)
    (h2 : σ (.n 2) = rec) (h4 : σ (.n 4) = pt) (hw : walk σ (pack8T (packLoopName first)) = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) :
    ChainsData (reoutVal (pack8U first) (pack8Nu D first) (packLoopName first) σ)
      (fun _ ↦ D.packSt first (8 * Memory.logG (σ (.n 0)))) [(List.range 8).map pk8P] ∧
      ((List.range 8).map pk8P).map (PermSpec.pend σ) = ((D.packMsgs.drop (8 * j)).take 8).map pair2 := by
  have hpm := hD.pack_len
  have hy := hD.y_lt
  obtain ⟨l16, F, -, -⟩ := pack8_facts hw hes
  have hk0 : D.recK j = 8 * j := by unfold LayerData.recK; split <;> omega
  have r := LayerData.recWords_rec hrec (j := j) (by omega)
  rw [hk0] at r
  rw [h2, h0] at l16
  have v16 : σ (.n 16) = cur * gen ^ (48 + 2 * (8 * j)) := loadHolds_unique l16 (by simpa [krCap] using r.2.1)
  have hlt : j < 2 ^ 64 - 1 := by omega
  have hmsg : ∀ q < 8, σ (.n (pkB q + 2)) = (D.packMsgs.getD (8 * j + q) (0, 0)).1 ∧
      σ (.n (pkB q + 5)) = (D.packMsgs.getD (8 * j + q) (0, 0)).2 ∧
      σ (.n (pkC q)) = challengeOf ((D.packOuts first).getD (8 * j + q) default) := by
    intro q hq
    obtain ⟨f1, f2, f3⟩ := F q hq
    obtain ⟨g1, g2⟩ := LayerData.packReads hpm hxs (k := 8 * j + q) (by omega)
    rw [v16, loadHolds_mul_gen_pow] at f1 f2
    rw [h4, h0, ← pow_mul, loadHolds_mul_gen_pow] at f3
    rw [show 48 + 2 * (8 * j) + 2 * q = 48 + 2 * (8 * j + q) by ring] at f1
    rw [show 48 + 2 * (8 * j) + (2 * q + 1) = 48 + 2 * (8 * j + q) + 1 by ring] at f2
    rw [show j * 8 + q = 8 * j + q by ring] at f3
    have c3 := LayerData.readsAt_getD hpt (k := 8 * j + q) (by rw [LayerData.chs_length hpm]; omega)
    refine ⟨loadHolds_unique f1 g1, loadHolds_unique f2 g2, ?_⟩
    rw [loadHolds_unique f3 c3, LayerData.chs_at hpm (by omega)]
  obtain ⟨hk, -⟩ := kChains_pack8 hf
  have hd := pack8_dataOk hf
  rw [hk] at hd
  have hpend : ((List.range 8).map pk8P).map (PermSpec.pend σ) =
      ((D.packMsgs.drop (8 * j)).take 8).map pair2 := by
    rw [pair2_getD_take (q := 0) (by omega) (by omega), List.map_map]
    refine List.map_congr_left fun q hq ↦ ?_
    have hq' := List.mem_range.mp hq
    simp only [Function.comp, pk8P_pend, (hmsg q hq').1, (hmsg q hq').2.1]
  refine ⟨chainsData_reoutVal hd (fun v _ ↦ by rw [pack8Nu, hk]) (pin_of_zip ?_ ?_), hpend⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simp only [pack8U, pk8P]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · rw [hpend, h0, Memory.logG_gen_pow hlt, LayerData.packSt_outs (by omega)]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zip, List.length_map, List.length_range, List.length_take, List.length_drop,
      lt_min_iff] at hi
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    rw [show (pk8P i).c = .n (pkC i) from rfl, (hmsg i hi.1).2.2, List.getD_eq_getElem _ _ (by omega)]

/-- **An iteration's chain writes its sponge's words** once re-chosen (`pack8_cd`), as `KD`. -/
theorem pack8_kd {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    {rec cur pt : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first))
    {j : ℕ} (hj : j < D.y / 8) {σ : Val} {es : List Memory.Ev} {vs : List V} (h0 : σ (.n 0) = gen ^ j)
    (h2 : σ (.n 2) = rec) (h4 : σ (.n 4) = pt) (hw : walk σ (pack8T (packLoopName first)) = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) :
    KD (packLoopName first) (reoutVal (pack8U first) (pack8Nu D first) (packLoopName first) σ) := by
  obtain ⟨hk, he⟩ := kChains_pack8 hf
  exact ⟨⟨_, by rw [hk]; exact (pack8_cd hf hD hrec hxs hpt hj h0 h2 h4 hw hes).1⟩,
    fun _ a ha ↦ by rw [he] at ha; exact absurd ha List.not_mem_nil⟩

/-- **Every iteration's chain writes its sponge's words** once re-chosen: the eight-round loop's tree from iteration
`j` on, `d + 1` iterations left. -/
theorem pack8_every {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    {rec cur pp pt tb : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first)) :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.y / 8 → t.name = packLoopName first →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.y / 8), rec, pp, pt, tb] rets →
      (t.reout (pack8U first) (pack8Nu D first)).Every KD := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hfn, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn', hf', hb, hpp⟩ := find_pack8 hf
    rw [hf', Option.some.injEq] at hfn
    subst hfn
    rw [hpp] at hp
    simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    rw [hb] at hw
    have hkd := pack8_kd hf hD hrec hxs hpt (j := j) (by omega) p0 p2 p4 hw hes
    obtain ⟨-, -, e161, e163⟩ := pack8_facts hw hes
    have hw' := hw
    rw [pack8T_eq, walk_straight σ [] _ (pack8_straight _), Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ (pack8_straight _)).2.2.2, List.filterMap_append, pack8Pre_callS] at hk
    simp only [List.nil_append, pack8Call, Stmt.callS, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil, mkCall] at hk
    rw [reout_node', Tree.every_node]
    refine ⟨hkd, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Tree.reoutKids, Tree.reoutKids, Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h161 : σ (.n 161) = 0
      · simp only [h161, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        rw [reout_phantom]
        exact Tree.every_phantom
      · simp only [h161, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e163, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (j + 1) k (by omega) hkn hkv
          | exact absurd (by rw [e161, p0, p1]; exact loop_last (by omega)) h161
    · exact hk.2.2.elim

/-! ## The one-round loop's iteration -/

/-- The one-round loop's permutation. -/
def remP : PermSpec :=
  ⟨[(.n 12, .n 13, 1), (.n 15, .n 16, 1)], [.n 18, .n 18, .n 18, .n 19, .n 18], .n 9, .n 20, .n 21, .n 22⟩

/-- The one-round loop's value its body reads only as its permutation's output: the second cell. -/
def remU (first : ℕ) (g : FnId) : List V := if g = remLoopName first then [.n 21] else []

theorem kChains_rem {first : ℕ} (hf : first < 2) :
    kChains (remLoopName first) = [[remP]] ∧ kExt (remLoopName first) = [] := by
  interval_cases first <;> decide +kernel

theorem remU_outOnly {first : ℕ} (hf : first < 2) :
    ∀ g fn, coreProgram.find? g = some fn → outOnly (remU first g) fn = true := by
  intro g fn hfg
  unfold remU
  split_ifs with hg
  · subst hg
    obtain ⟨fn', hf', hb, hp⟩ := find_packRem hf
    rw [hf', Option.some.injEq] at hfg
    subst hfg
    unfold outOnly
    rw [hb, hp]
    interval_cases first <;> decide +kernel
  · exact outOnly_nil fn

theorem rem_dataOk {first : ℕ} (hf : first < 2) :
    dataOk (kChains (remLoopName first)) (remU first (remLoopName first)) = true := by
  interval_cases first <;> decide +kernel

/-- The one-round loop's tail call. -/
def remCall (name : FnId) : Stmt := .callIf (.n 36) name [.n 38, .n 1, .n 2, .n 3, .n 4, .n 5]

theorem packRemT_eq (name : FnId) : packRemT name = (packRemPre ++ [remCall name]) ++ [.ret []] := by
  simp [packRemT, remCall]

theorem packRemPre_straight : packRemPre.all Stmt.straight = true := by decide +kernel

theorem packRemPre_callS : packRemPre.filterMap Stmt.callS = [] := by decide +kernel

theorem rem_straight (name : FnId) : (packRemPre ++ [remCall name]).all Stmt.straight = true := by
  rw [List.all_append, packRemPre_straight]
  rfl

/-- **What an iteration of the one-round loop gives**: its cursor in the record, the words its round absorbs, the
challenge it stores, its guard and next counter. -/
theorem rem_facts {name : FnId} {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (packRemT name) = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    LoadHolds rd (σ (.n 2) * σ (.n 0)) 11 (σ (.n 10)) ∧ LoadHolds rd (σ (.n 10)) 0 (σ (.n 12)) ∧
      LoadHolds rd (σ (.n 10)) 1 (σ (.n 15)) ∧ LoadHolds rd (σ (.n 5) * σ (.n 0)) 0 (σ (.n 20)) ∧
      σ (.n 36) = σ (.n 0) * gen + σ (.n 1) ∧ σ (.n 38) = σ (.n 0) * gen := by
  have hbody : Stmt.HoldsList (fun _ _ _ => True) rd σ (packRemT name) False (fun _ => True) :=
    holdsList_of_walk _ (by rw [hw]; exact ⟨fun e he => ⟨hes e he, fun _ _ _ _ => trivial⟩, trivial⟩)
  rw [packRemT, holdsList_append] at hbody
  obtain ⟨H, -⟩ := (holdsList_atoms (allAtoms_of_all packRemPre_atoms) _ _).1 hbody
  have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := H (.mul (.n 6) (.n 2) (.n 0)) (by simp [packRemPre])
  have l10 : LoadHolds rd (σ (.n 6)) 11 (σ (.n 10)) := H (.load (.n 10) (.n 6) 11) (by simp [packRemPre])
  have m1 : ∀ a, Stmt.atom a ∈ fsNextT (.n 10) 0 11 → a.Holds rd σ := fun a ha ↦
    H a (by simp only [packRemPre, List.mem_append]; exact Or.inl (Or.inl (Or.inl (Or.inr ha))))
  have m2 : ∀ a, Stmt.atom a ∈ fsNextT (.n 10) 1 14 → a.Holds rd σ := fun a ha ↦
    H a (by simp only [packRemPre, List.mem_append]; exact Or.inl (Or.inl (Or.inr ha)))
  obtain ⟨l11, p11⟩ := fsNextT_facts m1
  obtain ⟨l14, p14⟩ := fsNextT_facts m2
  have e23 : σ (.n 23) = σ (.n 5) * σ (.n 0) := H (.mul (.n 23) (.n 5) (.n 0)) (by simp [packRemPre])
  have l20 : LoadHolds rd (σ (.n 23)) 0 (σ (.n 20)) := H (.load (.n 20) (.n 23) 0) (by simp [packRemPre])
  have e34 : σ (.n 34) = word 2 0 := H (.const (.n 34) (word 2 0)) (by simp [packRemPre])
  have e35 : σ (.n 35) = σ (.n 0) * σ (.n 34) := H (.mul (.n 35) (.n 0) (.n 34)) (by simp [packRemPre])
  have e36 : σ (.n 36) = σ (.n 35) + σ (.n 1) := H (.add (.n 36) (.n 35) (.n 1)) (by simp [packRemPre])
  have e37 : σ (.n 37) = word 2 0 := H (.const (.n 37) (word 2 0)) (by simp [packRemPre])
  have e38 : σ (.n 38) = σ (.n 0) * σ (.n 37) := H (.mul (.n 38) (.n 0) (.n 37)) (by simp [packRemPre])
  have c12 : σ (.n 12) = σ (.n 11) := p11.1
  have c15 : σ (.n 15) = σ (.n 14) := p14.1
  refine ⟨by rw [← e6]; exact l10, by rw [c12]; exact l11, by rw [c15]; exact l14, by rw [← e23]; exact l20,
    by rw [e36, e35, e34, word_gen], by rw [e38, e37, word_gen]⟩

/-- The Spec's words of the one-round loop's permutation, on a node: iteration `i` (the counter `g^i`) from the
sponge after the first `8 ⌊y/8⌋ + i` pack rounds. -/
noncomputable def remNu (D : LayerData) (first : ℕ) (g : FnId) (σ : Val) : V → E :=
  specOut σ (fun _ ↦ D.packSt first (8 * (D.y / 8) + Memory.logG (σ (.n 0)))) (kChains g)

/-- **An iteration's chain writes its sponge's words** once re-chosen: at the counter `g^i`, from the Spec's sponge
after the first `8 ⌊y/8⌋ + i` pack rounds. -/
theorem rem_cd {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    {rec cur pt : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first))
    {i : ℕ} (hi : i < D.y % 8) {σ : Val} {es : List Memory.Ev} {vs : List V} (h0 : σ (.n 0) = gen ^ i)
    (h2 : σ (.n 2) = rec * gen ^ (D.y / 8)) (h5 : σ (.n 5) = pt * (gen ^ (D.y / 8)) ^ 8)
    (hw : walk σ (packRemT (remLoopName first)) = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    ChainsData (reoutVal (remU first) (remNu D first) (remLoopName first) σ)
      (fun _ ↦ D.packSt first (8 * (D.y / 8) + Memory.logG (σ (.n 0)))) [[remP]] ∧
      [remP].map (PermSpec.pend σ) = ((D.packMsgs.drop (8 * (D.y / 8) + i)).take 1).map pair2 := by
  have hpm := hD.pack_len
  have hy := hD.y_lt
  obtain ⟨l10, l12, l15, l20, -, -⟩ := rem_facts hw hes
  set k := 8 * (D.y / 8) + i with hkd
  have hk0 : D.recK (D.y / 8 + i) = k := by unfold LayerData.recK; split <;> omega
  have r := LayerData.recWords_rec hrec (j := D.y / 8 + i) (by omega)
  rw [hk0] at r
  rw [h2, h0, mul_assoc, ← pow_add] at l10
  have v10 : σ (.n 10) = cur * gen ^ (48 + 2 * k) := loadHolds_unique l10 (by simpa [krCap] using r.2.1)
  have hlt : i < 2 ^ 64 - 1 := by omega
  obtain ⟨g1, g2⟩ := LayerData.packReads hpm hxs (k := k) (by omega)
  rw [v10, loadHolds_mul_gen_pow] at l12 l15
  have v12 := loadHolds_unique l12 (by simpa using g1)
  have v15 := loadHolds_unique l15 (by rw [show 48 + 2 * k + 1 = 48 + 2 * k + 1 from rfl]; exact g2)
  rw [h5, h0, ← pow_mul, mul_assoc, ← pow_add, loadHolds_mul_gen_pow] at l20
  have c20 := LayerData.readsAt_getD hpt (k := k) (by rw [LayerData.chs_length hpm]; omega)
  have v20 : σ (.n 20) = challengeOf ((D.packOuts first).getD k default) := by
    rw [loadHolds_unique l20 (by rw [show D.y / 8 * 8 + i + 0 = k by omega]; exact c20),
      LayerData.chs_at hpm (by omega)]
  obtain ⟨hk, -⟩ := kChains_rem hf
  have hd := rem_dataOk hf
  rw [hk] at hd
  have hpend : [remP].map (PermSpec.pend σ) = ((D.packMsgs.drop k).take 1).map pair2 := by
    rw [pair2_getD_take (q := 0) (by omega) (by omega)]
    simp only [List.map_cons, List.map_nil, List.range_one, Nat.add_zero, PermSpec.pend, remP, v12, v15]
    rfl
  refine ⟨chainsData_reoutVal hd (fun v _ ↦ by rw [remNu, hk]) (pin_of_zip ?_ ?_), hpend⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [remU, remP]
  · rw [hpend, h0, Memory.logG_gen_pow hlt, ← hkd, LayerData.packSt_outs (by omega)]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simp only [List.length_zip, List.length_cons, List.length_nil, List.length_take, List.length_drop,
      lt_min_iff] at hj
    obtain rfl : j = 0 := by omega
    simp only [List.getElem_zip, List.getElem_cons_zero, List.getElem_take, List.getElem_drop, Nat.add_zero]
    rw [show remP.c = .n 20 from rfl, v20, List.getD_eq_getElem _ _ (by omega)]

/-- **An iteration's chain writes its sponge's words** once re-chosen (`rem_cd`), as `KD`. -/
theorem rem_kd {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    {rec cur pt : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first))
    {i : ℕ} (hi : i < D.y % 8) {σ : Val} {es : List Memory.Ev} {vs : List V} (h0 : σ (.n 0) = gen ^ i)
    (h2 : σ (.n 2) = rec * gen ^ (D.y / 8)) (h5 : σ (.n 5) = pt * (gen ^ (D.y / 8)) ^ 8)
    (hw : walk σ (packRemT (remLoopName first)) = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    KD (remLoopName first) (reoutVal (remU first) (remNu D first) (remLoopName first) σ) := by
  obtain ⟨hk, he⟩ := kChains_rem hf
  exact ⟨⟨_, by rw [hk]; exact (rem_cd hf hD hrec hxs hpt hi h0 h2 h5 hw hes).1⟩,
    fun _ a ha ↦ by rw [he] at ha; exact absurd ha List.not_mem_nil⟩

/-- **Every iteration's chain writes its sponge's words** once re-chosen: the one-round loop's tree from iteration
`i` on, `d + 1` iterations left. -/
theorem rem_every {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    {rec cur pp pt tb : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first)) :
    ∀ (d i : ℕ) (t : Tree) {rets : List E}, i + d + 1 = D.y % 8 → t.name = remLoopName first →
      t.Valid coreProgram rd [gen ^ i, gen ^ (D.y % 8), rec * gen ^ (D.y / 8), pp, tb,
        pt * (gen ^ (D.y / 8)) ^ 8] rets →
      (t.reout (remU first) (remNu D first)).Every KD := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro i t rets hid hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hfn, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    obtain ⟨fn', hf', hb, hpp⟩ := find_packRem hf
    rw [hf', Option.some.injEq] at hfn
    subst hfn
    rw [hpp] at hp
    simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    rw [hb] at hw
    have hkd := rem_kd hf hD hrec hxs hpt (i := i) (by omega) p0 p2 p5 hw hes
    obtain ⟨-, -, -, -, e36, e38⟩ := rem_facts hw hes
    have hw' := hw
    rw [packRemT_eq, walk_straight σ [] _ (rem_straight _), Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ (rem_straight _)).2.2.2, List.filterMap_append, packRemPre_callS] at hk
    simp only [List.nil_append, remCall, Stmt.callS, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil, mkCall] at hk
    rw [reout_node', Tree.every_node]
    refine ⟨hkd, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Tree.reoutKids, Tree.reoutKids, Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h36 : σ (.n 36) = 0
      · simp only [h36, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        rw [reout_phantom]
        exact Tree.every_phantom
      · simp only [h36, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e38, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (i + 1) k (by omega) hkn hkv
          | exact absurd (by rw [e36, p0, p1]; exact loop_last (by omega)) h36
    · exact hk.2.2.elim

/-! ## The loops complete -/

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The layer's loops, complete where it places them**, within their runs' words, by trees whose permutations
write the Spec's words (`exKT`). -/
theorem layerKids_completeK {first : ℕ} (hf : first < 2) {κ : ℕ} (D : LayerData) {iota : E}
    (hD : D.Ok first iota) (CL : ClaimLay) (hCL : CL.Ok first D.c D.y) (bcur bout tbE b : ℕ)
    {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first)))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))) :
    ∀ k ∈ layerKids D first CL bcur bout tbE b, k.taken = true →
      CompleteAtDTBR fs cert κ k.f k.Lin k.args k.Out exKT
        (if k.f = packLoopName first then D.y / 8 * KP + fs (packLoopName first)
          else D.y % 8 * KR + fs (remLoopName first)) := by
  have hpm := hD.pack_len
  have hpl := hD.product_len
  have hrd : ∀ rd : Reader, MemL rd (layerLin D first CL bcur bout tbE b ++
      layerBufs D first (ptr bcur) b) →
      ReadsAt rd (ptr (b + D.y)) (D.recWords first (ptr bcur) (fun _ ↦ 0)) ∧
      ReadsAt rd (ptr bcur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (ptr b) (D.chs first) := fun rd hm ↦
    ⟨memL_entry hm (by simp [layerBufs_eq]),
      (LayerData.xs_split hpl hpm (memL_entry hm (by simp [layerLin]))).2.2.1,
      memL_entry hm (by simp [layerBufs_eq])⟩
  intro k hk ht
  have H := layerKids_complete (cert := cert) (κ := κ) hf D hD CL hCL bcur bout tbE b hP hR k hk ht
  simp only [layerKids, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · have hm0 := pos_of_taken ht
    refine H.reout (U := pack8U first) (ν := pack8Nu D first) (pack8U_outOnly hf)
      fun rd t rets _ hm hn hv hT ↦ ⟨exT_reout (pack8U_outOnly hf) hT, ?_⟩
    obtain ⟨r1, r2, r3⟩ := hrd rd hm
    exact pack8_every hf hD r1 r2 r3 (D.y / 8 - 1) 0 t (by omega) hn (by rw [pow_zero]; exact hv)
  · have hm0 := pos_of_taken ht
    refine H.reout (U := remU first) (ν := remNu D first) (remU_outOnly hf)
      fun rd t rets _ hm hn hv hT ↦ ⟨exT_reout (remU_outOnly hf) hT, ?_⟩
    obtain ⟨r1, r2, r3⟩ := hrd rd hm
    exact rem_every hf hD r1 r2 r3 (D.y % 8 - 1) 0 t (by omega) hn (by rw [pow_zero]; exact hv)

end

end LeanVM.Guest.B1.VerifySub

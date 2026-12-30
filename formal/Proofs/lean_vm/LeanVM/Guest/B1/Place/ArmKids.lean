/-
  LeanVM.Guest.B1.Place.ArmKids

  `open_stacked`'s callees at the merged template placed, from their placed statements: the head's
  bounds, per level `opening_message`, `squeeze_point_from`, `level_positions`, `is_zero` and
  `level_queries`, after the levels the closing rounds, `fold_final_msg`, `is_zero` and the residuals.
-/

module

public import LeanVM.Guest.B1.Place.ArmShape
public import LeanVM.Guest.B1.Place.ArmPtrs
public import LeanVM.Guest.B1.Place.LqAtOP
public import LeanVM.Guest.B1.Place.Lq
public import LeanVM.Guest.B1.Place.Lr
public import LeanVM.Guest.B1.Place.ArmXT
public import LeanVM.Guest.B1.Place.LpAtE
import LeanVM.Guest.B1.Whir.CParting
import LeanVM.Guest.B1.Place.LpProof
public import LeanVM.Guest.Hints
public import LeanVM.Guest.B1.Place.ArmSlow
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Place.HelperAt
public import LeanVM.Guest.B1.Bits.QueryWindowsAt
public import LeanVM.Guest.B1.Whir.SlowSpec
public import LeanVM.Guest.B1.Whir.Config
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.Lift.RegD
public import LeanVM.Guest.B1.Place.ArmDataDefs
public import LeanVM.Guest.B1.Fs.LeafPlaced
public import LeanVM.Guest.B1.Fs.SqueezePointC
public import LeanVM.Guest.B1.Fs.PlainRoundC
public import LeanVM.Guest.B1.Common.Demands
public import LeanVM.Guest.B1.Place.KidsDemT
import LeanVM.Guest.B1.Bits.GrindPlaced
import Mathlib.Data.List.GetD
import LeanVM.Guest.B1.Whir.CHonCall

/-!
# The callees of an arm, by kind

* `CompleteAtDTBR.withTotal`: a callee's tree within its name's bound;
* the Fiat-Shamir callees placed with their runs, no demand (`om_completeAtDem`, `spf_completeAtDem`,
  `pr_completeAtDem`, the last through a sponge pointer naming only its capacity cells);
* `OsKidK`, `osKidKs`: the body's calls' kinds in body order, each at its index (`osKidKs_ix`); `osKV`: a call's values
  (`osCVA`'s entry); `osKidD`, `osKidDs`: the calls with demands, `KidOk` each one's completeness;
* `ArmKidHyps`: what the arm's lift takes of its callees and caller.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- **A callee placed within the bound of its name, by a tree of that many words at most.** -/
theorem CompleteAtDTBR.withTotal {κ : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {T : Reader → Tree → Prop} {Bk : FnId → ℕ}
    (h : CompleteAtDTBR fs cert κ f Lin args Out T (Bk f)) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ T rd t ∧ t.total fs ≤ Bk t.name) (Bk f) := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hT⟩ := hr rd hl hm
    ⟨t, ht, hT, by rw [ht.2.2.2.2.1, ht.1]; exact hn⟩⟩

/-! ## The Fiat-Shamir callees, placed with their runs -/

open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier hiding Layout

/-- A straight leaf's one frame run fits its frame. -/
theorem runLeafOk_fit {f : FnId} {spec : List (ℕ × ℕ)} {P R D j m : ℕ} (hok : RunLeafOk f spec P R D j m)
    (hfit : Lift.RunsFit fs cert) : cert f (.n R) + m ≤ fs f := by
  obtain ⟨fn, as, vs, hf, hs, -, -, -, -, hru, -, -⟩ := hok
  have hm : (V.n R, m) ∈ runs (as.map Ev.atom) := by rw [hru]; exact List.mem_singleton_self _
  obtain ⟨e, he, hre⟩ := List.mem_filterMap.mp hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
  cases a with
  | frameAddr p run =>
    cases run with
    | nil => simp [Ev.run?] at hre
    | cons r rs =>
      simp only [Ev.run?, Option.some.injEq, Prod.mk.injEq] at hre
      obtain ⟨rfl, rfl⟩ := hre
      exact hfit f fn hf p _ rs (by rw [blockAtoms_straight hs]; exact ha)
  | _ => simp [Ev.run?] at hre

/-- **What a callee returning its one run of `T` at its frame pointer gives**: the results, the run at
`fp + cert f (.n R)`, no demand. -/
def RunOutAt (cert : FnId → V → ℕ) (f : FnId) (R : ℕ) (T : KeccakState) (pre post : List E) :
    ℕ → List E → Layout → Layout → Prop := fun fp rets Lout Ldem =>
  rets = pre ++ ofK (addressOfIndex (fp + cert f (.n R))) :: post ∧
    Lout = [(fp + cert f (.n R), cellsList T)] ∧ Ldem = []

/-- **A straight leaf returning its one frame run, with no demand**: at every frame pointer within `fs f` words, its
run at `fp + cert f (.n R)`, its loads fixed on the memories holding its words, its relation holding on those
memories holding the run. -/
theorem completeAtDem_of_runLeafOk {f : FnId} {spec : List (ℕ × ℕ)} {P R D m : ℕ} {pre post : List E}
    (hok : RunLeafOk f spec P R D pre.length m) (hfit : Lift.RunsFit fs cert) (κ : ℕ) {Lin : ℕ → Layout}
    {args : List E} {T : KeccakState} (hm : (cellsList T).length = m)
    (hfix : ∀ fp, FixedReads κ spec args (Lin fp))
    (hrel : ∀ fp rd, LowDef κ rd → MemL rd ((fp + cert f (.n R), cellsList T) :: Lin fp) →
      coreProgram.Rel rd f args (pre ++ ofK (addressOfIndex (fp + cert f (.n R))) :: post)) :
    CompleteAtDem fs cert κ f Lin args (RunOutAt cert f R T pre post) (fun _ _ => True) (fs f) := by
  intro fp
  have hw : Within ([(fp + cert f (.n R), cellsList T)] ++ []) fp (fs f) := by
    have := runLeafOk_fit hok hfit
    intro q hq
    simp only [List.append_nil, List.mem_singleton] at hq
    subst hq
    dsimp only
    omega
  refine ⟨fs f, [], _, _, [], le_rfl, ⟨rfl, rfl, rfl⟩, hw, by rw [List.append_nil]; exact List.pairwise_singleton _ _,
    fun rd hl hL => ?_⟩
  have hL' : MemL rd ([(fp + cert f (.n R), cellsList T)] ++ Lin fp) := by simpa using hL
  have hreg : RegPtrs spec args (RegionL (Lin fp)) :=
    fixedReads_region (hfix fp) ⟨rd, hl, (Main.memL_append.mp hL').2⟩
  have hj : (pre ++ ofK (addressOfIndex (fp + cert f (.n R))) :: post)[pre.length]? =
      some (ofK (addressOfIndex (fp + cert f (.n R)))) := by simp
  have h := (relAtInT_of_runLeafOkAt hok κ hreg hfit fp hm hj (hrel fp)).2 rd hl hL'
  have e : (fun i => RegionL (Lin fp) i ∨ RegionL ([] : Layout) i) = RegionL (Lin fp) := by
    funext i
    simp [RegionL]
  rw [e]
  exact h

private theorem squeezeN_length : ∀ (n : ℕ) (s : Fs), (s.squeezeN n).1.length = n
  | 0, _ => rfl
  | n + 1, s => by simp only [Fs.squeezeN, List.length_cons, squeezeN_length n]

/-- **`opening_message__L{n}_L1` placed with its run, no demand**: through the run of `S` at `t`, the words `xs` and
the nonce at the cursor `cu`, `xs` at `out`, on every memory holding its words. -/
theorem om_completeAtDem (hfit : Lift.RunsFit fs cert) (κ : ℕ) {n : ℕ} (hn : (n, 1) ∈ omDeployed)
    (S : KeccakState) (xs : List E) (hl : xs.length = n) (nn t cu out : E) (Lin : ℕ → Layout)
    (hM : ∀ fp rd, LowDef κ rd → MemL rd (Lin fp) →
      Whir.RunHeld rd t S ∧ ReadsAt rd cu (xs ++ [nn]) ∧ ReadsAt rd out xs) :
    CompleteAtDem fs cert κ (omName (n, 1)) Lin [t, cu, out]
      (RunOutAt cert (omName (n, 1)) (omRunP n - 22) (omState ⟨S, []⟩ xs (some nn))
        [challengeOf (omState ⟨S, []⟩ xs (some nn)), powLane (omState ⟨S, []⟩ xs (some nn))]
        [cu * gen ^ (n + 1)])
      (fun _ _ => True) (fs (omName (n, 1))) := by
  have hsim := (sim_ofWords S).omState xs (some nn)
  refine completeAtDem_of_runLeafOk (om_ok n hn) hfit κ (by simp [cellsList]) (fun fp q hq => ?_)
    (fun fp rd hl' hm => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact ⟨xs ++ [nn], by simp [hl], fun rd hl hm => (hM fp rd hl hm).2.1⟩
    · exact ⟨xs, hl, fun rd hl hm => (hM fp rd hl hm).2.2⟩
    · exact ⟨cellsList S, by simp [cellsList], fun rd hl hm => Whir.RunHeld.readsAt (hM fp rd hl hm).1⟩
  · obtain ⟨hrun, hcu, hout⟩ := hM fp rd hl' fun q hq => hm q (List.mem_cons_of_mem _ hq)
    refine (opening_message_holds (n, 1) hn rd _ _).mpr ?_
    obtain ⟨hcur, hnn⟩ := readsAt_append_one hcu
    simp only [MeaningOpeningMessage, ↓reduceIte]
    refine ⟨xs, hl, hcur, hout, nn, fun _ => hl ▸ hnn, capOf S,
      (ptrAt_of_reads (Whir.RunHeld.readsAt hrun)).capAt, ?_⟩
    rw [hsim]
    exact ⟨_, stateAt_of_readsAt (hm _ (List.mem_cons_self ..)), rfl⟩

/-- **`squeeze_point_from__L{n}` placed with its run, no demand**: through the run of `S` at `t`, the point at `p`
holding `z` and the `n - 1` squeezes from `S`, on every memory holding its words. -/
theorem spf_completeAtDem (hfit : Lift.RunsFit fs cert) (κ : ℕ) {n : ℕ} (hn : n ∈ spfDeployed)
    (S : KeccakState) (t z p : E) (Lin : ℕ → Layout)
    (hM : ∀ fp rd, LowDef κ rd → MemL rd (Lin fp) →
      Whir.RunHeld rd t S ∧ ReadsAt rd p (z :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1)) :
    CompleteAtDem fs cert κ (spfName n) Lin [t, z, p]
      (RunOutAt cert (spfName n) (16 * (n - 2) + 13) ((⟨S, []⟩ : Fs).squeezeN (n - 1)).2.state [] [])
      (fun _ _ => True) (fs (spfName n)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  rw [List.mem_range] at hi
  have hsq := (sim_ofWords S).squeezeN_succ (i + 4)
  rw [show i + 6 - 1 = i + 4 + 1 by omega] at hM ⊢
  rw [show i + 6 - 2 = i + 4 by omega]
  refine completeAtDem_of_runLeafOk (spf_ok i hi) hfit κ (by simp [cellsList]) (fun fp q hq => ?_)
    (fun fp rd hl' hm => ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨_, by simp [squeezeN_length], fun rd hl hm => (hM fp rd hl hm).2⟩
    · exact ⟨cellsList S, by simp [cellsList], fun rd hl hm => Whir.RunHeld.readsAt (hM fp rd hl hm).1⟩
  · obtain ⟨hrun, hpt⟩ := hM fp rd hl' fun q hq => hm q (List.mem_cons_of_mem _ hq)
    refine (squeeze_point_from_holds (i + 6) hn rd _ _).mpr ?_
    simp only [MeaningSqueezePointFrom]
    rw [show i + 6 - 1 = i + 4 + 1 by omega]
    refine ⟨capOf S, (ptrAt_of_reads (Whir.RunHeld.readsAt hrun)).capAt, ?_⟩
    rw [hsq]
    exact ⟨hpt, _, stateAt_of_readsAt (hm _ (List.mem_cons_self ..)), rfl⟩

/-- The squeeze after a round's two words. -/
abbrev prSq (S : KeccakState) (c0 c2 : E) : E × Fs := ((⟨S, []⟩ : Fs).absorbAll [c0, c2] dsObserve).squeeze

/-- **`plain_round` placed with its run, no demand**: through the sponge pointer `t` naming `S` (its capacity cells
only), the round's words `c0`, `c2` at the cursor `p`, on every memory holding its words. -/
theorem pr_completeAtDem (hfit : Lift.RunsFit fs cert) (κ : ℕ) (S : KeccakState) (c0 c2 t p cl : E)
    (Lin : ℕ → Layout)
    (hM : ∀ fp rd, LowDef κ rd → MemL rd (Lin fp) → PtrAt rd t S ∧ ReadsAt rd p [c0, c2]) :
    CompleteAtDem fs cert κ fn_idx% «plain_round» Lin [t, p, cl]
      (RunOutAt cert fn_idx% «plain_round» 31 (prSq S c0 c2).2.state []
        [p * gen ^ 2, c0 + (prSq S c0 c2).1 * (cl + (1 + (prSq S c0 c2).1) * c2), (prSq S c0 c2).1])
      (fun _ _ => True) (fs fn_idx% «plain_round») := by
  have hf := hfit _ _ find_plain_round _ _ _ pr_frame
  simp only [List.length_cons, List.length_nil] at hf
  have hsim := ((sim_ofWords S).absorbAll [c0, c2] dsObserve).squeeze
  intro fp
  refine ⟨fs fn_idx% «plain_round», [], _, _, [], le_rfl, ⟨rfl, rfl, rfl⟩, fun q hq ↦ ?_,
    by rw [List.append_nil]; exact List.pairwise_singleton _ _, fun rd hl hL ↦ ?_⟩
  · simp only [List.append_nil, List.mem_singleton] at hq
    subst hq
    simp only [cellsList, List.length_cons, List.length_nil]
    omega
  have hL' : MemL rd ([(fp + cert fn_idx% «plain_round» (.n 31), cellsList (prSq S c0 c2).2.state)] ++ Lin fp) := by
    simpa using hL
  rw [region_or_nil]
  refine relAtInT_of_runLeafAt find_plain_round pr_straight rfl κ fp (fun i hi ↦ ?_)
    (fun rd' hl' hm ↦ ⟨?_, fun σ hp hr has ↦ ⟨fun q hq ↦ ?_, fun A hA ↦ ?_⟩⟩) rd hl hL'
  · obtain ⟨q, hq, h1, h2⟩ := hi
    rw [List.mem_singleton] at hq
    subst hq
    rw [pr_runs]
    exact ⟨_, List.mem_singleton_self _, h1, by simpa [cellsList] using h2⟩
  · obtain ⟨hpt, hcu⟩ := hM fp rd' hl' fun q hq ↦ hm q (List.mem_cons_of_mem _ hq)
    refine (plain_round_holds rd' _ _).mpr ?_
    simp only [MeaningPlainRound]
    refine ⟨c0, c2, hcu, capOf S, hpt.capAt, ?_⟩
    rw [hsim]
    exact ⟨_, stateAt_of_readsAt (hm (_, _) (List.mem_cons_self ..)), rfl⟩
  · rw [pr_params] at hp
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at hp hr
    have hc : σ (.n 48) = σ (.n 47) := has _ (List.mem_of_getElem? pr_copy)
    rw [pr_addrs, List.mem_singleton] at hq
    subst hq
    show σ (.n 47) = _
    rw [← hc]
    exact hr.1
  · rw [pr_params] at hp
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at hp
    have hm' : MemL rd' (Lin fp) := fun q hq ↦ hm q (List.mem_cons_of_mem _ hq)
    have hreg : ∀ (x : E) (o : ℕ) (v : E), (∀ rd, LowDef κ rd → MemL rd (Lin fp) → LoadHolds rd x o v) →
        ∃ i, x.limb 0 * addressOfIndex o = addressOfIndex i ∧ RegionL (Lin fp) i :=
      fun x o v h ↦ forced_load_region hl' hm' h
    rw [pr_loads, hp.1, hp.2.1] at hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨i, hi, hr⟩ := hreg p 0 c0 fun rd hl hm ↦ (hM fp rd hl hm).2 0 (by simp)
      exact ⟨i, hi, hr⟩
    · obtain ⟨i, hi, hr⟩ := hreg p 1 c2 fun rd hl hm ↦ (hM fp rd hl hm).2 1 (by simp)
      exact ⟨i, hi, hr⟩
    · obtain ⟨i, hi, hr⟩ := hreg t (8 + 0) _ fun rd hl hm ↦ (hM fp rd hl hm).1 0 (by omega)
      exact ⟨i, hi, hr⟩
    · obtain ⟨i, hi, hr⟩ := hreg t (8 + 1) _ fun rd hl hm ↦ (hM fp rd hl hm).1 1 (by omega)
      exact ⟨i, hi, hr⟩
    · obtain ⟨i, hi, hr⟩ := hreg t (8 + 2) _ fun rd hl hm ↦ (hM fp rd hl hm).1 2 (by omega)
      exact ⟨i, hi, hr⟩
    · obtain ⟨i, hi, hr⟩ := hreg t (8 + 3) _ fun rd hl hm ↦ (hM fp rd hl hm).1 3 (by omega)
      exact ⟨i, hi, hr⟩
    · obtain ⟨i, hi, hr⟩ := hreg t (8 + 4) _ fun rd hl hm ↦ (hM fp rd hl hm).1 4 (by omega)
      exact ⟨i, hi, hr⟩

end
end LeanVM.Guest.B1

/-!
# The callees, placed

* `winW … l p`: level `l`'s windows' pointers in the queries' cells, its `level_positions` at `p` (the
  pointers into its decoders' runs, `winPtrsA`); `runsS … l p`: those runs.
* `osLq_static`: a level's honest data as `level_queries`' static facts; `osFold_fn`: its folds a function of its
  positions' words.
* `osKidD`, `osKidDs`, `KidOk`: the calls with demands; `ArmKidHyps`: the arm's hypotheses.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-! ## Small facts -/

theorem regionL_append_left {L L' : Layout} {i : ℕ} (h : RegionL L i) : RegionL (L ++ L') i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  exact ⟨q, List.mem_append_left _ hq, h1, h2⟩

theorem regionL_append_right {L L' : Layout} {i : ℕ} (h : RegionL L' i) : RegionL (L ++ L') i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  exact ⟨q, List.mem_append_right _ hq, h1, h2⟩

/-! ## The window pointers -/

/-- Level `l`'s window pointers, its `level_positions` at `p`. -/
def winPtrsA (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (l p : ℕ) : List E :=
  sqWinPtrs fs cert (lpLvP (osLvA c l).depth (osLvA c l).capDepth) (lpLoopA c l)
    (osLvA c l).squeezes (lpKidsAt fs (osPositionsName (osLvA c l)) (osLvA c l).squeezes p)

/-- Level `l`'s windows' pointers in the queries' cells, `qWins` past its positions, its
`level_positions` at `p`. -/
def winW (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (b0 l p : ℕ) : Layout :=
  [(baseA c b0 osIxQposA + qWins + (osLvA c l).posOff, winPtrsA fs cert c l p)]

/-- Level `l`'s decoders' runs, its `level_positions` at `p`. -/
def runsS (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (D : ℕ → OsLvData) (l p : ℕ) :
    Layout :=
  lpRuns fs cert (osPositionsName (osLvA c l)) (lpLoopA c l) (osLvA c l).squeezes
    (osLvA c l).depth (osLvA c l).capDepth (D l).S (sqSample (D l).w0 (D l).S) p

theorem winPtrsA_length (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (l p : ℕ) :
    (winPtrsA fs cert c l p).length = (osLvA c l).squeezes * (192 / (osLvA c l).depth) := by
  simp only [winPtrsA, sqWinPtrs, List.length_map, List.length_range]
  rfl

theorem winW_eq (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (b0 l p : ℕ) :
    winW fs cert c b0 l p =
      [(baseA c b0 osIxQposA + qWins + (osLvA c l).posOff, winPtrsA fs cert c l p)] := rfl

/-- Query `k`'s windows' pointer, `qWins` past its position. -/
theorem regionL_winW {c : OsCfg} {b0 l p k : ℕ}
    (hk : k < (osLvA c l).squeezes * (192 / (osLvA c l).depth)) :
    RegionL (winW fs cert c b0 l p) (baseA c b0 osIxQposA + (osLvA c l).posOff + (qWins + k)) := by
  rw [winW_eq]
  refine ⟨_, List.mem_singleton_self _, ?_, ?_⟩
  · dsimp only; omega
  · simp only [winPtrsA_length]; omega

/-- Query `k`'s windows' pointer, loaded from the level's cells. -/
theorem winW_load {rd : Reader} {c : OsCfg} {b0 l p k : ℕ} (hm : MemL rd (winW fs cert c b0 l p))
    (hk : k < (winPtrsA fs cert c l p).length) :
    LoadHolds rd (ofK (addressOfIndex (baseA c b0 osIxQposA + (osLvA c l).posOff))) (qWins + k)
      (winPtrsA fs cert c l p)[k] :=
  (loadHolds_ofK_iff (by omega)).mp (memL_run_load hm hk)

/-! ## A level -/

section Honest

variable {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}

theorem osTieA_succ (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (l j : ℕ) :
    osTieA H l (j + 1) = if H.ops l j = H.ops l (j + 1) then (oqSA c l).pd + 2
      else if Nat.log2 (H.ops l (j + 1) ^^^ H.ops l j) < (oqSA c l).pd then
        2 + Nat.log2 (H.ops l (j + 1) ^^^ H.ops l j) else 1 := by
  unfold osTieA
  rw [show (if j + 1 = 0 then none else some (H.ops l (j + 1 - 1))) = some (H.ops l j) by simp]
  rfl

/-- Every query is a path's. -/
theorem osOpened_of (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    {k : ℕ} (hk : k < (osLvA c l).queries) : ∃ j < (osLvA c l).queries, H.slot l j = k := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ((H.cover l hl).mem_iff.mpr (List.mem_range.mpr hk))
  exact ⟨j, List.mem_range.mp hj, rfl⟩

/-- The paths' positions ascend. -/
theorem osOps_le (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    {a b : ℕ} (hab : a ≤ b) (hb : b < (osLvA c l).queries) : H.ops l a ≤ H.ops l b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact (ih (by omega)).trans (H.ops_mono l hl b hb)

/-- **Paths at one position have one row**: the paths between are at it too. -/
theorem osRows_eq (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    {a b : ℕ} (hab : a ≤ b) (hb : b < (osLvA c l).queries) (heq : H.ops l a = H.ops l b) :
    H.rows l b = H.rows l a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have h1 := osOps_le H hl hab (by omega)
    have h2 := H.ops_mono l hl b hb
    rw [(H.same l hl b hb (by omega)).1, ih (by omega) (by omega)]

/-- A query's position's word in the queries' cells. -/
theorem osPos_word (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    (hqS : (osLvA c l).queries ≤ (osLvA c l).squeezes * (192 / (osLvA c l).depth))
    (hper : 0 < 192 / (osLvA c l).depth) {k : ℕ} (hk : k < (osLvA c l).queries) :
    (osOwnA H.own osIxQposA).getD ((osLvA c l).posOff + k) 0 = eOfNat (H.qs l k) := by
  have hper' : 0 < osPerA c l := hper
  have hj : k / osPerA c l < (osLvA c l).squeezes :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact lt_of_lt_of_le hk hqS)
  have hv := H.posW l hl (k / osPerA c l) hj (k % osPerA c l) (Nat.mod_lt _ hper')
  rw [Nat.add_assoc, Nat.mul_comm, Nat.div_add_mod k (osPerA c l)] at hv
  rw [hv, ← H.qs_eq l hl k hk]

/-- **A level's folds are a function of its positions' words**: queries of one position have one fold. -/
theorem osFold_fn (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    (hF : LvFacts c l) :
    ∃ fo : E → E, ∀ k < (osLvA c l).queries,
      fo ((osOwnA H.own osIxQposA).getD ((osLvA c l).posOff + k) 0) =
        (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + k) 0 := by
  classical
  have hd : (osLvA c l).depth ≤ 30 := (qwShape_all _ (lpTable_facts _ hF.1).2).2.1
  -- a query's fold is its path's row's
  have hpath : ∀ k < (osLvA c l).queries, ∃ j < (osLvA c l).queries, H.qs l k = H.ops l j ∧
      (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + k) 0 =
        foldRow (lanesOf (baseIndex (oqSA c l).base) (oqSA c l).folds (H.rows l j)) (H.alphas l) :=
      fun k hk ↦ by
    obtain ⟨j, hj, rfl⟩ := osOpened_of H hl hk
    exact ⟨j, hj, (H.slot_ok l hl j hj).2, H.folds l hl j hj⟩
  have h64 : ∀ k < (osLvA c l).queries, H.qs l k < 2 ^ 64 := fun k hk ↦ by
    obtain ⟨j, hj, hjk, -⟩ := hpath k hk
    rw [hjk]
    exact lt_of_lt_of_le (H.ops_lt l hl j hj) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨fun x ↦ if h : ∃ k, k < (osLvA c l).queries ∧ eOfNat (H.qs l k) = x then
    (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + h.choose) 0 else 0, fun k hk ↦ ?_⟩
  rw [osPos_word H hl hF.2.2.2.2.1 hF.2.2.2.2.2.1 hk]
  have hex : ∃ k', k' < (osLvA c l).queries ∧ eOfNat (H.qs l k') = eOfNat (H.qs l k) := ⟨k, hk, rfl⟩
  obtain ⟨hk', he⟩ := hex.choose_spec
  simp only [dite_eq_left hex]
  obtain ⟨j, hj, hjk, hf⟩ := hpath k hk
  obtain ⟨j', hj', hjk', hf'⟩ := hpath _ hk'
  have hop : H.ops l j' = H.ops l j := by
    rw [← hjk', ← hjk]; exact eOfNat_inj (h64 _ hk') (h64 _ hk) he
  have hrow : H.rows l j' = H.rows l j := by
    rcases Nat.le_total j j' with h | h
    · exact osRows_eq H hl h hj' hop.symm
    · exact (osRows_eq H hl h hj hop).symm
  rw [hf, hf', hrow]

/-- **Level `l`'s static facts**, as `level_queries` takes them: its paths tied in order, the marks and folds its
queries' cells end with, the final level's folds the final polynomial's values. -/
theorem osLq_static (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) {l : ℕ} (hl : l < c.levels.length)
    (hpd : (oqSA c l).pd + (osLvA c l).capDepth = (osLvA c l).depth) :
    LqStatic (oqSA c l) (osLvA c l).capDepth (osLvA c l).queries
      (if l = c.yrLevel then (osLvA c l).logCols else 0) (if l = c.yrLevel then 1 else 0) (H.alphas l) (H.hsv l)
      (H.qs l)
      (fun k ↦ (osOwnA H.own osIxQposA).getD (qMark + (osLvA c l).posOff + k) 0)
      (fun k ↦ (osOwnA H.own osIxQposA).getD (qFold + (osLvA c l).posOff + k) 0)
      (H.slot l) (osTieA H l) (H.ops l) (H.rows l) (H.sibs l) := by
  refine ⟨⟨fun j hj ↦ ⟨(H.slot_ok l hl j hj).1, ?_, H.rows_len l hl j hj, H.sibs_len l hl j hj⟩,
    fun _ ↦ rfl, fun j hj ↦ ?_⟩, fun j hj ↦ ⟨(H.slot_ok l hl j hj).2, H.marks l hl j hj,
      by rw [qwFold, H.alphas_len l hl]; exact H.folds l hl j hj⟩,
    fun hf ↦ ?_⟩
  · rw [hpd]
    exact H.ops_lt l hl j hj
  · rw [osTieA_succ]
    by_cases heq : H.ops l j = H.ops l (j + 1)
    · -- one position: one opening
      obtain ⟨hr, hs⟩ := H.same l hl j hj heq
      refine Or.inr (Or.inr ⟨by simp only [heq, ↓reduceIte], ?_⟩)
      simp only [oqQW, ← heq, hr, hs]
    · -- neighbouring positions part in the cap, or below it where their paths meet
      have hlt := Nat.lt_of_le_of_ne (H.ops_mono l hl j hj) heq
      obtain ⟨h1, h2, h3⟩ := Whir.xor_parting hlt
      by_cases ht : Nat.log2 (H.ops l (j + 1) ^^^ H.ops l j) < (oqSA c l).pd
      · exact Or.inr (Or.inl ⟨_, ht, by simp only [heq, ht, ↓reduceIte], h1, h2, h3,
          H.ties l hl j hj heq ht⟩)
      · exact Or.inl ⟨by simp only [heq, ht, ↓reduceIte], Whir.parting_cap (Nat.le_of_not_lt ht) h1 h2 h3⟩
  · have hy : l = c.yrLevel := by
      by_contra h
      exact absurd hf (by simp [h])
    subst hy
    simp only [↓reduceIte]
    refine ⟨H.hsv_len, fun k hk ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := osOpened_of H hl hk
    show (osOwnA H.own osIxQposA).getD (qFold + (osLvA c c.yrLevel).posOff + H.slot c.yrLevel j) 0 = _
    rw [H.folds c.yrLevel hl j hj, (H.slot_ok c.yrLevel hl j hj).2]
    exact H.finals j hj

end Honest

/-! ## The callees with demands -/

/-- The kinds of the body's calls: the head's two `assert_small_g_power`; per level its rounds' `plain_round`, then
`squeeze_point_from` (non-final) or `opening_message` (final), `level_positions`, `is_zero` of `λ` (non-final),
`level_queries`; the closing rounds; the finish's `fold_final_msg`, the basis rows' `is_zero`, per non-final level
`level_residual`, `is_zero` and `level_residual_slow`. -/
inductive OsKidK where
  | asg (i : ℕ)
  | rnd (l j : ℕ)
  | spf (l : ℕ)
  | om (l : ℕ)
  | lp (l : ℕ)
  | izl (l : ℕ)
  | lq (l : ℕ)
  | otr (j : ℕ)
  | ffm
  | izb (l : ℕ)
  | res (l : ℕ)
  | izr (l : ℕ)
  | slow (l : ℕ)

/-- Level `l`'s calls' kinds, in body order. -/
def osLvKs (c : OsCfg) (l : ℕ) : List OsKidK :=
  (List.range (osLvA c l).folds).map (.rnd l) ++
    if l = c.yrLevel then [.om l, .lp l, .lq l] else [.spf l, .lp l, .izl l, .lq l]

/-- **The body's calls' kinds, in body order.** -/
def osKidKs (c : OsCfg) : List OsKidK :=
  [.asg 0, .asg 1] ++ (List.range c.levels.length).flatMap (osLvKs c) ++
    (List.range c.yrLog).map .otr ++ [.ffm] ++ (List.range c.yrLevel).map .izb ++
    (List.range c.yrLevel).flatMap fun l ↦ [.res l, .izr l, .slow l]

/-- The index of level `l`'s first call. -/
def osLvIx (c : OsCfg) : ℕ → ℕ
  | 0 => 2
  | l + 1 => osLvIx c l + (osLvA c l).folds + if l = c.yrLevel then 3 else 4

/-- The index of level `l`'s first call after its rounds. -/
def osMsgIx (c : OsCfg) (l : ℕ) : ℕ := osLvIx c l + (osLvA c l).folds

/-- The index of level `l`'s `level_positions` call. -/
def osLpIx (c : OsCfg) (l : ℕ) : ℕ := osMsgIx c l + 1

/-- The index of the first closing round's call. -/
def osTlIx (c : OsCfg) : ℕ := osLvIx c c.levels.length

/-- The index of the finish's first call, `fold_final_msg`'s. -/
def osFnIx (c : OsCfg) : ℕ := osTlIx c + c.yrLog

/-- **A call's index in body order.** -/
def OsKidK.ix (c : OsCfg) : OsKidK → ℕ
  | .asg i => i
  | .rnd l j => osLvIx c l + j
  | .spf l | .om l => osMsgIx c l
  | .lp l => osLpIx c l
  | .izl l => osMsgIx c l + 2
  | .lq l => osMsgIx c l + if l = c.yrLevel then 2 else 3
  | .otr j => osTlIx c + j
  | .ffm => osFnIx c
  | .izb l => osFnIx c + 1 + l
  | .res l => osFnIx c + 1 + c.yrLevel + 3 * l
  | .izr l => osFnIx c + 1 + c.yrLevel + 3 * l + 1
  | .slow l => osFnIx c + 1 + c.yrLevel + 3 * l + 2

/-- A call's callee. -/
def OsKidK.f (c : OsCfg) : OsKidK → FnId
  | .asg _ => fn_idx% «assert_small_g_power»
  | .rnd _ _ | .otr _ => fn_idx% «plain_round»
  | .spf l => spfName (osLvA c l).logCols
  | .om _ => omName (c.yrLen, 1)
  | .lp l => osPositionsName (osLvA c l)
  | .izl _ | .izb _ | .izr _ => fn_idx% «is_zero»
  | .lq l => osQueriesName c l (osLvA c l)
  | .ffm => foldFinalMsgName c.yrLog
  | .res l => osResidualName (osLvA c l)
  | .slow l => osSlowName c (osLvA c l)

/-- A call's selector count (a dispatch's selector leads its values) and argument count. -/
def OsKidK.sig : OsKidK → ℕ × ℕ
  | .asg _ => (0, 2)
  | .rnd _ _ | .otr _ | .om _ | .spf _ => (0, 3)
  | .lp _ => (1, 5)
  | .izl _ | .izb _ | .izr _ => (0, 1)
  | .lq _ => (1, 6)
  | .ffm => (0, 2)
  | .res _ => (0, 5)
  | .slow _ => (0, 7)

/-- The first value of the run a Fiat-Shamir callee returns. -/
def OsKidK.runR (c : OsCfg) : OsKidK → ℕ
  | .rnd _ _ | .otr _ => 31
  | .om _ => omRunP c.yrLen - 22
  | .spf l => 16 * ((osLvA c l).logCols - 2) + 13
  | _ => 0

/-- The run a Fiat-Shamir callee placed at `p` returns. -/
def OsKidK.runAt (cert : FnId → V → ℕ) (c : OsCfg) (K : OsKidK) (p : ℕ) : ℕ := p + cert (K.f c) (.n (K.runR c))

/-- The pointer to the run a Fiat-Shamir callee placed at `p` returns. -/
abbrev OsKidK.ptrAt (cert : FnId → V → ℕ) (c : OsCfg) (K : OsKidK) (p : ℕ) : E :=
  ofK (addressOfIndex (K.runAt cert c p))

/-- **The callees' returned pointers, the callees at the frame pointers `fps`**: the rounds', `squeeze_point_from`'s,
`opening_message`'s and the closing rounds' runs, `level_positions`' last row. -/
def osPkOf (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (f : FnId) (fp : ℕ) (fps : List ℕ) : OsKidPtrs where
  mid l := ((List.range (osLvA c l).folds).map (fun j ↦ (OsKidK.rnd l j).ptrAt cert c (fps.getD (osLvIx c l + j) 0)),
    (OsKidK.spf l).ptrAt cert c (fps.getD (osMsgIx c l) 0),
    lpLast fs cert (osPositionsName (osLvA c l)) (lpLoopA c l) (osLvA c l).squeezes (osLvA c l).depth
      (osLvA c l).capDepth (fps.getD (osLpIx c l) 0) (osFrP cert c f fp (3 * l + 1)))
  fin := ((List.range (osLvA c c.yrLevel).folds).map
      (fun j ↦ (OsKidK.rnd c.yrLevel j).ptrAt cert c (fps.getD (osLvIx c c.yrLevel + j) 0)),
    (OsKidK.om c.yrLevel).ptrAt cert c (fps.getD (osMsgIx c c.yrLevel) 0),
    lpLast fs cert (osPositionsName (osLvA c c.yrLevel)) (lpLoopA c c.yrLevel) (osLvA c c.yrLevel).squeezes
      (osLvA c c.yrLevel).depth (osLvA c c.yrLevel).capDepth (fps.getD (osLpIx c c.yrLevel) 0)
      ((OsKidK.om c.yrLevel).ptrAt cert c (fps.getD (osMsgIx c c.yrLevel) 0)))
  ts := (List.range c.yrLog).map fun j ↦ (OsKidK.otr j).ptrAt cert c (fps.getD (osTlIx c + j) 0)

/-- The cells of the queries' buffer, the windows' pointers of the levels' `level_positions` at `fps` written
`qWins` past the positions. -/
def osOwnQ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (own : List (List E)) (fps : List ℕ) : List E :=
  (own.getD osIxQposA []).take qWins ++ qbpA c (fun l ↦ winPtrsA fs cert c l (fps.getD (osLpIx c l) 0)) ++
    (own.getD osIxQposA []).drop (qWins + (qbpA c fun l ↦ winPtrsA fs cert c l (fps.getD (osLpIx c l) 0)).length)

/-- The frame pointers of the calls before call `k` from `pre`, then call `k`'s own, `p`. -/
def fixK (k : ℕ) (pre : List ℕ) (p : ℕ) : List ℕ := (List.range k).map (pre.getD · 0) ++ [p]

/-- Level `l`'s calls' values (`osCVA`'s level part). -/
def osLvCV (c : OsCfg) (args : List E) (b : ℕ) (cur tabs : E) (own : List (List E)) (z : ℕ) (Sp : OsSpD)
    (lcl : ℕ → E) (l : ℕ) : List (List E) :=
  if l = c.yrLevel then
    cvFin c (osLvA c l) (osLvStA c Sp l) (lcl l) (cur * gen ^ osCurOffA c l) (osFinWA c b own Sp)
      (args.getD 0 0) (osPtrA c b 0) (osPtrA c b osIxFchA) (osPtrA c b osIxQposA) tabs (gen ^ z)
  else
    cvMid l (osLvA c l) (osLvStA c Sp l) (lcl l) (cur * gen ^ osCurOffA c l) (osMidWA own Sp l)
      (args.getD 0 0) (osPtrA c b osIxOodA) (osPtrA c b osIxFchA) (osPtrA c b osIxQposA) tabs (gen ^ z)

/-- The closing rounds' calls' values (`osCVA`'s). -/
def osTlCV (c : OsCfg) (cur : E) (Sp : OsSpD) (tcl : E) : List (List E) :=
  tailCV Sp.tw (Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c Sp c.yrLevel) 0) Sp.fin.tq tcl
    (cur * gen ^ osCurOffA c c.levels.length) Sp.ts

/-- **A call's values** (its selector, arguments and returns), `osCVA`'s entry of its kind. -/
def osKV (c : OsCfg) (args : List E) (b : ℕ) (cur tabs : E) (own : List (List E)) (z e1 e2 : ℕ) (Sp : OsSpD)
    (lcl : ℕ → E) (tcl res : E) : OsKidK → List E
  | .asg i => [gen ^ (if i = 0 then e1 else e2), args.getD 8 0]
  | .rnd l j => (osLvCV c args b cur tabs own z Sp lcl l).getD j []
  | .spf l | .om l => (osLvCV c args b cur tabs own z Sp lcl l).getD (osLvA c l).folds []
  | .lp l => (osLvCV c args b cur tabs own z Sp lcl l).getD ((osLvA c l).folds + 1) []
  | .izl l => (osLvCV c args b cur tabs own z Sp lcl l).getD ((osLvA c l).folds + 2) []
  | .lq l => (osLvCV c args b cur tabs own z Sp lcl l).getD ((osLvA c l).folds + if l = c.yrLevel then 2 else 3) []
  | .otr j => (osTlCV c cur Sp tcl).getD j []
  | .ffm => (osFinCVA c b own (osLvDA c Sp) res).getD 0 []
  | .izb l => (osFinCVA c b own (osLvDA c Sp) res).getD (1 + l) []
  | .res l => (osFinCVA c b own (osLvDA c Sp) res).getD (1 + c.yrLevel + 3 * l) []
  | .izr l => (osFinCVA c b own (osLvDA c Sp) res).getD (1 + c.yrLevel + 3 * l + 1) []
  | .slow l => (osFinCVA c b own (osLvDA c Sp) res).getD (1 + c.yrLevel + 3 * l + 2) []

section Kids

variable {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}

/-- A call's values at the pointers of the callees at `fps`. -/
def osKVAt (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (name : FnId) (fp : ℕ) (fps : List ℕ) (K : OsKidK) : List E :=
  osKV c args (fp + fs name) cur tabs H.own H.z H.e1 H.e2
    (H.Sp.withP (osPtrsOf cert c name fp (osPkOf fs cert c name fp fps))) H.lcl H.tcl res K

/-- The runs a call placed at `p` returns: a Fiat-Shamir callee's state run, `level_positions`' decoders' and loop's
runs. -/
def OsKidK.lout (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) :
    OsKidK → ℕ → Layout
  | .rnd l j, p => [((OsKidK.rnd l j).runAt cert c p,
      cellsList (osRndStA (osPairsA c H.Sp l) (osLvStA c H.Sp l) (j + 1)))]
  | .spf l, p => [((OsKidK.spf l).runAt cert c p, cellsList ((H.Sp.mid l).S2s (osLvA c l) (osLvStA c H.Sp l) 0))]
  | .om _, p => [((OsKidK.om c.yrLevel).runAt cert c p, cellsList (osMsgOutA c H.Sp))]
  | .lp l, p => runsS fs cert c (osLvDA c H.Sp) l p
  | .otr j, p => [((OsKidK.otr j).runAt cert c p, cellsList (osTailStA c H.Sp (j + 1)))]
  | _, _ => []

/-- A call's demand placed at `p`: `level_positions`' windows' pointers in the queries' cells. -/
def OsKidK.dem (fs : FnId → ℕ) (cert : FnId → V → ℕ) (c : OsCfg) (b0 : ℕ) : OsKidK → ℕ → Layout
  | .lp l, p => winW fs cert c b0 l p
  | _, _ => []

/-- The runs and demands of the calls before call `k`, the calls at `ps`. -/
def osPrevL (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (b0 : ℕ)
    (ps : List ℕ) (k : ℕ) : Layout :=
  (List.range k).flatMap fun j ↦
    ((osKidKs c).getD j (.asg 0)).lout fs cert H (ps.getD j 0) ++
      ((osKidKs c).getD j (.asg 0)).dem fs cert c b0 (ps.getD j 0)

/-- **A call of kind `K` with its demand at the arm's frame pointer `fp`**: its values read off `osKV` at the pointers
of the calls before it (and, for its returns, its own), its words the caller's (`osLkA`), the body's frame runs and
the earlier calls' runs and demands, its runs `K.lout` and its demand `K.dem`. -/
def osKidD (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (name : FnId) (Lin : Layout) (fp : ℕ) (K : OsKidK) : KidDem where
  f := K.f c
  taken := true
  args pre := ((osKVAt fs cert H name fp (fixK (K.ix c) pre 0) K).drop K.sig.1).take K.sig.2
  Lin qs := osLkA c (fp + fs name) H.own Lin ++ osFrL cert c name H.Sp fp ++
    osPrevL fs cert H (fp + fs name) qs.dropLast (K.ix c)
  Out qs rets Lout Ldem :=
    rets = (osKVAt fs cert H name fp (fixK (K.ix c) qs.dropLast (qs.getLastD 0)) K).drop (K.sig.1 + K.sig.2) ∧
      Lout = K.lout fs cert H (qs.getLastD 0) ∧ Ldem = K.dem fs cert c (fp + fs name) (qs.getLastD 0)

/-- **The arm's callees with demands at the frame pointer `fp`**, in body order. -/
def osKidDs (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (name : FnId) (Lin : Layout) (fp : ℕ) : List KidDem :=
  (osKidKs c).map (osKidD fs cert H name Lin fp)

/-- A call's trees' predicate (`armTsR`'s, the levels' `level_queries` popping their honest entries). -/
def OsKidK.T (fs : FnId → ℕ) (Bk : FnId → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) :
    OsKidK → Reader → Tree → Prop
  | .rnd l _ | .om l | .spf l | .lp l => lvTB fs (some Bk) (fun _ ↦ armXT) l
  | .izl l | .lq l => lvTB fs (some Bk)
      (fun l rd t ↦ (t.name ≠ fn_idx% «is_zero» → t.pops coreProgram rd = osLvPops H l) ∧ armXT rd t) l
  | _ => bdT fs (some Bk) armXT

/-- The callees' trees' predicates. -/
def osKidTs (fs : FnId → ℕ) (Bk : FnId → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) :
    List (Reader → Tree → Prop) :=
  (osKidKs c).map (OsKidK.T fs Bk H)

/-- The callees' bounds: a callee's frame or its name's bound. -/
def osKidBs (fs : FnId → ℕ) (c : OsCfg) (Bk : FnId → ℕ) : List ℕ :=
  (osKidKs c).map fun K ↦ max (fs (K.f c)) (Bk (K.f c))

/-- **A call of kind `K` is complete with its demand** after every prefix of frame pointers, within its bound, by a
tree of its predicate. -/
def KidOk (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (Bk : FnId → ℕ)
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (name : FnId) (Lin : Layout) (fp : ℕ) (K : OsKidK) :
    Prop :=
  ∀ ps, CompleteAtDem fs cert κ (K.f c) (fun p ↦ (osKidD fs cert H name Lin fp K).Lin (ps ++ [p]))
    ((osKidD fs cert H name Lin fp K).args ps) (fun p ↦ (osKidD fs cert H name Lin fp K).Out (ps ++ [p]))
    (K.T fs Bk H) (max (fs (K.f c)) (Bk (K.f c)))

end Kids

/-! ## The calls' indices -/

theorem osLvIx_ge (c : OsCfg) : ∀ l, 2 ≤ osLvIx c l
  | 0 => le_rfl
  | l + 1 => by
    have := osLvIx_ge c l
    simp only [osLvIx]
    split <;> omega

/-- Level `l`'s calls' indices: from `osLvIx c l` on. -/
theorem osLvKs_ix (c : OsCfg) (l : ℕ) : (osLvKs c l).map (OsKidK.ix c) =
    List.range' (osLvIx c l) ((osLvA c l).folds + if l = c.yrLevel then 3 else 4) := by
  have h1 : ((List.range (osLvA c l).folds).map (OsKidK.rnd l)).map (OsKidK.ix c) =
      List.range' (osLvIx c l) (osLvA c l).folds := by
    rw [List.map_map, List.range'_eq_map_range]
    rfl
  unfold osLvKs
  rw [List.map_append, h1, ← List.range'_append_1]
  split_ifs with h <;> simp [OsKidK.ix, osLpIx, osMsgIx, h, List.range'_succ, Nat.add_assoc]

theorem osKidKs_lv_ix (c : OsCfg) : ∀ n, ((List.range n).flatMap (osLvKs c)).map (OsKidK.ix c) =
    List.range' 2 (osLvIx c n - 2)
  | 0 => rfl
  | n + 1 => by
    have h2 := osLvIx_ge c n
    obtain ⟨a, ha⟩ : ∃ a, osLvIx c n = 2 + a := ⟨osLvIx c n - 2, by omega⟩
    have e1 : osLvIx c (n + 1) - 2 = a + ((osLvA c n).folds + if n = c.yrLevel then 3 else 4) := by
      simp only [osLvIx, ha]; omega
    rw [List.range_succ, List.flatMap_append, List.map_append, osKidKs_lv_ix c n, ha, Nat.add_sub_cancel_left,
      List.flatMap_singleton, osLvKs_ix, ha, e1, List.range'_append_1]

theorem osKidKs_res_ix (c : OsCfg) : ∀ k, ((List.range k).flatMap fun l ↦ [OsKidK.res l, .izr l, .slow l]).map
    (OsKidK.ix c) = List.range' (osFnIx c + 1 + c.yrLevel) (3 * k)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, List.map_append, osKidKs_res_ix c k]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil, OsKidK.ix]
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, ← List.range'_append_1]
    simp [List.range'_succ, Nat.add_assoc]

private theorem range'_app {s m t n : ℕ} (h : t = s + m) :
    List.range' s m ++ List.range' t n = List.range' s (m + n) := by
  subst h; exact List.range'_append_1

/-- **The calls' kinds' indices are their positions.** -/
theorem osKidKs_ix (c : OsCfg) : (osKidKs c).map (OsKidK.ix c) = List.range (osKidKs c).length := by
  have h2 := osLvIx_ge c c.levels.length
  obtain ⟨X, hX⟩ : ∃ X, osLvIx c c.levels.length = X := ⟨_, rfl⟩
  have hT : osTlIx c = X := hX
  have hF : osFnIx c = X + c.yrLog := by rw [osFnIx, hT]
  have hTl : (List.range c.yrLog).map (fun j ↦ OsKidK.ix c (.otr j)) = List.range' X c.yrLog := by
    rw [List.range'_eq_map_range]; simp [OsKidK.ix, hT]
  have hB : (List.range c.yrLevel).map (fun l ↦ OsKidK.ix c (.izb l)) =
      List.range' (X + c.yrLog + 1) c.yrLevel := by
    rw [List.range'_eq_map_range]; simp [OsKidK.ix, hF, Nat.add_assoc]
  have e : (osKidKs c).map (OsKidK.ix c) =
      List.range' 0 (2 + (X - 2) + c.yrLog + 1 + c.yrLevel + 3 * c.yrLevel) := by
    simp only [osKidKs, List.map_append, List.map_map, Function.comp_def, osKidKs_lv_ix, osKidKs_res_ix, hTl, hB,
      hF, hX, List.map_cons, List.map_nil]
    simp only [OsKidK.ix, hF]
    rw [show [0, 1] = List.range' 0 2 from rfl, show [X + c.yrLog] = List.range' (X + c.yrLog) 1 from rfl,
      range'_app (s := 0) (m := 2) (t := 2) rfl,
      range'_app (s := 0) (m := 2 + (X - 2)) (t := X) (by omega),
      range'_app (s := 0) (m := 2 + (X - 2) + c.yrLog) (t := X + c.yrLog) (by omega),
      range'_app (s := 0) (m := 2 + (X - 2) + c.yrLog + 1) (t := X + c.yrLog + 1) (by omega),
      range'_app (s := 0) (m := 2 + (X - 2) + c.yrLog + 1 + c.yrLevel) (t := X + c.yrLog + 1 + c.yrLevel)
        (by omega)]
  rw [e]
  have hl := congrArg List.length e
  rw [List.length_map, List.length_range'] at hl
  rw [hl, List.range_eq_range']

/-- A call of the body's kinds sits at its index. -/
theorem osKidKs_getD_ix {c : OsCfg} {K : OsKidK} (hK : K ∈ osKidKs c) :
    K.ix c < (osKidKs c).length ∧ (osKidKs c).getD (K.ix c) (.asg 0) = K := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hK
  have e := congrArg (·[j]?) (osKidKs_ix c)
  simp only [List.getElem?_map, List.getElem?_range hj, List.getElem?_eq_getElem hj, Option.map_some,
    Option.some.injEq] at e
  rw [e]
  exact ⟨hj, by rw [List.getD_eq_getElem _ _ hj]⟩

/-- **Callees with demands, each of its own predicate and bound, from each one's completeness.** -/
theorem kidsDemT_map {α : Type} {κ : ℕ} (D : α → KidDem) (T : α → Reader → Tree → Prop) (B : α → ℕ) :
    ∀ Ks : List α, (∀ K ∈ Ks, (D K).taken = true → ∀ ps, CompleteAtDem fs cert κ (D K).f
      (fun p ↦ (D K).Lin (ps ++ [p])) ((D K).args ps) (fun p ↦ (D K).Out (ps ++ [p])) (T K) (B K)) →
      KidsDemT fs cert κ (Ks.map D) (Ks.map T) (Ks.map B)
  | [], _ => trivial
  | K :: Ks, h => ⟨h K List.mem_cons_self, kidsDemT_map D T B Ks fun K' hK' ↦ h K' (List.mem_cons_of_mem _ hK')⟩

/-! ## Completeness with demands, helpers -/

/-- **`CompleteAtDem` at a larger bound, by a tree of a weaker predicate** knowing the tree's name, validity and
buffers. -/
theorem CompleteAtDem.monoV {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Layout → Prop} {T T' : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B) (hB : B ≤ B')
    (hT : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → t.BufsOk coreProgram → T rd t → T' rd t) :
    CompleteAtDem fs cert κ f Lin args Out T' B' := fun fp ↦
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, Ldem, hn.trans hB, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets ht.1 ht.2.1 ht.2.2.1 hTt⟩⟩

/-- `CompleteAtDem` with its results described otherwise. -/
theorem CompleteAtDem.out {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out Out' : ℕ → List E → Layout → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B) (hO : ∀ fp rets Lout Ldem, Out fp rets Lout Ldem →
      Out' fp rets Lout Ldem) :
    CompleteAtDem fs cert κ f Lin args Out' T B := fun fp ↦
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, Ldem, hn, hO fp rets Lout Ldem ho, hw, hd, hr⟩

/-- **A callee returning no buffer, complete at every caller's words `Lin p`, is complete with no demand.** -/
theorem completeAtDem_of_dtbr {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args rets : List E}
    {T : Reader → Tree → Prop} {B : ℕ} (h : ∀ p, CompleteAtDTBR fs cert κ f (Lin p) args (Returns rets) T B) :
    CompleteAtDem fs cert κ f Lin args (fun _ r Lo Ld ↦ r = rets ∧ Lo = [] ∧ Ld = []) T B := fun fp ↦
  let ⟨n, Lown, rets', Lout, hn, ⟨hr, hlo⟩, hw, hd, hR⟩ := h fp fp
  ⟨n, Lown, rets', Lout, [], hn, ⟨hr, hlo, rfl⟩, hw, hd, fun rd hlw hm ↦ by
    have := hR rd hlw (by simpa using hm)
    rwa [region_or_nil]⟩

/-- **Every arm's final level is its last.** -/
theorem arm_yr : ∀ m < 13, ∀ ri, (osCfgR m ri).yrLevel + 1 = (osCfgR m ri).levels.length := by
  intro m hm ri
  rw [osCfgR_levels_length]
  change (osCfg m).yrLevel + 1 = osNLevels m
  revert m
  decide +kernel

/-! ## A call's words and results -/

section KidD

variable {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}

/-- A call's words after the frame pointers `ps`: the caller's, the frame runs, the earlier calls' runs and demands. -/
theorem osKidD_Lin (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (name : FnId) (Lin : Layout) (fp : ℕ)
    (K : OsKidK) (ps : List ℕ) (p : ℕ) :
    (osKidD fs cert H name Lin fp K).Lin (ps ++ [p]) =
      osLkA c (fp + fs name) H.own Lin ++ osFrL cert c name H.Sp fp ++ osPrevL fs cert H (fp + fs name) ps (K.ix c) := by
  simp [osKidD]

/-- A call's results placed at `p` after the frame pointers `ps`. -/
theorem osKidD_Out (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (name : FnId) (Lin : Layout) (fp : ℕ)
    (K : OsKidK) (ps : List ℕ) (p : ℕ) (rets : List E) (Lout Ldem : Layout) :
    (osKidD fs cert H name Lin fp K).Out (ps ++ [p]) rets Lout Ldem ↔
      rets = (osKVAt fs cert H name fp (fixK (K.ix c) ps p) K).drop (K.sig.1 + K.sig.2) ∧
        Lout = K.lout fs cert H p ∧ Ldem = K.dem fs cert c (fp + fs name) p := by
  simp [osKidD]

/-- A call's arguments after the frame pointers `ps`. -/
theorem osKidD_args (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (name : FnId) (Lin : Layout) (fp : ℕ)
    (K : OsKidK) (ps : List ℕ) :
    (osKidD fs cert H name Lin fp K).args ps = ((osKVAt fs cert H name fp (fixK (K.ix c) ps 0) K).drop K.sig.1).take
      K.sig.2 := rfl

/-- The frame pointers of the calls before call `k`, then its own: before `k`, `ps`'s. -/
theorem fixK_getD {k : ℕ} {ps : List ℕ} {p j : ℕ} (hj : j < k) : (fixK k ps p).getD j 0 = ps.getD j 0 := by
  unfold fixK
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
  simp [hj, List.getD_eq_getElem?_getD]

theorem fixK_getD_self {k : ℕ} {ps : List ℕ} {p : ℕ} : (fixK k ps p).getD k 0 = p := by
  simp [fixK, List.getD_eq_getElem?_getD]

end KidD

/-! ## A valuation on the rate -/

/-- The valuation on the rate's selector `g^ri`. -/
def σRate (ri : ℕ) : Val := fun _ ↦ ofK (addressOfIndex ri)

/-- At the rate's selector, every dispatch of an arm enters an arm of its own. -/
theorem dispOk_rate {m ri : ℕ} (hm : m < 13) (hri : ri < 4) :
    ∀ s ∈ osBodyA (osCfgR m ri), DispOk (σRate ri) s := by
  obtain ⟨hBall, -⟩ := armBody_ok ri hm
  intro s hs
  match s, hs with
  | .dispatch x fs' a r, hs =>
    have hb' : bodyOkS (.dispatch x fs' a r) = true := by
      simpa [isLrCall] using List.all_eq_true.mp hBall _ hs
    obtain ⟨hx, hl4⟩ := bodyOkS_dispatch hb'
    subst hx
    exact ⟨ri, by omega, by omega, rfl⟩
  | .atom _, _ => trivial
  | .call .., _ => trivial
  | .callIf .., _ => trivial
  | .ite .., _ => trivial
  | .match_ .., _ => trivial
  | .ret _, _ => trivial

/-! ## The arm's hypotheses -/

/-- **What the arm's lift takes of its callees and its caller**: the arm's shape, the frames' runs fitting their
frames, the named callees' placed statements and bounds, the helpers' (`LpAtOE`, `LqAtOP`, `LrAtOq`, `LsAtO`), the
exponent table's pointer, the caller's words holding the cursor's words, the window table, the sponge's parameter and
the split tables. -/
structure ArmKidHyps (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (Bk : FnId → ℕ) (m ri : ℕ) {args : List E}
    {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) (Lin : Layout) (sqE etabs : ℕ) : Prop where
  hm : m < 13
  hri : ri < 4
  hκ : 11 ≤ κ
  hrf : Lift.RunsFit fs cert
  htl : ∀ f, fs (tailKey f) ≤ fs f
  hasg : fn_idx% «assert_small_g_power» ∈ osCalleeNames (osCfgR m ri) →
    TotalLe coreProgram fs fn_idx% «assert_small_g_power» (fun _ ↦ Bk fn_idx% «assert_small_g_power»)
  hnamedT : ∀ f ∈ osCalleeNames (osCfgR m ri), ∀ K, osKindOf f = some K → K.leaf = true →
    ∀ (args rets : List E) (L' : Layout), RegPtrs K.spec args (RegionL L') →
    (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
    CompleteAtDTBR fs cert κ f L' args (Returns rets) armXT (Bk f)
  hnamedB : ∀ f ∈ osCalleeNames (osCfgR m ri), (osKindOf f).isSome = true →
    TotalLe coreProgram fs f (fun _ ↦ Bk f)
  hlp : ∀ l < (osCfgR m ri).levels.length, osPositionsName (osLvA (osCfgR m ri) l) ∈ osCalleeNames (osCfgR m ri) →
    LpAtOE fs cert κ (osPositionsName (osLvA (osCfgR m ri) l))
    (lpLoopA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth
    (osLvA (osCfgR m ri) l).capDepth (some (Bk (osPositionsName (osLvA (osCfgR m ri) l))))
  hlq : ∀ e ∈ lqTable, e.1 ∈ osCalleeNames (osCfgR m ri) →
    LqAtOP fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1
    e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2 (some (Bk e.1))
  hlr : ∀ j < (osCfgR m ri).yrLevel, osResidualName (osLvA (osCfgR m ri) j) ∈ osCalleeNames (osCfgR m ri) →
    LrAtOq fs cert κ (osResidualName (osLvA (osCfgR m ri) j))
    (osLvA (osCfgR m ri) j).logCols (osLvA (osCfgR m ri) j).queries
    (some (Bk (osResidualName (osLvA (osCfgR m ri) j))))
  hls : ∀ j < (osCfgR m ri).yrLevel,
    osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) ∈ osCalleeNames (osCfgR m ri) →
    LsAtO fs cert κ (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)) (osLvA (osCfgR m ri) j).queries
      (osLvA (osCfgR m ri) j).prefixLen (osCfgR m ri).yrLog (osLvA (osCfgR m ri) j).vanish
      (some (Bk (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j))))
  hsq : args.getD 8 0 = ofK (addressOfIndex sqE)
  hLin : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs ∧ PtrAt rd H.Sp.fs0 H.Sp.S0
  hTabs : SplitAt κ Lin tabs etabs
  hLsq : ∀ rd, MemL rd Lin → MemL rd (log2Lin sqE)
  hRsq : ∀ i, RegionL (log2Lin sqE) i → RegionL Lin i

/-! ## The queries' cells -/

/-- The queries' cells of the honest data: the positions, then `qFold` more. -/
theorem osOwnQ_lenW {m ri : ℕ} {own : List (List E)}
    (hown : List.Forall₂ (fun w s ↦ w.length = s) own (osSizesL (osCfgR m ri))) :
    (own.getD osIxQposA []).length = osPosTotal (osCfgR m ri) + qFold := by
  have hSL := osSizesL_length (osCfgR m ri)
  rw [forall₂_getD_len hown (by simp only [osIxQposA]; omega)]
  rfl

/-- The queries' cells: as many as the honest data's. -/
theorem osOwnQ_length {m ri : ℕ} (hm : m < 13) (hri : ri < 4) {own : List (List E)}
    (hown : List.Forall₂ (fun w s ↦ w.length = s) own (osSizesL (osCfgR m ri))) (fps : List ℕ) :
    (osOwnQ fs cert (osCfgR m ri) own fps).length = (own.getD osIxQposA []).length := by
  have hW := osOwnQ_lenW hown
  have hP := armPos_ok m hm ri hri
  have hF : qWins ≤ qFold := by decide
  simp only [osOwnQ, List.length_append, List.length_take, List.length_drop, qbpA_length]
  omega

/-- The queries' cells: the honest data's before the windows' pointers. -/
theorem osOwnQ_take {m ri : ℕ} (_hm : m < 13) (_hri : ri < 4) {own : List (List E)}
    (hown : List.Forall₂ (fun w s ↦ w.length = s) own (osSizesL (osCfgR m ri))) (fps : List ℕ) :
    (osOwnQ fs cert (osCfgR m ri) own fps).take qWins = (own.getD osIxQposA []).take qWins := by
  have hW := osOwnQ_lenW hown
  have hF : qWins ≤ qFold := by decide
  rw [osOwnQ, List.append_assoc, List.take_left' (by rw [List.length_take]; omega)]

/-- The queries' cells: the honest data's from the marks on. -/
theorem osOwnQ_drop {m ri : ℕ} (hm : m < 13) (hri : ri < 4) {own : List (List E)}
    (hown : List.Forall₂ (fun w s ↦ w.length = s) own (osSizesL (osCfgR m ri))) (fps : List ℕ) :
    (osOwnQ fs cert (osCfgR m ri) own fps).drop qMark = (own.getD osIxQposA []).drop qMark := by
  have hW := osOwnQ_lenW hown
  have hP := armPos_ok m hm ri hri
  have hF : qWins ≤ qFold := by decide
  have hM : qWins + qWins ≤ qMark := by decide
  have hl : ((own.getD osIxQposA []).take qWins ++
      qbpA (osCfgR m ri) (fun l ↦ winPtrsA fs cert (osCfgR m ri) l (fps.getD (osLpIx (osCfgR m ri) l) 0))).length =
      qWins + osPosTotal (osCfgR m ri) := by
    simp only [List.length_append, List.length_take, qbpA_length]
    omega
  rw [osOwnQ, List.drop_append, List.drop_eq_nil_of_le (by rw [hl]; omega), List.nil_append,
    List.drop_drop, hl, qbpA_length]
  congr 1
  omega

end
end LeanVM.Guest.B1.Arm

/-
  LeanVM.Guest.B1.KeccakGkr.LayerLoopsKS

  The layer's loops complete by trees decorated over every heap holding the Spec's states at the layer's records'
  token cells.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerLoopsK
public import LeanVM.Guest.B1.KeccakGkr.VkKNode
public import LeanVM.Guest.B1.Common.KSpecHeap
public import LeanVM.Guest.B1.Common.ChainAccs
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
import LeanVM.Guest.B1.KeccakGkr.PackLoop
public import LeanVM.Guest.B1.Common.StAccs
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The layer's loops, decorated

`keccak_layer` keeps its rounds in records from `rec`, the sponge's token of record `k` at `rec·g^k`. The
eight-round loop's iteration `j` loads record `j`'s token, permutes eight times and stores its last output's token
in record `j + 1`; the one-round loop's iteration `i`, from `rec·g^⌊y/8⌋`, does so once. On the Spec's run record
`k`'s token names `packSt (recK k)` (`recCells`).

`pack8_nodeKH`, `rem_nodeKH`: an iteration, re-chosen as in `layerKids_completeK`, is decorated on its own over
every heap holding its loop's records (`NodeKH`). `layerKids_completeKS`: the loops complete by trees of `exKT`
decorated so, whose accesses store their records.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-! ## Generic facts -/

/-- The address of word `k` past `p·g^j`. -/
theorem addr_mul_gen_pow (p : E) (j k : ℕ) :
    (p * gen ^ j).limb 0 * addressOfIndex k = p.limb 0 * addressOfIndex (j + k) := by
  rw [gen_pow_eq_ofK, limb0_mul_ofK, mul_assoc, Parameters.addressOfIndex, Parameters.addressOfIndex, ← pow_add]

/-- A member of the reduction's functions with chains. -/
theorem exists_chainFn {g : FnId} (h : kChains g ≠ []) :
    ∃ q ∈ vkChainFns, q.f = g ∧ q.cs = kChains g ∧ q.ext = kExt g := by
  unfold kChains at h
  cases hq : vkChainFns.find? (fun q => q.f == g) with
  | none => rw [hq] at h; exact absurd rfl h
  | some q =>
    have hm := List.mem_of_find?_eq_some hq
    have hf : q.f = g := by simpa using List.find?_some hq
    exact ⟨q, hm, hf, by rw [kChains, hq]; rfl, by rw [kExt, hq]; rfl⟩

theorem getLastD_append_ne {α : Type} (l1 l2 : List α) (d d' : α) (h : l2 ≠ []) :
    (l1 ++ l2).getLastD d = l2.getLastD d' := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_append, List.getLast?_eq_some_getLast h]
  rfl

theorem chainLast_append (S : KeccakState) (A B : List (List (E × ℕ))) :
    chainLast S (A ++ B) = chainLast (chainLast S A) B := by
  cases B with
  | nil => rw [List.append_nil]; simp [chainLast, chainOuts]
  | cons P B =>
    show (chainOuts S (A ++ P :: B)).getLastD S = (chainOuts (chainLast S A) (P :: B)).getLastD (chainLast S A)
    rw [chainOuts_append]
    exact getLastD_append_ne _ _ _ _ (by simp [chainOuts])

/-- **A decorated chain's last token** names the state after its permutations. -/
theorem chainSp_last {σ : Val} {sp : V → KeccakState} : ∀ {S : KeccakState} {ps : List PermSpec} {p : PermSpec},
    ChainSp sp σ S (ps ++ [p]) → sp p.t' = chainLast S ((ps ++ [p]).map (PermSpec.pend σ))
  | S, [], p, ⟨h, _⟩ => by rw [h]; rfl
  | S, q :: ps, p, ⟨_, h⟩ => by
    rw [chainSp_last h]
    simp only [List.cons_append, List.map_cons, chainLast, chainOuts, List.getLastD_cons]
    rfl

namespace LayerData

variable {D : LayerData} {first : ℕ}

/-- **`n` pack rounds from round `k`** end at the state after `k + n`. -/
theorem packSt_add (k n : ℕ) :
    chainLast (D.packSt first k) (((D.packMsgs.drop k).take n).map pair2) = D.packSt first (k + n) := by
  unfold packSt
  rw [← chainLast_append, ← List.map_append, ← List.take_add]

/-- **The layer's records' token cells** from `rec`, records `base` to `base + n`: record `k` at `rec·g^(k -
base)`, at the state after `recK k` pack rounds. -/
noncomputable def recCells (D : LayerData) (first : ℕ) (r : E) (base n : ℕ) : List (K × KeccakState) :=
  (List.range (n + 1)).map fun i => (r.limb 0 * addressOfIndex i, D.packSt first (D.recK (base + i)))

end LayerData

/-! ## The eight-round loop -/

theorem pack8_chains {first : ℕ} (hf : first < 2) : kChains (packLoopName first) ≠ [] := by
  rw [(kChains_pack8 hf).1]; simp

/-- The eight-round loop's kernel-checked facts: its chain's atoms on the spine, its data values and tokens, the
record pointer's product, no token parameter, its token loads and copies, its scalars kept by the re-choice. -/
theorem pack8_kernel {first : ℕ} (hf : first < 2) :
    (∀ p ∈ ((List.range 8).map pk8P), p.atom ∈ Bridge.spine (pack8T (packLoopName first))) ∧
    (∀ v ∈ chainKeep [(List.range 8).map pk8P], guestTk (packLoopName first) v = false) ∧
    (∀ v ∈ chainsToks [(List.range 8).map pk8P], guestTk (packLoopName first) v = true) ∧
    (chainsToks [(List.range 8).map pk8P]).Nodup ∧
    (Bridge.spine (pack8T (packLoopName first))).contains (.mul (.n 6) (.n 2) (.n 0)) = true ∧
    (Bridge.spine (pack8T (packLoopName first))).contains (.load (.n (pkC 7 + 2)) (.n 6) 1) = true ∧
    (∀ p ∈ loopParams, guestTk (packLoopName first) p = false) ∧
    tokLoads (guestTk (packLoopName first)) (pack8T (packLoopName first)) =
      [(.n (pkTok 0), .n 6, 0), (.n (pkC 7 + 2), .n 6, 1)] ∧
    tokCopies (guestTk (packLoopName first)) (pack8T (packLoopName first)) = [] ∧
    (∀ p ∈ ((List.range 8).map pk8P), ∀ q ∈ p.cells, q.1 ∉ pack8U first (packLoopName first)) ∧
    V.n 6 ∉ pack8U first (packLoopName first) ∧ guestTk (packLoopName first) (.n (pkC 7 + 2)) = true ∧
    V.n 2 ∉ pack8U first (packLoopName first) := by
  interval_cases first <;> decide +kernel

theorem pack8_notFree {first : ℕ} (hf : first < 2) : packLoopName first ∉ freeFns := by
  interval_cases first <;> decide +kernel

theorem range8_split : (List.range 8).map pk8P = (List.range 7).map pk8P ++ [pk8P 7] := by
  rw [List.range_succ, List.map_append]; rfl

/-- **An iteration of the eight-round loop is decorated on its own**, once re-chosen, over every heap holding the
records from `rec`: it reads record `j`'s token, at the state after `8 j` pack rounds, and stores record
`j + 1`'s. -/
theorem pack8_nodeKH {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    {rec cur pt : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first))
    {j : ℕ} (hj : j < D.y / 8) {σ : Val} {es : List Memory.Ev} {vs : List V} (h0 : σ (.n 0) = gen ^ j)
    (h2 : σ (.n 2) = rec) (h4 : σ (.n 4) = pt) (hw : walk σ (pack8T (packLoopName first)) = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd σ) {H : K → KeccakState}
    (hH : ∀ q ∈ D.recCells first rec 0 (D.y / 8), H q.1 = q.2) :
    NodeKH coreProgram guestTk H (packLoopName first)
      (reoutVal (pack8U first) (pack8Nu D first) (packLoopName first) σ) := by
  have hpm := hD.pack_len
  have hy := hD.y_lt
  have hlt : j < 2 ^ 64 - 1 := by omega
  obtain ⟨hsp0, hkeep, htok, hnd, hmul, -, hpar, hld, hcp, hsc, h6U, -, -⟩ := pack8_kernel hf
  obtain ⟨q, hq, hqf, hqc, hqe⟩ := exists_chainFn (pack8_chains hf)
  rw [(kChains_pack8 hf).1] at hqc
  rw [(kChains_pack8 hf).2] at hqe
  obtain ⟨fnL, hfL, hbL, hpL⟩ := find_pack8 hf
  have hqfn : q.fn = fnL := Option.some.inj (((vkChainFns_spec q hq).1.symm.trans (by rw [hqf, hfL])))
  set σr := reoutVal (pack8U first) (pack8Nu D first) (packLoopName first) σ with hσr
  obtain ⟨hcd, hpend⟩ := pack8_cd hf hD hrec hxs hpt hj h0 h2 h4 hw hes
  set S : ℕ → KeccakState := fun _ ↦ D.packSt first (8 * Memory.logG (σ (.n 0))) with hSdef
  have hS : S 0 = D.packSt first (8 * j) := by simp only [hSdef, h0, Memory.logG_gen_pow hlt]
  have hspd := chainsSp_spOf (σ := σr) (S := S) hnd (fun _ ↦ zeroState)
  set sp := spOf (chainsSpL σr S 0 [(List.range 8).map pk8P]) (fun _ ↦ zeroState) with hspdef
  have hkn : KNode coreProgram guestTk q.f σr sp [] := KNode.of_chainFn hq (hqf ▸ pack8_notFree hf)
    (by rw [hqc, hqfn, hbL]; simpa using hsp0) (by rw [hqc, hqf]; exact hkeep) (by rw [hqc, hqf]; exact htok)
    (by rw [hqe]; intro a ha; simp at ha) (by rw [hqe]; intro _ a ha; simp at ha) (by rw [hqc]; exact hcd)
    (by rw [hqc]; exact hspd)
  rw [hqf] at hkn
  -- the record pointer
  have h6 : σr (.n 6) = rec * gen ^ j := by
    have hm : Ev.atom (.mul (.n 6) (.n 2) (.n 0)) ∈ es := Bridge.spine_on_path _ hw _ (List.contains_iff_mem.mp hmul)
    have e6 := hes _ hm
    simp only [Memory.Ev.Holds, Atom.Holds] at e6
    rw [hσr, reoutVal_eq h6U, e6, h2, h0]
  -- the chain's two ends
  have hc0 := hspd 0 (by simp)
  simp only [List.getElem_cons_zero] at hc0
  have hrd : sp (.n (pkTok 0)) = D.packSt first (8 * j) := by
    rw [← hS]; exact hc0.1 (pk8P 0) (by simp [List.range_succ_eq_map])
  have hst : sp (.n (pkC 7 + 2)) = D.packSt first (8 * (j + 1)) := by
    have h := chainSp_last (by rw [← range8_split]; exact hc0.2)
    have hpr : ((List.range 7).map pk8P ++ [pk8P 7]).map (PermSpec.pend σr) =
        ((D.packMsgs.drop (8 * j)).take 8).map pair2 := by
      rw [← range8_split, ← hpend]
      refine List.map_congr_left fun p hp ↦ List.map_congr_left fun c hc ↦ ?_
      rw [hσr, reoutVal_eq (hsc p hp c hc)]
    rw [hpr, hS, LayerData.packSt_add] at h
    rw [show 8 * (j + 1) = 8 * j + 8 by ring]
    exact h
  refine ⟨sp, hkn, fun fn es' vs' hfn hw' ↦ ?_⟩
  rw [hfL, Option.some.injEq] at hfn
  subst hfn
  rw [hbL] at hw'
  have hw'' := hw'
  rw [pack8T_eq, walk_straight σr [] _ (pack8_straight _), Out.ret.injEq] at hw''
  obtain ⟨-, rfl⟩ := hw''
  refine ⟨by rw [hpL]; exact hpar, fun _ h ↦ absurd h List.not_mem_nil, fun x y hx ht ↦ ?_, fun x p off hx ht ↦ ?_⟩
  · have := mem_tokCopies hw' hx ht
    rw [hcp] at this
    exact absurd this List.not_mem_nil
  · have := mem_tokLoads hw' hx ht
    rw [hld] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
    have hk : ∀ k, k ≤ D.y / 8 → H (rec.limb 0 * addressOfIndex k) = D.packSt first (8 * k) := fun k hk ↦ by
      have e := hH (rec.limb 0 * addressOfIndex k, D.packSt first (D.recK (0 + k)))
        (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
      have hr : D.recK (0 + k) = 8 * k := by
        unfold LayerData.recK
        split <;> omega
      rw [e, hr]
    rcases this with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · subst e2 e3
      rw [e1, h6, addr_mul_gen_pow, Nat.add_zero, hk j (by omega), hrd]
    · subst e2 e3
      rw [e1, h6, addr_mul_gen_pow, hk (j + 1) (by omega), hst]

/-! ## The one-round loop -/

theorem rem_chains {first : ℕ} (hf : first < 2) : kChains (remLoopName first) ≠ [] := by
  rw [(kChains_rem hf).1]; simp

theorem rem_notFree {first : ℕ} (hf : first < 2) : remLoopName first ∉ freeFns := by
  interval_cases first <;> decide +kernel

/-- The one-round loop's kernel-checked facts (`pack8_kernel`'s). -/
theorem rem_kernel {first : ℕ} (hf : first < 2) :
    (∀ p ∈ [remP], p.atom ∈ Bridge.spine (packRemT (remLoopName first))) ∧
    (∀ v ∈ chainKeep [[remP]], guestTk (remLoopName first) v = false) ∧
    (∀ v ∈ chainsToks [[remP]], guestTk (remLoopName first) v = true) ∧
    (chainsToks [[remP]]).Nodup ∧
    (Bridge.spine (packRemT (remLoopName first))).contains (.mul (.n 6) (.n 2) (.n 0)) = true ∧
    (Bridge.spine (packRemT (remLoopName first))).contains (.load (.n 22) (.n 6) 1) = true ∧
    (∀ p ∈ loopParams, guestTk (remLoopName first) p = false) ∧
    tokLoads (guestTk (remLoopName first)) (packRemT (remLoopName first)) = [(.n 9, .n 6, 0), (.n 22, .n 6, 1)] ∧
    tokCopies (guestTk (remLoopName first)) (packRemT (remLoopName first)) = [] ∧
    (∀ q ∈ remP.cells, q.1 ∉ remU first (remLoopName first)) ∧ V.n 6 ∉ remU first (remLoopName first) ∧
    guestTk (remLoopName first) (.n 22) = true ∧ V.n 2 ∉ remU first (remLoopName first) := by
  interval_cases first <;> decide +kernel

/-- **An iteration of the one-round loop is decorated on its own**, once re-chosen, over every heap holding the
records from `rec'`, the eight-round loop's last: it reads record `i`'s token, at the state after `8 ⌊y/8⌋ + i`
pack rounds, and stores record `i + 1`'s. -/
theorem rem_nodeKH {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    {rec cur pt : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first))
    {i : ℕ} (hi : i < D.y % 8) {σ : Val} {es : List Memory.Ev} {vs : List V} (h0 : σ (.n 0) = gen ^ i)
    (h2 : σ (.n 2) = rec * gen ^ (D.y / 8)) (h5 : σ (.n 5) = pt * (gen ^ (D.y / 8)) ^ 8)
    (hw : walk σ (packRemT (remLoopName first)) = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) {H : K → KeccakState}
    (hH : ∀ q ∈ D.recCells first (rec * gen ^ (D.y / 8)) (D.y / 8) (D.y % 8), H q.1 = q.2) :
    NodeKH coreProgram guestTk H (remLoopName first) (reoutVal (remU first) (remNu D first) (remLoopName first) σ) := by
  have hpm := hD.pack_len
  have hy := hD.y_lt
  have hlt : i < 2 ^ 64 - 1 := by omega
  obtain ⟨hsp0, hkeep, htok, hnd, hmul, -, hpar, hld, hcp, hsc, h6U, -, -⟩ := rem_kernel hf
  obtain ⟨q, hq, hqf, hqc, hqe⟩ := exists_chainFn (rem_chains hf)
  rw [(kChains_rem hf).1] at hqc
  rw [(kChains_rem hf).2] at hqe
  obtain ⟨fnL, hfL, hbL, hpL⟩ := find_packRem hf
  have hqfn : q.fn = fnL := Option.some.inj (((vkChainFns_spec q hq).1.symm.trans (by rw [hqf, hfL])))
  set σr := reoutVal (remU first) (remNu D first) (remLoopName first) σ with hσr
  obtain ⟨hcd, hpend⟩ := rem_cd hf hD hrec hxs hpt hi h0 h2 h5 hw hes
  set S : ℕ → KeccakState := fun _ ↦ D.packSt first (8 * (D.y / 8) + Memory.logG (σ (.n 0))) with hSdef
  have hS : S 0 = D.packSt first (8 * (D.y / 8) + i) := by simp only [hSdef, h0, Memory.logG_gen_pow hlt]
  have hspd := chainsSp_spOf (σ := σr) (S := S) hnd (fun _ ↦ zeroState)
  set sp := spOf (chainsSpL σr S 0 [[remP]]) (fun _ ↦ zeroState) with hspdef
  have hkn : KNode coreProgram guestTk q.f σr sp [] := KNode.of_chainFn hq (hqf ▸ rem_notFree hf)
    (by rw [hqc, hqfn, hbL]; simpa using hsp0) (by rw [hqc, hqf]; exact hkeep) (by rw [hqc, hqf]; exact htok)
    (by rw [hqe]; intro a ha; simp at ha) (by rw [hqe]; intro _ a ha; simp at ha) (by rw [hqc]; exact hcd)
    (by rw [hqc]; exact hspd)
  rw [hqf] at hkn
  have h6 : σr (.n 6) = rec * gen ^ (D.y / 8 + i) := by
    have hm : Ev.atom (.mul (.n 6) (.n 2) (.n 0)) ∈ es := Bridge.spine_on_path _ hw _ (List.contains_iff_mem.mp hmul)
    have e6 := hes _ hm
    simp only [Memory.Ev.Holds, Atom.Holds] at e6
    rw [hσr, reoutVal_eq h6U, e6, h2, h0, mul_assoc, ← pow_add]
  have hc0 := hspd 0 (by simp)
  simp only [List.getElem_cons_zero] at hc0
  have hrd : sp (.n 9) = D.packSt first (8 * (D.y / 8) + i) := by
    rw [← hS]; exact hc0.1 remP (by simp)
  have hst : sp (.n 22) = D.packSt first (8 * (D.y / 8) + (i + 1)) := by
    have h := chainSp_last (ps := []) hc0.2
    have hpr : ([] ++ [remP]).map (PermSpec.pend σr) =
        ((D.packMsgs.drop (8 * (D.y / 8) + i)).take 1).map pair2 := by
      rw [List.nil_append, ← hpend]
      refine List.map_congr_left fun p hp ↦ List.map_congr_left fun c hc ↦ ?_
      rw [List.mem_singleton] at hp
      subst hp
      rw [hσr, reoutVal_eq (hsc c hc)]
    rw [hpr, hS, LayerData.packSt_add] at h
    exact h
  refine ⟨sp, hkn, fun fn es' vs' hfn hw' ↦ ?_⟩
  rw [hfL, Option.some.injEq] at hfn
  subst hfn
  rw [hbL] at hw'
  have hw'' := hw'
  rw [packRemT_eq, walk_straight σr [] _ (rem_straight _), Out.ret.injEq] at hw''
  obtain ⟨-, rfl⟩ := hw''
  refine ⟨by rw [hpL]; exact hpar, fun _ h ↦ absurd h List.not_mem_nil, fun x y hx ht ↦ ?_, fun x p off hx ht ↦ ?_⟩
  · have := mem_tokCopies hw' hx ht
    rw [hcp] at this
    exact absurd this List.not_mem_nil
  · have := mem_tokLoads hw' hx ht
    rw [hld] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
    have hk : ∀ k, k ≤ D.y % 8 →
        H (rec.limb 0 * addressOfIndex (D.y / 8 + k)) = D.packSt first (8 * (D.y / 8) + k) := fun k hk ↦ by
      have e := hH ((rec * gen ^ (D.y / 8)).limb 0 * addressOfIndex k, D.packSt first (D.recK (D.y / 8 + k)))
        (List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩)
      have hr : D.recK (D.y / 8 + k) = 8 * (D.y / 8) + k := by
        unfold LayerData.recK
        split <;> omega
      rw [addr_mul_gen_pow, hr] at e
      exact e
    rcases this with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
    · subst e2 e3
      rw [e1, h6, addr_mul_gen_pow, Nat.add_zero, hk i (by omega), hrd]
    · subst e2 e3
      rw [e1, h6, addr_mul_gen_pow, show D.y / 8 + i + 1 = D.y / 8 + (i + 1) by ring, hk (i + 1) (by omega), hst]

/-! ## The loops' trees -/

/-- **The eight-round loop's tree from iteration `j` on**, `d + 1` iterations left, re-chosen: decorated node by
node over every heap holding the records from `rec`, and storing records `j + 1` to `j + d + 1`. -/
theorem pack8_everyKS {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    (hfree : rd.free = true) {rec cur pp pt tb : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first)) :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.y / 8 → t.name = packLoopName first →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.y / 8), rec, pp, pt, tb] rets →
      (∀ H : K → KeccakState, (∀ q ∈ D.recCells first rec 0 (D.y / 8), H q.1 = q.2) →
        (t.reout (pack8U first) (pack8Nu D first)).Every (NodeKH coreProgram guestTk H)) ∧
      ∀ k, j ≤ k → k ≤ j + d →
        ∃ b, (b, rec.limb 0 * addressOfIndex (k + 1)) ∈ (t.reout (pack8U first) (pack8Nu D first)).accs coreProgram
          guestTk := by
  have hy := hD.y_lt
  obtain ⟨-, -, -, -, hmul, hst, -, -, -, -, h6U, htk, -⟩ := pack8_kernel hf
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv
    have hv0 := hv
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
    obtain ⟨-, -, e161, e163⟩ := pack8_facts hw hes
    -- the node's own store
    have hown : ∃ b, (b, rec.limb 0 * addressOfIndex (j + 1)) ∈
        ((Memory.Tree.node (packLoopName first) σ bufs kids).reout (pack8U first) (pack8Nu D first)).accs
          coreProgram guestTk := by
      have hvr := valid_reout (pack8U_outOnly hf) hfree _ hv0 (ν := pack8Nu D first)
      rw [reout_node'] at hvr ⊢
      obtain ⟨b, hb'⟩ := mem_accs_of_spine hvr hf' (by rw [hb]; exact hst) htk
      have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := by
        have e := hes _ (Bridge.spine_on_path _ hw _ (List.contains_iff_mem.mp hmul))
        simpa only [Memory.Ev.Holds, Atom.Holds] using e
      rw [reoutVal_eq h6U, e6, p2, p0, addr_mul_gen_pow] at hb'
      exact ⟨b, hb'⟩
    have hw' := hw
    rw [pack8T_eq, walk_straight σ [] _ (pack8_straight _), Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ (pack8_straight _)).2.2.2, List.filterMap_append, pack8Pre_callS] at hk
    simp only [List.nil_append, pack8Call, Stmt.callS, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      by_cases h161 : σ (.n 161) = 0
      · -- the last iteration
        first
          | (exfalso
             rw [e161, p0, p1, ← pow_succ] at h161
             have := Digest.gen_pow_inj' (a := j + 1) (b := D.y / 8) (by omega) (by omega)
               (Value.e_add_eq_zero_iff.mp h161)
             omega)
          | (simp only [h161, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
             obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
             refine ⟨fun H hH ↦ ?_, fun k hjk hkd ↦ ?_⟩
             · rw [reout_node', Tree.every_node, Tree.reoutKids, Tree.reoutKids, reout_phantom]
               exact ⟨pack8_nodeKH hf hD hrec hxs hpt (j := j) (by omega) p0 p2 p4 hw hes hH,
                 Tree.every_phantom, trivial⟩
             · obtain rfl : k = j := by omega
               exact hown)
      · simp only [h161, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e163, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | (obtain ⟨ihE, ihA⟩ := ih (j + 1) k (by omega) hkn hkv
             refine ⟨fun H hH ↦ ?_, fun k' hjk hkd ↦ ?_⟩
             · rw [reout_node', Tree.every_node, Tree.reoutKids, Tree.reoutKids]
               exact ⟨pack8_nodeKH hf hD hrec hxs hpt (j := j) (by omega) p0 p2 p4 hw hes hH, ihE H hH, trivial⟩
             · rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
               · exact hown
               · obtain ⟨b, hb'⟩ := ihA k' (by omega) (by omega)
                 have hvr := valid_reout (pack8U_outOnly hf) hfree _ hv0 (ν := pack8Nu D first)
                 rw [reout_node'] at hvr ⊢
                 obtain ⟨L1, L2, e⟩ := accs_sub (P := coreProgram) (tk := guestTk)
                   (Tree.Sub.kid (k := k.reout (pack8U first) (pack8Nu D first))
                     (by rw [Tree.reoutKids]; exact List.mem_cons_self) .refl) hvr
                 exact ⟨b, by rw [e]; exact List.mem_append_left _ (List.mem_append_right _ hb')⟩)
          | (exfalso
             exact h161 (by rw [e161, p0, p1]; exact loop_last (by omega)))
    · exact hk.2.2.elim

/-- **The one-round loop's tree from iteration `j` on**, `d + 1` iterations left, re-chosen: decorated node by
node over every heap holding the records from `rec'`, and storing records `j + 1` to `j + d + 1` from it. -/
theorem rem_everyKS {D : LayerData} {first : ℕ} (hf : first < 2) {iota : E} (hD : D.Ok first iota) {rd : Reader}
    (hfree : rd.free = true) {rec cur pp pt tb : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first)) :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.y % 8 → t.name = remLoopName first →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.y % 8), rec * gen ^ (D.y / 8), pp, tb,
        pt * (gen ^ (D.y / 8)) ^ 8] rets →
      (∀ H : K → KeccakState, (∀ q ∈ D.recCells first (rec * gen ^ (D.y / 8)) (D.y / 8) (D.y % 8), H q.1 = q.2) →
        (t.reout (remU first) (remNu D first)).Every (NodeKH coreProgram guestTk H)) ∧
      ∀ k, j ≤ k → k ≤ j + d →
        ∃ b, (b, (rec * gen ^ (D.y / 8)).limb 0 * addressOfIndex (k + 1)) ∈
          (t.reout (remU first) (remNu D first)).accs coreProgram guestTk := by
  have hy := hD.y_lt
  obtain ⟨-, -, -, -, hmul, hst, -, -, -, -, h6U, htk, -⟩ := rem_kernel hf
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv
    have hv0 := hv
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
    obtain ⟨-, -, -, -, e36, e38⟩ := rem_facts hw hes
    -- the node's own store
    have hown : ∃ b, (b, (rec * gen ^ (D.y / 8)).limb 0 * addressOfIndex (j + 1)) ∈
        ((Memory.Tree.node (remLoopName first) σ bufs kids).reout (remU first) (remNu D first)).accs
          coreProgram guestTk := by
      have hvr := valid_reout (remU_outOnly hf) hfree _ hv0 (ν := remNu D first)
      rw [reout_node'] at hvr ⊢
      obtain ⟨b, hb'⟩ := mem_accs_of_spine hvr hf' (by rw [hb]; exact hst) htk
      have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := by
        have e := hes _ (Bridge.spine_on_path _ hw _ (List.contains_iff_mem.mp hmul))
        simpa only [Memory.Ev.Holds, Atom.Holds] using e
      rw [reoutVal_eq h6U, e6, p2, p0, mul_assoc, ← pow_add, addr_mul_gen_pow] at hb'
      refine ⟨b, ?_⟩
      rw [addr_mul_gen_pow, ← Nat.add_assoc]
      exact hb'
    have hw' := hw
    rw [packRemT_eq, walk_straight σ [] _ (rem_straight _), Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ (rem_straight _)).2.2.2, List.filterMap_append, packRemPre_callS] at hk
    simp only [List.nil_append, remCall, Stmt.callS, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      by_cases h36 : σ (.n 36) = 0
      · -- the last iteration
        first
          | (exfalso
             rw [e36, p0, p1, ← pow_succ] at h36
             have := Digest.gen_pow_inj' (a := j + 1) (b := D.y % 8) (by omega) (by omega)
               (Value.e_add_eq_zero_iff.mp h36)
             omega)
          | (simp only [h36, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
             obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
             refine ⟨fun H hH ↦ ?_, fun k hjk hkd ↦ ?_⟩
             · rw [reout_node', Tree.every_node, Tree.reoutKids, Tree.reoutKids, reout_phantom]
               exact ⟨rem_nodeKH hf hD hrec hxs hpt (i := j) (by omega) p0 p2 p5 hw hes hH,
                 Tree.every_phantom, trivial⟩
             · obtain rfl : k = j := by omega
               exact hown)
      · simp only [h36, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e38, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | (obtain ⟨ihE, ihA⟩ := ih (j + 1) k (by omega) hkn hkv
             refine ⟨fun H hH ↦ ?_, fun k' hjk hkd ↦ ?_⟩
             · rw [reout_node', Tree.every_node, Tree.reoutKids, Tree.reoutKids]
               exact ⟨rem_nodeKH hf hD hrec hxs hpt (i := j) (by omega) p0 p2 p5 hw hes hH, ihE H hH, trivial⟩
             · rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
               · exact hown
               · obtain ⟨b, hb'⟩ := ihA k' (by omega) (by omega)
                 have hvr := valid_reout (remU_outOnly hf) hfree _ hv0 (ν := remNu D first)
                 rw [reout_node'] at hvr ⊢
                 obtain ⟨L1, L2, e⟩ := accs_sub (P := coreProgram) (tk := guestTk)
                   (Tree.Sub.kid (k := k.reout (remU first) (remNu D first))
                     (by rw [Tree.reoutKids]; exact List.mem_cons_self) .refl) hvr
                 exact ⟨b, by rw [e]; exact List.mem_append_left _ (List.mem_append_right _ hb')⟩)
          | (exfalso
             exact h36 (by rw [e36, p0, p1]; exact loop_last (by omega)))
    · exact hk.2.2.elim

/-! ## The loops' token accesses -/

theorem pack8_stAccs {first : ℕ} (hf : first < 2) :
    stAccs (guestTk (packLoopName first)) (loopParams.filter (guestTk (packLoopName first)))
      (pack8Pre ++ [pack8Call (packLoopName first)]) = [some (false, .n 6, 0), some (true, .n 6, 1), none] := by
  interval_cases first <;> decide +kernel

theorem rem_stAccs {first : ℕ} (hf : first < 2) :
    stAccs (guestTk (remLoopName first)) (loopParams.filter (guestTk (remLoopName first)))
      (packRemPre ++ [remCall (remLoopName first)]) = [some (false, .n 6, 0), some (true, .n 6, 1), none] := by
  interval_cases first <;> decide +kernel

/-- **The eight-round loop's accesses from iteration `j` on**, `d + 1` iterations left, re-chosen: each reads its
record `rec·g^j` and stores the next. -/
theorem pack8_accsE {D : LayerData} {first : ℕ} (hf : first < 2) {rd : Reader} {n : ℕ} (hn : n < 2 ^ 34)
    {rec pp pt tb : E} :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = n → t.name = packLoopName first →
      t.Valid coreProgram rd [gen ^ j, gen ^ n, rec, pp, pt, tb] rets →
      (t.reout (pack8U first) (pack8Nu D first)).accs coreProgram guestTk =
        rndAccs (fun i ↦ rec.limb 0 * addressOfIndex i) j (d + 1) := by
  obtain ⟨-, -, -, -, hmul, -, -, -, -, -, h6U, -, -⟩ := pack8_kernel hf
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn' hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hfn, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn'
    subst hn'
    obtain ⟨fn', hf', hb, hpp⟩ := find_pack8 hf
    rw [hf', Option.some.injEq] at hfn
    subst hfn
    rw [hpp] at hp
    simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    rw [hb] at hw
    obtain ⟨-, -, e161, e163⟩ := pack8_facts hw hes
    have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := by
      have e := hes _ (Bridge.spine_on_path _ hw _ (List.contains_iff_mem.mp hmul))
      simpa only [Memory.Ev.Holds, Atom.Holds] using e
    have hacc : ∀ k : Tree, ((Memory.Tree.node (packLoopName first) σ bufs [k]).reout (pack8U first)
        (pack8Nu D first)).accs coreProgram guestTk = (false, rec.limb 0 * addressOfIndex j) ::
          (true, rec.limb 0 * addressOfIndex (j + 1)) :: (k.reout (pack8U first) (pack8Nu D first)).accs
            coreProgram guestTk := fun k ↦ by
      rw [reout_node', accs_straight hf' (hb.trans (pack8T_eq _)) (pack8_straight _), hpp, pack8_stAccs hf,
        reoutKids_eq_map, List.map_cons, List.map_nil, accsKids_cons, Tree.accsKids]
      simp only [expandAccs, ldAddr, reoutVal_eq h6U, e6, p2, p0, addr_mul_gen_pow, Nat.add_zero,
        List.append_nil]
    have hw' := hw
    rw [pack8T_eq, walk_straight σ [] _ (pack8_straight _), Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ (pack8_straight _)).2.2.2, List.filterMap_append, pack8Pre_callS] at hk
    simp only [List.nil_append, pack8Call, Stmt.callS, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [hacc k, rndAccs_succ]
      by_cases h161 : σ (.n 161) = 0
      · first
          | (exfalso
             rw [e161, p0, p1, ← pow_succ] at h161
             have := Digest.gen_pow_inj' (a := j + 1) (b := n) (by omega) hn (Value.e_add_eq_zero_iff.mp h161)
             omega)
          | (simp only [h161, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
             obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
             simp only [reout_phantom, accs_phantom, rndAccs])
      · simp only [h161, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e163, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | rw [ih (j + 1) k (by omega) hkn hkv]
          | (exfalso
             exact h161 (by rw [e161, p0, p1]; exact loop_last (by omega)))
    · exact hk.2.2.elim

/-- **The one-round loop's accesses from iteration `j` on**, `d + 1` iterations left, re-chosen: each reads its
record `rec·g^j` and stores the next. -/
theorem rem_accsE {D : LayerData} {first : ℕ} (hf : first < 2) {rd : Reader} {n : ℕ} (hn : n < 2 ^ 34)
    {rec pp pt tb : E} :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = n → t.name = remLoopName first →
      t.Valid coreProgram rd [gen ^ j, gen ^ n, rec, pp, tb, pt] rets →
      (t.reout (remU first) (remNu D first)).accs coreProgram guestTk =
        rndAccs (fun i ↦ rec.limb 0 * addressOfIndex i) j (d + 1) := by
  obtain ⟨-, -, -, -, hmul, -, -, -, -, -, h6U, -, -⟩ := rem_kernel hf
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn' hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hfn, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn'
    subst hn'
    obtain ⟨fn', hf', hb, hpp⟩ := find_packRem hf
    rw [hf', Option.some.injEq] at hfn
    subst hfn
    rw [hpp] at hp
    simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    rw [hb] at hw
    obtain ⟨-, -, -, -, e36, e38⟩ := rem_facts hw hes
    have e6 : σ (.n 6) = σ (.n 2) * σ (.n 0) := by
      have e := hes _ (Bridge.spine_on_path _ hw _ (List.contains_iff_mem.mp hmul))
      simpa only [Memory.Ev.Holds, Atom.Holds] using e
    have hacc : ∀ k : Tree, ((Memory.Tree.node (remLoopName first) σ bufs [k]).reout (remU first)
        (remNu D first)).accs coreProgram guestTk = (false, rec.limb 0 * addressOfIndex j) ::
          (true, rec.limb 0 * addressOfIndex (j + 1)) :: (k.reout (remU first) (remNu D first)).accs
            coreProgram guestTk := fun k ↦ by
      rw [reout_node', accs_straight hf' (hb.trans (packRemT_eq _)) (rem_straight _), hpp, rem_stAccs hf,
        reoutKids_eq_map, List.map_cons, List.map_nil, accsKids_cons, Tree.accsKids]
      simp only [expandAccs, ldAddr, reoutVal_eq h6U, e6, p2, p0, addr_mul_gen_pow, Nat.add_zero,
        List.append_nil]
    have hw' := hw
    rw [packRemT_eq, walk_straight σ [] _ (rem_straight _), Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ (rem_straight _)).2.2.2, List.filterMap_append, packRemPre_callS] at hk
    simp only [List.nil_append, remCall, Stmt.callS, List.filterMap_cons, List.filterMap_nil, List.map_cons,
      List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [hacc k, rndAccs_succ]
      by_cases h36 : σ (.n 36) = 0
      · first
          | (exfalso
             rw [e36, p0, p1, ← pow_succ] at h36
             have := Digest.gen_pow_inj' (a := j + 1) (b := n) (by omega) hn (Value.e_add_eq_zero_iff.mp h36)
             omega)
          | (simp only [h36, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
             obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
             simp only [reout_phantom, accs_phantom, rndAccs])
      · simp only [h36, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e38, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | rw [ih (j + 1) k (by omega) hkn hkv]
          | (exfalso
             exact h36 (by rw [e36, p0, p1]; exact loop_last (by omega)))
    · exact hk.2.2.elim

/-! ## The loops complete -/

/-- **The layer's loops' trees**: `exKT`, and the eight-round loop's (resp. the one-round loop's) decorated over
every heap holding the records from its record pointer `rec` (its parameter `2`), the ones it iterates over, each
of which but the first it stores, its accesses reading each record and storing the next. -/
def LoopsKS (D : LayerData) (first : ℕ) (rd : Reader) (t : Tree) : Prop :=
  exKT rd t ∧
    (t.name = packLoopName first → t.KSpecHs coreProgram guestTk (D.recCells first (t.val (.n 2)) 0 (D.y / 8))
      (fun _ _ ↦ True) ∧ (∀ k < D.y / 8, ∃ b, (b, (t.val (.n 2)).limb 0 * addressOfIndex (k + 1)) ∈
        t.accs coreProgram guestTk) ∧
      t.accs coreProgram guestTk = rndAccs (fun i ↦ (t.val (.n 2)).limb 0 * addressOfIndex i) 0 (D.y / 8)) ∧
    (t.name = remLoopName first →
      t.KSpecHs coreProgram guestTk (D.recCells first (t.val (.n 2)) (D.y / 8) (D.y % 8)) (fun _ _ ↦ True) ∧
      (∀ k < D.y % 8, ∃ b, (b, (t.val (.n 2)).limb 0 * addressOfIndex (k + 1)) ∈ t.accs coreProgram guestTk) ∧
      t.accs coreProgram guestTk = rndAccs (fun i ↦ (t.val (.n 2)).limb 0 * addressOfIndex i) 0 (D.y % 8))

theorem loopNames_ne {first : ℕ} (hf : first < 2) : packLoopName first ≠ remLoopName first := by
  interval_cases first <;> decide

/-- A re-chosen loop node's record pointer is its parameter's. -/
theorem val2_reout {U : FnId → List V} {ν : FnId → Val → V → E} {g : FnId} (hU : V.n 2 ∉ U g) {t : Tree}
    {rd : Reader} {a0 a1 a2 a3 a4 a5 : E} {rets : List E} (hn : t.name = g) {fn : Fn}
    (hf : coreProgram.find? g = some fn) (hp : fn.params = loopParams)
    (hv : t.Valid coreProgram rd [a0, a1, a2, a3, a4, a5] rets) : (t.reout U ν).val (.n 2) = a2 := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids =>
    obtain ⟨fn', hf', hpm, -⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [hf, Option.some.injEq] at hf'
    subst hf'
    rw [hp] at hpm
    simp only [loopParams, List.map_cons, List.map_nil, List.cons.injEq] at hpm
    rw [reout_node']
    exact (reoutVal_eq hU).trans hpm.2.2.1

/-- **The eight-round loop's tree, re-chosen, is of `LoopsKS`**: entered at `1` for `⌊y/8⌋ > 0` iterations over
the records from `rec`, on a memory holding them, the stream's pack messages and the challenges at `pt`. -/
theorem pack8_loopsKS {first : ℕ} (hf : first < 2) {D : LayerData} {iota : E} (hD : D.Ok first iota) {rd : Reader}
    (hfree : rd.free = true) {rec cur pp pt tb : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first))
    (hm0 : 0 < D.y / 8) {t : Tree} {rets : List E} (hn : t.name = packLoopName first)
    (hv : t.Valid coreProgram rd [1, gen ^ (D.y / 8), rec, pp, pt, tb] rets) (hT : exT rd t) :
    LoopsKS D first rd (t.reout (pack8U first) (pack8Nu D first)) := by
  have hne := loopNames_ne hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h2P⟩ := pack8_kernel hf
  obtain ⟨fnP, hfP, -, hpP⟩ := find_pack8 hf
  replace hv : t.Valid coreProgram rd [gen ^ 0, gen ^ (D.y / 8), rec, pp, pt, tb] rets := by rw [pow_zero]; exact hv
  refine ⟨⟨exT_reout (pack8U_outOnly hf) hT, ?_⟩, fun _ ↦ ?_, fun h ↦ ?_⟩
  · exact pack8_every hf hD hrec hxs hpt (D.y / 8 - 1) 0 t (by omega) hn hv
  · have hE := pack8_everyKS hf hD hfree hrec hxs hpt (D.y / 8 - 1) 0 t (by omega) hn hv
    rw [val2_reout h2P hn hfP hpP hv]
    refine ⟨fun H hH ↦ ?_, fun k hk ↦ hE.2 k (by omega) (by omega), ?_⟩
    · obtain ⟨d, hd⟩ := Tree.KSpec.of_localH _ (valid_reout (pack8U_outOnly hf) hfree t hv) (hE.1 H hH)
      exact ⟨d, fun ins outs _ ↦ hd ins outs⟩
    · have e := pack8_accsE (D := D) hf (n := D.y / 8) (by have := hD.y_lt; omega) (D.y / 8 - 1) 0 t (by omega)
        hn hv
      rwa [show D.y / 8 - 1 + 1 = D.y / 8 by omega] at e
  · rw [name_reout, hn] at h
    exact absurd h hne

/-- **The one-round loop's tree, re-chosen, is of `LoopsKS`**: entered at `1` for `y % 8 > 0` iterations over
the records from `rec·g^⌊y/8⌋`. -/
theorem rem_loopsKS {first : ℕ} (hf : first < 2) {D : LayerData} {iota : E} (hD : D.Ok first iota) {rd : Reader}
    (hfree : rd.free = true) {rec cur pp pt tb : E} (hrec : ReadsAt rd rec (D.recWords first cur fun _ ↦ 0))
    (hxs : ReadsAt rd (cur * gen ^ 48) (D.packMsgs.flatMap fun m ↦ [m.1, m.2])) (hpt : ReadsAt rd pt (D.chs first))
    (hm0 : 0 < D.y % 8) {t : Tree} {rets : List E} (hn : t.name = remLoopName first)
    (hv : t.Valid coreProgram rd [1, gen ^ (D.y % 8), rec * gen ^ (D.y / 8), pp, tb,
      pt * (gen ^ (D.y / 8)) ^ 8] rets) (hT : exT rd t) :
    LoopsKS D first rd (t.reout (remU first) (remNu D first)) := by
  have hne := loopNames_ne hf
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h2R⟩ := rem_kernel hf
  obtain ⟨fnR, hfR, -, hpR⟩ := find_packRem hf
  replace hv : t.Valid coreProgram rd [gen ^ 0, gen ^ (D.y % 8), rec * gen ^ (D.y / 8), pp, tb,
      pt * (gen ^ (D.y / 8)) ^ 8] rets := by rw [pow_zero]; exact hv
  refine ⟨⟨exT_reout (remU_outOnly hf) hT, ?_⟩, fun h ↦ ?_, fun _ ↦ ?_⟩
  · exact rem_every hf hD hrec hxs hpt (D.y % 8 - 1) 0 t (by omega) hn hv
  · rw [name_reout, hn] at h
    exact absurd h.symm hne
  · have hE := rem_everyKS hf hD hfree hrec hxs hpt (D.y % 8 - 1) 0 t (by omega) hn hv
    rw [val2_reout h2R hn hfR hpR hv]
    refine ⟨fun H hH ↦ ?_, fun k hk ↦ hE.2 k (by omega) (by omega), ?_⟩
    · obtain ⟨d, hd⟩ := Tree.KSpec.of_localH _ (valid_reout (remU_outOnly hf) hfree t hv) (hE.1 H hH)
      exact ⟨d, fun ins outs _ ↦ hd ins outs⟩
    · have e := rem_accsE (D := D) hf (n := D.y % 8) (by omega) (D.y % 8 - 1) 0 t (by omega) hn hv
      rwa [show D.y % 8 - 1 + 1 = D.y % 8 by omega] at e

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The layer's loops, complete where it places them** (`layerKids_completeK`), by trees of `LoopsKS`. -/
theorem layerKids_completeKS {first : ℕ} (hf : first < 2) {κ : ℕ} (D : LayerData) {iota : E}
    (hD : D.Ok first iota) (CL : ClaimLay) (hCL : CL.Ok first D.c D.y) (bcur bout tbE b : ℕ)
    {KP KR : ℕ}
    (hP : TotalLeOn coreProgram fs (packLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first)))
    (hR : TotalLeOn coreProgram fs (remLoopName first) LoopPre
      (fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))) :
    ∀ k ∈ layerKids D first CL bcur bout tbE b, k.taken = true →
      CompleteAtDTBR fs cert κ k.f k.Lin k.args k.Out (LoopsKS D first)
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
  · refine H.reout (U := pack8U first) (ν := pack8Nu D first) (pack8U_outOnly hf)
      fun rd t rets hl hm hn hv hT ↦ ?_
    obtain ⟨r1, r2, r3⟩ := hrd rd hm
    exact pack8_loopsKS hf hD hl.free_eq r1 r2 r3 (pos_of_taken ht) hn hv hT
  · refine H.reout (U := remU first) (ν := remNu D first) (remU_outOnly hf)
      fun rd t rets hl hm hn hv hT ↦ ?_
    obtain ⟨r1, r2, r3⟩ := hrd rd hm
    exact rem_loopsKS hf hD hl.free_eq r1 r2 r3 (pos_of_taken ht) hn hv hT

end
end LeanVM.Guest.B1.VerifySub

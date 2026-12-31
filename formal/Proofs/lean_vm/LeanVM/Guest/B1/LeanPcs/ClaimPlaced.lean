/-
  LeanVM.Guest.B1.LeanPcs.ClaimPlaced

  `lean_pcs_claim`, placed: a node of the root's lanes, the pairs' loop, `lean_pcs_odd_value` at an
  even size and the two hashes, popping the claim's hints.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ClaimParts
public import LeanVM.Guest.B1.LeanPcs.ClaimPath
public import LeanVM.Guest.B1.LeanPcs.ClaimLoops
public import LeanVM.Guest.B1.LeanPcs.PairPlaced
public import LeanVM.Guest.B1.LeanPcs.OpeningProofPlaced
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Memory.GuestWf

/-!
# `lean_pcs_claim`, placed

`lean_pcs_claim(nsel, tabs, point, out)` pops the root's five lanes and the elements, into `point`
those its pairs pop, lays out the claim's bytes in its buffer `msg`, hashes them twice and writes
the claim's record to `out`. On a claim of `2^n` words its honest memory is the caller's words, the
point holding the elements the pairs pop, and its two buffers (`claimOwnBufs`), and the call is
complete placed by `node_complete`, at the valuation of `lean_pcs_claim_sem` on the loads of
`claimLoads_of_mem`.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Memory
open LeanVM.Core.Memory LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen kToNat)
open LeanVM.Guest.B1.Main (Layout MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)
open _root_.LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## Shapes, entries and callees -/

/-- **The shapes of `lean_pcs_claim`'s callees**, in call order, `lean_pcs_odd_value` among them at
an even size (`b`). -/
def claimKidShps (n : ℕ) (b : Bool) : List Shp :=
  [.leaf fn_idx% «lean_pcs_lane» [], .leaf fn_idx% «lean_pcs_lane» [], .leaf fn_idx% «lean_pcs_lane» [],
    .leaf fn_idx% «lean_pcs_lane» [], .leaf fn_idx% «lean_pcs_lane» [],
    .loop fn_idx% lean_pcs_claim_loop0 0 ((n + 1) / 2)] ++
  ((bif b then [.leaf fn_idx% «lean_pcs_odd_value» []] else []) ++
  [.leaf fn_idx% «lean_pcs_shake» [(1, (98 + 24 * n) / 136 / 2)],
    .leaf fn_idx% «lean_pcs_shake» [(1, (66 + 24 * n) / 136 / 2)]])

/-- `claimShp n` with its callees at `n`'s parity. -/
theorem claimShp_eq (n : ℕ) (b : Bool) (hb : b = true ↔ n % 2 = 0) :
    claimShp n = .node fn_idx% «lean_pcs_claim»
      (guest_const% LEAN_PCS_MSG_CELLS + guest_const% LEAN_PCS_PAIRS_CAP + 1) (claimKidShps n b) := by
  cases b with
  | false =>
    have h : ¬ n % 2 = 0 := fun h ↦ absurd (hb.mpr h) (by decide)
    rw [claimShp, ite_neg' h]
    rfl
  | true =>
    rw [claimShp, ite_pos' (hb.mp rfl)]
    rfl

/-- **The callees' entries and predicates**, in call order: the pairs' loop pops the elements
`xs`, `lean_pcs_odd_value` the value `xv`, the others nothing. -/
noncomputable def claimSpecs (b : Bool) (n : ℕ) (xs : List E) (xv : E) :
    List (List Pop × (Tree → Prop)) :=
  [([], (Shp.leaf fn_idx% «lean_pcs_lane» []).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «lean_pcs_lane» []).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «lean_pcs_lane» []).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «lean_pcs_lane» []).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «lean_pcs_lane» []).Holds coreProgram),
    (xs.map fun x ↦ ("lean_pcs_elem", [x]),
      (Shp.loop fn_idx% lean_pcs_claim_loop0 0 ((n + 1) / 2)).Holds coreProgram)] ++
  ((bif b then [([("lean_pcs_elem", [xv])], (Shp.leaf fn_idx% «lean_pcs_odd_value» []).Holds coreProgram)]
    else []) ++
  [([], (Shp.leaf fn_idx% «lean_pcs_shake» [(1, (98 + 24 * n) / 136 / 2)]).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «lean_pcs_shake» [(1, (66 + 24 * n) / 136 / 2)]).Holds coreProgram)])

theorem claimSpecs_holds (b : Bool) (n : ℕ) (xs : List E) (xv : E) :
    (claimSpecs b n xs xv).map (·.2) = Shp.HoldsL coreProgram (claimKidShps n b) := by
  cases b <;>
    simp only [claimSpecs, claimKidShps, Shp.HoldsL, Bool.cond_true, Bool.cond_false,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil]

/-- **The entries `lean_pcs_claim` pops**: the root's lanes, the pairs' elements `xs`, and the value
`xv` at an even size. -/
def claimPs (b : Bool) (r0 r1 r2 r3 r4 : ℕ) (xs : List E) (xv : E) : List Pop :=
  ("lean_pcs_root", [word r0 0, word r1 0, word r2 0, word r3 0, word r4 0]) ::
    (xs.map (fun x ↦ ("lean_pcs_elem", [x])) ++ bif b then [("lean_pcs_elem", [xv])] else [])

/-- They are the claim's hints. -/
theorem claimPs_eq {n : ℕ} (b : Bool) (hb : b = true ↔ n % 2 = 0) (claim : LeanPcs.Claim)
    (hsz : claim.point.length = n) {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats claim.commitment.root = [r0, r1, r2, r3, r4]) :
    claimPs b r0 r1 r2 r3 r4 ((claimElements claim).take (2 * ((n + 1) / 2))) claim.value =
      LeanVM.Guest.Prover.leanPcsClaimHints n claim.encode := by
  rw [claimHints_eq claim hsz, hrs, claimPs]
  refine congrArg₂ List.cons rfl ?_
  have hxs := length_claimElements claim hsz
  cases b with
  | false =>
    have h : ¬ n % 2 = 0 := fun h ↦ absurd (hb.mpr h) (by decide)
    rw [List.take_of_length_le (by omega)]
    exact List.append_nil _
  | true =>
    have h := hb.mp rfl
    rw [show 2 * ((n + 1) / 2) = n by omega]
    conv_rhs =>
      rw [← List.take_append_drop n (claimElements claim), claimElements_drop claim hsz]
    simp only [Bool.cond_true, List.map_append, List.map_cons, List.map_nil]

/-- **`lean_pcs_claim`'s callees**, in call order, at the parity `b`, the function's buffers at `B`,
each reading `L`: the five lanes, the pairs' loop, `lean_pcs_odd_value` writing the value to the
record's cell, the two hashes. -/
noncomputable def claimKids (b : Bool) (n : ℕ) (r0 r1 r2 r3 r4 : ℕ) (k0 k1 k2 s0 s1 s2 : E)
    (sqE pointE outE : ℕ) (L : Layout) (B : ℕ) : List Kid :=
  [⟨fn_idx% «lean_pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r0 0], L, Returns (lanePieces r0)⟩,
    ⟨fn_idx% «lean_pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r1 0], L, Returns (lanePieces r1)⟩,
    ⟨fn_idx% «lean_pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r2 0], L, Returns (lanePieces r2)⟩,
    ⟨fn_idx% «lean_pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r3 0], L, Returns (lanePieces r3)⟩,
    ⟨fn_idx% «lean_pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r4 0], L, Returns (lanePieces r4)⟩,
    ⟨fn_idx% lean_pcs_claim_loop0, true,
      [gen ^ 0, gen ^ ((n + 1) / 2), ptr sqE * gen ^ winTabAt, ptr pointE, ptr (B + 2),
        ptr (B + 55)], L, Returns []⟩] ++
  ((bif b then [⟨fn_idx% «lean_pcs_odd_value», true,
      [ptr sqE * gen ^ winTabAt, ptr (outE + 5), ptr (B + 55 + (n + 1) / 2),
        ptr (B + (8 + 3 * n) / 2)], L, Returns []⟩] else []) ++
  [⟨fn_idx% «lean_pcs_shake», true,
      [ptr B, rowAt (n - 16) 3, rowAt (n - 16) 4, rowAt (n - 16) 7], L,
      Returns [k0, k1, k2]⟩,
    ⟨fn_idx% «lean_pcs_shake», true,
      [ptr (B + 2), rowAt (n - 16) 5, rowAt (n - 16) 6, rowAt (n - 16) 7], L,
      Returns [s0, s1, s2]⟩])

/-- Every callee reads `L` and is entered. -/
theorem claimKids_lin {b : Bool} {n r0 r1 r2 r3 r4 : ℕ} {k0 k1 k2 s0 s1 s2 : E}
    {sqE pointE outE : ℕ} {L : Layout} {B : ℕ} :
    ∀ k ∈ claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE outE L B,
      k.Lin = L ∧ k.taken = true := by
  cases b <;> simp [claimKids]

/-- The callees' bounds: the lanes' frames, the pairs' loop's words, `lean_pcs_odd_value`'s and the
hashes'. -/
def claimBs (b : Bool) (fl fo v0 vk vs : ℕ) : List ℕ :=
  [fl, fl, fl, fl, fl, v0] ++ ((bif b then [fo] else []) ++ [vk, vs])

/-- Their sum. -/
def claimKB (b : Bool) (fl fo v0 vk vs : ℕ) : ℕ :=
  fl + (fl + (fl + (fl + (fl + (v0 + bif b then fo + (vk + (vs + 0)) else vk + (vs + 0))))))

/-- The words of a list of shapes one of which is present at `b`. -/
theorem evalL_bif_some {α : Bool} {cert : FnId → Cert} {ω : FnId → ℕ} {b : Bool} {s : Shp}
    {ss : List Shp} {v : ℕ}
    (h : Shp.evalL α cert ω ((bif b then [s] else []) ++ ss) = some v) :
    ∃ a r, (b = true → s.eval α cert ω = some a) ∧ Shp.evalL α cert ω ss = some r ∧
      v = (bif b then a else 0) + r := by
  cases b with
  | false => exact ⟨0, v, fun h ↦ absurd h (by decide), h, (Nat.zero_add v).symm⟩
  | true =>
    obtain ⟨a, r, ha, hr, e⟩ := Shp.evalL_cons_some h
    exact ⟨a, r, fun _ ↦ ha, hr, e⟩

/-- A callee's lemma that pops entries of one form, as a callee's predicate of
`node_complete`. -/
theorem CompleteAtDTBR.ofPopsExact {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : Layout} {args : List E} {Out : List E → Layout → Prop} {B : ℕ} {ps : List Pop}
    (h : CompleteAtDTBR fs cert κ f Lin args Out (PopsExact ps) B)
    (heq : ∀ a, SameStreams a ps → a = ps) :
    CompleteAtDTBR fs cert κ f Lin args Out (fun rd t ↦ (True ∧ t.pops coreProgram rd = ps) ∧
      t.Every (ExactAt coreProgram rd)) B :=
  CompleteAtDTBR.mono h le_rfl fun _ _ h ↦ ⟨⟨trivial, heq _ h.1⟩, h.2⟩

/-- The buffers hold no more than their sizes. -/
theorem claimOwn_le {n : ℕ} (h32 : n ≤ 32) (claim : LeanPcs.Claim) (hsz : claim.point.length = n) :
    List.Forall₂ (fun (c : List E) s ↦ c.length ≤ s) (claimOwnBufs n claim)
      claimSizes := by
  have h2 := length_claimMsg n claim
  have h3 := length_claimCarries n claim
  exact .cons (by omega) (.cons (by omega) .nil)

/-- The two buffers, as entries. -/
theorem claimBufs_mem (n : ℕ) (claim : LeanPcs.Claim) (B : ℕ) :
    (B, claimTagCells ++ claimCells n claim) ∈ bufL B claimSizes (claimOwnBufs n claim) ∧
      (B + 55, claimCarries n claim) ∈ bufL B claimSizes (claimOwnBufs n claim) :=
  ⟨mem_bufL_head _ _ _ _ _, mem_bufL_tail (mem_bufL_head _ _ _ _ _)⟩

/-! ## The callees, placed -/

/-- **`lean_pcs_claim`'s callees are complete placed**, each on the slices of the buffers and the
caller's words, by a tree of its shape popping its entries, exact at every node, within its
shape's words. -/
theorem claim_kids {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (b : Bool) (hb : b = true ↔ n % 2 = 0)
    (claim : LeanPcs.Claim) (hsz : claim.point.length = n) {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats claim.commitment.root = [r0, r1, r2, r3, r4]) {s0 s1 s2 k0 k1 k2 : E}
    (hw : claimHashWords claim.encode = [s0, s1, s2, k0, k1, k2]) (sqE pointE outE : ℕ)
    (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hpoint : (pointE, (claimElements claim).take (2 * ((n + 1) / 2))) ∈ Lin) {v0 vk vs : ℕ}
    (hv0 : (Shp.loop fn_idx% lean_pcs_claim_loop0 0 ((n + 1) / 2)).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v0)
    (hvk : (Shp.leaf fn_idx% «lean_pcs_shake» [(1, (98 + 24 * n) / 136 / 2)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some vk)
    (hvs : (Shp.leaf fn_idx% «lean_pcs_shake» [(1, (66 + 24 * n) / 136 / 2)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some vs) (B : ℕ) :
    KidsDTBR LeanVM.Guest.Deployed.fs cert 16
      (claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE outE
        (claimLay b n claim B outE ++ Lin) B)
      (fun rd ↦ (claimSpecs b n ((claimElements claim).take (2 * ((n + 1) / 2)))
        claim.value).map fun s t ↦
          (s.2 t ∧ t.pops coreProgram rd = s.1) ∧ t.Every (ExactAt coreProgram rd))
      (claimBs b (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_lane»)
        (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_odd_value» + LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element»)
        v0 vk vs) := by
  have hlt := rootNats_lt claim.commitment.root
  rw [hrs] at hlt
  have hxs := length_claimElements claim hsz
  have hsq' : (sqE, expTabAllWords) ∈ claimLay b n claim B outE ++ Lin :=
    List.mem_append_right _ hsq
  -- the lanes
  have lane : ∀ r, r < 2 ^ 64 → CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16
      fn_idx% «lean_pcs_lane» (claimLay b n claim B outE ++ Lin)
      [ptr sqE * gen ^ winTabAt, word r 0] (Returns (lanePieces r))
      (fun rd t ↦ ((Shp.leaf fn_idx% «lean_pcs_lane» []).Holds coreProgram t ∧
        t.pops coreProgram rd = []) ∧ t.Every (ExactAt coreProgram rd))
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_lane») := fun r hr ↦
    CompleteAtDTBR.leafEq (CompleteAtDTBR.ofPopsExactNil (lean_pcs_lane_complete hr sqE _ hsq')) []
      (fun q hq ↦ absurd hq List.not_mem_nil)
  -- the pairs' loop
  have m1 : (pointE, (claimElements claim).take (2 * ((n + 1) / 2))) ∈
      claimLay b n claim B outE ++ Lin := List.mem_append_right _ hpoint
  have m2 : (B + 2 + 2, ((claimCells n claim).drop 2).take (3 * ((n + 1) / 2))) ∈
      claimLay b n claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have m3 : (B + 55, claimCarries n claim) ∈
      claimLay b n claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have c0 := CompleteAtDTBR.ofPlacedT (PlacedAt.at (claimLoop0_placed (cert := cert) ((n + 1) / 2) _ _ _ sqE
    pointE (B + 2) (B + 55) _ (by omega) (by omega) (by rw [List.length_take]; omega)
    (by rw [List.length_take, List.length_drop, length_claimCells]; omega)
    (length_claimCarries n claim) (claim_pairs claim hsz hrs) hsq' m1 m2 m3) hv0)
    (fun a h ↦ sameStreams_single (s := "lean_pcs_elem") (fun q hq ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
      rfl) h)
  -- `lean_pcs_odd_value`
  have co : b = true → CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16
      fn_idx% «lean_pcs_odd_value» (claimLay b n claim B outE ++ Lin)
      [ptr sqE * gen ^ winTabAt, ptr (outE + 5), ptr (B + 55 + (n + 1) / 2),
        ptr (B + (8 + 3 * n) / 2)] (Returns [])
      (fun rd t ↦ ((Shp.leaf fn_idx% «lean_pcs_odd_value» []).Holds coreProgram t ∧
        t.pops coreProgram rd = [("lean_pcs_elem", [claim.value])]) ∧
        t.Every (ExactAt coreProgram rd))
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_odd_value» +
        LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element») := by
    rintro rfl
    exact CompleteAtDTBR.leafEq (CompleteAtDTBR.ofPopsExact (lean_pcs_odd_value_complete claim.value
      (carryCell (claimDigitsOf n claim) ((n + 1) / 2)) sqE _ _ _ _ hsq'
      (List.mem_append_left _ (by simp [claimLay])) (List.mem_append_left _ (by simp [claimLay]))
      (List.mem_append_left _ (by simp [claimLay])))
      (fun a h ↦ sameStreams_single (s := "lean_pcs_elem") (by simp) h)) []
      (fun q hq ↦ absurd hq List.not_mem_nil)
  -- the hashes
  have m4 : (B, claimTagCells ++ claimCells n claim) ∈
      claimLay b n claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have m5 : (B + 2, claimCells n claim) ∈
      claimLay b n claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have ck := CompleteAtDTBR.ofPlacedT (PlacedAt.at
    (claim_hash_placed (cert := cert) h16 h32 claim hsz hw B _ m4) hvk)
    (fun a h ↦ h.eq_nil)
  have cs := CompleteAtDTBR.ofPlacedT (PlacedAt.at
    (claim_seed_placed (cert := cert) h16 h32 claim hsz hw (B + 2) _ m5) hvs)
    (fun a h ↦ h.eq_nil)
  cases b with
  | false =>
    exact ⟨fun _ ↦ lane r0 (hlt r0 (by simp)), fun _ ↦ lane r1 (hlt r1 (by simp)),
      fun _ ↦ lane r2 (hlt r2 (by simp)), fun _ ↦ lane r3 (hlt r3 (by simp)),
      fun _ ↦ lane r4 (hlt r4 (by simp)), fun _ ↦ c0, fun _ ↦ ck, fun _ ↦ cs, trivial⟩
  | true =>
    exact ⟨fun _ ↦ lane r0 (hlt r0 (by simp)), fun _ ↦ lane r1 (hlt r1 (by simp)),
      fun _ ↦ lane r2 (hlt r2 (by simp)), fun _ ↦ lane r3 (hlt r3 (by simp)),
      fun _ ↦ lane r4 (hlt r4 (by simp)), fun _ ↦ c0, fun _ ↦ co rfl, fun _ ↦ ck, fun _ ↦ cs,
      trivial⟩

/-! ## The honest valuation -/

/-- An observed value's word, by its place. -/
theorem co_val {σ : Val} {R : List E} (h : (fnObs fn% «lean_pcs_claim»).map σ = R) {k : ℕ}
    (hk : k < 25) : σ (co k) = R.getD k 0 :=
  obs_getD h (by rw [claim_obs_len]; exact hk)

/-- A frame of the skeleton matches a callee: its callee, whether it is entered, its arguments,
and what it returns. -/
def KidOk (σ : Val) (H : FnId → List E → List E) (s : Option V × FnId × List V) (k : Kid) :
    Prop :=
  s.2.1 = k.f ∧ takenOf σ s.1 = k.taken ∧ (k.taken = true → s.2.2.map σ = k.args ∧
    ∀ rs L, k.Out rs L → rs = H k.f k.args)

/-- A load of the caller's words. -/
theorem load_inL {σ : Val} {v : V} {e k : ℕ} {Lin LB : Layout} {ws : List E} (hv : σ v = ptr e)
    (h : (e, ws) ∈ Lin) (hk : k < ws.length) :
    ∃ i, (σ v).limb 0 * addressOfIndex k = addressOfIndex i ∧ (RegionL Lin i ∨ RegionL LB i) :=
  ⟨e + k, by rw [hv]; exact Main.addr_ofK e k,
    Or.inl ⟨(e, ws), h, Nat.le_add_right e k, Nat.add_lt_add_left hk e⟩⟩

/-- A load of a buffer, through its pointer. -/
theorem load_in0 {σ : Val} {v : V} {e k : ℕ} {Lin LB : Layout} {ws : List E} (hv : σ v = ptr e)
    (h : (e, ws) ∈ LB) (hk : k < ws.length) :
    ∃ i, (σ v).limb 0 * addressOfIndex k = addressOfIndex i ∧ (RegionL Lin i ∨ RegionL LB i) :=
  ⟨e + k, by rw [hv]; exact Main.addr_ofK e k,
    Or.inr ⟨(e, ws), h, Nat.le_add_right e k, Nat.add_lt_add_left hk e⟩⟩

/-- A load of a buffer, through a pointer `j` words in. -/
theorem load_inB {σ : Val} {v : V} {e j k : ℕ} {Lin LB : Layout} {ws : List E}
    (hv : σ v = ptr (e + j)) (h : (e, ws) ∈ LB) (hk : j + k < ws.length) :
    ∃ i, (σ v).limb 0 * addressOfIndex k = addressOfIndex i ∧ (RegionL Lin i ∨ RegionL LB i) :=
  ⟨e + j + k, by rw [hv]; exact Main.addr_ofK (e + j) k,
    Or.inr ⟨(e, ws), h, by show e ≤ e + j + k; omega, by show e + j + k < e + ws.length; omega⟩⟩

/-- A load of the caller's words, through a pointer `j` words in. -/
theorem load_inLB {σ : Val} {v : V} {e j k : ℕ} {Lin LB : Layout} {ws : List E}
    (hv : σ v = ptr (e + j)) (h : (e, ws) ∈ Lin) (hk : j + k < ws.length) :
    ∃ i, (σ v).limb 0 * addressOfIndex k = addressOfIndex i ∧ (RegionL Lin i ∨ RegionL LB i) :=
  ⟨e + j + k, by rw [hv]; exact Main.addr_ofK (e + j) k,
    Or.inl ⟨(e, ws), h, by show e ≤ e + j + k; omega, by show e + j + k < e + ws.length; omega⟩⟩

attribute [local irreducible] co claimPath

/-- **`lean_pcs_claim`'s honest valuation**: on a memory defined below `2^16` that holds the
caller's words and the function's buffers, at the callees' results, the valuation of
`lean_pcs_claim_sem` gives what `node_complete` asks of the body, its walk, its buffers, its
callees, its loads and its pops. -/
theorem claim_val {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (b : Bool) (hb : b = true ↔ n % 2 = 0)
    (claim : LeanPcs.Claim) (hsz : claim.point.length = n) {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats claim.commitment.root = [r0, r1, r2, r3, r4]) {s0 s1 s2 k0 k1 k2 : E}
    (hw : claimHashWords claim.encode = [s0, s1, s2, k0, k1, k2]) (sqE pointE outE : ℕ)
    (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hpoint : (pointE, (claimElements claim).take (2 * ((n + 1) / 2))) ∈ Lin)
    (hout : (outE, (claimRecOf claim).cells) ∈ Lin) (B : ℕ) (outs : List (List E × Layout))
    (ho : OutsOk (claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE outE
      (claimLay b n claim B outE ++ Lin) B) outs) (rd : Reader) (hlow : LowDef 16 rd)
    (hB : MemL rd (bufL B claimSizes (claimOwnBufs n claim))) (hLin : MemL rd Lin) :
    ∃ (C : CallRel) (σ : Val),
      (Fn.params fn% «lean_pcs_claim»).map σ =
        [gen ^ (n - 16), ptr sqE * gen ^ winTabAt, ptr pointE, ptr outE] ∧
      walk σ (Fn.body fn% «lean_pcs_claim») =
        .ret ((claimPath (n - 16) b).flatMap (flEvs σ)) claimRet ∧
      Stmt.HoldsList C rd σ (Fn.body fn% «lean_pcs_claim») False (fun r ↦ r = []) ∧
      ((claimPath (n - 16) b).filterMap Main.Stmt.allocSz).map
        (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) = claimSizes ∧
      (((claimPath (n - 16) b).filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases B claimSizes).map (fun b ↦ ofK (addressOfIndex b)) ∧
      CallsMatch σ (flatCalls (claimPath (n - 16) b) σ)
        (claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE outE
          (claimLay b n claim B outE ++ Lin) B) outs ∧
      (∀ q ∈ (claimPath (n - 16) b).flatMap (loadsEv σ), ∃ i,
        (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL B claimSizes (claimOwnBufs n claim)) i)) ∧
      KidsPopsOk (flatCalls (claimPath (n - 16) b) σ)
        ((claimSpecs b n ((claimElements claim).take (2 * ((n + 1) / 2)))
          claim.value).map (·.1)) ∧
      spliceS rd σ ((claimPath (n - 16) b).filterMap Digest.popSD)
        ((claimSpecs b n ((claimElements claim).take (2 * ((n + 1) / 2)))
          claim.value).map (·.1)) =
        claimPs b r0 r1 r2 r3 r4 ((claimElements claim).take (2 * ((n + 1) / 2)))
          claim.value := by
  have hlt := rootNats_lt claim.commitment.root
  rw [hrs] at hlt
  have h0 : r0 < 2 ^ 64 := hlt r0 (by simp)
  have h1 : r1 < 2 ^ 64 := hlt r1 (by simp)
  have h2 : r2 < 2 ^ 64 := hlt r2 (by simp)
  have h3 : r3 < 2 ^ 64 := hlt r3 (by simp)
  have h4 : r4 < 2 ^ 64 := hlt r4 (by simp)
  -- the flat list's facts
  have hr : n - 16 ∈ List.range 17 := List.mem_range.mpr (by omega)
  have hbm : b ∈ [true, false] := by cases b <;> simp
  have hfl := List.all_eq_true.mp (List.all_eq_true.mp claim_flat _ hr) b hbm
  simp only [Bool.and_eq_true] at hfl
  obtain ⟨⟨⟨⟨hflat, -⟩, hndisp⟩, hnli⟩, -⟩ := hfl
  have hal : (claimPath (n - 16) b).filterMap Main.Stmt.allocSz =
      [(co 0, .inl (guest_const% LEAN_PCS_MSG_CELLS)), (co 1, .inl (guest_const% LEAN_PCS_PAIRS_CAP + 1))] :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claim_allocs _ hr) b hbm)
  have hlo : (claimPath (n - 16) b).filterMap B1.Stmt.loadS = claimLoadsL b :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claim_loads _ hr) b hbm)
  have hca : ((claimPath (n - 16) b).filterMap Main.Stmt.callS).map
      (fun c ↦ (c.1, c.2.1, c.2.2.1)) = claimCallsL b :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claim_calls _ hr) b hbm)
  have hpo : (claimPath (n - 16) b).filterMap Digest.popSD = claimPopsL b :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claim_pops _ hr) b hbm)
  -- the memory
  obtain ⟨hmM, hmC⟩ := claimBufs_mem n claim B
  have hE : ReadsAt rd (ptr pointE) ((claimElements claim).take (2 * ((n + 1) / 2))) :=
    hLin _ hpoint
  have hM : ReadsAt rd (ptr B) (claimTagCells ++ claimCells n claim) := hB _ hmM
  have hC : ReadsAt rd (ptr (B + 55)) (claimCarries n claim) := hB _ hmC
  have hO : ReadsAt rd (ptr outE) (claimRecOf claim).cells := hLin _ hout
  have htag : ReadsAt rd (ptr B) claimTagCells := (readsAt_append.mp hM).1
  have hcells : ReadsAt rd (ptr B * gen ^ 2) (claimCells n claim) :=
    (readsAt_append.mp hM).2
  have hloads := claimLoads_of_mem hlow (winTabs_of_memL hsq hLin) h16 h32 claim hsz hrs
    hO htag hcells hE hC hw
  -- the valuation
  obtain ⟨σ, hp, hobs, hh⟩ := sem_obs
    (args := [gen ^ (n - 16), ptr sqE * gen ^ winTabAt, ptr pointE, ptr outE]) rfl
    (lean_pcs_claim_sem h16 h32 hloads)
  rw [claim_params] at hp
  have a0 : σ (.n 0) = gen ^ (n - 16) := (List.cons.inj hp).1
  have a1 : σ (.n 1) = ptr sqE * gen ^ winTabAt := (List.cons.inj (List.cons.inj hp).2).1
  have a2 : σ (.n 2) = ptr pointE := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
  have a3 : σ (.n 3) = ptr outE :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).2).1
  have ho' := fun k (hk : k < 25) ↦ co_val hobs hk
  obtain ⟨p17, p10, p18, p20, p21, p22, p23, png⟩ := claim_ptrs h16 h32 pointE B (B + 55) outE
  obtain ⟨hne16, hpar⟩ := claim_conds h16 h32
  have o0 : σ (co 0) = ptr B := ho' 0 (by norm_num)
  have o1 : σ (co 1) = ptr (B + 55) := ho' 1 (by norm_num)
  have o2 : σ (co 2) = word r0 0 := ho' 2 (by norm_num)
  have o3 : σ (co 3) = word r1 0 := ho' 3 (by norm_num)
  have o4 : σ (co 4) = word r2 0 := ho' 4 (by norm_num)
  have o5 : σ (co 5) = word r3 0 := ho' 5 (by norm_num)
  have o6 : σ (co 6) = word r4 0 := ho' 6 (by norm_num)
  have o7 : σ (co 7) = ptr sqE * gen ^ winTabAt * gen ^ n :=
    (ho' 7 (by norm_num)).trans (congrArg (ptr sqE * gen ^ winTabAt * ·) png)
  have o9 : σ (co 9) = rowAt (n - 16) 7 := ho' 9 (by norm_num)
  have o10 : σ (co 10) = gen ^ ((n + 1) / 2) := (ho' 10 (by norm_num)).trans p10
  have o12 : σ (co 12) = rowAt (n - 16) 3 := ho' 12 (by norm_num)
  have o13 : σ (co 13) = rowAt (n - 16) 4 := ho' 13 (by norm_num)
  have o14 : σ (co 14) = rowAt (n - 16) 5 := ho' 14 (by norm_num)
  have o15 : σ (co 15) = rowAt (n - 16) 6 := ho' 15 (by norm_num)
  have o16 : σ (co 16) ≠ 0 := fun h ↦ hne16 ((ho' 16 (by norm_num)).symm.trans h)
  have o17 : σ (co 17) = gen ^ 0 := (ho' 17 (by norm_num)).trans p17
  have o18 : σ (co 18) = ptr (B + 2) := (ho' 18 (by norm_num)).trans p18
  have o19 : σ (co 19) = 0 ↔ b = true := by
    rw [ho' 19 (by norm_num)]
    exact hpar.trans hb.symm
  have o20 : σ (co 20) = ptr (outE + 5) := (ho' 20 (by norm_num)).trans p20
  have o21 : σ (co 21) = ptr (B + 55 + (n + 1) / 2) := (ho' 21 (by norm_num)).trans p21
  have o22 : σ (co 22) = ptr (B + (8 + 3 * n) / 2) := (ho' 22 (by norm_num)).trans p22
  have o23 : σ (co 23) = ptr (pointE + n) := (ho' 23 (by norm_num)).trans p23
  have o24 : σ (co 24) = ptr (B + 2) := (ho' 24 (by norm_num)).trans p18
  -- the walk
  have hwk := claim_walk (r := n - 16) (by omega) (b := b)
    (by rw [a0]; exact gen_pow_eq_ofK _) o19 hh
  have hsat := walk_sat (P := coreProgram) _
    (coreProgram_wf _ (List.mem_of_find?_eq_some (find% «lean_pcs_claim»))) hh
  rw [hwk] at hsat
  have hcalls : calls ((claimPath (n - 16) b).flatMap (flEvs σ)) =
      flatCalls (claimPath (n - 16) b) σ := (B1.flat_parts σ _ hflat).2.2.2.1
  -- the callees
  have kl : ∀ (j r : ℕ), r < 2 ^ 64 → σ (co j) = word r 0 →
      KidOk σ (claimH (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2])
        (none, fn_idx% «lean_pcs_lane», [.n 1, co j])
        ⟨fn_idx% «lean_pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r 0],
          claimLay b n claim B outE ++ Lin, Returns (lanePieces r)⟩ := fun j r hr hj ↦
    ⟨rfl, rfl, fun _ ↦ ⟨by
      show [σ (.n 1), σ (co j)] = [ptr sqE * gen ^ winTabAt, word r 0]
      rw [a1, hj], fun _ _ h ↦ h.1.trans (claimC_lane hr)⟩⟩
  have kp : KidOk σ (claimH (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2])
      (some (co 16), fn_idx% lean_pcs_claim_loop0, [co 17, co 10, .n 1, .n 2, co 18, co 1])
      ⟨fn_idx% lean_pcs_claim_loop0, true,
        [gen ^ 0, gen ^ ((n + 1) / 2), ptr sqE * gen ^ winTabAt, ptr pointE, ptr (B + 2),
          ptr (B + 55)], claimLay b n claim B outE ++ Lin, Returns []⟩ :=
    ⟨rfl, decide_eq_true o16, fun _ ↦ ⟨by
      show [σ (co 17), σ (co 10), σ (.n 1), σ (.n 2), σ (co 18), σ (co 1)] =
        [gen ^ 0, gen ^ ((n + 1) / 2), ptr sqE * gen ^ winTabAt, ptr pointE, ptr (B + 2),
          ptr (B + 55)]
      rw [o17, o10, a1, a2, o18, o1], fun _ _ h ↦
        h.1.trans (claimH_nil _ _ _ (f := fn_idx% lean_pcs_claim_loop0) (by decide) (by decide)
          _).symm⟩⟩
  have kv : KidOk σ (claimH (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2])
      (none, fn_idx% «lean_pcs_odd_value», [.n 1, co 20, co 21, co 22])
      ⟨fn_idx% «lean_pcs_odd_value», true,
        [ptr sqE * gen ^ winTabAt, ptr (outE + 5), ptr (B + 55 + (n + 1) / 2),
          ptr (B + (8 + 3 * n) / 2)], claimLay b n claim B outE ++ Lin,
        Returns []⟩ :=
    ⟨rfl, rfl, fun _ ↦ ⟨by
      show [σ (.n 1), σ (co 20), σ (co 21), σ (co 22)] =
        [ptr sqE * gen ^ winTabAt, ptr (outE + 5), ptr (B + 55 + (n + 1) / 2),
          ptr (B + (8 + 3 * n) / 2)]
      rw [a1, o20, o21, o22], fun _ _ h ↦
        h.1.trans (claimH_nil _ _ _ (f := fn_idx% «lean_pcs_odd_value») (by decide) (by decide)
          _).symm⟩⟩
  have kk : KidOk σ (claimH (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2])
      (none, fn_idx% «lean_pcs_shake», [co 0, co 12, co 13, co 9])
      ⟨fn_idx% «lean_pcs_shake», true,
        [ptr B, rowAt (n - 16) 3, rowAt (n - 16) 4, rowAt (n - 16) 7],
        claimLay b n claim B outE ++ Lin, Returns [k0, k1, k2]⟩ :=
    ⟨rfl, rfl, fun _ ↦ ⟨by
      show [σ (co 0), σ (co 12), σ (co 13), σ (co 9)] =
        [ptr B, rowAt (n - 16) 3, rowAt (n - 16) 4, rowAt (n - 16) 7]
      rw [o0, o12, o13, o9], fun _ _ h ↦ h.1.trans (claimH_hash _ _ _ _ _ _).symm⟩⟩
  have ks : KidOk σ (claimH (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2])
      (none, fn_idx% «lean_pcs_shake», [co 24, co 14, co 15, co 9])
      ⟨fn_idx% «lean_pcs_shake», true,
        [ptr (B + 2), rowAt (n - 16) 5, rowAt (n - 16) 6, rowAt (n - 16) 7],
        claimLay b n claim B outE ++ Lin, Returns [s0, s1, s2]⟩ :=
    ⟨rfl, rfl, fun _ ↦ ⟨by
      show [σ (co 24), σ (co 14), σ (co 15), σ (co 9)] =
        [ptr (B + 2), rowAt (n - 16) 5, rowAt (n - 16) 6, rowAt (n - 16) 7]
      rw [o24, o14, o15, o9], fun _ _ h ↦
        h.1.trans (claimH_seed (rowAt_sel_ne (by omega)) _ _ _ _ _).symm⟩⟩
  have hcm : CallsMatch σ (flatCalls (claimPath (n - 16) b) σ)
      (claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE outE
        (claimLay b n claim B outE ++ Lin) B) outs := by
    rw [flatCalls_noDisp hndisp]
    refine callsMatch_of (H := claimH (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2]) _ _ _ ho
      (fun c hc ht ↦ rets_of_ok hsat.1 c
        (by rw [hcalls, flatCalls_noDisp hndisp]; exact hc) ht) ?_
    rw [hca]
    cases b with
    | false =>
      exact .cons (kl 2 r0 h0 o2) (.cons (kl 3 r1 h1 o3) (.cons (kl 4 r2 h2 o4)
        (.cons (kl 5 r3 h3 o5) (.cons (kl 6 r4 h4 o6) (.cons kp (.cons kk (.cons ks .nil)))))))
    | true =>
      exact .cons (kl 2 r0 h0 o2) (.cons (kl 3 r1 h1 o3) (.cons (kl 4 r2 h2 o4)
        (.cons (kl 5 r3 h3 o5) (.cons (kl 6 r4 h4 o6) (.cons kp (.cons kv (.cons kk
          (.cons ks .nil))))))))
  refine ⟨claimC (rowAt (n - 16) 4) [k0, k1, k2] [s0, s1, s2], σ,
    by rw [claim_params]; exact hp, hwk, hh, by rw [hal]; rfl, ?_, hcm, ?_,
    kidsPopsOk_of_match hcm (fun k hk ↦ (claimKids_lin k hk).2) (by cases b <;> rfl), ?_⟩
  · rw [hal]
    exact (show ([σ (co 0), σ (co 1)] : List E) = [ptr B, ptr (B + 55)] from by rw [o0, o1])
  · -- the loads
    rw [B1.flatMap_loadsEv σ _ hnli, hlo]
    intro q hq
    have hlM := length_claimMsg n claim
    have hlE := length_claimElements_take claim hsz
    have hlC := length_claimCarries n claim
    have hlO : (claimRecOf claim).cells.length = 14 := ClaimRec.length_cells _
    simp only [claimLoadsL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hq |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact load_in0 o0 hmM (by omega)
    · exact load_in0 o0 hmM (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact ⟨_, by rw [o7]; exact (tab_region hsq (b := n) (by omega)).1,
        Or.inl (tab_region hsq (b := n) (by omega)).2⟩
    · exact load_in0 o0 hmM (by omega)
    · exact load_in0 o0 hmM (by omega)
    · exact load_in0 o1 hmC (by omega)
    · cases b with
      | true => simp at hq
      | false =>
        simp only [Bool.cond_false, List.mem_cons, List.not_mem_nil, or_false] at hq
        have hodd : n % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one n with h | h
          · exact absurd (hb.mpr h) (by decide)
          · exact h
        rcases hq with rfl | rfl | rfl | rfl
        · exact load_inB (j := (n + 1) / 2) o21 hmC (by omega)
        · exact load_inB (j := (8 + 3 * n) / 2) o22 hmM (by omega)
        · exact load_inLB (j := n) o23 hpoint (by omega)
        · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
    · exact load_inL a3 hout (by omega)
  · -- the entries
    rw [hpo]
    cases b <;> simp [claimPopsL, claimSpecs, claimPs, spliceS, Dest.words, o2, o3, o4, o5, o6]

/-! ## The placed lemma -/

/-- **`lean_pcs_claim`, placed**: for a claim of `2^n` words, `16 ≤ n ≤ 32`, on a layout that holds
the exponent table, at `point` the elements the pairs pop (the claim's point, then its value at an
odd size) and the claim's record at `out`, the call at `g^(n - 16)` is complete by a tree of the
shape `claimShp n` that pops the claim's hints and is exact at every node, within that shape's
words. -/
theorem lean_pcs_claim_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (claim : LeanPcs.Claim)
    (hsz : claim.point.length = n) (sqE pointE outE : ℕ) (Lin : Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hpoint : (pointE, (claimElements claim).take (2 * ((n + 1) / 2))) ∈ Lin)
    (hout : (outE, (claimRecOf claim).cells) ∈ Lin) :
    PlacedAt cert fn_idx% «lean_pcs_claim» Lin
      [gen ^ (n - leanPcsMinVars), ptr sqE * gen ^ winTabAt, ptr pointE, ptr outE]
      (Returns []) (claimShp n)
      (LeanVM.Guest.Prover.leanPcsClaimHints n claim.encode) := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, b = true ↔ n % 2 = 0 := ⟨decide (n % 2 = 0), by simp⟩
  obtain ⟨r0, r1, r2, r3, r4, hrs⟩ : ∃ r0 r1 r2 r3 r4,
      rootNats claim.commitment.root = [r0, r1, r2, r3, r4] := by
    have hl := length_rootNats claim.commitment.root
    match rootNats claim.commitment.root, hl with
    | [a0, a1, a2, a3, a4], _ => exact ⟨a0, a1, a2, a3, a4, rfl⟩
  obtain ⟨s0, s1, s2, k0, k1, k2, hwords⟩ : ∃ s0 s1 s2 k0 k1 k2,
      claimHashWords claim.encode = [s0, s1, s2, k0, k1, k2] :=
    ⟨_, _, _, _, _, _, rfl⟩
  -- the shape's words: the frame, the two buffers and the callees'
  have hW := openingProofShp_words h16 h32
  rw [openingProofShp] at hW
  obtain ⟨N0, hN0, -⟩ := Shp.eval_node_some hW
  obtain ⟨vc, -, hvc, -, -⟩ := Shp.evalL_cons_some hN0
  rw [claimShp_eq n b hb] at hvc ⊢
  obtain ⟨N, hN, rfl⟩ := Shp.eval_node_some hvc
  simp only [claimKidShps, List.cons_append, List.nil_append] at hN
  obtain ⟨vl0, t0, hvl0, ht0, rfl⟩ := Shp.evalL_cons_some hN
  obtain ⟨vl1, t1, hvl1, ht1, rfl⟩ := Shp.evalL_cons_some ht0
  obtain ⟨vl2, t2, hvl2, ht2, rfl⟩ := Shp.evalL_cons_some ht1
  obtain ⟨vl3, t3, hvl3, ht3, rfl⟩ := Shp.evalL_cons_some ht2
  obtain ⟨vl4, t4, hvl4, ht4, rfl⟩ := Shp.evalL_cons_some ht3
  obtain ⟨v0, t5, hv0, ht5, rfl⟩ := Shp.evalL_cons_some ht4
  obtain ⟨vo, t6, hvo, ht6, rfl⟩ := evalL_bif_some ht5
  obtain ⟨vk, t7, hvk, ht7, rfl⟩ := Shp.evalL_cons_some ht6
  obtain ⟨vs, t8, hvs, ht8, rfl⟩ := Shp.evalL_cons_some ht7
  obtain rfl : t8 = 0 := by
    rw [Shp.evalL] at ht8
    exact (Option.some.inj ht8).symm
  refine ⟨_, hvc, ?_⟩
  have hr : n - 16 ∈ List.range 17 := List.mem_range.mpr (by omega)
  have hbm : b ∈ [true, false] := by cases b <;> simp
  have hfl := List.all_eq_true.mp (List.all_eq_true.mp claim_flat _ hr) b hbm
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hfl
  obtain ⟨⟨⟨⟨hflat, hnd⟩, -⟩, -⟩, haddr⟩ := hfl
  refine CompleteAtDTBR.mono (node_complete (fs := LeanVM.Guest.Deployed.fs)
    (cert := cert) (find% «lean_pcs_claim») (by decide +kernel) claim_pin 16 Lin
    [gen ^ (n - 16), ptr sqE * gen ^ winTabAt, ptr pointE, ptr outE] []
    (pre := claimPath (n - 16) b) (vs := claimRet) hflat hnd haddr claimSizes
    (fun _ ↦ claimOwnBufs n claim) (fun _ ↦ claimOwn_le h32 claim hsz)
    (fun fp ↦ claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE outE
      (claimLay b n claim (fp + LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_claim») outE ++ Lin)
      (fp + LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_claim»))
    (claimSpecs b n ((claimElements claim).take (2 * ((n + 1) / 2))) claim.value)
    (claimBs b (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_lane»)
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_odd_value» + LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element»)
      v0 vk vs)
    (claimKB b (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_lane»)
      (LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_odd_value» + LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element»)
      v0 vk vs)
    (claimPs b r0 r1 r2 r3 r4 ((claimElements claim).take (2 * ((n + 1) / 2)))
      claim.value)
    (fun fp ↦ claim_kids h16 h32 b hb claim hsz hrs hwords sqE pointE outE Lin hsq
      hpoint hv0 hvk hvs _)
    (fun fp ↦ by cases b <;> exact le_of_eq rfl)
    (fun fp ↦ by cases b <;> exact Nat.le_refl _)
    (fun fp k hk _ i hi ↦ by
      rw [(claimKids_lin k hk).1] at hi
      exact region_subs (claimLay_sub b hb.mp claim hsz hrs _ hout) hi)
    (fun fp rd hB hLin k hk ↦ by
      rw [(claimKids_lin k hk).1]
      exact memL_subs (claimLay_sub b hb.mp claim hsz hrs _ hout) hB hLin)
    (fun fp outs ho rd hlow hB hLin ↦ claim_val h16 h32 b hb claim hsz hrs hwords sqE
      pointE outE Lin hsq hpoint hout _ outs ho rd hlow hB hLin)) ?_ (fun rd t hT ↦ ?_)
  · -- the words: the callees' are within their shapes'
    have l0 := lane_words_le hvl0
    have l1 := lane_words_le hvl1
    have l2 := lane_words_le hvl2
    have l3 := lane_words_le hvl3
    have l4 := lane_words_le hvl4
    have lo : b = true → LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_odd_value» +
        LeanVM.Guest.Deployed.fs fn_idx% «lean_pcs_element» ≤ vo := fun h ↦ odd_words_le (hvo h)
    cases b with
    | false =>
      simp only [claimSizes, claimKB, List.sum_cons, List.sum_nil, Bool.cond_true,
        Bool.cond_false]
      omega
    | true =>
      have := lo rfl
      simp only [claimSizes, claimKB, List.sum_cons, List.sum_nil, Bool.cond_true]
      omega
  · -- the shape and the entries
    have hS := hT.1.1
    rw [claimSpecs_holds] at hS
    refine ⟨⟨?_, ?_⟩, hT.2⟩
    · rw [Shp.Holds]
      exact hS
    · rw [hT.1.2, claimPs_eq b hb claim hsz hrs]
      exact SameStreams.refl _

/-- **`lean_pcs_claim` is complete, placed, on every claim of a size of leanPCS.** -/
theorem leanPcsClaimPlaced : LeanPcsClaimPlaced cert :=
  fun _ h16 h32 claim hsz sqE pointE outE Lin hsq hpoint hout ↦
    lean_pcs_claim_placed h16 h32 claim hsz sqE pointE outE Lin hsq hpoint hout

end
end LeanVM.Guest.B1.LeanPcs

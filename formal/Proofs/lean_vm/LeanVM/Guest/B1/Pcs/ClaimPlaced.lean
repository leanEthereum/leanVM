/-
  LeanVM.Guest.B1.Pcs.ClaimPlaced

  `pcs_claim`, placed: a node of the root's lanes, the pairs' loop, `pcs_odd_value` at an odd size,
  the two hashes and the points' loop, popping the claim's hints.
-/

module

public import LeanVM.Guest.B1.Pcs.ClaimParts
public import LeanVM.Guest.B1.Pcs.ClaimPath
public import LeanVM.Guest.B1.Pcs.ClaimLoops
public import LeanVM.Guest.B1.Pcs.PairPlaced
public import LeanVM.Guest.B1.Pcs.OpeningPlaced
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Memory.GuestWf

/-!
# `pcs_claim`, placed

`pcs_claim(nsel, tabs, point, oodp, out)` pops the root's five lanes, takes each to its pieces
(`pcs_lane`), lays out the claim's bytes in the cells of its buffer `msg` from the elements its
pairs' loop pops (`pcs_claim_loop0`, then `pcs_odd_value` at an odd size, which pops the value
into the record's cell), hashes them
(`pcs_keccak`, `pcs_shake`), writes the claim's record to `out`, and copies the point and computes
the out-of-domain point (`pcs_claim_loop1`). On a claim of `2^n` words its honest memory is the
caller's words and its three buffers (`claimOwnBufs`), and the call is complete placed by
`node_complete`: its honest valuation is that of `pcs_claim_sem` on the loads of
`claimLoads_of_mem`, its walk that of `claim_walk`.

* `claimKidShps`, `claimSpecs`, `claimKids`: the callees' shapes, their entries and predicates,
  and the callees, in call order, at the parity `b`;
* `claim_kids`: the callees are complete placed, within their shapes' words;
* `claim_val`: the honest valuation and what `node_complete` asks of it;
* **`pcs_claim_placed`**, `pcsClaimPlaced`: the placed lemma, as `pcs_claim_opening` takes it.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Memory
open LeanVM.Core.Memory LeanVM.Guest.B1 LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier (gen kToNat)
open LeanVM.Guest.B1.Main (Layout MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanPcs

@[expose] public section

variable {cert : FnId → V → ℕ}

/-! ## Shapes, entries and callees -/

/-- **The shapes of `pcs_claim`'s callees**, in call order, `pcs_odd_value` among them at an odd
size (`b`). -/
def claimKidShps (n : ℕ) (b : Bool) : List Shp :=
  [.leaf fn_idx% «pcs_lane» [], .leaf fn_idx% «pcs_lane» [], .leaf fn_idx% «pcs_lane» [],
    .leaf fn_idx% «pcs_lane» [], .leaf fn_idx% «pcs_lane» [],
    .loop fn_idx% pcs_claim_loop0 0 (n / 2 + 1)] ++
  ((bif b then [.leaf fn_idx% «pcs_odd_value» []] else []) ++
  [.leaf fn_idx% «pcs_keccak» [(1, (122 + 24 * n) / 136 / 2)],
    .leaf fn_idx% «pcs_shake» [(1, (90 + 24 * n) / 136 / 2)],
    .loop fn_idx% pcs_claim_loop1 0 n])

/-- `claimShp n` with its callees at `n`'s parity. -/
theorem claimShp_eq (n : ℕ) (b : Bool) (hb : b = true ↔ n % 2 = 1) :
    claimShp n = .node fn_idx% «pcs_claim»
      (guest_const% PCS_ELEMS_CAP + guest_const% PCS_MSG_CELLS + guest_const% PCS_PAIRS_CAP + 1)
      (claimKidShps n b) := by
  cases b with
  | false =>
    have h : ¬ n % 2 = 1 := fun h ↦ absurd (hb.mpr h) (by decide)
    rw [claimShp, ite_neg' h]
    rfl
  | true =>
    rw [claimShp, ite_pos' (hb.mp rfl)]
    rfl

/-- **The callees' entries and predicates**, in call order: the pairs' loop pops the elements
`xs`, `pcs_odd_value` the value `xv`, the others nothing. -/
noncomputable def claimSpecs (b : Bool) (n : ℕ) (xs : List E) (xv : E) :
    List (List Pop × (Tree → Prop)) :=
  [([], (Shp.leaf fn_idx% «pcs_lane» []).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «pcs_lane» []).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «pcs_lane» []).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «pcs_lane» []).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «pcs_lane» []).Holds coreProgram),
    (xs.map fun x ↦ ("pcs_elem", [x]),
      (Shp.loop fn_idx% pcs_claim_loop0 0 (n / 2 + 1)).Holds coreProgram)] ++
  ((bif b then [([("pcs_elem", [xv])], (Shp.leaf fn_idx% «pcs_odd_value» []).Holds coreProgram)]
    else []) ++
  [([], (Shp.leaf fn_idx% «pcs_keccak» [(1, (122 + 24 * n) / 136 / 2)]).Holds coreProgram),
    ([], (Shp.leaf fn_idx% «pcs_shake» [(1, (90 + 24 * n) / 136 / 2)]).Holds coreProgram),
    ([], (Shp.loop fn_idx% pcs_claim_loop1 0 n).Holds coreProgram)])

theorem claimSpecs_holds (b : Bool) (n : ℕ) (xs : List E) (xv : E) :
    (claimSpecs b n xs xv).map (·.2) = Shp.HoldsL coreProgram (claimKidShps n b) := by
  cases b <;>
    simp only [claimSpecs, claimKidShps, Shp.HoldsL, Bool.cond_true, Bool.cond_false,
      List.cons_append, List.nil_append, List.map_cons, List.map_nil]

/-- **The entries `pcs_claim` pops**: the root's lanes, the pairs' elements `xs`, and the value
`xv` at an odd size. -/
def claimPs (b : Bool) (r0 r1 r2 r3 r4 : ℕ) (xs : List E) (xv : E) : List Pop :=
  ("pcs_root", [word r0 0, word r1 0, word r2 0, word r3 0, word r4 0]) ::
    (xs.map (fun x ↦ ("pcs_elem", [x])) ++ bif b then [("pcs_elem", [xv])] else [])

/-- They are the claim's hints. -/
theorem claimPs_eq {n : ℕ} (b : Bool) (hb : b = true ↔ n % 2 = 1) (commitment : Commitment)
    (claim : PcsClaim n) {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats commitment.root = [r0, r1, r2, r3, r4]) :
    claimPs b r0 r1 r2 r3 r4 ((claimElements commitment claim).take (2 * (n / 2 + 1)))
        claim.value =
      LeanVM.Guest.Prover.pcsClaimHints n (claimBytes commitment claim) := by
  rw [claimHints_eq, hrs, claimPs]
  refine congrArg₂ List.cons rfl ?_
  have hxs := length_claimElements commitment claim
  cases b with
  | false =>
    have h : ¬ n % 2 = 1 := fun h ↦ absurd (hb.mpr h) (by decide)
    rw [List.take_of_length_le (by omega)]
    exact List.append_nil _
  | true =>
    have h := hb.mp rfl
    rw [show 2 * (n / 2 + 1) = n + 1 by omega]
    conv_rhs =>
      rw [← List.take_append_drop (n + 1) (claimElements commitment claim), claimElements_drop]
    simp only [Bool.cond_true, List.map_append, List.map_cons, List.map_nil]

/-- **`pcs_claim`'s callees**, in call order, at the parity `b`, the function's buffers at `B`,
each reading `L`: the five lanes, the pairs' loop, `pcs_odd_value` writing the value to the
record's cell, the two hashes, the points' loop. -/
noncomputable def claimKids (b : Bool) (n : ℕ) (r0 r1 r2 r3 r4 : ℕ) (k0 k1 k2 s0 s1 s2 : E)
    (sqE pointE oodpE outE : ℕ) (L : Layout) (B : ℕ) : List Kid :=
  [⟨fn_idx% «pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r0 0], L, Returns (lanePieces r0)⟩,
    ⟨fn_idx% «pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r1 0], L, Returns (lanePieces r1)⟩,
    ⟨fn_idx% «pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r2 0], L, Returns (lanePieces r2)⟩,
    ⟨fn_idx% «pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r3 0], L, Returns (lanePieces r3)⟩,
    ⟨fn_idx% «pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r4 0], L, Returns (lanePieces r4)⟩,
    ⟨fn_idx% pcs_claim_loop0, true,
      [gen ^ 0, gen ^ (n / 2 + 1), ptr sqE * gen ^ winTabAt, ptr B, ptr (B + 34 + 2),
        ptr (B + 34 + 56)], L, Returns []⟩] ++
  ((bif b then [⟨fn_idx% «pcs_odd_value», true,
      [ptr sqE * gen ^ winTabAt, ptr (outE + 6), ptr (B + 34 + 56 + (n / 2 + 1)),
        ptr (B + 34 + (11 + 3 * n) / 2)], L, Returns []⟩] else []) ++
  [⟨fn_idx% «pcs_keccak», true,
      [ptr (B + 34), rowAt (n - 16) 3, rowAt (n - 16) 4, rowAt (n - 16) 7, rowAt (n - 16) 8], L,
      Returns [k0, k1, k2]⟩,
    ⟨fn_idx% «pcs_shake», true,
      [ptr (B + 34 + 2), rowAt (n - 16) 5, rowAt (n - 16) 6, rowAt (n - 16) 9], L,
      Returns [s0, s1, s2]⟩,
    ⟨fn_idx% pcs_claim_loop1, true,
      [gen ^ 0, gen ^ n, ptr pointE, ptr B, ptr oodpE, ptr sqE * gen ^ winTabAt,
        cellAt (oodDigits n [r0, r1, r2, r3, r4]) 0, cellAt (oodDigits n [r0, r1, r2, r3, r4]) 1,
        cellAt (oodDigits n [r0, r1, r2, r3, r4]) 2, cellAt (oodDigits n [r0, r1, r2, r3, r4]) 3],
      L, Returns []⟩])

/-- Every callee reads `L` and is entered. -/
theorem claimKids_lin {b : Bool} {n r0 r1 r2 r3 r4 : ℕ} {k0 k1 k2 s0 s1 s2 : E}
    {sqE pointE oodpE outE : ℕ} {L : Layout} {B : ℕ} :
    ∀ k ∈ claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE oodpE outE L B,
      k.Lin = L ∧ k.taken = true := by
  cases b <;> simp [claimKids]

/-- The callees' bounds: the lanes' frames, the pairs' loop's words, `pcs_odd_value`'s, the
hashes' and the points' loop's. -/
def claimBs (b : Bool) (fl fo v0 vk vs v1 : ℕ) : List ℕ :=
  [fl, fl, fl, fl, fl, v0] ++ ((bif b then [fo] else []) ++ [vk, vs, v1])

/-- Their sum. -/
def claimKB (b : Bool) (fl fo v0 vk vs v1 : ℕ) : ℕ :=
  fl + (fl + (fl + (fl + (fl + (v0 +
    bif b then fo + (vk + (vs + (v1 + 0))) else vk + (vs + (v1 + 0)))))))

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
theorem claimOwn_le {n : ℕ} (h32 : n ≤ 32) (commitment : Commitment) (claim : PcsClaim n) :
    List.Forall₂ (fun (c : List E) s ↦ c.length ≤ s) (claimOwnBufs commitment claim)
      claimSizes := by
  have h1 := length_claimElements_take commitment claim
  have h2 := length_claimMsg commitment claim
  have h3 := length_claimCarries commitment claim
  exact .cons (by omega) (.cons (by omega) (.cons (by omega) .nil))

/-- The three buffers, as entries. -/
theorem claimBufs_mem {n : ℕ} (commitment : Commitment) (claim : PcsClaim n) (B : ℕ) :
    (B, (claimElements commitment claim).take (2 * (n / 2 + 1))) ∈
        bufL B claimSizes (claimOwnBufs commitment claim) ∧
      (B + 34, claimTagCells ++ claimCells n commitment claim) ∈
        bufL B claimSizes (claimOwnBufs commitment claim) ∧
      (B + 34 + 56, claimCarries n commitment claim) ∈
        bufL B claimSizes (claimOwnBufs commitment claim) :=
  ⟨mem_bufL_head _ _ _ _ _, mem_bufL_tail (mem_bufL_head _ _ _ _ _),
    mem_bufL_tail (mem_bufL_tail (mem_bufL_head _ _ _ _ _))⟩

/-! ## The callees, placed -/

/-- **`pcs_claim`'s callees are complete placed**, each on the slices of the buffers and the
caller's words, by a tree of its shape popping its entries, exact at every node, within its
shape's words. -/
theorem claim_kids {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (b : Bool) (hb : b = true ↔ n % 2 = 1)
    (commitment : Commitment) (claim : PcsClaim n) {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats commitment.root = [r0, r1, r2, r3, r4]) {s0 s1 s2 k0 k1 k2 : E}
    (hw : claimHashWords (claimBytes commitment claim) = [s0, s1, s2, k0, k1, k2])
    (sqE pointE oodpE outE : ℕ) (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hpoint : (pointE, claim.point.toList) ∈ Lin)
    (hoodp : (oodpE, oodPointWith (M := Id) keccakF1600 n commitment.root) ∈ Lin)
    {v0 vk vs v1 : ℕ}
    (hv0 : (Shp.loop fn_idx% pcs_claim_loop0 0 (n / 2 + 1)).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some v0)
    (hvk : (Shp.leaf fn_idx% «pcs_keccak» [(1, (122 + 24 * n) / 136 / 2)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some vk)
    (hvs : (Shp.leaf fn_idx% «pcs_shake» [(1, (90 + 24 * n) / 136 / 2)]).eval true wcertOf
      LeanVM.Guest.Deployed.fs = some vs)
    (hv1 : (Shp.loop fn_idx% pcs_claim_loop1 0 n).eval true wcertOf LeanVM.Guest.Deployed.fs = some v1)
    (B : ℕ) :
    KidsDTBR LeanVM.Guest.Deployed.fs cert 16
      (claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE oodpE outE
        (claimLay b commitment claim B outE ++ Lin) B)
      (fun rd ↦ (claimSpecs b n ((claimElements commitment claim).take (2 * (n / 2 + 1)))
        claim.value).map fun s t ↦
          (s.2 t ∧ t.pops coreProgram rd = s.1) ∧ t.Every (ExactAt coreProgram rd))
      (claimBs b (LeanVM.Guest.Deployed.fs fn_idx% «pcs_lane»)
        (LeanVM.Guest.Deployed.fs fn_idx% «pcs_odd_value» + LeanVM.Guest.Deployed.fs fn_idx% «pcs_element»)
        v0 vk vs v1) := by
  have hlt := rootNats_lt commitment.root
  rw [hrs] at hlt
  have hxs := length_claimElements commitment claim
  have hsq' : (sqE, expTabAllWords) ∈ claimLay b commitment claim B outE ++ Lin :=
    List.mem_append_right _ hsq
  -- the lanes
  have lane : ∀ r, r < 2 ^ 64 → CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16
      fn_idx% «pcs_lane» (claimLay b commitment claim B outE ++ Lin)
      [ptr sqE * gen ^ winTabAt, word r 0] (Returns (lanePieces r))
      (fun rd t ↦ ((Shp.leaf fn_idx% «pcs_lane» []).Holds coreProgram t ∧
        t.pops coreProgram rd = []) ∧ t.Every (ExactAt coreProgram rd))
      (LeanVM.Guest.Deployed.fs fn_idx% «pcs_lane») := fun r hr ↦
    CompleteAtDTBR.leafEq (CompleteAtDTBR.ofPopsExactNil (pcs_lane_complete hr sqE _ hsq')) []
      (fun q hq ↦ absurd hq List.not_mem_nil)
  -- the pairs' loop
  have m1 : (B, (claimElements commitment claim).take (2 * (n / 2 + 1))) ∈
      claimLay b commitment claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have m2 : (B + 34 + 2 + 2, ((claimCells n commitment claim).drop 2).take (3 * (n / 2 + 1))) ∈
      claimLay b commitment claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have m3 : (B + 34 + 56, claimCarries n commitment claim) ∈
      claimLay b commitment claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have c0 := CompleteAtDTBR.ofPlacedT (PlacedAt.at (claimLoop0_placed (cert := cert) (n / 2 + 1) _ _ _ sqE B
    (B + 34 + 2) (B + 34 + 56) _ (by omega) (by omega) (by rw [List.length_take]; omega)
    (by rw [List.length_take, List.length_drop, length_claimCells]; omega)
    (length_claimCarries commitment claim) (claim_pairs commitment claim hrs) hsq' m1 m2 m3) hv0)
    (fun a h ↦ sameStreams_single (s := "pcs_elem") (fun q hq ↦ by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hq
      rfl) h)
  -- `pcs_odd_value`
  have co : b = true → CompleteAtDTBR LeanVM.Guest.Deployed.fs cert 16
      fn_idx% «pcs_odd_value» (claimLay b commitment claim B outE ++ Lin)
      [ptr sqE * gen ^ winTabAt, ptr (outE + 6), ptr (B + 34 + 56 + (n / 2 + 1)),
        ptr (B + 34 + (11 + 3 * n) / 2)] (Returns [])
      (fun rd t ↦ ((Shp.leaf fn_idx% «pcs_odd_value» []).Holds coreProgram t ∧
        t.pops coreProgram rd = [("pcs_elem", [claim.value])]) ∧
        t.Every (ExactAt coreProgram rd))
      (LeanVM.Guest.Deployed.fs fn_idx% «pcs_odd_value» +
        LeanVM.Guest.Deployed.fs fn_idx% «pcs_element») := by
    rintro rfl
    exact CompleteAtDTBR.leafEq (CompleteAtDTBR.ofPopsExact (pcs_odd_value_complete claim.value
      (carryCell (claimDigitsOf n commitment claim) (n / 2 + 1)) sqE _ _ _ _ hsq'
      (List.mem_append_left _ (by simp [claimLay])) (List.mem_append_left _ (by simp [claimLay]))
      (List.mem_append_left _ (by simp [claimLay])))
      (fun a h ↦ sameStreams_single (s := "pcs_elem") (by simp) h)) []
      (fun q hq ↦ absurd hq List.not_mem_nil)
  -- the hashes
  have m4 : (B + 34, claimTagCells ++ claimCells n commitment claim) ∈
      claimLay b commitment claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have m5 : (B + 34 + 2, claimCells n commitment claim) ∈
      claimLay b commitment claim B outE ++ Lin := List.mem_append_left _ (by simp [claimLay])
  have ck := CompleteAtDTBR.ofPlacedT (PlacedAt.at
    (claim_keccak_placed (cert := cert) h16 h32 commitment claim hw (B + 34) _ m4) hvk)
    (fun a h ↦ sameStreams_nil h)
  have cs := CompleteAtDTBR.ofPlacedT (PlacedAt.at
    (claim_shake_placed (cert := cert) h16 h32 commitment claim hw (B + 34 + 2) _ m5) hvs)
    (fun a h ↦ sameStreams_nil h)
  -- the points' loop
  have m6 : (B + 1, claim.point.toList) ∈ claimLay b commitment claim B outE ++ Lin :=
    List.mem_append_left _ (by simp [claimLay])
  obtain ⟨hbytes, htops⟩ := claim_ood_input (n := n) (by omega) commitment.root hrs
  have c1 := CompleteAtDTBR.ofPlacedT (PlacedAt.at (claimLoop1_placed (cert := cert) n commitment.root
    claim.point.toList _ _ _ _ sqE pointE B oodpE _ (by omega) h32 (by simp) hbytes htops hsq' m6
    (List.mem_append_right _ hpoint) (List.mem_append_right _ hoodp)) hv1)
    (fun a h ↦ sameStreams_nil h)
  cases b with
  | false =>
    exact ⟨fun _ ↦ lane r0 (hlt r0 (by simp)), fun _ ↦ lane r1 (hlt r1 (by simp)),
      fun _ ↦ lane r2 (hlt r2 (by simp)), fun _ ↦ lane r3 (hlt r3 (by simp)),
      fun _ ↦ lane r4 (hlt r4 (by simp)), fun _ ↦ c0, fun _ ↦ ck, fun _ ↦ cs, fun _ ↦ c1,
      trivial⟩
  | true =>
    exact ⟨fun _ ↦ lane r0 (hlt r0 (by simp)), fun _ ↦ lane r1 (hlt r1 (by simp)),
      fun _ ↦ lane r2 (hlt r2 (by simp)), fun _ ↦ lane r3 (hlt r3 (by simp)),
      fun _ ↦ lane r4 (hlt r4 (by simp)), fun _ ↦ c0, fun _ ↦ co rfl, fun _ ↦ ck, fun _ ↦ cs,
      fun _ ↦ c1, trivial⟩

/-! ## The honest valuation -/

/-- An observed value's word, by its place. -/
theorem co_val {σ : Val} {R : List E} (h : (fnObs fn% «pcs_claim»).map σ = R) {k : ℕ}
    (hk : k < 35) : σ (co k) = R.getD k 0 :=
  obs_getD h (by rw [claim_obs_len]; exact hk)

/-- A frame of the skeleton matches a callee: its callee, whether it is entered, its arguments,
and what it returns. -/
def KidOk (σ : Val) (H : FnId → List E → List E) (s : Option V × FnId × List V) (k : Kid) :
    Prop :=
  s.2.1 = k.f ∧ takenOf σ s.1 = k.taken ∧ (k.taken = true → s.2.2.map σ = k.args ∧
    ∀ rs L, k.Out rs L → rs = H k.f k.args)

theorem claimH_keccak (kw sw : List E) (as : List E) :
    claimH kw sw fn_idx% «pcs_keccak» as = kw := by
  rw [claimH, ite_neg' (by decide), ite_pos' rfl]

theorem claimH_shake (kw sw : List E) (as : List E) :
    claimH kw sw fn_idx% «pcs_shake» as = sw := by
  rw [claimH, ite_neg' (by decide), ite_neg' (by decide), ite_pos' rfl]

theorem claimH_nil (kw sw : List E) {f : FnId} (h1 : f ≠ fn_idx% «pcs_lane»)
    (h2 : f ≠ fn_idx% «pcs_keccak») (h3 : f ≠ fn_idx% «pcs_shake») (as : List E) :
    claimH kw sw f as = [] := by
  rw [claimH, ite_neg' h1, ite_neg' h2, ite_neg' h3]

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

attribute [local irreducible] co claimPath

/-- **`pcs_claim`'s honest valuation**: on a memory defined below `2^16` that holds the caller's
words and the function's buffers, at the callees' results, the valuation of `pcs_claim_sem` holds
of the body, walks the flat list of the size's arm and parity, allocates the three buffers,
matches the callees, loads the caller's words and the buffers, and pops the root's lanes before
its callees' entries. -/
theorem claim_val {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (b : Bool) (hb : b = true ↔ n % 2 = 1)
    (commitment : Commitment) (claim : PcsClaim n) {r0 r1 r2 r3 r4 : ℕ}
    (hrs : rootNats commitment.root = [r0, r1, r2, r3, r4]) {s0 s1 s2 k0 k1 k2 : E}
    (hw : claimHashWords (claimBytes commitment claim) = [s0, s1, s2, k0, k1, k2])
    (sqE pointE oodpE outE : ℕ) (Lin : Layout) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hout : (outE, (claimRecOf n commitment claim).cells) ∈ Lin) (B : ℕ)
    (outs : List (List E × Layout))
    (ho : OutsOk (claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE oodpE outE
      (claimLay b commitment claim B outE ++ Lin) B) outs)
    (rd : Reader) (hlow : LowDef 16 rd)
    (hB : MemL rd (bufL B claimSizes (claimOwnBufs commitment claim))) (hLin : MemL rd Lin) :
    ∃ (C : CallRel) (σ : Val),
      (Fn.params fn% «pcs_claim»).map σ =
        [gen ^ (n - 16), ptr sqE * gen ^ winTabAt, ptr pointE, ptr oodpE, ptr outE] ∧
      walk σ (Fn.body fn% «pcs_claim») =
        .ret ((claimPath (n - 16) b).flatMap (flEvs σ)) claimRet ∧
      Stmt.HoldsList C rd σ (Fn.body fn% «pcs_claim») False (fun r ↦ r = []) ∧
      ((claimPath (n - 16) b).filterMap Main.Stmt.allocSz).map
        (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) = claimSizes ∧
      (((claimPath (n - 16) b).filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
        (bases B claimSizes).map (fun b ↦ ofK (addressOfIndex b)) ∧
      CallsMatch σ (flatCalls (claimPath (n - 16) b) σ)
        (claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE oodpE outE
          (claimLay b commitment claim B outE ++ Lin) B) outs ∧
      (∀ q ∈ (claimPath (n - 16) b).flatMap (loadsEv σ), ∃ i,
        (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL B claimSizes (claimOwnBufs commitment claim)) i)) ∧
      KidsPopsOk (flatCalls (claimPath (n - 16) b) σ)
        ((claimSpecs b n ((claimElements commitment claim).take (2 * (n / 2 + 1)))
          claim.value).map (·.1)) ∧
      spliceS rd σ ((claimPath (n - 16) b).filterMap Digest.popSD)
        ((claimSpecs b n ((claimElements commitment claim).take (2 * (n / 2 + 1)))
          claim.value).map (·.1)) =
        claimPs b r0 r1 r2 r3 r4 ((claimElements commitment claim).take (2 * (n / 2 + 1)))
          claim.value := by
  have hlt := rootNats_lt commitment.root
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
      [(co 0, .inl (guest_const% PCS_ELEMS_CAP)), (co 1, .inl (guest_const% PCS_MSG_CELLS)),
        (co 2, .inl (guest_const% PCS_PAIRS_CAP + 1))] :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claim_allocs _ hr) b hbm)
  have hlo : (claimPath (n - 16) b).filterMap B1.Stmt.loadS = claimLoadsL b :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claim_loads _ hr) b hbm)
  have hca : ((claimPath (n - 16) b).filterMap Main.Stmt.callS).map
      (fun c ↦ (c.1, c.2.1, c.2.2.1)) = claimCallsL b :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claim_calls _ hr) b hbm)
  have hpo : (claimPath (n - 16) b).filterMap Digest.popSD = claimPopsL b :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp claim_pops _ hr) b hbm)
  -- the memory
  obtain ⟨hmE, hmM, hmC⟩ := claimBufs_mem commitment claim B
  have hE : ReadsAt rd (ptr B) ((claimElements commitment claim).take (2 * (n / 2 + 1))) :=
    hB _ hmE
  have hM : ReadsAt rd (ptr (B + 34)) (claimTagCells ++ claimCells n commitment claim) :=
    hB _ hmM
  have hC : ReadsAt rd (ptr (B + 34 + 56)) (claimCarries n commitment claim) := hB _ hmC
  have hO : ReadsAt rd (ptr outE) (claimRecOf n commitment claim).cells := hLin _ hout
  have htag : ReadsAt rd (ptr (B + 34)) claimTagCells := (readsAt_append.mp hM).1
  have hcells : ReadsAt rd (ptr (B + 34) * gen ^ 2) (claimCells n commitment claim) :=
    (readsAt_append.mp hM).2
  have hloads := claimLoads_of_mem hlow (winTabs_of_memL hsq hLin) h16 h32 commitment claim hrs
    hO htag hcells hE hC hw
  -- the valuation
  obtain ⟨σ, hp, hobs, hh⟩ := sem_obs
    (args := [gen ^ (n - 16), ptr sqE * gen ^ winTabAt, ptr pointE, ptr oodpE, ptr outE]) rfl
    (pcs_claim_sem h16 h32 hloads)
  rw [claim_params] at hp
  have a0 : σ (.n 0) = gen ^ (n - 16) := (List.cons.inj hp).1
  have a1 : σ (.n 1) = ptr sqE * gen ^ winTabAt := (List.cons.inj (List.cons.inj hp).2).1
  have a2 : σ (.n 2) = ptr pointE := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
  have a3 : σ (.n 3) = ptr oodpE :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).2).1
  have a4 : σ (.n 4) = ptr outE :=
    (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).2).2).1
  have ho' := fun k (hk : k < 35) ↦ co_val hobs hk
  obtain ⟨p20, p13, p21, p23, p24, p25, p26, p30⟩ :=
    claim_ptrs h16 h32 B (B + 34) (B + 34 + 56) outE
  obtain ⟨hne19, hne28, hpar⟩ := claim_conds h16 h32
  obtain ⟨q31, q32, q33, q34⟩ := claim_ood_words h0 h1 h2 h3 h4 (n := n) (by omega)
    (ptr sqE * gen ^ winTabAt) (ptr outE) (ptr B) (ptr (B + 34)) (ptr (B + 34 + 56))
  have o0 : σ (co 0) = ptr B := ho' 0 (by norm_num)
  have o1 : σ (co 1) = ptr (B + 34) := ho' 1 (by norm_num)
  have o2 : σ (co 2) = ptr (B + 34 + 56) := ho' 2 (by norm_num)
  have o3 : σ (co 3) = word r0 0 := ho' 3 (by norm_num)
  have o4 : σ (co 4) = word r1 0 := ho' 4 (by norm_num)
  have o5 : σ (co 5) = word r2 0 := ho' 5 (by norm_num)
  have o6 : σ (co 6) = word r3 0 := ho' 6 (by norm_num)
  have o7 : σ (co 7) = word r4 0 := ho' 7 (by norm_num)
  have o8 : σ (co 8) = ptr sqE * gen ^ winTabAt * gen ^ n :=
    (ho' 8 (by norm_num)).trans (congrArg (ptr sqE * gen ^ winTabAt * ·) p30)
  have o10 : σ (co 10) = rowAt (n - 16) 7 := ho' 10 (by norm_num)
  have o11 : σ (co 11) = rowAt (n - 16) 8 := ho' 11 (by norm_num)
  have o12 : σ (co 12) = rowAt (n - 16) 9 := ho' 12 (by norm_num)
  have o13 : σ (co 13) = gen ^ (n / 2 + 1) := (ho' 13 (by norm_num)).trans p13
  have o15 : σ (co 15) = rowAt (n - 16) 3 := ho' 15 (by norm_num)
  have o16 : σ (co 16) = rowAt (n - 16) 4 := ho' 16 (by norm_num)
  have o17 : σ (co 17) = rowAt (n - 16) 5 := ho' 17 (by norm_num)
  have o18 : σ (co 18) = rowAt (n - 16) 6 := ho' 18 (by norm_num)
  have o19 : σ (co 19) ≠ 0 := fun h ↦ hne19 ((ho' 19 (by norm_num)).symm.trans h)
  have o20 : σ (co 20) = gen ^ 0 := (ho' 20 (by norm_num)).trans p20
  have o21 : σ (co 21) = ptr (B + 34 + 2) := (ho' 21 (by norm_num)).trans p21
  have o22 : σ (co 22) = 0 ↔ b = true := by
    rw [ho' 22 (by norm_num)]
    exact hpar.trans hb.symm
  have o23 : σ (co 23) = ptr (outE + 6) := (ho' 23 (by norm_num)).trans p23
  have o24 : σ (co 24) = ptr (B + 34 + 56 + (n / 2 + 1)) := (ho' 24 (by norm_num)).trans p24
  have o25 : σ (co 25) = ptr (B + 34 + (11 + 3 * n) / 2) := (ho' 25 (by norm_num)).trans p25
  have o26 : σ (co 26) = ptr (B + n) := (ho' 26 (by norm_num)).trans p26
  have o27 : σ (co 27) = ptr (B + 34 + 2) := (ho' 27 (by norm_num)).trans p21
  have o28 : σ (co 28) ≠ 0 := fun h ↦ hne28 ((ho' 28 (by norm_num)).symm.trans h)
  have o29 : σ (co 29) = gen ^ 0 := (ho' 29 (by norm_num)).trans p20
  have o30 : σ (co 30) = gen ^ n := (ho' 30 (by norm_num)).trans p30
  have o31 : σ (co 31) = cellAt (oodDigits n [r0, r1, r2, r3, r4]) 0 :=
    (ho' 31 (by norm_num)).trans q31
  have o32 : σ (co 32) = cellAt (oodDigits n [r0, r1, r2, r3, r4]) 1 :=
    (ho' 32 (by norm_num)).trans q32
  have o33 : σ (co 33) = cellAt (oodDigits n [r0, r1, r2, r3, r4]) 2 :=
    (ho' 33 (by norm_num)).trans q33
  have o34 : σ (co 34) = cellAt (oodDigits n [r0, r1, r2, r3, r4]) 3 :=
    (ho' 34 (by norm_num)).trans q34
  -- the walk
  have hwk := claim_walk (r := n - 16) (by omega) (b := b)
    (by rw [a0]; exact gen_pow_eq_ofK _) o22 hh
  have hsat := walk_sat (P := coreProgram) _
    (coreProgram_wf _ (List.mem_of_find?_eq_some (find% «pcs_claim»))) hh
  rw [hwk] at hsat
  have hcalls : calls ((claimPath (n - 16) b).flatMap (flEvs σ)) =
      flatCalls (claimPath (n - 16) b) σ := (B1.flat_parts σ _ hflat).2.2.2.1
  -- the callees
  have kl : ∀ (j r : ℕ), r < 2 ^ 64 → σ (co j) = word r 0 →
      KidOk σ (claimH [k0, k1, k2] [s0, s1, s2]) (none, fn_idx% «pcs_lane», [.n 1, co j])
        ⟨fn_idx% «pcs_lane», true, [ptr sqE * gen ^ winTabAt, word r 0],
          claimLay b commitment claim B outE ++ Lin, Returns (lanePieces r)⟩ := fun j r hr hj ↦
    ⟨rfl, rfl, fun _ ↦ ⟨by
      show [σ (.n 1), σ (co j)] = [ptr sqE * gen ^ winTabAt, word r 0]
      rw [a1, hj], fun _ _ h ↦ h.1.trans (claimC_lane hr)⟩⟩
  have kp : KidOk σ (claimH [k0, k1, k2] [s0, s1, s2])
      (some (co 19), fn_idx% pcs_claim_loop0, [co 20, co 13, .n 1, co 0, co 21, co 2])
      ⟨fn_idx% pcs_claim_loop0, true,
        [gen ^ 0, gen ^ (n / 2 + 1), ptr sqE * gen ^ winTabAt, ptr B, ptr (B + 34 + 2),
          ptr (B + 34 + 56)], claimLay b commitment claim B outE ++ Lin, Returns []⟩ :=
    ⟨rfl, decide_eq_true o19, fun _ ↦ ⟨by
      show [σ (co 20), σ (co 13), σ (.n 1), σ (co 0), σ (co 21), σ (co 2)] =
        [gen ^ 0, gen ^ (n / 2 + 1), ptr sqE * gen ^ winTabAt, ptr B, ptr (B + 34 + 2),
          ptr (B + 34 + 56)]
      rw [o20, o13, a1, o0, o21, o2], fun _ _ h ↦
        h.1.trans (claimH_nil _ _ (f := fn_idx% pcs_claim_loop0) (by decide) (by decide)
          (by decide) _).symm⟩⟩
  have kv : KidOk σ (claimH [k0, k1, k2] [s0, s1, s2])
      (none, fn_idx% «pcs_odd_value», [.n 1, co 23, co 24, co 25])
      ⟨fn_idx% «pcs_odd_value», true,
        [ptr sqE * gen ^ winTabAt, ptr (outE + 6), ptr (B + 34 + 56 + (n / 2 + 1)),
          ptr (B + 34 + (11 + 3 * n) / 2)], claimLay b commitment claim B outE ++ Lin,
        Returns []⟩ :=
    ⟨rfl, rfl, fun _ ↦ ⟨by
      show [σ (.n 1), σ (co 23), σ (co 24), σ (co 25)] =
        [ptr sqE * gen ^ winTabAt, ptr (outE + 6), ptr (B + 34 + 56 + (n / 2 + 1)),
          ptr (B + 34 + (11 + 3 * n) / 2)]
      rw [a1, o23, o24, o25], fun _ _ h ↦
        h.1.trans (claimH_nil _ _ (f := fn_idx% «pcs_odd_value») (by decide) (by decide)
          (by decide) _).symm⟩⟩
  have kk : KidOk σ (claimH [k0, k1, k2] [s0, s1, s2])
      (none, fn_idx% «pcs_keccak», [co 1, co 15, co 16, co 10, co 11])
      ⟨fn_idx% «pcs_keccak», true,
        [ptr (B + 34), rowAt (n - 16) 3, rowAt (n - 16) 4, rowAt (n - 16) 7, rowAt (n - 16) 8],
        claimLay b commitment claim B outE ++ Lin, Returns [k0, k1, k2]⟩ :=
    ⟨rfl, rfl, fun _ ↦ ⟨by
      show [σ (co 1), σ (co 15), σ (co 16), σ (co 10), σ (co 11)] =
        [ptr (B + 34), rowAt (n - 16) 3, rowAt (n - 16) 4, rowAt (n - 16) 7, rowAt (n - 16) 8]
      rw [o1, o15, o16, o10, o11], fun _ _ h ↦ h.1.trans (claimH_keccak _ _ _).symm⟩⟩
  have ks : KidOk σ (claimH [k0, k1, k2] [s0, s1, s2])
      (none, fn_idx% «pcs_shake», [co 27, co 17, co 18, co 12])
      ⟨fn_idx% «pcs_shake», true,
        [ptr (B + 34 + 2), rowAt (n - 16) 5, rowAt (n - 16) 6, rowAt (n - 16) 9],
        claimLay b commitment claim B outE ++ Lin, Returns [s0, s1, s2]⟩ :=
    ⟨rfl, rfl, fun _ ↦ ⟨by
      show [σ (co 27), σ (co 17), σ (co 18), σ (co 12)] =
        [ptr (B + 34 + 2), rowAt (n - 16) 5, rowAt (n - 16) 6, rowAt (n - 16) 9]
      rw [o27, o17, o18, o12], fun _ _ h ↦ h.1.trans (claimH_shake _ _ _).symm⟩⟩
  have ko : KidOk σ (claimH [k0, k1, k2] [s0, s1, s2])
      (some (co 28), fn_idx% pcs_claim_loop1,
        [co 29, co 30, .n 2, co 0, .n 3, .n 1, co 31, co 32, co 33, co 34])
      ⟨fn_idx% pcs_claim_loop1, true,
        [gen ^ 0, gen ^ n, ptr pointE, ptr B, ptr oodpE, ptr sqE * gen ^ winTabAt,
          cellAt (oodDigits n [r0, r1, r2, r3, r4]) 0, cellAt (oodDigits n [r0, r1, r2, r3, r4]) 1,
          cellAt (oodDigits n [r0, r1, r2, r3, r4]) 2,
          cellAt (oodDigits n [r0, r1, r2, r3, r4]) 3],
        claimLay b commitment claim B outE ++ Lin, Returns []⟩ :=
    ⟨rfl, decide_eq_true o28, fun _ ↦ ⟨by
      show [σ (co 29), σ (co 30), σ (.n 2), σ (co 0), σ (.n 3), σ (.n 1), σ (co 31), σ (co 32),
          σ (co 33), σ (co 34)] =
        [gen ^ 0, gen ^ n, ptr pointE, ptr B, ptr oodpE, ptr sqE * gen ^ winTabAt,
          cellAt (oodDigits n [r0, r1, r2, r3, r4]) 0, cellAt (oodDigits n [r0, r1, r2, r3, r4]) 1,
          cellAt (oodDigits n [r0, r1, r2, r3, r4]) 2,
          cellAt (oodDigits n [r0, r1, r2, r3, r4]) 3]
      rw [o29, o30, a2, o0, a3, a1, o31, o32, o33, o34], fun _ _ h ↦
        h.1.trans (claimH_nil _ _ (f := fn_idx% pcs_claim_loop1) (by decide) (by decide)
          (by decide) _).symm⟩⟩
  have hcm : CallsMatch σ (flatCalls (claimPath (n - 16) b) σ)
      (claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE oodpE outE
        (claimLay b commitment claim B outE ++ Lin) B) outs := by
    rw [flatCalls_noDisp hndisp]
    refine callsMatch_of (H := claimH [k0, k1, k2] [s0, s1, s2]) _ _ _ ho
      (fun c hc ht ↦ rets_of_ok hsat.1 c
        (by rw [hcalls, flatCalls_noDisp hndisp]; exact hc) ht) ?_
    rw [hca]
    cases b with
    | false =>
      exact .cons (kl 3 r0 h0 o3) (.cons (kl 4 r1 h1 o4) (.cons (kl 5 r2 h2 o5)
        (.cons (kl 6 r3 h3 o6) (.cons (kl 7 r4 h4 o7) (.cons kp (.cons kk (.cons ks
          (.cons ko .nil))))))))
    | true =>
      exact .cons (kl 3 r0 h0 o3) (.cons (kl 4 r1 h1 o4) (.cons (kl 5 r2 h2 o5)
        (.cons (kl 6 r3 h3 o6) (.cons (kl 7 r4 h4 o7) (.cons kp (.cons kv (.cons kk (.cons ks
          (.cons ko .nil)))))))))
  refine ⟨claimC [k0, k1, k2] [s0, s1, s2], σ, by rw [claim_params]; exact hp, hwk, hh,
    by rw [hal]; rfl, ?_, hcm, ?_,
    kidsPopsOk_of_match hcm (fun k hk ↦ (claimKids_lin k hk).2) (by cases b <;> rfl), ?_⟩
  · rw [hal]
    exact (show ([σ (co 0), σ (co 1), σ (co 2)] : List E) =
      [ptr B, ptr (B + 34), ptr (B + 34 + 56)] from by rw [o0, o1, o2])
  · -- the loads
    rw [B1.flatMap_loadsEv σ _ hnli, hlo]
    intro q hq
    have hlM := length_claimMsg commitment claim
    have hlE := length_claimElements_take commitment claim
    have hlC := length_claimCarries commitment claim
    have hlO : (claimRecOf n commitment claim).cells.length = 15 := ClaimRec.length_cells _
    simp only [claimLoadsL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hq |
      (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact load_in0 o1 hmM (by omega)
    · exact load_in0 o1 hmM (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact ⟨_, by rw [o8]; exact (tab_region hsq (b := n) (by omega)).1,
        Or.inl (tab_region hsq (b := n) (by omega)).2⟩
    · exact load_in0 o1 hmM (by omega)
    · exact load_in0 o1 hmM (by omega)
    · exact load_in0 o2 hmC (by omega)
    · cases b with
      | true => simp at hq
      | false =>
        simp only [Bool.cond_false, List.mem_cons, List.not_mem_nil, or_false] at hq
        have hev : n % 2 = 0 := by
          rcases Nat.mod_two_eq_zero_or_one n with h | h
          · exact h
          · exact absurd (hb.mpr h) (by decide)
        rcases hq with rfl | rfl | rfl | rfl
        · exact load_inB (j := n / 2 + 1) o24 hmC (by omega)
        · exact load_inB (j := (11 + 3 * n) / 2) o25 hmM (by omega)
        · exact load_inB (j := n) o26 hmE (by omega)
        · exact load_inL a4 hout (by omega)
    · exact load_in0 o0 hmE (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
    · exact load_inL a4 hout (by omega)
  · -- the entries
    rw [hpo]
    cases b <;> simp [claimPopsL, claimSpecs, claimPs, spliceS, Dest.words, o3, o4, o5, o6, o7]

/-! ## The placed lemma -/

/-- **`pcs_claim`, placed**: for a commitment and a claim of `2^n` words, `16 ≤ n ≤ 32`, on a
layout that holds the exponent table, the claim's point at `point`, the commitment's
out-of-domain point at `oodp` and the claim's record at `out`, the call at `g^(n - 16)` is
complete, by a tree of the shape `claimShp n`, exact at every node, within that shape's words,
which pops the claim's hints. -/
theorem pcs_claim_placed {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (commitment : Commitment)
    (claim : PcsClaim n) (sqE pointE oodpE outE : ℕ) (Lin : Layout)
    (hsq : (sqE, expTabAllWords) ∈ Lin) (hpoint : (pointE, claim.point.toList) ∈ Lin)
    (hoodp : (oodpE, oodPointWith (M := Id) keccakF1600 n commitment.root) ∈ Lin)
    (hout : (outE, (claimRecOf n commitment claim).cells) ∈ Lin) :
    PlacedAt cert fn_idx% «pcs_claim» Lin
      [gen ^ (n - pcsMinVars), ptr sqE * gen ^ winTabAt, ptr pointE, ptr oodpE, ptr outE]
      (Returns []) (claimShp n)
      (LeanVM.Guest.Prover.pcsClaimHints n (claimBytes commitment claim)) := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, b = true ↔ n % 2 = 1 := ⟨decide (n % 2 = 1), by simp⟩
  obtain ⟨r0, r1, r2, r3, r4, hrs⟩ : ∃ r0 r1 r2 r3 r4,
      rootNats commitment.root = [r0, r1, r2, r3, r4] := by
    have hl := length_rootNats commitment.root
    match rootNats commitment.root, hl with
    | [a0, a1, a2, a3, a4], _ => exact ⟨a0, a1, a2, a3, a4, rfl⟩
  obtain ⟨s0, s1, s2, k0, k1, k2, hwords⟩ : ∃ s0 s1 s2 k0 k1 k2,
      claimHashWords (claimBytes commitment claim) = [s0, s1, s2, k0, k1, k2] :=
    ⟨_, _, _, _, _, _, rfl⟩
  -- the shape's words: the frame, the three buffers and the callees'
  have hW := openingShp_words h16 h32
  rw [openingShp] at hW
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
  obtain ⟨v1, t9, hv1, ht9, rfl⟩ := Shp.evalL_cons_some ht8
  obtain rfl : t9 = 0 := by
    rw [Shp.evalL] at ht9
    exact (Option.some.inj ht9).symm
  refine ⟨_, hvc, ?_⟩
  have hr : n - 16 ∈ List.range 17 := List.mem_range.mpr (by omega)
  have hbm : b ∈ [true, false] := by cases b <;> simp
  have hfl := List.all_eq_true.mp (List.all_eq_true.mp claim_flat _ hr) b hbm
  simp only [Bool.and_eq_true, List.isEmpty_iff] at hfl
  obtain ⟨⟨⟨⟨hflat, hnd⟩, -⟩, -⟩, haddr⟩ := hfl
  refine CompleteAtDTBR.mono (node_complete (fs := LeanVM.Guest.Deployed.fs)
    (cert := cert) (find% «pcs_claim») (by decide +kernel) claim_pin 16 Lin
    [gen ^ (n - 16), ptr sqE * gen ^ winTabAt, ptr pointE, ptr oodpE, ptr outE] []
    (pre := claimPath (n - 16) b) (vs := claimRet) hflat hnd haddr claimSizes
    (fun _ ↦ claimOwnBufs commitment claim) (fun _ ↦ claimOwn_le h32 commitment claim)
    (fun fp ↦ claimKids b n r0 r1 r2 r3 r4 k0 k1 k2 s0 s1 s2 sqE pointE oodpE outE
      (claimLay b commitment claim (fp + LeanVM.Guest.Deployed.fs fn_idx% «pcs_claim») outE ++ Lin)
      (fp + LeanVM.Guest.Deployed.fs fn_idx% «pcs_claim»))
    (claimSpecs b n ((claimElements commitment claim).take (2 * (n / 2 + 1))) claim.value)
    (claimBs b (LeanVM.Guest.Deployed.fs fn_idx% «pcs_lane»)
      (LeanVM.Guest.Deployed.fs fn_idx% «pcs_odd_value» + LeanVM.Guest.Deployed.fs fn_idx% «pcs_element»)
      v0 vk vs v1)
    (claimKB b (LeanVM.Guest.Deployed.fs fn_idx% «pcs_lane»)
      (LeanVM.Guest.Deployed.fs fn_idx% «pcs_odd_value» + LeanVM.Guest.Deployed.fs fn_idx% «pcs_element»)
      v0 vk vs v1)
    (claimPs b r0 r1 r2 r3 r4 ((claimElements commitment claim).take (2 * (n / 2 + 1)))
      claim.value)
    (fun fp ↦ claim_kids h16 h32 b hb commitment claim hrs hwords sqE pointE oodpE outE Lin hsq
      hpoint hoodp hv0 hvk hvs hv1 _)
    (fun fp ↦ by cases b <;> exact le_of_eq rfl)
    (fun fp ↦ by cases b <;> exact Nat.le_refl _)
    (fun fp k hk _ i hi ↦ by
      rw [(claimKids_lin k hk).1] at hi
      exact region_subs (claimLay_sub b hb.mp commitment claim hrs _ hout) hi)
    (fun fp rd hB hLin k hk ↦ by
      rw [(claimKids_lin k hk).1]
      exact memL_subs (claimLay_sub b hb.mp commitment claim hrs _ hout) hB hLin)
    (fun fp outs ho rd hlow hB hLin ↦ claim_val h16 h32 b hb commitment claim hrs hwords sqE
      pointE oodpE outE Lin hsq hout _ outs ho rd hlow hB hLin)) ?_ (fun rd t hT ↦ ?_)
  · -- the words: the callees' are within their shapes'
    have l0 := lane_words_le hvl0
    have l1 := lane_words_le hvl1
    have l2 := lane_words_le hvl2
    have l3 := lane_words_le hvl3
    have l4 := lane_words_le hvl4
    have lo : b = true → LeanVM.Guest.Deployed.fs fn_idx% «pcs_odd_value» +
        LeanVM.Guest.Deployed.fs fn_idx% «pcs_element» ≤ vo := fun h ↦ odd_words_le (hvo h)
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
    · rw [hT.1.2, claimPs_eq b hb commitment claim hrs]
      exact SameStreams.refl _

/-- **`pcs_claim` is complete, placed, on every claim of a size of leanPCS.** -/
theorem pcsClaimPlaced : PcsClaimPlaced cert :=
  fun _ h16 h32 commitment claim sqE pointE oodpE outE Lin hsq hpoint hoodp hout ↦
    pcs_claim_placed h16 h32 commitment claim sqE pointE oodpE outE Lin hsq hpoint hoodp hout

end
end LeanVM.Guest.B1.Pcs

/-
  LeanVM.Guest.B1.Gkr.VbgKS

  `verify_bus_gkr`'s re-chosen tree, decorated over its slots' and round records' Spec states (`VbgKS`).
-/

module

public import LeanVM.Guest.B1.Gkr.VbgHp
public import LeanVM.Guest.B1.Gkr.GlsEvery
public import LeanVM.Guest.B1.Common.KSpecNode
public import LeanVM.Guest.B1.Common.KSpecBridge
public import LeanVM.Guest.B1.VerifySub.FamKinds
public import LeanVM.Guest.Memory.RetokScope
import LeanVM.Guest.Value.FieldBits
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Tables.VtKSpec
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_bus_gkr»
import LeanVM.Guest.Value.Bits
import LeanVM.KernelRfl
import Mathlib.Tactic.IntervalCases

/-!
# `verify_bus_gkr`, decorated

`verify_bus_gkr` absorbs the two roots and squeezes the combiner (`vbgR`), then, on its arm (`vbgT` at an even
depth, `vbgE` at an odd one), absorbs the root-most step's children and squeezes its coordinates, and stores its
last token into slot `1 - sh` (`sh = depth % 2`). It dispatches the radix-four layers (`gkr_layers__L{sh}`), which
read and write slots and round records only, and returns the token of the last slot `depth / 2`.

* `vbg_kspecH`: on a heap extending `vbgHp` (slots' and records' Spec states), the re-chosen node is decorated, its
  token parameter of state `S`, its returned token of the last slot's state. Its node facts (`VbgF`): the combiner,
  the pinned values its decoration reads, its buffers' words; the layers' subtrees by `GlEveryKH` (a layer's
  re-chosen subtree is decorated node by node over the heap).
* `VbgKS`, `vbg_ks`: a partial heap on the node's `HeapBuf` cells every extension of which decorates it.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec

@[expose] public section

/-! ## Chains in two parts -/

theorem chainSp_append {sp : V → KeccakState} {σ : Val} : ∀ (S : KeccakState) (ps qs : List PermSpec),
    ChainSp sp σ S (ps ++ qs) → ChainSp sp σ S ps ∧ ChainSp sp σ (chainEndState σ S ps) qs
  | _, [], _, h => ⟨trivial, h⟩
  | S, p :: ps, qs, h => by
    rw [List.cons_append, ChainSp] at h
    obtain ⟨h1, h2⟩ := chainSp_append _ ps qs h.2
    refine ⟨?_, by rw [chainEndState]; exact h2⟩
    rw [ChainSp]
    exact ⟨h.1, h1⟩

theorem chainSpecWords_append {σ : Val} : ∀ (S : KeccakState) (ps qs : List PermSpec),
    chainSpecWords σ S (ps ++ qs) = chainSpecWords σ S ps ++ chainSpecWords σ (chainEndState σ S ps) qs
  | _, [], _ => rfl
  | S, p :: ps, qs => by
    simp only [List.cons_append, chainSpecWords, chainEndState, chainSpecWords_append _ ps qs]

theorem lookup_append_left {l1 l2 : List (V × E)} (hn : (l1.map Prod.fst).Nodup) {a : V} {b : E}
    (h : (a, b) ∈ l1) : (l1 ++ l2).lookup a = some b := by
  induction l1 with
  | nil => exact absurd h List.not_mem_nil
  | cons x l1 ih =>
    obtain ⟨k, c⟩ := x
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with e | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      simp
    · have hv : (a == k) = false :=
        beq_eq_false_iff_ne.mpr fun he => hn.1 (he ▸ List.mem_map.mpr ⟨(a, b), h, rfl⟩)
      simp only [List.cons_append, List.lookup, hv]
      exact ih hn.2 h

theorem lookup_append_right {l1 l2 : List (V × E)} {a : V} (h : a ∉ l1.map Prod.fst) :
    (l1 ++ l2).lookup a = l2.lookup a := by
  induction l1 with
  | nil => rfl
  | cons x l1 ih =>
    obtain ⟨k, c⟩ := x
    rw [List.map_cons, List.mem_cons, not_or] at h
    have hv : (a == k) = false := beq_eq_false_iff_ne.mpr h.1
    simp only [List.cons_append, List.lookup, hv]
    exact ih h.2

/-- **The Spec's words of two chains sharing the prefix `R`**: a word of either chain is its `specOut`. -/
theorem specOut_two {σ : Val} {S : KeccakState} {R T F : List PermSpec}
    (hRT : ((R ++ T).flatMap fun p => [p.c, p.d]).Nodup) (hRF : ((R ++ F).flatMap fun p => [p.c, p.d]).Nodup)
    (hdis : ∀ v ∈ F.flatMap (fun p => [p.c, p.d]), v ∉ (R ++ T).flatMap fun p => [p.c, p.d]) :
    (∀ q ∈ chainSpecWords σ S (R ++ T), specOut σ (fun _ => S) [R ++ T, R ++ F] q.1 = q.2) ∧
    ∀ q ∈ chainSpecWords σ (chainEndState σ S R) F, specOut σ (fun _ => S) [R ++ T, R ++ F] q.1 = q.2 := by
  have hw : specWords σ (fun _ => S) [R ++ T, R ++ F] =
      chainSpecWords σ S (R ++ T) ++ (chainSpecWords σ S (R ++ F) ++ []) := rfl
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rw [specOut, hw, lookup_append_left (by rw [chainWords_fst]; exact hRT) hq]
    rfl
  · have hq' : q ∈ chainSpecWords σ S (R ++ F) := by
      rw [chainSpecWords_append]; exact List.mem_append_right _ hq
    have hk : q.1 ∉ (chainSpecWords σ S (R ++ T)).map Prod.fst := by
      rw [chainWords_fst]
      apply hdis
      have := List.mem_map_of_mem (f := Prod.fst) hq
      rwa [chainWords_fst] at this
    rw [specOut, hw, lookup_append_right hk,
      lookup_append_left (by rw [chainWords_fst]; exact hRF) hq']
    rfl

/-- **The chains write their sponges' words** on a re-chosen valuation: the re-chosen cells of the chains take
their Spec's words, the others hold them already. -/
theorem chainsData_reoutSub {U : FnId → List V} {ν : FnId → Val → V → E} {f : FnId} {σ : Val}
    {S : ℕ → KeccakState} {cs : List (List PermSpec)} (hok : dataOk cs (U f) = true)
    (hν : ∀ q ∈ specWords σ S cs, q.1 ∈ U f → ν f σ q.1 = q.2)
    (hpin : ∀ q ∈ specWords σ S cs, q.1 ∉ U f → σ q.1 = q.2) : ChainsData (reoutVal U ν f σ) S cs := by
  intro k hk
  refine chainData_of _ _ (fun p hp v hv => reoutVal_eq (keep_of_dataOk hok
    (List.mem_flatten.mpr ⟨_, List.getElem_mem hk, hp⟩) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))))
    fun q hq => ?_
  have hq' : q ∈ specWords σ S cs := chainWords_sub 0 cs k hk q (by rw [Nat.zero_add]; exact hq)
  by_cases hu : q.1 ∈ U f
  · exact (ite_eq_left hu).trans (hν q hq' hu)
  · rw [reoutVal_eq hu]; exact hpin q hq' hu

/-! ## The node's facts -/

/-- **`verify_bus_gkr`'s node facts its decoration reads**, `layers` at `g^b`: its combiner the walk's, the cursor
holding the words, its pinned buffers (`layers`, `rounds`, `gkr_pts`), selector, `start_g`, root-most slot `nxt`,
branch condition, `n_four`, `rem_g` and last slot `last` (`vbgPinsAt`'s), its buffers holding `vbgLay`'s words. -/
def VbgF (depth : ℕ) (S : KeccakState) (xs : List E) (cur : E) (tl tr : ℕ → E) (rd : Reader) (b : ℕ)
    (σ : Val) : Prop :=
  σ (.n 105) = (gkRootS S xs).squeeze.1 ∧ ReadsAt rd cur xs ∧
  σ (vpv 1) = ofK (addressOfIndex b) ∧ σ (vpv 5) = ofK (addressOfIndex (vbgER depth b)) ∧
  σ (vpv 8) = ofK (addressOfIndex (vbgEP depth b)) ∧ σ (vpv 13) = gen ^ (depth % 2) ∧
  σ (vpv 14) = gen ^ (2 - depth % 2) ∧ σ (vpv 15) = ofK (addressOfIndex b) * gen ^ (6 * (2 - depth % 2)) ∧
  σ (vpv 16) = gen ^ (depth % 2) + 1 ∧ σ (vpv 18) = gen ^ ((depth - 1) / 8) ∧
  σ (vpv 20) = gen ^ ((depth - 1) / 2 % 4) ∧ σ (vpv 22) = ofK (addressOfIndex b) * gen ^ (6 * depth) ∧
  MemLay rd (vbgLay depth S xs cur tl tr b (vbgER depth b) (vbgEP depth b) (vbgEO depth b) (vbgEB depth b)
    (vbgEM depth b) (vbgEV depth b) (vbgES depth b))

/-- **A radix-four layer's re-chosen subtree, decorated node by node** over a heap holding its slots' and records'
Spec states (the layers' statement). -/
def GlEveryKH : Prop :=
  ∀ {S : KeccakState} {xs : List E} {sh : ℕ}, sh < 2 → ∀ {j : ℕ}, j < 2 ^ 30 → ∀ {rd : Reader}
    {layers rounds pts cur gmu tabs stream : E} {tl tr : ℕ → E},
    GlM rd sh j layers rounds pts cur (gkSl S xs sh (j + 1 - sh)).1 (gkSl S xs sh (j + 1 - sh)).2.1
      (gkD S xs sh (j + 1 - sh)) (gkPos sh (j + 1 - sh)) tl tr →
    (gkSl S xs sh (j + 1 - sh)).1.pend = [] →
    ∀ {H : K → KeccakState}, H (gkSlotCell layers sh (j + 1 - sh)) = gkSlotS S xs sh (j + 1 - sh) →
    (∀ y ≤ j / 4, H (gkRecCell rounds sh j y) = gkRecS S xs sh j y) →
    H (gkSlotCell layers sh (j + 2 - sh)) = gkSlotS S xs sh (j + 2 - sh) →
    ∀ {t : Memory.Tree} {rets : List E}, t.name = glLayerName (j % 4) sh →
    t.Valid coreProgram rd [layers, rounds, pts, gen ^ (j / 4), gen ^ j, gen ^ (2 - sh), gmu, tabs, stream] rets →
    t.Every (glQ S xs sh) → (t.reout gkU (gkNu S xs sh)).Every (NodeKH coreProgram guestTk H)

/-! ## The body's chains and values -/

/-- `verify_bus_gkr`'s root chain. -/
noncomputable abbrev vbgR : List PermSpec := vbgChains.getD 0 []

/-- Its even arm's chain. -/
noncomputable abbrev vbgT : List PermSpec := vbgThenChains.getD 0 []

/-- Its odd arm's chain. -/
noncomputable abbrev vbgE : List PermSpec := vbgElseChains.getD 0 []

/-- The arm's chain at the parity `sh`. -/
noncomputable def vbgArm (sh : ℕ) : List PermSpec := if sh = 0 then vbgT else vbgE

theorem vbg_chains : vbgChains = [vbgR] ∧ vbgThenChains = [vbgT] ∧ vbgElseChains = [vbgE] := by decide +kernel

theorem vbgR_eq : vbgR = [⟨[(.n 90, .n 91, 1), (.n 95, .n 96, 1)], [.n 103, .n 103, .n 103, .n 104, .n 103],
    .n 0, .n 105, .n 106, .n 107⟩] := by decide +kernel

theorem vbgT_eq : vbgT =
    [⟨[(.n 225, .n 226, 1), (.n 229, .n 230, 1), (.n 233, .n 234, 1), (.n 237, .n 238, 1)], [.n 103], .n 107,
      .n 240, .n 241, .n 242⟩,
    ⟨[(.n 244, .n 245, 1), (.n 248, .n 249, 1), (.n 252, .n 253, 1), (.n 256, .n 257, 1)], [.n 103], .n 242,
      .n 259, .n 260, .n 261⟩,
    ⟨[(.n 263, .n 264, 1), (.n 267, .n 268, 1), (.n 271, .n 272, 1), (.n 275, .n 276, 1)], [.n 103], .n 261,
      .n 294, .n 295, .n 296⟩,
    ⟨[], [.n 103, .n 103, .n 103, .n 103, .n 103, .n 103, .n 103, .n 104, .n 103], .n 296, .n 297, .n 298,
      .n 299⟩] := by decide +kernel

theorem vbgE_eq : vbgE =
    [⟨[(.n 331, .n 332, 1), (.n 335, .n 336, 1), (.n 339, .n 340, 1), (.n 343, .n 344, 1)], [.n 103], .n 107,
      .n 346, .n 347, .n 348⟩,
    ⟨[(.n 350, .n 351, 1), (.n 354, .n 355, 1)], [.n 103, .n 103, .n 103, .n 104, .n 103], .n 348, .n 367,
      .n 368, .n 369⟩] := by decide +kernel

/-- `verify_bus_gkr`'s re-chosen values: its permutations' second cells and its arms' first children blocks'
challenge cells. -/
theorem vbgU_eq : gkU fn_idx% «verify_bus_gkr» =
    [.n 106, .n 240, .n 241, .n 259, .n 260, .n 295, .n 298, .n 346, .n 347, .n 368] := by decide +kernel

theorem vbg_dataOk : dataOk vbgChains (gkU fn_idx% «verify_bus_gkr») = true ∧
    dataOk vbgThenChains (gkU fn_idx% «verify_bus_gkr») = true ∧
    dataOk vbgElseChains (gkU fn_idx% «verify_bus_gkr») = true := by
  rw [vbgU_eq]; decide +kernel

theorem vbg_cells : ((vbgR ++ vbgT).flatMap fun p => [p.c, p.d]).Nodup ∧
    ((vbgR ++ vbgE).flatMap fun p => [p.c, p.d]).Nodup ∧
    ∀ v ∈ vbgE.flatMap (fun p => [p.c, p.d]), v ∉ (vbgR ++ vbgT).flatMap fun p => [p.c, p.d] := by
  decide +kernel

/-- The single chain `vbgR ++ vbgArm sh`: distinct tokens, from `.n 0` to the arm's last, the returned token
`.n 414` off it. -/
theorem vbg_toks : ∀ sh < 2,
    ((List.range [vbgR ++ vbgArm sh].length).flatMap fun k => chainToks ([vbgR ++ vbgArm sh].getD k [])).Nodup ∧
    V.n 414 ∉ (List.range [vbgR ++ vbgArm sh].length).flatMap
      (fun k => chainToks ([vbgR ++ vbgArm sh].getD k [])) ∧
    (vbgR ++ vbgArm sh).head?.map PermSpec.tok = some (.n 0) ∧
    (vbgR ++ vbgArm sh).getLast?.map PermSpec.t' = some (if sh = 0 then .n 299 else .n 369) := by
  decide +kernel

theorem vbg_vpv : vpv 1 = .n 11 ∧ vpv 5 = .n 85 ∧ vpv 8 = .n 88 ∧ vpv 13 = .n 215 ∧ vpv 14 = .n 217 ∧
    vpv 15 = .n 221 ∧ vpv 16 = .n 223 ∧ vpv 18 = .n 384 ∧ vpv 20 = .n 386 ∧ vpv 22 = .n 396 := by
  decide +kernel

/-- Only parameter `0` is a token value. -/
theorem vbg_params_tokB : (List.range (fn% «verify_bus_gkr»).params.length).all (fun i =>
    !guestTk fn_idx% «verify_bus_gkr» ((fn% «verify_bus_gkr»).params.getD i default) ||
      (i == 0 && (fn% «verify_bus_gkr»).params.getD i default == .n 0)) = true := by decide +kernel

theorem vbg_params' : (fn% «verify_bus_gkr»).params = (List.range 6).map V.n := by decide +kernel

/-- Only returned value `0` is a token value. -/
theorem vbg_rets_tokB : (List.range vbgRets.length).all (fun i =>
    !guestTk fn_idx% «verify_bus_gkr» (vbgRets.getD i default) ||
      (i == 0 && vbgRets.getD i default == .n 414)) = true := by decide +kernel

/-- Its copies copy no token; its token loads are the arms' stores into the root-most slot and the last slot's
read. -/
theorem vbg_atoms_tok : (B2C.lAtoms (fn% «verify_bus_gkr»).body).all (fun a => match a with
    | .copy x _ => !guestTk fn_idx% «verify_bus_gkr» x
    | .load x p off => !guestTk fn_idx% «verify_bus_gkr» x || (x == .n 299 && p == .n 221 && off == 0) ||
        (x == .n 369 && p == .n 221 && off == 0) || (x == .n 414 && p == .n 396 && off == 0)
    | _ => true) = true := by decide +kernel

/-- The root chain's messages: the two roots, copied from the cursor's first two words. -/
def vbgAAtoms : List Atom :=
  [.load (.n 89) (.n 1) 0, .copy (.n 90) (.n 89), .load (.n 94) (.n 1) 1, .copy (.n 95) (.n 94)]

/-- The even arm's messages (the cursor's words `2 .. 13`) and its coordinates' loads from point row `1`. -/
def vbgZAtoms : List Atom :=
  [.load (.n 224) (.n 1) 2, .copy (.n 225) (.n 224), .load (.n 228) (.n 1) 3, .copy (.n 229) (.n 228),
    .load (.n 232) (.n 1) 4, .copy (.n 233) (.n 232), .load (.n 236) (.n 1) 5, .copy (.n 237) (.n 236),
    .load (.n 243) (.n 1) 6, .copy (.n 244) (.n 243), .load (.n 247) (.n 1) 7, .copy (.n 248) (.n 247),
    .load (.n 251) (.n 1) 8, .copy (.n 252) (.n 251), .load (.n 255) (.n 1) 9, .copy (.n 256) (.n 255),
    .load (.n 262) (.n 1) 10, .copy (.n 263) (.n 262), .load (.n 266) (.n 1) 11, .copy (.n 267) (.n 266),
    .load (.n 270) (.n 1) 12, .copy (.n 271) (.n 270), .load (.n 274) (.n 1) 13, .copy (.n 275) (.n 274),
    .load (.n 294) (.n 88) 40, .load (.n 297) (.n 88) 41]

/-- The odd arm's messages (the cursor's words `2 .. 7`) and its coordinate's load from point row `1`. -/
def vbgNAtoms : List Atom :=
  [.load (.n 330) (.n 1) 2, .copy (.n 331) (.n 330), .load (.n 334) (.n 1) 3, .copy (.n 335) (.n 334),
    .load (.n 338) (.n 1) 4, .copy (.n 339) (.n 338), .load (.n 342) (.n 1) 5, .copy (.n 343) (.n 342),
    .load (.n 349) (.n 1) 6, .copy (.n 350) (.n 349), .load (.n 353) (.n 1) 7, .copy (.n 354) (.n 353),
    .load (.n 367) (.n 88) 40]

private theorem vbg_atoms_inB : (vbgAAtoms.all fun a => vbgA.any fun s => stmtsEqb [s] [.atom a]) = true ∧
    (vbgZAtoms.all fun a => vbgZ.any fun s => stmtsEqb [s] [.atom a]) = true ∧
    (vbgNAtoms.all fun a => vbgN.any fun s => stmtsEqb [s] [.atom a]) = true := by decide +kernel

theorem mem_of_anyEqb {l : List Stmt} {a : Atom} (h : (l.any fun s => stmtsEqb [s] [.atom a]) = true) :
    Stmt.atom a ∈ l := by
  obtain ⟨s, hs, he⟩ := List.any_eq_true.mp h
  have := stmtsEqb_sound he
  simp only [List.cons.injEq, and_true] at this
  rwa [← this]

theorem vbg_atoms_in : (∀ a ∈ vbgAAtoms, Stmt.atom a ∈ vbgA) ∧ (∀ a ∈ vbgZAtoms, Stmt.atom a ∈ vbgZ) ∧
    ∀ a ∈ vbgNAtoms, Stmt.atom a ∈ vbgN :=
  ⟨fun a ha => mem_of_anyEqb (List.all_eq_true.mp vbg_atoms_inB.1 a ha),
    fun a ha => mem_of_anyEqb (List.all_eq_true.mp vbg_atoms_inB.2.1 a ha),
    fun a ha => mem_of_anyEqb (List.all_eq_true.mp vbg_atoms_inB.2.2 a ha)⟩

/-! ## The Spec's root-most step -/

/-- `n` words of the cursor from `o`, each with the observation tag. -/
def vbgWs (xs : List E) (o n : ℕ) : List (E × ℕ) := (List.range n).map fun i => (xs.getD (o + i) 0, 1)

/-- The state after the roots' permutation. -/
noncomputable def vbgP0 (S : KeccakState) (xs : List E) : KeccakState := (⟨S, vbgWs xs 0 2⟩ : Fs).perm

/-- The even step's state after its third children block's permutation. -/
noncomputable def vbgP3 (S : KeccakState) (xs : List E) : KeccakState :=
  (⟨(⟨(⟨vbgP0 S xs, vbgWs xs 2 4⟩ : Fs).perm, vbgWs xs 6 4⟩ : Fs).perm, vbgWs xs 10 4⟩ : Fs).perm

/-- The odd step's state after its children's permutations. -/
noncomputable def vbgQ2 (S : KeccakState) (xs : List E) : KeccakState :=
  (⟨(⟨vbgP0 S xs, vbgWs xs 2 4⟩ : Fs).perm, vbgWs xs 6 2⟩ : Fs).perm

theorem take_drop_getD {xs : List E} {o n : ℕ} (h : o + n ≤ xs.length) :
    (xs.drop o).take n = (List.range n).map fun i => xs.getD (o + i) 0 := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp at h2; omega)]

theorem vbgRoot_squeeze (S : KeccakState) (xs : List E) : (gkRootS S xs).squeeze = (challengeOf (vbgP0 S xs),
    ⟨vbgP0 S xs, []⟩) := rfl

theorem gkrRun_nilCs (es : List E) (claim : E) (s : Fs) : gkrRun [] es claim s = ([], claim, s) := by
  cases es <;> rfl

/-- **The even root-most step**: slot `1`'s sponge after the coordinates' squeezes, its point the two
coordinates. -/
theorem vbg_then_spec (S : KeccakState) (xs : List E) (hl : 14 ≤ xs.length) :
    (gkSl S xs 0 1).1 = ⟨(⟨vbgP3 S xs, []⟩ : Fs).perm, []⟩ ∧
    (gkSl S xs 0 1).2.1.point = [challengeOf (vbgP3 S xs), challengeOf (⟨vbgP3 S xs, []⟩ : Fs).perm] := by
  have e0 := take_drop_getD (xs := xs) (o := 2) (n := 4) (by omega)
  have e1 := take_drop_getD (xs := xs) (o := 6) (n := 4) (by omega)
  have e2 := take_drop_getD (xs := xs) (o := 10) (n := 4) (by omega)
  have hs0 : gkSl S xs 0 0 = (gkRootS S xs, gkRootSt xs, 2) := rfl
  simp [gkSl_succ, gkD, hs0, gkStepAt, GkStepD.s', GkStepD.st', GkStepD.ys, GkStepD.sb, GkStepD.run, e0, e1,
    e2, gkrRun_nilCs, Fs.absorbAll, Fs.absorb, rateScalars, Fs.squeezeN, Fs.squeeze, vbgP3, vbgP0, vbgWs, gkRootS,
    dsObserve,
    List.range_succ]

/-- **The odd root-most step**: slot `0`'s sponge after the coordinate's squeeze, its point the coordinate. -/
theorem vbg_else_spec (S : KeccakState) (xs : List E) (hl : 8 ≤ xs.length) :
    (gkSl S xs 1 0).1 = ⟨vbgQ2 S xs, []⟩ ∧ (gkSl S xs 1 0).2.1.point = [challengeOf (vbgQ2 S xs)] := by
  have e0 := take_drop_getD (xs := xs) (o := 2) (n := 2) (by omega)
  have e1 := take_drop_getD (xs := xs) (o := 4) (n := 2) (by omega)
  have e2 := take_drop_getD (xs := xs) (o := 6) (n := 2) (by omega)
  have hs0 : gkSl S xs 1 0 = ((gkOdd xs).s' (gkRootS S xs) (gkRootSt xs) 1,
      (gkOdd xs).st' (gkRootS S xs) (gkRootSt xs) 1, 8) := rfl
  simp [hs0, gkOdd, gkStepAt, GkStepD.s', GkStepD.st', GkStepD.ys, GkStepD.sb, GkStepD.run, e0, e1, e2,
    gkrRun_nilCs, Fs.absorbAll, Fs.absorb, rateScalars, Fs.squeezeN, Fs.squeeze, vbgQ2, vbgP0, vbgWs, gkRootS,
    dsObserve,
    List.range_succ]

/-! ## The arms' words -/

theorem cur_word {rd : Reader} {σ : Val} {xs : List E} (hx : ReadsAt rd (σ (.n 1)) xs) {i : ℕ}
    (hi : i < xs.length) {s d : V} (hl : (Atom.load s (.n 1) i).Holds rd σ) (hc : (Atom.copy d s).Holds rd σ) :
    σ d = xs.getD i 0 := by
  simp only [Atom.Holds] at hl hc
  rw [hc]; exact loadHolds_unique hl (readsAt_get hx hi)

/-- **The root chain's Spec words**: its challenge the combiner, its output `vbgP0`. -/
theorem vbg_root {σ : Val} {S : KeccakState} {xs : List E} (h90 : σ (.n 90) = xs.getD 0 0)
    (h95 : σ (.n 95) = xs.getD 1 0) (hlam : σ (.n 105) = (gkRootS S xs).squeeze.1) :
    (∀ q ∈ chainSpecWords σ S vbgR, q.1 ∉ gkU fn_idx% «verify_bus_gkr» → σ q.1 = q.2) ∧
    chainEndState σ S vbgR = vbgP0 S xs := by
  have hP : (⟨S, [(σ (.n 90), 1), (σ (.n 95), 1)]⟩ : Fs).perm = vbgP0 S xs := by rw [h90, h95]; rfl
  have hend : chainEndState σ S vbgR = vbgP0 S xs := by
    rw [vbgR_eq]
    simp only [chainEndState, PermSpec.out, PermSpec.pend, List.map_cons, List.map_nil]
    exact hP
  refine ⟨fun q hq hu => ?_, hend⟩
  rw [vbgR_eq] at hq
  simp only [chainSpecWords, PermSpec.out, PermSpec.pend, List.map_cons, List.map_nil, hP] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · rw [hlam, vbgRoot_squeeze]
  · exact (hu (by rw [vbgU_eq]; simp)).elim

/-- **The even arm's Spec words**: its kept coordinates the point row's, its output slot `1`'s state. -/
theorem vbg_then {rd : Reader} {σ : Val} {S : KeccakState} {xs : List E} (hl : 14 ≤ xs.length)
    (hx : ReadsAt rd (σ (.n 1)) xs) (hrow : ReadsAt rd (σ (.n 88) * gen ^ 40) (gkSl S xs 0 1).2.1.point)
    (hat : ∀ a ∈ vbgZAtoms, a.Holds rd σ) :
    (∀ q ∈ chainSpecWords σ (vbgP0 S xs) vbgT, q.1 ∉ gkU fn_idx% «verify_bus_gkr» → σ q.1 = q.2) ∧
    chainEndState σ (vbgP0 S xs) vbgT = gkSlotS S xs 0 1 := by
  have w : ∀ i (s d : ℕ), i < 14 → Atom.load (.n s) (.n 1) i ∈ vbgZAtoms →
      Atom.copy (.n d) (.n s) ∈ vbgZAtoms →
      σ (.n d) = xs.getD i 0 := fun i s d hi h1 h2 => cur_word hx (by omega) (hat _ h1) (hat _ h2)
  have hpt := (vbg_then_spec S xs hl).2
  have r0 : σ (.n 294) = challengeOf (vbgP3 S xs) := by
    have h := hat (.load (.n 294) (.n 88) 40) (by simp [vbgZAtoms])
    simp only [Atom.Holds] at h
    refine loadHolds_unique h ?_
    have := readsAt_get hrow (k := 0) (by rw [hpt]; simp)
    rw [loadHolds_mul_gen_pow, hpt] at this
    exact this
  have r1 : σ (.n 297) = challengeOf (⟨vbgP3 S xs, []⟩ : Fs).perm := by
    have h := hat (.load (.n 297) (.n 88) 41) (by simp [vbgZAtoms])
    simp only [Atom.Holds] at h
    refine loadHolds_unique h ?_
    have := readsAt_get hrow (k := 1) (by rw [hpt]; simp)
    rw [loadHolds_mul_gen_pow, hpt] at this
    exact this
  have hP3 : (⟨(⟨(⟨vbgP0 S xs,
      [(σ (.n 225), 1), (σ (.n 229), 1), (σ (.n 233), 1), (σ (.n 237), 1)]⟩ : Fs).perm,
      [(σ (.n 244), 1), (σ (.n 248), 1), (σ (.n 252), 1), (σ (.n 256), 1)]⟩ : Fs).perm,
      [(σ (.n 263), 1), (σ (.n 267), 1), (σ (.n 271), 1), (σ (.n 275), 1)]⟩ : Fs).perm = vbgP3 S xs := by
    rw [w 2 224 225 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 3 228 229 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 4 232 233 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 5 236 237 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 6 243 244 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 7 247 248 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 8 251 252 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 9 255 256 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 10 262 263 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 11 266 267 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 12 270 271 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms]),
      w 13 274 275 (by omega) (by simp [vbgZAtoms]) (by simp [vbgZAtoms])]
    rfl
  rw [vbgT_eq]
  simp only [chainSpecWords, chainEndState, PermSpec.out, PermSpec.pend, List.map_cons, List.map_nil, hP3]
  refine ⟨fun q hq hu => ?_, by rw [gkSlotS, (vbg_then_spec S xs hl).1]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hu (by rw [vbgU_eq]; simp)).elim
  · exact (hu (by rw [vbgU_eq]; simp)).elim
  · exact (hu (by rw [vbgU_eq]; simp)).elim
  · exact (hu (by rw [vbgU_eq]; simp)).elim
  · exact r0
  · exact (hu (by rw [vbgU_eq]; simp)).elim
  · exact r1
  · exact (hu (by rw [vbgU_eq]; simp)).elim

/-- **The odd arm's Spec words**: its kept coordinate the point row's, its output slot `0`'s state. -/
theorem vbg_else {rd : Reader} {σ : Val} {S : KeccakState} {xs : List E} (hl : 8 ≤ xs.length)
    (hx : ReadsAt rd (σ (.n 1)) xs)
    (hrow : ReadsAt rd (σ (.n 88) * gen ^ 40) ((gkSl S xs 1 0).2.1.point ++ [0]))
    (hat : ∀ a ∈ vbgNAtoms, a.Holds rd σ) :
    (∀ q ∈ chainSpecWords σ (vbgP0 S xs) vbgE, q.1 ∉ gkU fn_idx% «verify_bus_gkr» → σ q.1 = q.2) ∧
    chainEndState σ (vbgP0 S xs) vbgE = gkSlotS S xs 1 0 := by
  have w : ∀ i (s d : ℕ), i < 8 → Atom.load (.n s) (.n 1) i ∈ vbgNAtoms →
      Atom.copy (.n d) (.n s) ∈ vbgNAtoms →
      σ (.n d) = xs.getD i 0 := fun i s d hi h1 h2 => cur_word hx (by omega) (hat _ h1) (hat _ h2)
  have hpt := (vbg_else_spec S xs hl).2
  have r0 : σ (.n 367) = challengeOf (vbgQ2 S xs) := by
    have h := hat (.load (.n 367) (.n 88) 40) (by simp [vbgNAtoms])
    simp only [Atom.Holds] at h
    refine loadHolds_unique h ?_
    have := readsAt_get hrow (k := 0) (by rw [hpt]; simp)
    rw [loadHolds_mul_gen_pow, hpt] at this
    exact this
  have hQ2 : (⟨(⟨vbgP0 S xs, [(σ (.n 331), 1), (σ (.n 335), 1), (σ (.n 339), 1), (σ (.n 343), 1)]⟩ : Fs).perm,
      [(σ (.n 350), 1), (σ (.n 354), 1)]⟩ : Fs).perm = vbgQ2 S xs := by
    rw [w 2 330 331 (by omega) (by simp [vbgNAtoms]) (by simp [vbgNAtoms]),
      w 3 334 335 (by omega) (by simp [vbgNAtoms]) (by simp [vbgNAtoms]),
      w 4 338 339 (by omega) (by simp [vbgNAtoms]) (by simp [vbgNAtoms]),
      w 5 342 343 (by omega) (by simp [vbgNAtoms]) (by simp [vbgNAtoms]),
      w 6 349 350 (by omega) (by simp [vbgNAtoms]) (by simp [vbgNAtoms]),
      w 7 353 354 (by omega) (by simp [vbgNAtoms]) (by simp [vbgNAtoms])]
    rfl
  rw [vbgE_eq]
  simp only [chainSpecWords, chainEndState, PermSpec.out, PermSpec.pend, List.map_cons, List.map_nil, hQ2]
  refine ⟨fun q hq hu => ?_, by rw [gkSlotS, (vbg_else_spec S xs hl).1]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact (hu (by rw [vbgU_eq]; simp)).elim
  · exact (hu (by rw [vbgU_eq]; simp)).elim
  · exact r0
  · exact (hu (by rw [vbgU_eq]; simp)).elim

/-! ## The walk -/

theorem chainEndState_congr {σ σ' : Val} : ∀ (S : KeccakState) (ps : List PermSpec),
    (∀ p ∈ ps, ∀ v ∈ p.msgs, σ' v = σ v) → chainEndState σ' S ps = chainEndState σ S ps
  | _, [], _ => rfl
  | S, p :: ps, h => by
    rw [chainEndState, chainEndState, PermSpec.out_congr (h p List.mem_cons_self) S]
    exact chainEndState_congr _ ps fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem chainEndState_append {σ : Val} : ∀ (S : KeccakState) (ps qs : List PermSpec),
    chainEndState σ S (ps ++ qs) = chainEndState σ (chainEndState σ S ps) qs
  | _, [], _ => rfl
  | S, p :: ps, qs => by rw [List.cons_append, chainEndState, chainEndState, chainEndState_append]

theorem gen_add_one_ne : gen + 1 ≠ 0 := fun h => by
  have := gen_pow_inj (a := 1) (b := 0) (by omega) (by omega)
    ((pow_one gen).trans ((e_add_eq_zero_iff.mp h).trans (pow_zero gen).symm))
  omega

/-- The arm walked at the parity `sh`: straight, allocating and calling nothing. -/
theorem vbg_armW (sh : ℕ) : (if sh = 0 then vbgZ else vbgN).all Stmt.straight = true ∧
    (if sh = 0 then vbgZ else vbgN).filterMap Stmt.allocSz = [] ∧
    (if sh = 0 then vbgZ else vbgN).filterMap Stmt.callS = [] := by
  split
  · exact ⟨vbg_straight.2.1, vbg_allocs.2.1, vbg_calls.2.1⟩
  · exact ⟨vbg_straight.2.2.1, vbg_allocs.2.2.1, vbg_calls.2.2.1⟩

/-- `verify_bus_gkr`'s events on a node whose selector is `g^sh` and branch condition `g^sh + 1`. -/
noncomputable def vbgEvs (σ : Val) (sh : ℕ) : List Memory.Ev :=
  vbgA.flatMap (slEvs σ) ++ .inK (vpv 16) :: ((if sh = 0 then vbgZ else vbgN).flatMap (slEvs σ) ++
    (vbgB.flatMap (slEvs σ) ++ .call (glcLsN sh) vbgDArgs [vpv 21] :: vbgC.flatMap (slEvs σ)))

theorem vbg_walk {σ : Val} {depth : ℕ} (h13 : σ (vpv 13) = gen ^ (depth % 2))
    (h16 : σ (vpv 16) = gen ^ (depth % 2) + 1) :
    walk σ (fn% «verify_bus_gkr»).body = .ret (vbgEvs σ (depth % 2)) vbgRets := by
  obtain ⟨hA, -, -, hBs, hC⟩ := vbg_straight
  have hsel : [fn_idx% «gkr_layers__L0», fn_idx% «gkr_layers__L1»][depth % 2]! = glcLsN (depth % 2) := by
    rcases Nat.mod_two_eq_zero_or_one depth with h | h <;> simp [h, glcLsN]
  rw [vbgEvs, ← hsel, show (fn% «verify_bus_gkr»).body = vbgBody from rfl, vbg_shape]
  refine walk_vbgShape σ hA (vbg_armW _).1 hBs hC ?_ _ _ _ _ (i := depth % 2)
    (by simp only [List.length_cons, List.length_nil]; omega) (by norm_num) (by rw [h13]; exact gen_pow_eq_ofK _)
  rcases Nat.mod_two_eq_zero_or_one depth with h | h
  · left; rw [h16, h, pow_zero]; exact ⟨e_add_self 1, by simp⟩
  · right; rw [h16, h, pow_one]; exact ⟨gen_add_one_ne, by simp⟩

theorem vbg_callsE (σ : Val) (sh : ℕ) : calls (vbgEvs σ sh) =
    [⟨glcLsN sh, vbgDArgs, [vpv 21], true⟩,
      mkCall σ (some (vpv 24), fn_idx% «verify_bus_gkr_loop0», [vpv 25, vprm 2, vprm 3, vpv 23], [])] := by
  obtain ⟨hA, -, -, hBs, hC⟩ := vbg_straight
  obtain ⟨hW, -, hWc⟩ := vbg_armW sh
  rw [vbgEvs, calls_append', calls_inK, calls_append', calls_append', calls_call, (straight_parts σ _ hA).2.2.2,
    (straight_parts σ _ hW).2.2.2, (straight_parts σ _ hBs).2.2.2, (straight_parts σ _ hC).2.2.2, vbg_calls.1, hWc,
    vbg_calls.2.2.2.1, vbg_calls.2.2.2.2]
  rfl

theorem vbg_allocDstsE (σ : Val) (sh : ℕ) : allocDsts (vbgEvs σ sh) =
    [vpv 1, vpv 2, vpv 5, vpv 8, vpv 9, vpv 10, vpv 11, vpv 26] := by
  obtain ⟨hA, -, -, hBs, hC⟩ := vbg_straight
  obtain ⟨hW, hWa, -⟩ := vbg_armW sh
  rw [vbgEvs, allocDsts_append', show ∀ l, allocDsts (.inK (vpv 16) :: l) = allocDsts l from fun _ => rfl,
    allocDsts_append', allocDsts_append',
    show ∀ l, allocDsts (.call (glcLsN sh) vbgDArgs [vpv 21] :: l) = allocDsts l from fun _ => rfl,
    (straight_parts σ _ hA).1, (straight_parts σ _ hW).1, (straight_parts σ _ hBs).1, (straight_parts σ _ hC).1,
    vbg_allocs.1, hWa, vbg_allocs.2.2.2.1, vbg_allocs.2.2.2.2]
  rfl

/-! ## The loop -/

theorem vbgLoop_find : coreProgram.find? vbgLoopName = some (fn% «verify_bus_gkr_loop0») :=
  coreProgram_find?_at (j := idx% «verify_bus_gkr_loop0») rfl

theorem vbgLoop_kin : (∀ g ∈ Stmt.blockCallees (fn% «verify_bus_gkr_loop0»).body, g = vbgLoopName) ∧
    tokBits vbgLoopName = 0 ∧ vbgLoopName ∉ keccakFns := by decide +kernel

/-- **`verify_bus_gkr`'s loop is decorated on its own** over any heap: no token value, no `KECCAK`. -/
theorem vbgLoop_everyIn (rd : Reader) (H : K → KeccakState) :
    coreProgram.EveryIn rd (NodeKH coreProgram guestTk H) (· = vbgLoopName) := by
  intro f hf fn hfn
  subst hf
  rw [vbgLoop_find, Option.some.injEq] at hfn
  subst hfn
  exact ⟨vbgLoop_kin.1, fun σ _ _ _ _ => nodeKH_of_noTok vbgLoop_kin.2.1 vbgLoop_kin.2.2 H σ⟩

/-! ## The node -/

/-- The decoration off the chain: the returned token the last slot's state, the arms' last tokens the root-most
slot's. -/
noncomputable def vbgDflt (S0 S' : KeccakState) (v : V) : KeccakState :=
  if v = .n 414 then S' else if v = .n 299 ∨ v = .n 369 then S0 else zeroState

theorem vbg_toks2 : ∀ sh < 2, (if sh = 0 then V.n 369 else V.n 299) ∉
      (List.range [vbgR ++ vbgArm sh].length).flatMap
      (fun k => chainToks ([vbgR ++ vbgArm sh].getD k [])) ∧
    vbgR.getLast?.map PermSpec.t' = some (.n 107) ∧ (vbgArm sh).head?.map PermSpec.tok = some (.n 107) ∧
    vbgR.head?.map PermSpec.tok = some (.n 0) := by
  decide +kernel

theorem vbg_misc : vbgCond = vpv 16 ∧ vpv 16 ∉ gkU fn_idx% «verify_bus_gkr» ∧
    vpv 1 ∉ gkU fn_idx% «verify_bus_gkr» ∧ vpv 5 ∉ gkU fn_idx% «verify_bus_gkr» ∧
    V.n 221 ∉ gkU fn_idx% «verify_bus_gkr» ∧ V.n 396 ∉ gkU fn_idx% «verify_bus_gkr» ∧
    vprm 2 = .n 2 ∧ vprm 4 = .n 4 ∧ vprm 5 = .n 5 := by
  rw [vbgU_eq]; decide +kernel

theorem head_tok {ps : List PermSpec} {v : V} (h : ps.head?.map PermSpec.tok = some v) {p : PermSpec}
    (hp : p ∈ ps.head?) : p.tok = v := by
  rw [Option.mem_def.mp hp, Option.map_some] at h
  exact Option.some.inj h

/-- **`verify_bus_gkr`'s node, re-chosen, is decorated** over a heap holding the Spec's states at its slots' and
round records' token cells: on an accepting run of the phase, its node facts (`VbgF`), its node valid at its
arguments, its layers' tree of pinned combiners, each layer's re-chosen subtree decorated node by node
(`GlEveryKH`); its token parameter of state `S`, its returned token of the last slot's. -/
theorem vbg_kspecH {rd : Reader} (hfree : rd.free = true) {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) {cur : E} {tl tr : ℕ → E} {b : ℕ} {σ : Val}
    (hF : VbgF depth S xs cur tl tr rd b σ) {bufs : List ℕ} {ks : List Memory.Tree} {fs0 ez tabs stream : E}
    {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_bus_gkr» σ bufs ks).Valid coreProgram rd
      [fs0, cur, gen ^ depth, ez, tabs, stream] rets)
    (hks : ∀ k ∈ ks.head?, k.Every (glQ S xs (depth % 2))) (hlyr : GlEveryKH) {H : K → KeccakState}
    (hHs : ∀ k, SlotIn depth k →
      H (gkSlotCell (ofK (addressOfIndex b)) (depth % 2) k) = gkSlotS S xs (depth % 2) k)
    (hHr : ∀ j y, RecIn depth j y →
      H (gkRecCell (ofK (addressOfIndex (vbgER depth b))) (depth % 2) j y) = gkRecS S xs (depth % 2) j y) :
    ∃ d, ∀ ins outs, ins 0 = S ∧ outs 0 = gkSlotS S xs (depth % 2) (depth / 2) →
      ((Memory.Tree.node fn_idx% «verify_bus_gkr» σ bufs ks).reout gkU
        (gkNu S xs (depth % 2))).KSpec coreProgram guestTk H d ins outs := by
  obtain ⟨hlam, hx, h1, h5, h8, h13, h14, h15, h16, h18, h20, h22, hm⟩ := hF
  obtain ⟨vp1, vp5, vp8, vp13, vp14, vp15, vp16, vp18, vp20, vp22⟩ := vbg_vpv
  obtain ⟨mc, m16, m1, m5, m221, m396, mp2, mp4, mp5⟩ := vbg_misc
  have hsh2 : depth % 2 < 2 := Nat.mod_lt _ (by norm_num)
  set ν := gkNu S xs (depth % 2) with hν
  have hO : outOnly (gkU fn_idx% «verify_bus_gkr») (fn% «verify_bus_gkr») = true := gkU_outOnly _ _ vbg_findK
  have hv' := valid_reout (ν := ν) gkU_outOnly hfree _ hv
  rw [reout_node'] at hv' ⊢
  set σ' := reoutVal gkU ν fn_idx% «verify_bus_gkr» σ with hσ'
  obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hkv⟩ := hv
  rw [vbg_findK, Option.some.injEq] at hf
  subst hf
  have pv : ∀ i (hi : i < 6), σ (.n i) = [fs0, cur, gen ^ depth, ez, tabs, stream].getD i 0 := fun i hi => by
    rw [← hp, vbg_params', List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  have p1 : σ (.n 1) = cur := pv 1 (by norm_num)
  have p2 : σ (.n 2) = gen ^ depth := pv 2 (by norm_num)
  have p4 : σ (.n 4) = tabs := pv 4 (by norm_num)
  have p5 : σ (.n 5) = stream := pv 5 (by norm_num)
  rw [vbg_walk h13 h16, Out.ret.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  have hAat : ∀ a ∈ vbgAAtoms, a.Holds rd σ := fun a ha => hes (.atom a)
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, vbg_atoms_in.1 a ha, List.mem_singleton_self _⟩))
  have hWat : ∀ a, Stmt.atom a ∈ (if depth % 2 = 0 then vbgZ else vbgN) → a.Holds rd σ := fun a ha =>
    hes (.atom a) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨_, ha, List.mem_singleton_self _⟩))))
  obtain ⟨-, h2l, hodd, hsteps, -, -, -, -⟩ := gk_walk hrun
  have hx' : ReadsAt rd (σ (.n 1)) xs := by rw [p1]; exact hx
  have h90 := cur_word hx' (i := 0) (by omega) (hAat (.load (.n 89) (.n 1) 0) (by simp [vbgAAtoms]))
    (hAat (.copy (.n 90) (.n 89)) (by simp [vbgAAtoms]))
  have h95 := cur_word hx' (i := 1) (by omega) (hAat (.load (.n 94) (.n 1) 1) (by simp [vbgAAtoms]))
    (hAat (.copy (.n 95) (.n 94)) (by simp [vbgAAtoms]))
  obtain ⟨hRpin, hRend⟩ := vbg_root h90 h95 hlam
  have e88 : σ (.n 88) = ofK (addressOfIndex (vbgEP depth b)) := vp8 ▸ h8
  -- the arm's words
  have harm : (∀ q ∈ chainSpecWords σ (vbgP0 S xs) (vbgArm (depth % 2)),
      q.1 ∉ gkU fn_idx% «verify_bus_gkr» → σ q.1 = q.2) ∧
      chainEndState σ (vbgP0 S xs) (vbgArm (depth % 2)) = gkSlotS S xs (depth % 2) (1 - depth % 2) := by
    rcases Nat.mod_two_eq_zero_or_one depth with h | h
    · have hl : 14 ≤ xs.length := by
        have := (hsteps 0 (by omega)).1.2.2.2.2.1
        rw [h] at this
        simp [gkD, gkStepAt, gkSl0_off] at this
        omega
      have hrow := vbgLay_row hm (k := 1) (by omega) (by omega)
      rw [h, ← e88] at hrow
      simp only [List.replicate_zero, List.append_nil, Nat.add_zero, Nat.mul_one] at hrow
      rw [h]
      exact vbg_then hl hx' hrow fun a ha => hWat a (by rw [h]; exact vbg_atoms_in.2.1 a ha)
    · have hl : 8 ≤ xs.length := by
        have := (hodd h).1.2.2.2.2.1
        simp [gkOdd, gkStepAt] at this
        omega
      have hrow := vbgLay_row hm (k := 0) (by omega) (by omega)
      rw [h, ← e88] at hrow
      simp only [List.replicate_one, Nat.zero_add, Nat.mul_one] at hrow
      rw [h]
      exact vbg_else hl hx' hrow fun a ha => hWat a (by rw [h]; exact vbg_atoms_in.2.2 a ha)
  -- the chains' data
  have hcell := vbg_cells
  have hso := specOut_two (σ := σ) (S := S) hcell.1 hcell.2.1 hcell.2.2
  have hνeq : ∀ v, ν fn_idx% «verify_bus_gkr» σ v = specOut σ (fun _ => S) [vbgR ++ vbgT, vbgR ++ vbgE] v :=
    fun v => by simp only [hν, gkNu, ↓reduceIte]
  have hcond : σ' vbgCond = gen ^ (depth % 2) + 1 := by rw [mc, hσ', reoutVal_eq m16, h16]
  have hsh0 : σ' vbgCond = 0 → depth % 2 = 0 := fun hc => by
    rw [hcond] at hc
    rcases Nat.mod_two_eq_zero_or_one depth with h | h
    · exact h
    · rw [h, pow_one] at hc; exact absurd hc gen_add_one_ne
  have hsh1 : σ' vbgCond ≠ 0 → depth % 2 = 1 := fun hc => by
    rcases Nat.mod_two_eq_zero_or_one depth with h | h
    · rw [hcond, h, pow_zero] at hc; exact absurd (e_add_self 1) hc
    · exact h
  have hd0 : ChainsData σ' (fun _ => S) vbgChains := by
    have hw0 : specWords σ (fun _ => S) vbgChains = chainSpecWords σ S vbgR ++ [] := by rw [vbg_chains.1]; rfl
    refine chainsData_reoutSub vbg_dataOk.1 (fun q hq _ => ?_) (fun q hq hu => ?_) <;>
      rw [hw0, List.append_nil] at hq
    · rw [hνeq]; exact hso.1 q (by rw [chainSpecWords_append]; exact List.mem_append_left _ hq)
    · exact hRpin q hq hu
  have hdT : σ' vbgCond = 0 → ChainsData σ' (fun _ => vbgP0 S xs) vbgThenChains := fun hc => by
    have h := hsh0 hc
    have hpin := harm.1
    rw [h] at hpin
    have hw0 : specWords σ (fun _ => vbgP0 S xs) vbgThenChains = chainSpecWords σ (vbgP0 S xs) vbgT ++ [] := by
      rw [vbg_chains.2.1]; rfl
    refine chainsData_reoutSub vbg_dataOk.2.1 (fun q hq _ => ?_) (fun q hq hu => ?_) <;>
      rw [hw0, List.append_nil] at hq
    · rw [hνeq]; exact hso.1 q (by rw [chainSpecWords_append, hRend]; exact List.mem_append_right _ hq)
    · exact hpin q hq hu
  have hdE : σ' vbgCond ≠ 0 → ChainsData σ' (fun _ => vbgP0 S xs) vbgElseChains := fun hc => by
    have h := hsh1 hc
    have hpin := harm.1
    rw [h] at hpin
    have hw0 : specWords σ (fun _ => vbgP0 S xs) vbgElseChains = chainSpecWords σ (vbgP0 S xs) vbgE ++ [] := by
      rw [vbg_chains.2.2]; rfl
    refine chainsData_reoutSub vbg_dataOk.2.2 (fun q hq _ => ?_) (fun q hq hu => ?_) <;>
      rw [hw0, List.append_nil] at hq
    · rw [hνeq]; exact hso.2 q (by rw [hRend]; exact hq)
    · exact hpin q hq hu
  -- the decoration
  set S0 := gkSlotS S xs (depth % 2) (1 - depth % 2) with hS0
  set SL := gkSlotS S xs (depth % 2) (depth / 2) with hSL
  set sp := chainsSpOf σ' (fun _ => S) [vbgR ++ vbgArm (depth % 2)] (vbgDflt S0 SL) with hsp_def
  obtain ⟨htn, h414, hhead, hlast⟩ := vbg_toks (depth % 2) hsh2
  obtain ⟨hoff, hRl, hAh, hR0⟩ := vbg_toks2 (depth % 2) hsh2
  have hspA : ChainsSp sp σ' (fun _ => S) [vbgR ++ vbgArm (depth % 2)] := chainsSp_of _ htn
  have hch : ChainSp sp σ' S (vbgR ++ vbgArm (depth % 2)) := (hspA 0 (by simp)).2
  obtain ⟨hcR, hcA⟩ := chainSp_append S _ _ hch
  have s0 : sp (.n 0) = S := chainsSp_head hspA (k := 0) (by simp) hhead
  have hkeep : ∀ cs : List (List PermSpec), dataOk cs (gkU fn_idx% «verify_bus_gkr») = true →
      ∀ ps ∈ cs, ∀ p ∈ ps, ∀ v ∈ p.msgs, σ' v = σ v := fun cs hok ps hps p hp v hv =>
    reoutVal_eq (keep_of_dataOk hok (List.mem_flatten.mpr ⟨ps, hps, hp⟩)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
  have hRend' : chainEndState σ' S vbgR = vbgP0 S xs :=
    (chainEndState_congr S vbgR (hkeep _ vbg_dataOk.1 vbgR (by rw [vbg_chains.1]; simp))).trans hRend
  have s107 : sp (.n 107) = vbgP0 S xs := by
    obtain ⟨p, hp, hpt⟩ := Option.map_eq_some_iff.mp hRl
    rw [← hpt, ← hRend']
    exact chainSp_end hcR hp
  have hsp : ChainsSp sp σ' (fun _ => S) vbgChains := by
    rw [vbg_chains.1]
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨fun p hp => by rw [head_tok hR0 hp]; exact s0, hcR⟩
  have hspArm : ChainsSp sp σ' (fun _ => vbgP0 S xs) [vbgArm (depth % 2)] := by
    intro k hk
    obtain rfl : k = 0 := by simpa using hk
    exact ⟨fun p hp => by rw [head_tok hAh hp]; exact s107, by rw [← hRend']; exact hcA⟩
  have hspT : σ' vbgCond = 0 → ChainsSp sp σ' (fun _ => vbgP0 S xs) vbgThenChains := fun hc => by
    have h := hsh0 hc
    rw [vbg_chains.2.1]
    have := hspArm
    rw [h] at this
    exact this
  have hspE : σ' vbgCond ≠ 0 → ChainsSp sp σ' (fun _ => vbgP0 S xs) vbgElseChains := fun hc => by
    have h := hsh1 hc
    rw [vbg_chains.2.2]
    have := hspArm
    rw [h] at this
    exact this
  have hkn := verify_bus_gkr_knode (tk := guestTk) vbg_keep_guest vbg_tok_guest hd0 hsp hdT hspT hdE hspE
  -- the decoration's values
  have s414 : sp (.n 414) = SL := by rw [hsp_def, chainsSpOf_off _ h414]; simp [vbgDflt]
  have sArm : ∀ x, (x = .n 299 ∨ x = .n 369) → sp x = S0 := by
    have sEnd : sp (if depth % 2 = 0 then .n 299 else .n 369) = S0 := by
      rw [chainsSp_lastE hspA (k := 0) (by simp) hlast]
      show chainEndState σ' S (vbgR ++ vbgArm (depth % 2)) = S0
      rw [chainEndState_append, hRend', ← harm.2]
      refine chainEndState_congr _ _ (hkeep [vbgArm (depth % 2)] ?_ _ List.mem_cons_self)
      rcases Nat.mod_two_eq_zero_or_one depth with h | h <;> rw [h]
      · rw [show [vbgArm 0] = vbgThenChains by rw [vbg_chains.2.1]; rfl]; exact vbg_dataOk.2.1
      · rw [show [vbgArm 1] = vbgElseChains by rw [vbg_chains.2.2]; rfl]; exact vbg_dataOk.2.2
    have sOff : sp (if depth % 2 = 0 then .n 369 else .n 299) = S0 := by
      rw [hsp_def, chainsSpOf_off _ hoff]
      rcases Nat.mod_two_eq_zero_or_one depth with h | h <;> simp [h, vbgDflt]
    intro x hx
    rcases Nat.mod_two_eq_zero_or_one depth with h | h <;> rw [h] at sEnd sOff <;>
      simp only [↓reduceIte, one_ne_zero] at sEnd sOff <;> rcases hx with rfl | rfl <;> assumption
  refine Tree.KSpec.of_nodeP hv' hkn (fun ins outs => ins 0 = S ∧ outs 0 = SL) fun fn' es' vs' hf' hw' => ?_
  rw [vbg_findK, Option.some.injEq] at hf'
  subst hf'
  rw [walk_reout hO, vbg_walk h13 h16, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hat := path_atoms_all (vbg_walk h13 h16) vbg_atoms_tok
  refine ⟨fun ins outs hio => ⟨fun i p hp ht => ?_, fun i p hp ht => ?_⟩, fun x y hx ht => ?_,
    fun x p off hx ht => ?_, fun ck k' hck htk => ?_⟩
  · obtain ⟨rfl, rfl⟩ := tokPos_of vbg_params_tokB hp ht
    rw [s0, hio.1]
  · obtain ⟨rfl, rfl⟩ := tokPos_of vbg_rets_tokB hp ht
    rw [s414, hio.2]
  · have := hat _ hx
    simp only [ht, Bool.not_true] at this
    exact absurd this Bool.false_ne_true
  · have := hat _ hx
    simp only [ht, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, rfl⟩
    · rw [sArm _ (Or.inl rfl), hσ', reoutVal_eq m221, ← vp15, h15, recCell_gen_pow,
        show 6 * (2 - depth % 2) + 0 = 6 * (2 * (1 - depth % 2) + depth % 2) by omega]
      exact (hHs _ ⟨by omega, by omega⟩).symm
    · rw [sArm _ (Or.inr rfl), hσ', reoutVal_eq m221, ← vp15, h15, recCell_gen_pow,
        show 6 * (2 - depth % 2) + 0 = 6 * (2 * (1 - depth % 2) + depth % 2) by omega]
      exact (hHs _ ⟨by omega, by omega⟩).symm
    · rw [s414, hσ', reoutVal_eq m396, ← vp22, h22, recCell_gen_pow,
        show 6 * depth + 0 = 6 * (2 * (depth / 2) + depth % 2) by omega]
      exact (hHs _ ⟨by omega, le_rfl⟩).symm
  · -- the callees
    rw [reoutKids_eq_map, List.zip_map_right] at hck
    obtain ⟨⟨c1, k0⟩, hmem, he⟩ := List.mem_map.mp hck
    simp only [Prod.map, id, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [vbg_callsE] at hkv hmem
    rcases ks with _ | ⟨a, _ | ⟨a', _ | ⟨x, xs'⟩⟩⟩
    · exact hkv.elim
    · exact hkv.2.2.elim
    swap
    · exact hkv.2.2.2.2.elim
    obtain ⟨hna, hva, hna', hva', -⟩ := hkv
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, hk0⟩ | ⟨rfl, hk0⟩ <;> rw [hk0]
    · -- the radix-four layers
      simp only [↓reduceIte] at hva
      simp only [vbgDArgs, List.map_cons, List.map_nil] at hva
      rw [h1, h5, h8, h18, h20, h14, mp2, mp4, mp5, p2, p4, p5] at hva
      have hn4 : (depth - 1) / 2 = 4 * ((depth - 1) / 8) + (depth - 1) / 2 % 4 := by omega
      have hE := gls_every (Φ := NodeKH coreProgram guestTk H) (U := gkU) (ν := ν) hsh2 (Nat.mod_lt _ (by norm_num))
        (fun σ1 => gls_nodeKH hsh2 H σ1) (fun j hj t rets' htn htv htQ => ?_) hna hva (hks a rfl)
      · obtain ⟨d, hd'⟩ := Tree.KSpec.of_localH _ (valid_reout gkU_outOnly hfree a hva) hE
        exact ⟨d, hd' _ _⟩
      · have hjj : j < (depth - 1) / 2 := by omega
        exact hlyr hsh2 (by omega) (vbgLay_glM hrun hx hm hjj) ((gkSl_inv S xs _ _).2 (by omega))
          (hHs _ ⟨by omega, by omega⟩) (fun y hy => hHr j y ⟨hjj, hy⟩) (hHs _ ⟨by omega, by omega⟩)
          htn htv htQ
    · -- the loop
      simp only [mkCall] at htk hna' hva'
      simp only [htk, ↓reduceIte] at hva'
      obtain ⟨d, hd'⟩ := Tree.KSpec.of_localH _ (valid_reout (ν := ν) gkU_outOnly hfree a' hva')
        (every_of_everyIn (vbgLoop_everyIn rd H) _ (valid_reout (ν := ν) gkU_outOnly hfree a' hva')
          (by rw [name_reout]; exact hna'))
      exact ⟨d, hd' _ _⟩

/-! ## Assembly -/

/-- **`verify_bus_gkr`'s tree decorated on its own `HeapBuf` cells**: a partial heap on them, every total heap
extending which decorates `t`, its token parameter of state `S`, its returned token of state `S'`. -/
def VbgKS (S S' : KeccakState) (t : Memory.Tree) : Prop :=
  t.KSpecOnIO coreProgram guestTk (t.BufAddrs coreProgram) (fun ins outs => ins 0 = S ∧ outs 0 = S')

/-- **`verify_bus_gkr`'s node, re-chosen, is decorated on its slots and round records** (`vbgHp`), its token
parameter of state `S`, its returned token of the walk's last state. -/
theorem vbg_ks {rd : Reader} (hfree : rd.free = true) {depth : ℕ} (hd1 : 1 ≤ depth) (hd : depth ≤ 32)
    {S : KeccakState} {xs : List E} {r : E × List E × List E} {sF : Fs}
    (hrun : RunsTo (gkrPhase depth) ⟨S, []⟩ xs r sF) {cur : E} {tl tr : ℕ → E} {b : ℕ} {σ : Val}
    (hF : VbgF depth S xs cur tl tr rd b σ) {ks : List Memory.Tree} {fs0 ez tabs stream : E} {rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) ks).Valid coreProgram rd
      [fs0, cur, gen ^ depth, ez, tabs, stream] rets)
    (hks : ∀ k ∈ ks.head?, k.Every (glQ S xs (depth % 2))) (hlyr : GlEveryKH) :
    VbgKS S sF.state ((Memory.Tree.node fn_idx% «verify_bus_gkr» σ (vbgSizes depth) ks).reout gkU
      (gkNu S xs (depth % 2))) := by
  have hsF : sF.state = gkSlotS S xs (depth % 2) (depth / 2) := by rw [(gk_walk hrun).2.2.2.2.2.1]; rfl
  have hF' := hF
  obtain ⟨-, -, h1, h5, -, h13, -, -, h16, -⟩ := hF'
  obtain ⟨-, -, m1, m5, -⟩ := vbg_misc
  have hO : outOnly (gkU fn_idx% «verify_bus_gkr») (fn% «verify_bus_gkr») = true := gkU_outOnly _ _ vbg_findK
  refine ⟨vbgHp depth S xs (ofK (addressOfIndex b)) (ofK (addressOfIndex (vbgER depth b))), fun A hA => ?_,
    fun H hH => ?_⟩
  · rw [reout_node', bufAddrs_node]
    left
    rw [Memory.events_node (bufs := vbgSizes depth) (kids := Tree.reoutKids gkU (gkNu S xs (depth % 2)) ks) vbg_findK
      (by rw [walk_reout hO]; exact vbg_walk h13 h16), ownBufAddrs, vbg_allocDstsE]
    rcases vbgHp_support hA with ⟨k, hk, rfl⟩ | ⟨j, y, hjy, rfl⟩
    · refine ⟨(vpv 1, 6 * (depth + 2)), by simp [vbgSizes], 6 * (2 * k + depth % 2),
        by have := hk.2; dsimp only; omega, ?_⟩
      rw [reoutVal_eq m1, h1]; rfl
    · refine ⟨(vpv 5, 3 * gkRecCount depth), by simp [vbgSizes], 3 * (gkPos (depth % 2) (j + 1 - depth % 2) + y),
        ?_, ?_⟩
      · rw [gkPos_cnt (Nat.mod_lt _ (by norm_num))]; have := recPos_lt hd hjy; dsimp only; omega
      · rw [reoutVal_eq m5, h5]; rfl
  · obtain ⟨hHs, hHr⟩ := vbgHp_ext hd hH
    obtain ⟨d, hd'⟩ := vbg_kspecH hfree hd1 hd hrun hF hv hks hlyr hHs hHr
    exact ⟨d, fun ins outs h => hd' ins outs ⟨h.1, hsF ▸ h.2⟩⟩

end
end LeanVM.Guest.B1.Tables

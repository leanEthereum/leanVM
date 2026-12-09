/-
  LeanVM.Guest.B1.KeccakGkr.OpenLoopKS

  The opening's loop complete by trees decorated over every heap holding the Spec's states at its records' token
  cells.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.OpenLoopK
public import LeanVM.Guest.B1.KeccakGkr.VkKNode
public import LeanVM.Guest.B1.Common.KSpecHeap
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs
public import LeanVM.Guest.B1.Common.ChainAccs
public import LeanVM.Guest.B1.Common.StAccs
import LeanVM.Guest.B1.KeccakGkr.OpenLoop
import LeanVM.Guest.B1.KeccakGkr.PlainK
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.LowDef
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.B1.Digest.Range
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# The opening's loop, decorated

`verify_keccak` keeps the opening's rounds in records of five words from `OB`, the sponge's token first: record `j`
at `OB + 5 j`. Iteration `j` of `verify_keccak_loop0` loads record `j`'s token, permutes, and stores its output's
token in record `j + 1`. On the Spec's run the token of record `j` names the sponge after the opening's first
`4 + j` rounds (`openState`, `openState_succ`); `openCells` lists these.

`loop0_nodeKH`: an iteration, re-chosen as in `loop0_completeK`, is decorated on its own over every heap holding
`openCells` (`NodeKH`). `loop0_completeKS`: the loop complete by trees of `exKT` decorated over every such heap,
whose accesses read records `0` to `τ - 5` and store the next ones (`loop0_accsE`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

/-- The address of word `j` past the pointer `ptr b`, at offset `off`. -/
theorem ptr_addr (b j off : ℕ) : (ptr b * gen ^ j).limb 0 * addressOfIndex off = addressOfIndex (b + j + off) := by
  rw [ptr_gen_pow, Main.addr_ofK]

/-- The loop's member of `vkChainFns`. -/
noncomputable def loop0Q : ChainFn :=
  ⟨fn_idx% «verify_keccak_loop0», fn% «verify_keccak_loop0», [], vkLoop0Chains, vkLoop0Need⟩

theorem loop0Q_mem : loop0Q ∈ vkChainFns := by
  unfold vkChainFns
  exact List.mem_cons_of_mem _ List.mem_cons_self

theorem loop0_spine : ∀ p ∈ vkLoop0Chains.flatten, p.atom ∈ Bridge.spine (fn% «verify_keccak_loop0»).body := by
  rw [vkLoop0Chains_eq]; decide +kernel

theorem loop0_keep : ∀ v ∈ chainKeep vkLoop0Chains, guestTk fn_idx% «verify_keccak_loop0» v = false := by
  rw [vkLoop0Chains_eq]; decide +kernel

theorem loop0_toks : ∀ v ∈ chainsToks vkLoop0Chains, guestTk fn_idx% «verify_keccak_loop0» v = true := by
  rw [vkLoop0Chains_eq]; decide +kernel

theorem loop0_nodup : (chainsToks vkLoop0Chains).Nodup := by
  rw [vkLoop0Chains_eq]; decide +kernel

theorem loop0_params : ∀ p ∈ (fn% «verify_keccak_loop0»).params, guestTk fn_idx% «verify_keccak_loop0» p = false := by
  decide +kernel

theorem loop0_tokLoads : tokLoads (guestTk fn_idx% «verify_keccak_loop0») (fn% «verify_keccak_loop0»).body =
    [(.n 11, .n 10, 0), (.n 24, .n 10, 5)] := by
  decide +kernel

theorem loop0_tokCopies : tokCopies (guestTk fn_idx% «verify_keccak_loop0») (fn% «verify_keccak_loop0»).body = [] := by
  decide +kernel

theorem loop0_muls : [Atom.mul (.n 7) (.n 0) (.n 0), .mul (.n 8) (.n 7) (.n 7), .mul (.n 9) (.n 8) (.n 0),
    .mul (.n 10) (.n 2) (.n 9)].all (fun a => (Bridge.spine (fn% «verify_keccak_loop0»).body).contains a) = true := by
  decide +kernel

/-- **An iteration's record pointer**: `p · c^5` at the counter `c`. -/
theorem loop0_rec {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «verify_keccak_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    σ (.n 10) = σ (.n 2) * σ (.n 0) ^ 5 := by
  have hm := List.all_eq_true.mp loop0_muls
  have hh : ∀ a ∈ [Atom.mul (.n 7) (.n 0) (.n 0), .mul (.n 8) (.n 7) (.n 7), .mul (.n 9) (.n 8) (.n 0),
      .mul (.n 10) (.n 2) (.n 9)], a.Holds rd σ := fun a ha =>
    hes (.atom a) (Bridge.spine_on_path _ hw a (List.contains_iff_mem.mp (hm a ha)))
  have e7 := hh (.mul (.n 7) (.n 0) (.n 0)) (by simp)
  have e8 := hh (.mul (.n 8) (.n 7) (.n 7)) (by simp)
  have e9 := hh (.mul (.n 9) (.n 8) (.n 0)) (by simp)
  have e10 := hh (.mul (.n 10) (.n 2) (.n 9)) (by simp)
  simp only [Atom.Holds] at e7 e8 e9 e10
  rw [e10, e9, e8, e7]
  ring

namespace VkData

variable {D : VkData}

/-- **The opening's records' token cells**: record `j`'s at `OB + 5 j`, at the sponge after the opening's first
`4 + j` rounds, for `j ≤ τ - 4`. -/
noncomputable def openCells (D : VkData) (OB : ℕ) : List (K × KeccakState) :=
  (List.range (D.τ - 3)).map fun j => (addressOfIndex (OB + 5 * j), D.openState j)

/-- **Round `4 + j` of the opening**: the sponge after it is the permutation of the one before, its two stream
words waiting. -/
theorem openState_succ (h : D.Ok) {j : ℕ} (hj : 4 + j < D.τ + 6) :
    D.openState (j + 1) = (⟨D.openState j, [((D.ms.getD (4 + j) (0, 0)).1, dsObserve),
      ((D.ms.getD (4 + j) (0, 0)).2, dsObserve)]⟩ : Fs).perm := by
  have hml := ms_length h
  have e1 : D.ms.take (4 + j + 1) = D.ms.take (4 + j) ++ [D.ms.getD (4 + j) (0, 0)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  have hne : D.ms.take (4 + j) ≠ [] := by
    intro he
    have hl := congrArg List.length he
    simp only [List.length_take, List.length_nil] at hl
    omega
  have hp := plainRun_pend (D.ms.take (4 + j)) D.v0 D.g.2 (Or.inr hne)
  unfold openState
  rw [show 4 + (j + 1) = 4 + j + 1 by omega, e1, plainRun_append]
  generalize plainRun (D.ms.take (4 + j)) D.v0 D.g.2 = r at hp ⊢
  generalize D.ms.getD (4 + j) (0, 0) = m
  obtain ⟨c0, c2⟩ := m
  dsimp only
  rw [plainRun_one hp]

/-- **An iteration is decorated on its own** over every heap holding `openCells`, once re-chosen. -/
theorem loop0_nodeKH (h : D.Ok) {rd : Reader} {OB curE rhoE zvE LB : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) {j : ℕ} (hj : j < D.τ - 4) {σ : Val} {es : List Memory.Ev} {vs : List V}
    (h0 : σ (.n 0) = gen ^ j) (h2 : σ (.n 2) = ptr OB) (h4 : σ (.n 4) = ptr zvE * gen ^ 4)
    (hw : walk σ (fn% «verify_keccak_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ)
    {H : K → KeccakState} (hH : ∀ q ∈ D.openCells OB, H q.1 = q.2) :
    NodeKH coreProgram guestTk H fn_idx% «verify_keccak_loop0»
      (reoutVal loop0U D.loop0Nu fn_idx% «verify_keccak_loop0» σ) := by
  have hτ := h.1
  have hτ2 := h.2.1
  have hlt : j < 2 ^ 64 - 1 := by omega
  set σr := reoutVal loop0U D.loop0Nu fn_idx% «verify_keccak_loop0» σ with hσr
  have hU : ∀ k, k ≠ 23 → σr (.n k) = σ (.n k) := fun k hk =>
    reoutVal_eq (by simp [loop0U, hk])
  -- the scalars the permutation absorbs
  obtain ⟨l12, l14, l17, -, -, -⟩ := loop0_facts hw hes
  obtain ⟨m1, m2, m3, -⟩ := D.open_words_at h hm hj
  rw [h2, h0] at l12
  have v12 := loadHolds_unique l12 m1
  rw [v12] at l14 l17
  have v14 := loadHolds_unique l14 m2
  have v17 := loadHolds_unique l17 m3
  have hS0 : D.loop0S σ 0 = D.openState j := by simp only [loop0S, h0, Memory.logG_gen_pow hlt]
  have hout : loop0P.out σr (D.openState j) = D.openState (j + 1) := by
    rw [D.openState_succ h (by omega)]
    simp only [PermSpec.out, PermSpec.pend, loop0P, List.map_cons, List.map_nil, hU 14 (by omega),
      hU 17 (by omega), v14, v17]
    rfl
  have h10 : σr (.n 10) = ptr OB * gen ^ (5 * j) := by
    rw [hU 10 (by omega), loop0_rec hw hes, h2, h0, ← pow_mul, mul_comm j 5]
  refine ⟨spOf (chainsSpL σr (D.loop0S σ) 0 vkLoop0Chains) (fun _ => zeroState),
    KNode.of_chainFn (q := loop0Q) loop0Q_mem (by decide +kernel) loop0_spine loop0_keep loop0_toks
      (fun _ ha => absurd ha List.not_mem_nil) (fun _ _ ha => absurd ha List.not_mem_nil)
      (D.loop0_cd h hm hj h0 h2 h4 hw hes) (chainsSp_spOf loop0_nodup _), ?_⟩
  intro fn es' vs' hf hw'
  rw [find_openLoop, Option.some.injEq] at hf
  subst hf
  have hw'' := hw'
  rw [loop0_body_eq, walk_straight σr [] _ loop0_straight, Out.ret.injEq] at hw''
  obtain ⟨-, rfl⟩ := hw''
  refine ⟨loop0_params, fun _ h => absurd h List.not_mem_nil, fun x y hx ht => ?_, fun x p off hx ht => ?_⟩
  · have := mem_tokCopies hw' hx ht
    rw [loop0_tokCopies] at this
    exact absurd this List.not_mem_nil
  · have := mem_tokLoads hw' hx ht
    rw [loop0_tokLoads] at this
    have hsp : chainsSpL σr (D.loop0S σ) 0 vkLoop0Chains =
        [(.n 11, D.openState j), (.n 24, D.openState (j + 1))] := by
      rw [vkLoop0Chains_eq]
      simp only [chainsSpL, chainSpL, List.head?_cons, Option.map_some, Option.toList_some, hS0, hout,
        List.cons_append, List.append_nil]
      rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have hq : H (addressOfIndex (OB + 5 * j)) = D.openState j := hH _ (List.mem_map.mpr
        ⟨j, List.mem_range.mpr (by omega), rfl⟩)
      rw [h10, ptr_addr, hsp, show OB + 5 * j + 0 = OB + 5 * j from rfl, hq]
      simp only [spOf, List.lookup, beq_self_eq_true, Option.getD_some]
    · have hq : H (addressOfIndex (OB + 5 * (j + 1))) = D.openState (j + 1) := hH _ (List.mem_map.mpr
        ⟨j + 1, List.mem_range.mpr (by omega), rfl⟩)
      rw [h10, ptr_addr, hsp, show OB + 5 * j + 5 = OB + 5 * (j + 1) by ring, hq]
      have hne : (V.n 24 == V.n 11) = false := by decide
      simp only [spOf, List.lookup, hne, beq_self_eq_true, Option.getD_some]

/-- **Every iteration is decorated on its own**, and stores its next record's token: the loop's tree from
iteration `j` on, `d + 1` iterations left, re-chosen. -/
theorem loop0_everyKH (h : D.Ok) {rd : Reader} {OB curE rhoE zvE tbE LB : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) {H : K → KeccakState} (hH : ∀ q ∈ D.openCells OB, H q.1 = q.2) :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.τ - 4 → t.name = fn_idx% «verify_keccak_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB,
        ptr rhoE * gen ^ 4] rets → (t.reout loop0U D.loop0Nu).Every (NodeKH coreProgram guestTk H) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [find_openLoop, Option.some.injEq] at hf
    subst hf
    rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hp
    have hkh := D.loop0_nodeKH h hm (j := j) (by omega) p0 p2 p4 hw hes hH
    obtain ⟨-, -, -, -, e47, e49⟩ := loop0_facts hw hes
    have hw' := hw
    rw [loop0_body_eq, walk_straight σ [] _ loop0_straight, Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ loop0_straight).2.2.2, loop0_callS] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    rw [reout_node', Tree.every_node]
    refine ⟨hkh, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Tree.reoutKids, Tree.reoutKids, Tree.EveryKids, Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h47 : σ (.n 47) = 0
      · simp only [h47, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        rw [reout_phantom]
        exact Tree.every_phantom
      · simp only [h47, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e49, p0, ← pow_succ, p1, p2, p3, p4, p5, p6] at hkv
        first
          | exact ih (j + 1) k (by omega) hkn hkv
          | exact absurd (by rw [e47, p0, p1]; exact loop_last (by omega)) h47
    · exact hk.2.2.elim

theorem loop0_store24 : (Bridge.spine (fn% «verify_keccak_loop0»).body).contains (.load (.n 24) (.n 10) 5) = true := by
  decide +kernel

theorem loop0_tk24 : guestTk fn_idx% «verify_keccak_loop0» (.n 24) = true := by decide +kernel

/-- **An iteration stores its next record's token**, once re-chosen: at the counter `g^j`, record `j + 1`. -/
theorem loop0_node_store {rd : Reader} (hfree : rd.free = true) {OB j : ℕ} {σ : Val} {bufs : List ℕ}
    {kids : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_keccak_loop0» σ bufs kids).Valid coreProgram rd args rets)
    (h0 : σ (.n 0) = gen ^ j) (h2 : σ (.n 2) = ptr OB) :
    ∃ b, (b, addressOfIndex (OB + 5 * (j + 1))) ∈
      ((Memory.Tree.node fn_idx% «verify_keccak_loop0» σ bufs kids).reout loop0U D.loop0Nu).accs coreProgram
        guestTk := by
  have hvr := valid_reout loop0U_outOnly hfree _ hv (ν := D.loop0Nu)
  rw [reout_node'] at hvr ⊢
  obtain ⟨fn', hf', -, es', vs', hw', -, hes', -⟩ := id hvr
  rw [find_openLoop, Option.some.injEq] at hf'
  subst hf'
  have hl : Ev.atom (.load (.n 24) (.n 10) 5) ∈ es' :=
    Bridge.spine_on_path _ hw' _ (List.contains_iff_mem.mp loop0_store24)
  obtain ⟨b, hb⟩ := mem_accs_of_load (P := coreProgram) (tk := guestTk) hvr .refl find_openLoop hw' hl loop0_tk24
  refine ⟨b, ?_⟩
  have h10 : reoutVal loop0U D.loop0Nu fn_idx% «verify_keccak_loop0» σ (.n 10) = ptr OB * gen ^ (5 * j) := by
    rw [loop0_rec hw' hes', reoutVal_eq (by simp [loop0U]), reoutVal_eq (by simp [loop0U]), h2, h0, ← pow_mul,
      mul_comm j 5]
  rw [ldAddr, h10, ptr_addr] at hb
  rwa [show OB + 5 * (j + 1) = OB + 5 * j + 5 by ring]

/-- **Every iteration stores its next record's token**: the loop's tree from iteration `j` on, `d + 1` iterations
left, re-chosen, accesses records `j + 1` to `j + d + 1`. -/
theorem loop0_accs (h : D.Ok) {rd : Reader} (hfree : rd.free = true) {OB tbE zvE LB rhoE : ℕ} :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.τ - 4 → t.name = fn_idx% «verify_keccak_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB,
        ptr rhoE * gen ^ 4] rets → ∀ i, j ≤ i → i ≤ j + d →
        ∃ b, (b, addressOfIndex (OB + 5 * (i + 1))) ∈ (t.reout loop0U D.loop0Nu).accs coreProgram guestTk := by
  have hτ := h.1
  have hτ2 := h.2.1
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv i hji hid
    have hv0 := hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [find_openLoop, Option.some.injEq] at hf
    subst hf
    rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hp
    rcases Nat.eq_or_lt_of_le hji with rfl | hlt
    · exact loop0_node_store hfree hv0 p0 p2
  · omega
  · obtain ⟨-, -, -, -, e47, e49⟩ := loop0_facts hw hes
    have hw' := hw
    rw [loop0_body_eq, walk_straight σ [] _ loop0_straight, Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ loop0_straight).2.2.2, loop0_callS] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      by_cases h47 : σ (.n 47) = 0
      · exfalso
        rw [e47, p0, p1, ← pow_succ] at h47
        have := Digest.gen_pow_inj' (a := j + 1) (b := D.τ - 4) (by omega) (by omega) (Value.e_add_eq_zero_iff.mp h47)
        omega
      · simp only [h47, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e49, p0, ← pow_succ, p1, p2, p3, p4, p5, p6] at hkv
        obtain ⟨b, hb⟩ := ih (j + 1) k (by omega) hkn hkv i (by omega) (by omega)
        have hvr := valid_reout loop0U_outOnly hfree _ hv0 (ν := D.loop0Nu)
        rw [reout_node'] at hvr ⊢
        obtain ⟨L1, L2, e⟩ := accs_sub (P := coreProgram) (tk := guestTk)
          (Tree.Sub.kid (k := k.reout loop0U D.loop0Nu) (by rw [Tree.reoutKids]; exact List.mem_cons_self)
            .refl) hvr
        exact ⟨b, by rw [e]; exact List.mem_append_left _ (List.mem_append_right _ hb)⟩
    · exact hk.2.2.elim

theorem loop0_stAccs : stAccs (guestTk fn_idx% «verify_keccak_loop0»)
    ((fn% «verify_keccak_loop0»).params.filter (guestTk fn_idx% «verify_keccak_loop0»)) (openPre ++ [loop0Call]) =
      [some (false, .n 10, 0), some (true, .n 10, 5), none] := by
  decide +kernel

/-- **The loop's accesses from iteration `j` on**, `d + 1` iterations left, re-chosen: each reads its record and
stores the next. -/
theorem loop0_accsE (h : D.Ok) {rd : Reader} {OB tbE zvE LB rhoE : ℕ} :
    ∀ (d j : ℕ) (t : Tree) {rets : List E}, j + d + 1 = D.τ - 4 → t.name = fn_idx% «verify_keccak_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB,
        ptr rhoE * gen ^ 4] rets →
      (t.reout loop0U D.loop0Nu).accs coreProgram guestTk =
        rndAccs (fun i ↦ addressOfIndex (OB + 5 * i)) j (d + 1) := by
  have hτ := h.1
  have hτ2 := h.2.1
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Tree.name] at hn
    subst hn
    rw [find_openLoop, Option.some.injEq] at hf
    subst hf
    rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hp
    obtain ⟨-, -, -, -, e47, e49⟩ := loop0_facts hw hes
    have h10 : σ (.n 10) = ptr OB * gen ^ (5 * j) := by
      rw [loop0_rec hw hes, p2, p0, ← pow_mul, mul_comm j 5]
    have hacc : ∀ k : Tree, ((Memory.Tree.node fn_idx% «verify_keccak_loop0» σ bufs [k]).reout loop0U
        D.loop0Nu).accs coreProgram guestTk = (false, addressOfIndex (OB + 5 * j)) ::
          (true, addressOfIndex (OB + 5 * (j + 1))) :: (k.reout loop0U D.loop0Nu).accs coreProgram guestTk :=
        fun k ↦ by
      rw [reout_node', accs_straight find_openLoop loop0_body_eq loop0_straight, loop0_stAccs,
        reoutKids_eq_map, List.map_cons, List.map_nil, accsKids_cons, Tree.accsKids]
      simp only [expandAccs, ldAddr, reoutVal_eq (show V.n 10 ∉ loop0U fn_idx% «verify_keccak_loop0» by
        simp [loop0U]), h10, ptr_addr, Nat.add_zero, List.append_nil, show OB + 5 * j + 5 = OB + 5 * (j + 1) by ring]
    have hw' := hw
    rw [loop0_body_eq, walk_straight σ [] _ loop0_straight, Out.ret.injEq] at hw'
    obtain ⟨rfl, -⟩ := hw'
    rw [(straight_parts σ _ loop0_straight).2.2.2, loop0_callS] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [hacc k, rndAccs_succ]
      by_cases h47 : σ (.n 47) = 0
      · first
          | (exfalso
             rw [e47, p0, p1, ← pow_succ] at h47
             have := Digest.gen_pow_inj' (a := j + 1) (b := D.τ - 4) (by omega) (by omega)
               (Value.e_add_eq_zero_iff.mp h47)
             omega)
          | (simp only [h47, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
             obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
             simp only [reout_phantom, accs_phantom, rndAccs])
      · simp only [h47, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e49, p0, ← pow_succ, p1, p2, p3, p4, p5, p6] at hkv
        first
          | rw [ih (j + 1) k (by omega) hkn hkv]
          | (exfalso
             exact h47 (by rw [e47, p0, p1]; exact loop_last (by omega)))
    · exact hk.2.2.elim

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The opening's loop, complete** (`loop0_completeK`), by trees decorated over every heap holding `openCells`,
whose accesses store records `1` to `τ - 4`. -/
theorem loop0_completeKS (h : D.Ok) {KC : ℕ}
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (κ OB curE rhoE zvE tbE LB : ℕ) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak_loop0»
      [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
        (LB, (D.layer 11).chs (firstOf 11))]
      [1, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB, ptr rhoE * gen ^ 4]
      (Returns []) (fun rd t => exKT rd t ∧ t.KSpecHs coreProgram guestTk (D.openCells OB) (fun _ _ => True) ∧
        (∀ i < D.τ - 4, ∃ b, (b, addressOfIndex (OB + 5 * (i + 1))) ∈ t.accs coreProgram guestTk) ∧
        t.val (.n 2) = ptr OB ∧
        t.accs coreProgram guestTk = rndAccs (fun i ↦ addressOfIndex (OB + 5 * i)) 0 (D.τ - 4))
      ((D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop0») := by
  have hτ := h.1
  refine (D.loop0_complete (cert := cert) h hC κ OB curE rhoE zvE tbE LB).reout (U := loop0U) (ν := D.loop0Nu)
    loop0U_outOnly fun rd t rets hl hm hn hv hT => ⟨⟨exT_reout loop0U_outOnly hT,
      D.loop0_every h hm (D.τ - 5) 0 t (by omega) hn (by rw [pow_zero]; exact hv)⟩, fun H hH => ?_, fun i hi => ?_,
      ?_, ?_⟩
  · obtain ⟨d, hd⟩ := Tree.KSpec.of_localH _ (valid_reout loop0U_outOnly hl.free_eq t hv)
      (D.loop0_everyKH h hm hH (D.τ - 5) 0 t (by omega) hn (by rw [pow_zero]; exact hv))
    exact ⟨d, fun ins outs _ => hd ins outs⟩
  · exact D.loop0_accs h hl.free_eq (D.τ - 5) 0 t (by omega) hn (by rw [pow_zero]; exact hv) i (by omega)
      (by omega)
  · cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids =>
      obtain ⟨fn, hf, hp, -⟩ := hv
      simp only [Tree.name] at hn
      subst hn
      rw [find_openLoop, Option.some.injEq] at hf
      subst hf
      rw [show (fn% «verify_keccak_loop0»).params = (List.range 7).map V.n from rfl] at hp
      simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.cons_append, List.cons.injEq] at hp
      rw [reout_node']
      exact (reoutVal_eq (by simp [loop0U])).trans hp.2.2.1
  · have e := D.loop0_accsE h (rd := rd) (D.τ - 5) 0 t (by omega) hn (by rw [pow_zero]; exact hv)
    rwa [show D.τ - 5 + 1 = D.τ - 4 by omega] at e

end VkData

end
end LeanVM.Guest.B1.VerifySub

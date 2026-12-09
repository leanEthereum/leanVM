/-
  LeanVM.Guest.B1.KeccakGkr.VkKS

  `verify_keccak` complete by trees decorated on the token cells of its and its layers' records, from the state its
  token parameter names to the one its returned token names, owning their token accesses.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerKS
import LeanVM.Guest.B1.KeccakGkr.LayerPlainK
public import LeanVM.Guest.B1.KeccakGkr.OpenLoopKS
public import LeanVM.Guest.B1.KeccakGkr.VkCWK
public import LeanVM.Guest.B1.KeccakGkr.PlainK
public import LeanVM.Guest.B1.KeccakGkr.VkT
public import LeanVM.Guest.B1.KeccakGkr.VkPlace
public import LeanVM.Guest.B1.KeccakGkr.VkOblK
public import LeanVM.Guest.B1.Common.KSpecBridge
public import LeanVM.Guest.B1.Common.StaticAccs
public import LeanVM.Guest.B1.Common.MonoP
public import LeanVM.Guest.Memory.RetokOwnParts
import LeanVM.Guest.B1.KeccakGkr.VkBody
import LeanVM.Guest.B1.KeccakGkr.VkKidsK
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Run
import LeanVM.Guest.B1.Exact.VkExact
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Common.KSpecLocal
import LeanVM.Guest.B1.KeccakGkr.VkCWEK
import LeanVM.Guest.B1.KeccakGkr.VkObl
import LeanVM.Guest.Bridge.Pair
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Guest.B1.KeccakGkr.VkPHead
import LeanVM.Guest.B1.KeccakGkr.VkPSteps
import LeanVM.Guest.B1.KeccakGkr.VkPOpen
import LeanVM.Guest.B1.KeccakGkr.VkPSlices
import LeanVM.Guest.B1.KeccakGkr.VkPFin
import LeanVM.Guest.B2C.Cells
import LeanVM.Parameters.Generator

/-!
# `verify_keccak`, decorated

The Spec's states its tokens name: its parameter `D.S`; the segment's permutation `D.s0.perm`, which layer `0`
continues; layer `k`'s return, which layer `k + 1` continues (`layer_succ_S`), the last's `D.L.2.state`
(`L_state`); the batch's squeeze `D.L.2.perm = D.g.2.state` (`g_state`), which the pack's plain rounds continue to
the opening's record `0` (`plain4_out`); the record `τ - 4`, which the slot's plain rounds continue to `D.P.2.2`
(`plain6_in`, `plain6_out`); the slices' permutations to `D.sF.perm`, the returned token's.

Its token accesses are its layers' (each owning its records), the store of its records' first token, its loop's
(each iteration reading a record and storing the next) and the read of its last record (`vk_sItems`, `vk_kt`); the
layers' `HeapBuf`s and its records' lie apart at any frame pointer (`kids_bufAddrs_pairwise_win`,
`own_kids_bufAddrs_apart_win`), so it owns them (`tokOwn_of_parts`) and the records' states agree where their cells
meet, which gives spec states on the cells it accesses (`VkKT`, `verify_keccak_completeAtBKT_fs`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Guest.EndExec LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

namespace LayerData

variable {D : LayerData} {first : ℕ}

/-- **The layer's squeeze of `β` leaves `layerOut`.** -/
theorem beta_state (hpm : D.packMsgs.length = D.y) :
    (layerBeta D.c (D.s0 first) D.product D.nonce D.packMsgs D.localMsgs D.t).2.state = D.layerOut first := by
  rw [layerBeta, ← loc, (loc_chain hpm).2, absorbAll_short _ _ _ (by simp), layerOut, ps1, chainLast_append]
  rfl

end LayerData

/-- **`verify_keccak`'s body against its decoration**, checked by the kernel. -/
theorem vk_kernel :
    (∀ p ∈ vkChains.flatten, p.atom ∈ Bridge.spine vkT) ∧
    (∀ v ∈ chainKeep vkChains, guestTk fn_idx% «verify_keccak» v = false) ∧
    (∀ v ∈ chainsToks vkChains, guestTk fn_idx% «verify_keccak» v = true) ∧ (chainsToks vkChains).Nodup ∧
    (∀ v ∈ [V.n 3338, .n 644, .n 684] ++ (List.range 11).map (fun s ↦ (VkData.stepRets s).headD default),
      v ∉ chainsToks vkChains) ∧
    ([V.n 3338, .n 644, .n 684] ++ (List.range 11).map (fun s ↦ (VkData.stepRets s).headD default)).Nodup ∧
    (∀ i ∈ List.range 11, guestTk fn_idx% «verify_keccak» (.n (i + 1)) = false) ∧
    guestTk fn_idx% «verify_keccak» (.n 3341) = false ∧
    tokLoads (guestTk fn_idx% «verify_keccak») vkT = [(.n 644, .n 54, 0), (.n 684, .n 682, 0)] ∧
    tokCopies (guestTk fn_idx% «verify_keccak») vkT = [(.n 3338, .n 929)] ∧
    (Bridge.spine vkT).contains (.load (.n 644) (.n 54) 0) = true ∧ guestTk fn_idx% «verify_keccak» (.n 644) = true ∧
    vkChains.map (·.head?.map PermSpec.tok) = [some (.n 0), some (.n 634), some (.n 687)] ∧
    vkChains.map (·.getLast?.map PermSpec.t') = [some (.n 65), some (.n 638), some (.n 929)] ∧
    (VkData.stepArgs 0).headD default = .n 65 ∧
    (∀ s ∈ List.range 11, (VkData.stepArgs (s + 1)).headD default = (VkData.stepRets s).headD default) ∧
    (VkData.stepRets 11).headD default = .n 634 := by
  decide +kernel

namespace VkData

variable {D : VkData}

/-- Layer `0` continues the segment's permutation. -/
theorem layer0_S : (D.layer 0).S = D.s0.perm := by
  simp only [layer, chain, List.take_zero, chainEnd, S0, q]
  rfl

/-- **Layer `k + 1` continues layer `k`'s return.** -/
theorem layer_succ_S (h : D.Ok) {k : ℕ} (hk : k < 12) :
    (D.chain (k + 1)).2.state = (D.layer k).layerOut (firstOf k) := by
  rw [D.layer_succ h hk]
  exact LayerData.beta_state (D.layer_ok h hk).pack_len

/-- The layers leave layer `11`'s return. -/
theorem L_state (h : D.Ok) : D.L.2.state = (D.layer 11).layerOut (firstOf 11) := by
  rw [L_eq h]; exact D.layer_succ_S h (by norm_num)

/-- The batch's squeeze permutes the layers' sponge. -/
theorem g_state (h : D.Ok) : D.g.2.state = D.L.2.perm := by
  have hp := L_pend h
  unfold g
  generalize D.L.2 = s at hp ⊢
  obtain ⟨S, p⟩ := s
  subst hp
  rfl

/-- The pack's plain rounds end at the opening's record `0`. -/
theorem plain4_out (h : D.Ok) : prP (D.ms.take 4) D.v0 D.g.2 3 = D.openState 0 := by
  have hml := ms_length h
  have hτ := h.1
  have hs : D.g.2.pend = [] := rfl
  have e := prSt_succ (ms := D.ms.take 4) (j := 3) (by simp; omega) D.v0 hs
  have e' : prP (D.ms.take 4) D.v0 D.g.2 3 = (prSt (D.ms.take 4) D.v0 D.g.2 4).state := by rw [e]
  rw [e', openState, prSt, List.take_take, Nat.min_self]

/-- The slot's plain rounds start at the opening's record `τ - 4`. -/
theorem plain6_in (h : D.Ok) : (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2.state = D.openState (D.τ - 4) := by
  have hτ := h.1
  rw [openState, show 4 + (D.τ - 4) = D.τ by omega]

/-- The slot's plain rounds end at the opening's last sponge. -/
theorem plain6_out (h : D.Ok) :
    prP (D.ms.drop D.τ) (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1 (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 5 =
      D.P.2.2.state := by
  have hml := ms_length h
  have hτ := h.1
  have e := prSt_succ (ms := D.ms.drop D.τ) (j := 5) (by simp; omega) (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1
    (plainRun_pend_nil (D.ms.take D.τ) D.v0 D.g.2 rfl)
  have e' : prP (D.ms.drop D.τ) (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1 (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 5 =
      (prSt (D.ms.drop D.τ) (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1
        (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 6).state := by rw [e]
  rw [e', prSt, List.take_of_length_le (by simp; omega), run_split D.τ]

/-- The decoration's states of its other tokens: the returned one, the opening's two records' reads, each layer's
return but the last. -/
noncomputable def vkBaseL (D : VkData) : List (V × KeccakState) :=
  [(.n 3338, D.sF.perm), (.n 644, D.openState 0), (.n 684, D.openState (D.τ - 4))] ++
    (List.range 11).map fun s ↦ ((stepRets s).headD default, (D.chain (s + 1)).2.state)

/-- **The slices' chain ends at the state after the slices.** -/
theorem slSt_chain : ∀ (n : ℕ), chainLast (D.slSt 0) ((List.range n).map D.slGrp) = D.slSt n
  | 0 => by simp [chainLast, chainOuts]
  | n + 1 => by
    rw [List.range_succ, List.map_append, chainLast_append, slSt_chain n]
    simp [chainLast, chainOuts, slSt]

/-- **The permutations' scalars on the honest valuation**: the segment's `in_value`, none for the batch's, the
slices four at a time. -/
theorem vk_pends (h : D.Ok) {P : VkPlace} {rd : Reader} (hm : MemL rd (D.VL P)) :
    vkChains.map (·.map (PermSpec.pend (D.val P rd))) =
      [[[(D.inv, dsObserve)]], [[]], (List.range 16).map D.slGrp] := by
  obtain ⟨c0, c1, c2, hv, k0, k1, k2⟩ := vkChains_split
  rw [hv]
  have hp : ∀ c : List PermSpec, c.map (PermSpec.pend (D.val P rd)) =
      (c.map pkey).map fun k ↦ k.1.map fun q ↦ (D.val P rd q.1, q.2) := fun c ↦ by
    rw [List.map_map]; exact List.map_congr_left fun p _ ↦ pend_key _ p
  have g55 : Fwd.Good rd vkSt (D.orc P) (D.val P rd) (.copy (.n 55) (.n 5)) :=
    val_good (s := .atom (.copy (.n 55) (.n 5)))
      (mem_vkT_head (by simp only [vkHeadT, List.mem_append]; exact Or.inr (by simp [vkSegT, fsPackT]))) rfl
  have e55 : D.val P rd (.n 55) = D.inv := g55.trans val_5
  simp only [List.map_cons, List.map_nil]
  rw [hp c0, hp c1, hp c2, k0, k1, k2]
  simp only [List.map_cons, List.map_nil, List.map_map, e55, List.cons.injEq, and_true, true_and]
  refine List.map_congr_left fun g hg ↦ ?_
  have hg := List.mem_range.mp hg
  simp only [Function.comp, slGrp, slKey, List.map_map]
  refine List.map_congr_left fun j hj ↦ ?_
  have hj := List.mem_range.mp hj
  simp only [Function.comp, Prod.mk.injEq, and_true]
  exact val_slice_cell h hm (by omega)

/-! ## The callees' predicates -/

/-- **Callee `i`'s predicate**: a layer's trees decorated from its sponge to its return, owning their accesses; the
pack's plain rounds' from the batch's squeeze to record `0`, accessing nothing; the opening's loop's over its records
from `OB`, reading each and storing the next; the slot's plain rounds' from record `τ - 4` to the opening's last
sponge, accessing nothing. -/
noncomputable def vkTk (D : VkData) (OB : ℕ) (i : ℕ) : Reader → Tree → Prop :=
  if i < 12 then fun rd t ↦ exKT rd t ∧
    KSpecOwnC (fun ins outs ↦ ins 0 = (D.layer i).S ∧ outs 0 = (D.layer i).layerOut (firstOf i)) t ∧
    t.TokOwn coreProgram guestTk
  else if i = 12 then fun rd t ↦ exKT rd t ∧ t.KSpecHs coreProgram guestTk []
    (fun ins outs ↦ ins 0 = D.g.2.state ∧ outs 0 = prP (D.ms.take 4) D.v0 D.g.2 3) ∧ t.accs coreProgram guestTk = []
  else if i = 13 then fun rd t ↦ exKT rd t ∧ t.KSpecHs coreProgram guestTk (D.openCells OB) (fun _ _ ↦ True) ∧
    (∀ j < D.τ - 4, ∃ b, (b, addressOfIndex (OB + 5 * (j + 1))) ∈ t.accs coreProgram guestTk) ∧
    t.val (.n 2) = ptr OB ∧ t.accs coreProgram guestTk = rndAccs (fun i ↦ addressOfIndex (OB + 5 * i)) 0 (D.τ - 4)
  else fun rd t ↦ exKT rd t ∧ t.KSpecHs coreProgram guestTk []
    (fun ins outs ↦ ins 0 = (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2.state ∧
      outs 0 = prP (D.ms.drop D.τ) ((plainRun (D.ms.take D.τ) D.v0 D.g.2).2.1)
        (plainRun (D.ms.take D.τ) D.v0 D.g.2).2.2 5) ∧ t.accs coreProgram guestTk = []

/-- The callees' predicates, in call order. -/
noncomputable def vkTs (D : VkData) (OB : ℕ) : List (Reader → Tree → Prop) := (List.range 15).map (D.vkTk OB)

theorem vkTk_exKT {OB i : ℕ} {rd : Reader} {t : Tree} (h : D.vkTk OB i rd t) : exKT rd t := by
  unfold vkTk at h
  split_ifs at h
  all_goals exact h.1

end VkData

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **Callees complete by their predicates**, call by call. -/
theorem kidsGBTs_of_get {κ : ℕ} : ∀ (Ts : List (Reader → Tree → Prop)) (ks : List KidG) (Bs : List ℕ),
    (∀ i k, ks[i]? = some k → k.taken = true → ∀ ps, CompleteAtFBT fs cert κ k.f (fun p ↦ k.Lin (ps ++ [p]))
      (k.args ps) (fun p ↦ k.Out (ps ++ [p])) (Ts.getD i fun _ _ ↦ True) (Bs.getD i 0)) →
    KidsGBTs fs cert κ Ts ks Bs
  | _, [], _, _ => trivial
  | Ts, k :: ks, Bs, h => ⟨fun ht ps ↦ by
      have := h 0 k rfl ht ps
      cases Ts <;> cases Bs <;> simpa using this,
    kidsGBTs_of_get Ts.tail ks Bs.tail fun i k' hk ht ps ↦ by
      have := h (i + 1) k' (by simpa using hk) ht ps
      cases Ts <;> cases Bs <;> simpa using this⟩

/-- **Callees' lists of heap states, merged**: each entered callee's list in its own cells `O k`, agreeing with
itself, the callees' cells pairwise apart: the lists' concatenation, agreeing with itself, decorates them over every
heap holding it. -/
theorem kspecKids_ownC {rd : Reader} {σ : Val} {sp : V → KeccakState} {G : (K → KeccakState) → Prop}
    (O : Tree → K → Prop) :
    ∀ (cs : List Call) (Ts : List (Tree → Prop)) (ks : List Tree), Tree.KidsValid coreProgram rd σ cs ks →
      KidsT cs Ts ks → cs.length ≤ Ts.length → ks.Pairwise (fun k k' ↦ ∀ A, O k A → O k' A → False) →
      (∀ (i : ℕ) (c : Call) (T : Tree → Prop), cs[i]? = some c → Ts[i]? = some T → c.taken = true →
        ∀ k : Tree, k.name = c.f → k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → T k →
        ∃ L : List (K × KeccakState), (∀ q ∈ L, O k q.1 ∧ ∃ b, (b, q.1) ∈ k.accs coreProgram guestTk) ∧
          (∀ q ∈ L, ∀ q' ∈ L, q.1 = q'.1 → q.2 = q'.2) ∧
          ∀ H : K → KeccakState, G H → (∀ q ∈ L, H q.1 = q.2) →
            ∃ d, k.KSpec coreProgram guestTk H d (spAt sp c.args) (spAt sp c.rets)) →
      ∃ L : List (K × KeccakState), (∀ q ∈ L, ∃ k ∈ ks, O k q.1 ∧ ∃ b, (b, q.1) ∈ k.accs coreProgram guestTk) ∧
        (∀ q ∈ L, ∀ q' ∈ L, q.1 = q'.1 → q.2 = q'.2) ∧
        ∀ H : K → KeccakState, G H → (∀ q ∈ L, H q.1 = q.2) → ∃ ds, Tree.KSpecKids coreProgram guestTk H sp cs ks ds
  | [], _, [], _, _, _, _, _ =>
    ⟨[], fun _ h ↦ (List.not_mem_nil h).elim, fun _ h ↦ (List.not_mem_nil h).elim,
      fun _ _ _ ↦ ⟨[], by rw [Tree.KSpecKids]; trivial⟩⟩
  | c :: cs, T :: Ts, k :: ks, ⟨hn, hkv, hv⟩, ⟨hT, hTs⟩, hl, hpw, hk => by
    rw [List.pairwise_cons] at hpw
    obtain ⟨L, hsup, hcon, hd⟩ := kspecKids_ownC O cs Ts ks hv hTs (by simpa using hl) hpw.2
      fun i c' T' hc hT' ↦ hk (i + 1) c' T' (by simpa using hc) (by simpa using hT')
    by_cases ht : c.taken = true
    · simp only [ht, ↓reduceIte] at hkv
      obtain ⟨L0, hsup0, hcon0, hd0⟩ := hk 0 c T rfl rfl ht k hn hkv (hT ht)
      refine ⟨L0 ++ L, fun q hq ↦ ?_, fun q hq q' hq' e ↦ ?_, fun H hG hH ↦ ?_⟩
      · rcases List.mem_append.mp hq with hq | hq
        · exact ⟨k, List.mem_cons_self, hsup0 q hq⟩
        · obtain ⟨k', hk', h⟩ := hsup q hq
          exact ⟨k', List.mem_cons_of_mem _ hk', h⟩
      · rcases List.mem_append.mp hq with hq | hq <;> rcases List.mem_append.mp hq' with hq' | hq'
        · exact hcon0 q hq q' hq' e
        · obtain ⟨k', hk', hO', -⟩ := hsup q' hq'
          exact (hpw.1 k' hk' q.1 (hsup0 q hq).1 (e ▸ hO')).elim
        · obtain ⟨k', hk', hO', -⟩ := hsup q hq
          exact (hpw.1 k' hk' q.1 (e ▸ (hsup0 q' hq').1) hO').elim
        · exact hcon q hq q' hq' e
      · obtain ⟨d, hd'⟩ := hd0 H hG fun q hq ↦ hH q (List.mem_append_left _ hq)
        obtain ⟨ds, hds⟩ := hd H hG fun q hq ↦ hH q (List.mem_append_right _ hq)
        exact ⟨d :: ds, by rw [Tree.KSpecKids]; exact ⟨fun _ ↦ hd', hds⟩⟩
    · refine ⟨L, fun q hq ↦ ?_, hcon, fun H hG hH ↦ ?_⟩
      · obtain ⟨k', hk', h⟩ := hsup q hq
        exact ⟨k', List.mem_cons_of_mem _ hk', h⟩
      · obtain ⟨ds, hds⟩ := hd H hG hH
        exact ⟨KDec.none :: ds, by rw [Tree.KSpecKids]; exact ⟨fun h ↦ absurd h ht, hds⟩⟩
  | _ :: _, [], _, _, _, hl, _, _ => by simp at hl
  | [], _, _ :: _, hv, _, _, _, _ => hv.elim
  | _ :: _, _ :: _, [], hv, _, _, _, _ => hv.elim

/-- Static accesses: `n` callees' markers, then `xs`. -/
theorem realize_kids (σ : Val) (xs : List SAcc) (ks2 : List (List TokAcc)) :
    ∀ (ks1 : List (List TokAcc)) (n : ℕ), ks1.length = n →
      realize σ (List.replicate n .kid ++ xs) (ks1 ++ ks2) = ks1.flatten ++ realize σ xs ks2
  | [], _, h => by subst h; simp
  | k :: ks1, _, h => by
    subst h
    rw [List.length_cons, List.replicate_succ, List.cons_append, List.cons_append, realize,
      realize_kids σ xs ks2 ks1 _ rfl, List.flatten_cons, List.append_assoc]

/-- **`verify_keccak`'s body is a flat run whose token accesses are**: its thirteen first callees', the store of
the opening's record `0`, its loop's, the read of its last record, its last callee's. -/
theorem vk_sItems : vkPre.all sFlat = true ∧
    sItems (guestTk fn_idx% «verify_keccak») (((List.range 11).map V.n).filter (guestTk fn_idx% «verify_keccak»))
      vkPre = List.replicate 13 .kid ++ [.ld true (.n 644) (.n 54) 0, .kid, .ld false (.n 684) (.n 682) 0, .kid] := by
  decide +kernel

namespace VkData

variable {D : VkData}

/-- **`verify_keccak`'s calls, complete where it places them** (`kids_completeK`), each by its predicate. -/
theorem kids_completeKS (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) {KP KR KC K4 K6 : ℕ}
    (hP : ∀ first < 2, TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : ∀ first < 2, TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (h4 : TotalLe coreProgram fs (plainName 4) fun _ ↦ K4)
    (h6 : TotalLe coreProgram fs (plainName 6) fun _ ↦ K6) (htk : ∀ f, fs (tailKey f) ≤ fs f)
    (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E) :
    KidsGBTs fs cert κ (D.vkTs OB) (D.kids fs OB curE rhoE wtsE zvE slE tbE stream)
      (vkKidsB fs D.τ KP KR KC K4 K6) := by
  refine kidsGBTs_of_get _ _ _ fun i k hk _ ps ↦ ?_
  have hl : (D.kids fs OB curE rhoE wtsE zvE slE tbE stream).length = 15 := by simp [kids]
  have hi : i < 15 := by
    have := (List.getElem?_eq_some_iff.mp hk).1
    omega
  have hT : (D.vkTs OB).getD i (fun _ _ ↦ True) = D.vkTk OB i := by
    simp [vkTs, List.getD_eq_getElem?_getD, List.getElem?_range hi]
  rw [hT]
  rcases Nat.lt_or_ge i 12 with hs | hs
  · -- layer `i`
    have hkk : k = D.layKid fs (OB + 5 * (D.τ - 3)) rhoE wtsE curE tbE stream i := by
      rw [kids, List.getElem?_append_left (by simpa using hs), List.getElem?_map, List.getElem?_range hs] at hk
      exact (Option.some.inj hk).symm
    have hB : (vkKidsB fs D.τ KP KR KC K4 K6).getD i 0 = layerWords fs (firstOf i) (D.τ - 3) KP KR := by
      rw [vkKidsB, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hs), List.getElem?_map,
        List.getElem?_range hs]
      rfl
    rw [hB, hkk]
    simp only [vkTk, hs, ↓reduceIte]
    have hy := D.layer_y h (k := i) (by omega)
    have hf2 : firstOf i < 2 := by unfold firstOf; split <;> omega
    have H := layer_completeAtFBKP (cert := cert) hf2 hκ (D.layer i)
      (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE i (ps.getLast?.getD 0)) (curE + D.lcur i)
      (OB + 5 * (D.τ - 3) + 22 * (i + 1)) tbE (fs0 := 0)
      (p0 := if i = 0 then D.committed else 0) (p1 := if i = 0 then word 0 dsObserve else 0)
      (iota := keccakIota D.τ i (D.layer i).c) (st := stream) (t' := 0) (hP _ hf2) (hR _ hf2)
      (D.layer_ok h hs) (CLk_ok h fs _ rhoE wtsE hs _) htk (D.layer_grind h hs)
      (fun h1 ↦ by
        have hs0 : i = 0 := by unfold firstOf at h1; split at h1 <;> omega
        subst hs0
        exact ⟨rfl, rfl⟩)
    have hb : (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE i (ps.getLast?.getD 0)).bclaim =
        OB + 5 * (D.τ - 3) + 22 * i := by
      cases i <;> rfl
    rw [hb, hy] at H
    simp only [layKid, List.dropLast_concat, List.getLast?_concat, Option.getD_some, lb]
    exact H.monoP fun _ _ _ _ _ _ _ _ _ _ _ hT ↦ ⟨hT.1, hT.2.1, hT.2.2.1⟩
  · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
    · have hkk : k = D.plain4K curE rhoE wtsE zvE slE tbE := by simpa [kids] using hk.symm
      subst hkk
      simp only [vkTk, show ¬ (12 < 12) by omega, ↓reduceIte]
      exact CompleteAtDTBR.toFBT (plain4_completeKSH h h4 κ curE rhoE wtsE zvE slE tbE)
    · have hkk : k = D.loop0K fs OB curE rhoE zvE tbE := by simpa [kids] using hk.symm
      subst hkk
      simp only [vkTk, show ¬ (13 < 12) by omega, show (13 : ℕ) ≠ 12 by omega, ↓reduceIte]
      have H := CompleteAtDTBR.toFBT (loop0_completeKS (cert := cert) h hC κ OB curE rhoE zvE tbE
        (lb fs 11 (ps.getD 11 0)))
      simp only [loop0K, List.dropLast_concat]
      exact H
    · have hkk : k = D.plain6K curE rhoE wtsE zvE slE tbE := by simpa [kids] using hk.symm
      subst hkk
      simp only [vkTk, show ¬ (14 < 12) by omega, show (14 : ℕ) ≠ 12 by omega, show (14 : ℕ) ≠ 13 by omega,
        ↓reduceIte]
      exact CompleteAtDTBR.toFBT (plain6_completeKSH h h6 κ curE rhoE wtsE zvE slE tbE)

theorem spAt_zero (sp : V → KeccakState) : ∀ {vs : List V}, vs ≠ [] → spAt sp vs 0 = sp (vs.headD default)
  | _ :: _, _ => rfl

theorem vkBaseL_keys : D.vkBaseL.map Prod.fst =
    [V.n 3338, .n 644, .n 684] ++ (List.range 11).map (fun s ↦ (stepRets s).headD default) := by
  simp [vkBaseL]

/-- `verify_keccak`'s member of `vkChainFns`. -/
noncomputable def vkQ : ChainFn := ⟨fn_idx% «verify_keccak», fn% «verify_keccak», [], vkChains, vkNeed⟩

theorem vkQ_mem : vkQ ∈ vkChainFns := by
  rw [vkChainFns]; exact List.mem_cons_self

theorem vkQ_f : vkQ.f = fn_idx% «verify_keccak» := rfl

theorem vkQ_cs : vkQ.cs = vkChains := rfl

theorem vkQ_ext : vkQ.ext = [] := rfl

theorem vkQ_body : vkQ.fn.body = vkT := vk_body

theorem vk_notFree : fn_idx% «verify_keccak» ∉ freeFns := by decide +kernel

/-- **A chains' decoration with states past the chains** gives each listed value its state. -/
theorem spOf_chains_base {σ : Val} {S : ℕ → KeccakState} {cs : List (List PermSpec)} {L : List (V × KeccakState)}
    (hk : ∀ v ∈ L.map Prod.fst, v ∉ chainsToks cs) (hn : (L.map Prod.fst).Nodup) :
    ∀ q ∈ L, spOf (chainsSpL σ S 0 cs) (spOf L fun _ ↦ zeroState) q.1 = q.2 := fun q hq ↦ by
  rw [spOf_base (by rw [chainsSpL_keys]; exact hk _ (List.mem_map_of_mem hq)), spOf, lookupV_of_mem hn hq]
  rfl

/-- **`verify_keccak`'s node, decorated over every heap holding the Spec's states at its records' and its layers'
token cells, owning its accesses**: its chains writing their sponges' words from `vkStart` with the Spec's scalars,
its callees' trees meeting their predicates, from `D.S` at its token parameter to `D.sF.perm` at its returned token;
its accesses its first thirteen callees' and its records' chain, its callees' cells and its own apart. -/
theorem vk_kt (h : D.Ok) {OB : ℕ} {σ : Val} {bufs : List ℕ} {ks : List Tree} {rd : Reader} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).Valid coreProgram rd args rets)
    (hcd : ChainsData σ D.vkStart vkChains)
    (hpd : vkChains.map (·.map (PermSpec.pend σ)) = [[[(D.inv, dsObserve)]], [[]], (List.range 16).map D.slGrp])
    (h682 : σ (.n 682) = σ (.n 54) * gen ^ (5 * (D.τ - 4))) (h673 : σ (.n 673) ≠ 0)
    (h53 : σ (.n 53) = gen ^ (5 * (D.τ - 3)))
    (hbo : bufs = allocs σ ((Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).events coreProgram))
    (hpw : ks.Pairwise fun k k' ↦ ∀ A, k.BufAddrs coreProgram A → k'.BufAddrs coreProgram A → False)
    (hap : ∀ k ∈ ks, ∀ A, ownBufAddrs σ bufs ((Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).events
      coreProgram) A → k.BufAddrs coreProgram A → False)
    {es : List Memory.Ev} {vs : List V} (hw : walk σ vkT = .ret es vs)
    (hl : (calls es).length ≤ ((D.vkTs OB).map fun T ↦ T rd).length)
    (hK : KidsT (calls es) ((D.vkTs OB).map fun T ↦ T rd) ks) :
    KSpecOwnC (fun ins outs ↦ ins 0 = D.S ∧ outs 0 = D.sF.perm) (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks) ∧
      (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).TokOwn coreProgram guestTk := by
  have hτ := h.1
  have hτ2 := h.2.1
  obtain ⟨hspn, hkeep, htok, hnd, hbase, hbnd, hpar, hr1, hld, hcp, hst, htk644, hheads, hlasts, ha0, hargs, hr11⟩ :=
    vk_kernel
  have hev : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).events coreProgram = es :=
    Memory.events_node find_vkO (by rw [vk_body]; exact hw)
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := id hv
  rw [find_vkO, Option.some.injEq] at hf'
  subst hf'
  rw [vk_body, hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hwf := walk_flat σ vkVs vkPre vkPre_flat.1 (vkPre_disp σ)
  rw [← vkT_pre, hw, Out.ret.injEq] at hwf
  have hcalls : calls es = vkCalls.map (Main.mkCall σ) := by
    rw [hwf.1, (flat_parts σ _ vkPre_flat.1).2.2.2.1, vk_callSF σ]
  -- the decoration
  obtain ⟨base, hbased⟩ : ∃ base : V → KeccakState, base = spOf D.vkBaseL fun _ ↦ zeroState := ⟨_, rfl⟩
  have hspd := chainsSp_spOf (σ := σ) (S := D.vkStart) hnd base
  obtain ⟨sp, hspdef⟩ : ∃ sp, sp = spOf (chainsSpL σ D.vkStart 0 vkChains) base := ⟨_, rfl⟩
  rw [← hspdef] at hspd
  have hkn : KNode coreProgram guestTk vkQ.f σ sp [] :=
    KNode.of_chainFn vkQ_mem (by rw [vkQ_f]; exact vk_notFree) (by rw [vkQ_cs, vkQ_body]; exact hspn)
      (by rw [vkQ_cs, vkQ_f]; exact hkeep) (by rw [vkQ_cs, vkQ_f]; exact htok)
      (by rw [vkQ_ext]; intro a ha; exact absurd ha List.not_mem_nil)
      (by rw [vkQ_ext]; intro _ a ha; exact absurd ha List.not_mem_nil) (by rw [vkQ_cs]; exact hcd)
      (by rw [vkQ_cs]; exact hspd)
  rw [vkQ_f] at hkn
  have hbv : ∀ q ∈ D.vkBaseL, sp q.1 = q.2 := by
    rw [hspdef, hbased]
    exact spOf_chains_base (by rw [vkBaseL_keys]; exact hbase) (by rw [vkBaseL_keys]; exact hbnd)
  have hs3338 : sp (.n 3338) = D.sF.perm := hbv _ (by unfold vkBaseL; exact List.mem_append_left _ List.mem_cons_self)
  have hs644 : sp (.n 644) = D.openState 0 :=
    hbv _ (by unfold vkBaseL; exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hs684 : sp (.n 684) = D.openState (D.τ - 4) := hbv _ (by
    unfold vkBaseL
    exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hsret : ∀ s < 11, sp ((stepRets s).headD default) = (D.chain (s + 1)).2.state := fun s hs ↦
    hbv _ (by unfold vkBaseL; exact List.mem_append_right _ (List.mem_map.mpr ⟨s, List.mem_range.mpr hs, rfl⟩))
  -- the chains' ends
  obtain ⟨c0, c1, c2, hv3, -, -, -⟩ := vkChains_split
  rw [hv3] at hheads hlasts hpd hspd
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hheads hlasts hpd
  obtain ⟨h0h, h1h, h2h⟩ := hheads
  obtain ⟨h0l, h1l, h2l⟩ := hlasts
  obtain ⟨h0p, h1p, h2p⟩ := hpd
  have hc0 := hspd 0 (by simp)
  have hc1 := hspd 1 (by simp)
  have hc2 := hspd 2 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hc0 hc1 hc2
  have hhead : ∀ {c : List PermSpec} {v : V} {S0 : KeccakState}, c.head?.map PermSpec.tok = some v →
      (∀ p ∈ c.head?, sp p.tok = S0) → sp v = S0 := fun h1 h2 ↦ by
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h1
    exact h2 p hp
  have hlast : ∀ {c : List PermSpec} {v : V} {S0 : KeccakState}, c.getLast?.map PermSpec.t' = some v →
      ChainSp sp σ S0 c → sp v = chainLast S0 (c.map (PermSpec.pend σ)) := by
    intro c v S0 h1 h2
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h1
    have hne : c ≠ [] := fun h ↦ by simp [h] at hp
    have hl0 : c.getLast hne = p := Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hp)
    have := chainSp_last (ps := c.dropLast) (p := c.getLast hne) (by rw [List.dropLast_append_getLast]; exact h2)
    rw [List.dropLast_append_getLast, hl0] at this
    exact this
  have hs0 : sp (.n 0) = D.S := hhead h0h hc0.1
  have hs65 : sp (.n 65) = D.s0.perm := by
    rw [hlast h0l hc0.2, h0p]
    rfl
  have hs634 : sp (.n 634) = D.L.2.state := hhead h1h hc1.1
  have hs638 : sp (.n 638) = D.L.2.perm := by
    rw [hlast h1l hc1.2, h1p]
    have hL : (⟨D.L.2.state, []⟩ : Fs) = D.L.2 := by rw [← L_pend h]
    show (⟨D.vkStart 1, []⟩ : Fs).perm = _
    rw [show D.vkStart 1 = D.L.2.state from rfl, hL]
  have hs687 : sp (.n 687) = D.P.2.2.state := hhead h2h hc2.1
  have hs929 : sp (.n 929) = D.sF.perm := by
    rw [hlast h2l hc2.2, h2p, show D.vkStart 2 = D.slSt 0 from rfl, slSt_chain, slSt_sF h]
  -- the callees
  have hTs : ∀ i < 15, ((D.vkTs OB).map fun T ↦ T rd)[i]? = some (D.vkTk OB i rd) := fun i hi ↦ by
    simp [vkTs, List.getElem?_range hi]
  have hcs : ∀ i (hi : i < 15), (calls es)[i]? = some (Main.mkCall σ (vkCalls[i]'(by
      rw [vkCalls_length]; exact hi))) := fun i hi ↦ by
    rw [hcalls, List.getElem?_map, List.getElem?_eq_getElem (by rw [vkCalls_length]; exact hi)]
    rfl
  obtain ⟨Lk, hsupk, hconk, hdk⟩ := kspecKids_ownC (sp := sp)
    (G := fun H ↦ ∀ q ∈ D.openCells OB, H q.1 = q.2) (fun k A ↦ k.BufAddrs coreProgram A) (calls es) _ ks hkv hK hl
    hpw fun i c T hc hT ht k hkn hkv' hTk ↦ by
      have hi : i < 15 := by
        have := (List.getElem?_eq_some_iff.mp hc).1
        rw [hcalls, List.length_map, vkCalls_length] at this
        exact this
      rw [hTs i hi, Option.some.injEq] at hT
      subst hT
      rw [hcs i hi, Option.some.injEq] at hc
      subst hc
      rcases Nat.lt_or_ge i 12 with hs | hs
      · rw [vkCalls_lay hs]
        simp only [vkTk, hs, ↓reduceIte] at hTk
        obtain ⟨-, ⟨L, hsup, hks, hcon⟩, hown⟩ := hTk
        refine ⟨L, fun q hq ↦ ?_, hcon, fun H _ hH ↦ ?_⟩
        · obtain ⟨b, hb⟩ := hsup q hq
          exact ⟨hown.1 _ hb, b, hb⟩
        obtain ⟨d, hd⟩ := hks H hH
        refine ⟨d, hd _ _ ⟨?_, ?_⟩⟩
        · simp only [Main.mkCall]
          rw [spAt_zero sp (by unfold stepArgs; split; split <;> simp)]
          rcases Nat.eq_zero_or_pos i with rfl | hpos
          · rw [ha0, hs65, layer0_S]
          · obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
            rw [hargs s (List.mem_range.mpr (by omega)), hsret s (by omega)]
            rfl
        · simp only [Main.mkCall]
          rw [spAt_zero sp (by simp [stepRets])]
          rcases Nat.lt_or_ge i 11 with hs' | hs'
          · rw [hsret i hs', D.layer_succ_S h hs]
          · obtain rfl : i = 11 := by omega
            rw [hr11, hs634, L_state h]
      · obtain rfl | rfl | rfl : i = 12 ∨ i = 13 ∨ i = 14 := by omega
        · rw [vkCalls_12]
          simp only [vkTk, show ¬ (12 < 12) by omega, ↓reduceIte] at hTk
          obtain ⟨-, hks, -⟩ := hTk
          refine ⟨[], fun q hq ↦ absurd hq List.not_mem_nil, fun q hq ↦ absurd hq List.not_mem_nil,
            fun H _ _ ↦ ?_⟩
          obtain ⟨d, hd⟩ := hks H fun q hq ↦ absurd hq List.not_mem_nil
          refine ⟨d, hd _ _ ⟨?_, ?_⟩⟩
          · simp only [Main.mkCall, spAt_zero sp (List.cons_ne_nil _ _), List.headD_cons]
            rw [hs638, g_state h]
          · simp only [Main.mkCall, spAt_zero sp (List.cons_ne_nil _ _), List.headD_cons]
            rw [hs644, plain4_out h]
        · rw [vkCalls_13]
          simp only [vkTk, show ¬ (13 < 12) by omega, show (13 : ℕ) ≠ 12 by omega, ↓reduceIte] at hTk
          obtain ⟨-, hks, -, -, -⟩ := hTk
          refine ⟨[], fun q hq ↦ absurd hq List.not_mem_nil, fun q hq ↦ absurd hq List.not_mem_nil,
            fun H hG _ ↦ ?_⟩
          obtain ⟨d, hd⟩ := hks H hG
          exact ⟨d, hd _ _ trivial⟩
        · rw [vkCalls_14]
          simp only [vkTk, show ¬ (14 < 12) by omega, show (14 : ℕ) ≠ 12 by omega, show (14 : ℕ) ≠ 13 by omega,
            ↓reduceIte] at hTk
          obtain ⟨-, hks, -⟩ := hTk
          refine ⟨[], fun q hq ↦ absurd hq List.not_mem_nil, fun q hq ↦ absurd hq List.not_mem_nil,
            fun H _ _ ↦ ?_⟩
          obtain ⟨d, hd⟩ := hks H fun q hq ↦ absurd hq List.not_mem_nil
          refine ⟨d, hd _ _ ⟨?_, ?_⟩⟩
          · simp only [Main.mkCall, spAt_zero sp (List.cons_ne_nil _ _), List.headD_cons]
            rw [hs684, plain6_in h]
          · simp only [Main.mkCall, spAt_zero sp (List.cons_ne_nil _ _), List.headD_cons]
            rw [hs687, plain6_out h]
  -- the opening's loop: its record pointer, its stores
  obtain ⟨k13, hk13, hn13, hv13, hT13⟩ := kids_get (calls es) _ ks 13 _ _ hkv hK (hcs 13 (by norm_num))
    (hTs 13 (by norm_num)) (by rw [vkCalls_13]; simpa [Main.mkCall] using h673)
  rw [vkCalls_13] at hn13 hv13
  simp only [vkTk, show ¬ (13 < 12) by omega, show (13 : ℕ) ≠ 12 by omega, ↓reduceIte] at hT13
  obtain ⟨-, -, hacc13, hval13, hacc13E⟩ := hT13
  have h54 : σ (.n 54) = ptr OB := by
    rw [← hval13]
    exact (val_of_valid_param hv13 hn13 find_openLoop (j := 2) rfl (by simp [Main.mkCall])).symm
  have hsub : ∀ k ∈ ks, ∀ A, (∃ b, (b, A) ∈ k.accs coreProgram guestTk) →
      ∃ b, (b, A) ∈ (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).accs coreProgram guestTk := by
    intro k hk A ⟨b, hb⟩
    obtain ⟨L1, L2, e⟩ := accs_sub (P := coreProgram) (tk := guestTk) (Tree.Sub.kid hk .refl) hv
    exact ⟨b, by rw [e]; exact List.mem_append_left _ (List.mem_append_right _ hb)⟩
  -- the records' cells: words of its records' `HeapBuf`
  obtain ⟨hal1, hal2, -⟩ := flat_parts σ vkPre vkPre_flat.1
  have hbufs : bufs = [5 * (D.τ - 3), 286, 30, 2] := by
    rw [hbo, hev, hwf.1, hal2, vk_allocs]
    simp only [List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, id_eq]
    rw [h53, logG_gen_pow (by omega)]
  have hOBown : ∀ j ≤ D.τ - 4, ownBufAddrs σ bufs ((Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).events
      coreProgram) (addressOfIndex (OB + 5 * j)) := by
    intro j hj
    rw [hev, ownBufAddrs, hwf.1, hal1, vk_allocs, hbufs]
    refine ⟨(.n 54, 5 * (D.τ - 3)), by simp, 5 * j, by omega, ?_⟩
    rw [h54, Main.addr_ofK]
  have hoc : ∀ q ∈ D.openCells OB, ∃ j ≤ D.τ - 4, q.1 = addressOfIndex (OB + 5 * j) := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    exact ⟨j, by have := List.mem_range.mp hj; omega, rfl⟩
  have hinjOB : ∀ i ≤ D.τ - 4, ∀ i' ≤ D.τ - 4, addressOfIndex (OB + 5 * i) = addressOfIndex (OB + 5 * i') →
      i = i' := fun i hi i' hi' e ↦ by
    have := gpow_eq_win (a := OB) e ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    omega
  refine ⟨⟨D.openCells OB ++ Lk, fun q hq ↦ ?_, fun H hH ↦ ?_, fun q hq q' hq' e ↦ ?_⟩, ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      have hj' := List.mem_range.mp hj
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · obtain ⟨b, hb⟩ := mem_accs_of_spine hv find_vkO (by rw [vk_body]; exact hst) htk644
        rw [h54, Main.addr_ofK] at hb
        exact ⟨b, by simpa using hb⟩
      · obtain ⟨b, hb⟩ := hacc13 (j - 1) (by omega)
        have e : j - 1 + 1 = j := by omega
        rw [e] at hb
        exact hsub k13 (List.mem_of_getElem? hk13) _ ⟨b, hb⟩
    · obtain ⟨k, hk, -, hb⟩ := hsupk q hq
      exact hsub k hk _ hb
  · obtain ⟨ds, hds⟩ := hdk H (fun q hq ↦ hH q (List.mem_append_left _ hq))
      (fun q hq ↦ hH q (List.mem_append_right _ hq))
    have hcell : ∀ j, j ≤ D.τ - 4 → H (addressOfIndex (OB + 5 * j)) = D.openState j := fun j hj ↦
      hH _ (List.mem_append_left _ (List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩))
    refine ⟨.node sp [] ds, fun ins outs ⟨hi, ho⟩ ↦ ?_⟩
    rw [Tree.KSpec]
    refine ⟨hkn, fn% «verify_keccak», es, vs, find_vkO, by rw [vk_body]; exact hw, fun i p hip ht ↦ ?_,
      fun i p hip ht ↦ ?_, fun x y hx ht ↦ ?_, fun x p off hx ht ↦ ?_, hds⟩
    · rw [show (fn% «verify_keccak»).params = (List.range 11).map V.n from rfl, List.getElem?_map] at hip
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hip
      obtain ⟨hlt, hjeq⟩ := List.getElem?_eq_some_iff.mp hj
      rw [List.getElem_range] at hjeq
      subst hjeq
      rw [List.length_range] at hlt
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · rw [hs0, hi]
      · obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
        rw [hpar s (List.mem_range.mpr (by omega))] at ht
        cases ht
    · rw [hwf.2] at hip
      simp only [vkVs] at hip
      match i, hip with
      | 0, hip =>
        cases Option.some.inj hip
        rw [hs3338, ho]
      | 1, hip =>
        cases Option.some.inj hip
        rw [hr1] at ht
        cases ht
      | _ + 2, hip => simp at hip
    · have := mem_tokCopies hw hx ht
      rw [hcp, List.mem_singleton, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      rw [hs3338, hs929]
    · have := mem_tokLoads hw hx ht
      rw [hld] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at this
      rcases this with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · subst e2 e3
        rw [e1, hs644, h54, Main.addr_ofK, show OB + 0 = OB + 5 * 0 by rfl, hcell 0 (by omega)]
      · subst e2 e3
        rw [e1, hs684, h682, h54, ptr_addr, Nat.add_zero, hcell (D.τ - 4) le_rfl]
  · -- the records' states agree where their cells meet
    rcases List.mem_append.mp hq with hq | hq <;> rcases List.mem_append.mp hq' with hq' | hq'
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hq'
      have hj := List.mem_range.mp hj
      have hj' := List.mem_range.mp hj'
      dsimp only at e ⊢
      rw [hinjOB j (by omega) j' (by omega) e]
    · obtain ⟨j, hj, hq1⟩ := hoc q hq
      obtain ⟨k, hk, hkA, -⟩ := hsupk q' hq'
      exact (hap k hk _ (by rw [← e, hq1]; exact hOBown j hj) hkA).elim
    · obtain ⟨j, hj, hq1⟩ := hoc q' hq'
      obtain ⟨k, hk, hkA, -⟩ := hsupk q hq
      exact (hap k hk _ (by rw [e, hq1]; exact hOBown j hj) hkA).elim
    · exact hconk q hq q' hq' e
  · -- its accesses: its first thirteen callees' and its records' chain, at cells apart
    have hlen : ks.length = 15 := by
      rw [LeanVM.Guest.Memory.kidsValid_length hkv, hcalls, List.length_map, vkCalls_length]
    obtain ⟨k14, hk14, -, -, hT14⟩ := kids_get (calls es) _ ks 14 _ _ hkv hK (hcs 14 (by norm_num))
      (hTs 14 (by norm_num)) (by rw [vkCalls_14]; rfl)
    simp only [vkTk, show ¬ (14 < 12) by omega, show (14 : ℕ) ≠ 12 by omega, show (14 : ℕ) ≠ 13 by omega,
      ↓reduceIte] at hT14
    have hkidOwn : ∀ i < 13, ∀ k, ks[i]? = some k → k.TokOwn coreProgram guestTk := by
      intro i hi k hk
      have htk : (Main.mkCall σ (vkCalls[i]'(by rw [vkCalls_length]; omega))).taken = true := by
        rcases Nat.lt_or_ge i 12 with hs | hs
        · rw [vkCalls_lay hs]; rfl
        · obtain rfl : i = 12 := by omega
          rw [vkCalls_12]; rfl
      obtain ⟨k', hk', -, -, hT'⟩ := kids_get (calls es) _ ks i _ _ hkv hK (hcs i (by omega)) (hTs i (by omega)) htk
      obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
      rcases Nat.lt_or_ge i 12 with hs | hs
      · simp only [vkTk, hs, ↓reduceIte] at hT'
        exact hT'.2.2
      · obtain rfl : i = 12 := by omega
        simp only [vkTk, show ¬ (12 < 12) by omega, ↓reduceIte] at hT'
        exact tokOwn_of_nil hT'.2.2
    have hmem13 : ∀ k ∈ ks.take 13, k ∈ ks ∧ k.TokOwn coreProgram guestTk := fun k hk ↦ by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hk
      rw [List.getElem?_take] at hi
      split_ifs at hi with hi13
      exact ⟨List.mem_of_getElem? hi, hkidOwn i hi13 k hi⟩
    have hdrop : ks.drop 13 = [k13, k14] := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_drop]
      match i with
      | 0 => exact hk13
      | 1 => exact hk14
      | i + 2 => exact (List.getElem?_eq_none (by omega)).trans rfl
    have hks : ks.map (Tree.accs coreProgram guestTk) = (ks.take 13).map (Tree.accs coreProgram guestTk) ++
        [k13.accs coreProgram guestTk, k14.accs coreProgram guestTk] := by
      conv_lhs => rw [← List.take_append_drop 13 ks]
      simp only [List.map_append, hdrop, List.map_cons, List.map_nil]
    have hacc : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).accs coreProgram guestTk =
        ((ks.take 13).map (Tree.accs coreProgram guestTk)).flatten ++
          chainAccs (fun j ↦ addressOfIndex (OB + 5 * j)) (D.τ - 4) := by
      rw [accs_node find_vkO (by rw [vk_body]; exact hw), hwf.1,
        show (fn% «verify_keccak»).params = (List.range 11).map V.n from rfl, evAccs_flat _ _ _ vk_sItems.1,
        vk_sItems.2, accsKids_eq_map, hks, realize_kids σ _ _ _ 13 (by simp [hlen])]
      simp only [realize, ldAddr, hacc13E, hT14.2.2, h682, h54, Main.addr_ofK, ptr_addr, chainAccs, List.append_nil]
      rfl
    refine tokOwn_of_parts ((ks.take 13).map (fun k ↦ (k.accs coreProgram guestTk, k.BufAddrs coreProgram)) ++
      [(chainAccs (fun j ↦ addressOfIndex (OB + 5 * j)) (D.τ - 4),
        fun A ↦ ∃ j ≤ D.τ - 4, A = addressOfIndex (OB + 5 * j))]) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hacc]
      simp [Function.comp_def]
    · rw [List.pairwise_append, List.pairwise_map]
      refine ⟨hpw.sublist (List.take_sublist 13 ks), List.pairwise_singleton _ _, fun x hx y hy A hxA hyA ↦ ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [List.mem_singleton] at hy
      subst hy
      obtain ⟨j, hj, rfl⟩ := hyA
      exact hap k (hmem13 k hk).1 _ (hOBown j hj) hxA
    · intro x hx a ha
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact (hmem13 k hk).2.1 a ha
      · rw [List.mem_singleton] at hx
        subst hx
        exact chainAccs_addr ha
    · intro x hx A hA
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact bufAddrs_node.mpr (Or.inr (bufAddrsKids_iff.mpr ⟨k, (hmem13 k hk).1, hA⟩))
      · rw [List.mem_singleton] at hx
        subst hx
        obtain ⟨j, hj, rfl⟩ := hA
        exact bufAddrs_node.mpr (Or.inl (hOBown j hj))
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact (hmem13 k hk).2.2.1
      · rw [List.mem_singleton] at hx
        subst hx
        exact (chainAccs_ok hinjOB).1
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
        exact (hmem13 k hk).2.2.2
      · rw [List.mem_singleton] at hx
        subst hx
        exact (chainAccs_ok hinjOB).2

/-- **The honest valuation's facts the decoration reads**: its chains' words from `vkStart`, `KD`, its permutations'
scalars, the opening's last record's pointer, its loop entered, its records' size. -/
def VkQ (D : VkData) (σ : Val) : Prop :=
  ChainsData σ D.vkStart vkChains ∧ KD fn_idx% «verify_keccak» σ ∧
    vkChains.map (·.map (PermSpec.pend σ)) = [[[(D.inv, dsObserve)]], [[]], (List.range 16).map D.slGrp] ∧
    σ (.n 682) = σ (.n 54) * gen ^ (5 * (D.τ - 4)) ∧ σ (.n 673) ≠ 0 ∧ σ (.n 53) = gen ^ (5 * (D.τ - 3))

theorem vk_q (h : D.Ok) {P : VkPlace} {rd : Reader} (hm : MemL rd (D.VL P)) (hs : D.SecsOk P rd) :
    D.VkQ (D.val P rd) :=
  ⟨vk_chainsData h hm hs.hd hs.op, vk_kd h hm hs.hd hs.op, vk_pends h hm,
    by rw [hs.op.v682, hs.hd.v54], hs.op.ne673, hs.hd.v53⟩

theorem vk_calls_es {σ : Val} {es : List Memory.Ev} {vs : List V} (hw : walk σ vkT = .ret es vs) :
    calls es = vkCalls.map (Main.mkCall σ) := by
  have hwf := walk_flat σ vkVs vkPre vkPre_flat.1 (vkPre_disp σ)
  rw [← vkT_pre, hw, Out.ret.injEq] at hwf
  rw [hwf.1, (flat_parts σ _ vkPre_flat.1).2.2.2.1, vk_callSF σ]

end VkData

/-! ## `verify_keccak`, decorated -/

/-- **`verify_keccak`'s tree decorated on its token-access cells and owning its accesses**: spec states on the cells
it accesses as tokens, every heap extending which decorates it from `S` at its token parameter to `S'` at its
returned token (`Tree.KSpecOnIO`), its accesses its own (`Tree.TokOwn`). -/
def VkKT (S S' : KeccakState) (t : Memory.Tree) : Prop :=
  t.KSpecOnIO coreProgram guestTk (fun A ↦ ∃ b, (b, A) ∈ t.accs coreProgram guestTk)
      (fun ins outs ↦ ins 0 = S ∧ outs 0 = S') ∧ t.TokOwn coreProgram guestTk

/-- **`verify_keccak`, placed, within `Bvk` words** (`VkCompleteAtBKD`), by a tree of `exKT` decorated on its
token-access cells from the sponge before the run at its token parameter to the permutation of the one after it at
its returned token, owning its accesses (`VkKT`). -/
def VkCompleteAtBKT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ Bvk : ℕ) : Prop :=
  ∀ (τ : ℕ) (S : KeccakState) (chis cs es xs pt slices : List E) (outv inv fs0 tok stream : E)
    (s' : Fs) (curE rhoE wtsE zvE slE tbE : ℕ), 9 ≤ τ → τ ≤ 28 → τ ≤ chis.length →
    cs.length = keccakOutputWords → es.length = keccakInputWords →
    (∃ sp, (⟨S, [(inv, dsObserve)]⟩ : Fs).Carries sp) →
    RunsTo (verifyKeccak τ (chis.take τ) (keccakOutputWeights cs, outv) (es, inv))
      ⟨S, [(inv, dsObserve)]⟩ xs (pt, slices) s' →
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak»
      [(curE, xs), (rhoE, chis.take τ ++ ((⟨S, [(inv, dsObserve)]⟩ : Fs).squeezeN 1).1),
        (wtsE, cs ++ es), (zvE, pt), (slE, slices), (tbE, winTabWords)]
      [fs0, ptr curE, gen ^ τ, ptr rhoE, ptr wtsE, inv, outv, ptr zvE, ptr slE, ptr tbE, stream]
      (Returns [tok, ptr curE * gen ^ xs.length])
      (fun rd t ↦ exKT rd t ∧ VkKT S s'.perm t) Bvk

/-- Forgetting the decoration. -/
theorem VkCompleteAtBKT.toD {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ Bvk : ℕ} (h : VkCompleteAtBKT fs cert κ Bvk) :
    VkCompleteAtBKD fs cert κ Bvk :=
  fun τ S chis cs es xs pt slices outv inv fs0 tok stream s' curE rhoE wtsE zvE slE tbE h1 h2 h3 h4 h5 h6 h7 ↦
    (h τ S chis cs es xs pt slices outv inv fs0 tok stream s' curE rhoE wtsE zvE slE tbE h1 h2 h3 h4 h5 h6
      h7).mono le_rfl fun _ _ ht ↦ ht.1

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, decorated and owning its accesses**,
given its sections' facts on every honest run and its callees complete by their predicates (`vkTs`). -/
theorem verify_keccak_completeAtBKT_of {κ : ℕ}
    (hS : ∀ D : VkData, D.Ok → ∀ (P : VkPlace) (rd : Reader), rd.free = true →
      MemL rd (D.VL P) → D.SecsOk P rd)
    (hK : ∀ D : VkData, D.Ok → ∀ (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E),
      KidsGBTs LeanVM.Guest.B2C.fs cert κ (D.vkTs OB)
        (D.kids LeanVM.Guest.B2C.fs OB curE rhoE wtsE zvE slE tbE stream)
        (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86)) :
    VkCompleteAtBKT LeanVM.Guest.B2C.fs cert κ vkBound := by
  intro τ S chis cs es xs pt slices outv inv fs0 tok stream s' curE rhoE wtsE zvE slE tbE hτ1 hτ2
    hchis hcs hes hc hrun
  obtain ⟨D, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h, rfl, rfl, rfl⟩ :=
    vkData_of_run hτ1 hτ2 hchis hcs hes hc hrun
  have hB64 : vkBound < 2 ^ 64 - 1 := by
    have h30 := LeanVM.Guest.B2C.fs_lt fn_idx% «verify_keccak»
    unfold vkBound
    generalize LeanVM.Guest.B2C.fs fn_idx% «verify_keccak» = x at h30 ⊢
    omega
  refine CompleteAtDTBR.monoP ((completeAt_flatGBEQs (fs := LeanVM.Guest.B2C.fs) (cert := cert) find_vkO vk_loopF
    vk_pathExact κ (D.lin curE rhoE wtsE zvE slE tbE) (D.args fs0 stream curE rhoE wtsE zvE slE tbE)
    [tok, ptr curE * gen ^ D.xs.length] (vk_body.trans vkT_pre) vkPre_flat.1 vkPre_addrs
    vkPre_noLoadIte D.sizes (fun _ fps ↦ D.own LeanVM.Guest.B2C.fs curE rhoE wtsE fps)
    (fun _ fps ↦ own_fit D h _ _ _ _ fps)
    (fun fp ↦ D.kids LeanVM.Guest.B2C.fs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») curE rhoE
      wtsE zvE slE tbE stream)
    (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86)
    (vkKidsB LeanVM.Guest.B2C.fs D.τ 148 40 50 62 86).sum
    (fun fp ↦ D.vkTs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak»))
    (fun _ ↦ by simp [vkTs, kids]) (fun _ _ T hT t ht ↦ by
      simp only [vkTs, List.mem_map] at hT
      obtain ⟨i, -, rfl⟩ := hT
      exact (vkTk_exKT ht).1)
    (fun _ _ σ ↦ D.VkQ σ) (fun _ ↦ hK D h _ curE rhoE wtsE zvE slE tbE stream)
    (fun _ ↦ kids_bound _ _ curE rhoE wtsE zvE slE tbE stream 148 40 50 62 86)
    (fun fp fps outs hlen _ hout rd hlow hB hLin hto ↦
      vk_obl h LeanVM.Guest.B2C.fs curE rhoE wtsE zvE slE tbE fs0 stream tok (hS D h)
        (Q := D.VkQ) (fun _ _ hm hs ↦ vk_q h hm hs) fp fps outs hlen
        hout rd hlow hB hLin hto)).monoV ?_ fun _ _ _ _ h ↦ h) fun rd fp' t rets _ _ hv hbo hpl htot _
          ⟨hx, fp, σ, bufs, ks, fn, es, vs, ht, hf, hw, hQ, hK'⟩ ↦ ?_
  · have h1 := vkKidsB_le D.τ
    have h2 := vkWords_le h.1 h.2.1
    rw [sizes_sum D]
    unfold vkBound
    unfold vkBufW at h2
    omega
  subst ht
  rw [find_vkO, Option.some.injEq] at hf
  subst hf
  rw [vk_body] at hw
  obtain ⟨hcd, hkd, hpd, h682, h673, h53⟩ := hQ
  have hl : (calls es).length ≤ ((D.vkTs (fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak»)).map
      fun T ↦ T rd).length := by
    rw [vk_calls_es hw]; simp [vkTs, vkCalls_length]
  have hbd : (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).total LeanVM.Guest.B2C.fs ≤ 2 ^ 64 - 1 +
      (Memory.Tree.node fn_idx% «verify_keccak» σ bufs ks).block LeanVM.Guest.B2C.fs coreProgram.loop := by
    omega
  obtain ⟨⟨L, hs, hKs, hc⟩, hown⟩ := vk_kt h hv hcd hpd h682 h673 h53 (by rw [Tree.BufsOk] at hbo; exact hbo.1)
    (kids_bufAddrs_pairwise_win hpl hbo le_rfl hbd) (own_kids_bufAddrs_apart_win hpl hbo le_rfl hbd) hw hl hK'
  refine ⟨⟨hx, Tree.every_node.mpr ⟨hkd, ?_⟩⟩, Tree.KSpecOwn.toOnIO ⟨L, hs, hKs, hc⟩, hown⟩
  obtain ⟨fn2, hf2, -, es2, vs2, hw2, -, -, hkv⟩ := hv
  rw [find_vkO, Option.some.injEq] at hf2
  subst hf2
  rw [vk_body, hw, Out.ret.injEq] at hw2
  obtain ⟨rfl, rfl⟩ := hw2
  exact everyKids_of_kidsT_ex _ _ ks hl hkv hK' fun T hT k _ _ hTk _ ↦ by
    simp only [vkTs, List.map_map, List.mem_map] at hT
    obtain ⟨i, -, rfl⟩ := hT
    exact (vkTk_exKT (OB := fp + LeanVM.Guest.B2C.fs fn_idx% «verify_keccak») (i := i) (rd := rd) (t := k) hTk).2

variable {cert : FnId → V → ℕ}

open VkData in
/-- **`verify_keccak` is complete, placed, within `vkBound` words at `B2C.fs`, by a tree of `exKT` decorated on its
token-access cells and owning its accesses**, from the sponge before the run to the permutation of the one after
it. -/
theorem verify_keccak_completeAtBKT_fs {κ : ℕ} (hκ : 11 ≤ κ) : VkCompleteAtBKT LeanVM.Guest.B2C.fs cert κ vkBound :=
  verify_keccak_completeAtBKT_of
    (fun _ h _ _ hf hm ↦
      have hd := head_ok h hf hm
      have fi := first_ok h hf hm hd
      have op := open_ok h hf hm hd fi
      have sl := slices_ok h hf hm hd op
      ⟨hd, fi, steps_ok h hf hm hd fi, op, sl, fin_ok h hf hm hd fi op sl⟩)
    fun D h OB curE rhoE wtsE zvE slE tbE stream ↦
      D.kids_completeKS h hκ
        (fun first hf ↦ (packLoop_totalLeOn_fs _ (by interval_cases first <;> simp [packLoopName])).1)
        (fun first hf ↦ (remLoop_totalLeOn_fs _ (by interval_cases first <;> simp [remLoopName])).1)
        vkLoop_totalLeOn_fs plain4_totalLe_fs plain6_totalLe_fs LeanVM.Guest.B2C.fs_tailKey_le OB curE rhoE wtsE
        zvE slE tbE stream

end
end LeanVM.Guest.B1.VerifySub

/-
  LeanVM.Guest.B1.KeccakGkr.VkCLoop

  `verify_keccak`'s loadless callees, completely and placed: the copy loop and the plain rounds,
  each within a bound.
-/

module

public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.KeccakGkr.CopyLoop
public import LeanVM.Guest.B1.KeccakGkr.RecIn
public import LeanVM.Guest.B1.KeccakGkr.FlatGB
public import LeanVM.Guest.B1.KeccakGkr.LayerCLift
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Memory.Size
import LeanVM.Guest.Value.Bits
public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
import LeanVM.Guest.B1.KeccakGkr.PackChain
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_keccak_loop0
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.B1.KeccakGkr.PlainCompleteIn
import LeanVM.Guest.B1.Tables.FlatAtT
import LeanVM.Guest.Value.FieldBits
import Mathlib.Data.List.GetD

/-!
# The copy loop, completely

The copy loop from `x = 1` to `N = g^m` stores at `dst·g^j` the word at `src·g^j`, `j < m`. With
those words in memory (`hcp`) and both addresses in a region `R` at every counter (`hR`), the loop
runs loading from `R` (`copyLoop_relIn`): per iteration the valuation is written out
(`copyStepσ`), one tree per iteration, the next one its only callee.

`loop_completeB`, `plain_completeB`: the copy loop within `m` iterations' words and its frame, the
plain rounds within their words, placed on a layout. `kidsGB_of_zip`, `kidsGBound_le_sum`: bounded
callees entry by entry, and their words when every call is entered.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- An iteration's statements before its return. -/
def copyPre (name : FnId) : List Stmt := (copyLoopT name).dropLast

theorem copyLoopT_split (name : FnId) : copyLoopT name = copyPre name ⧺ [.ret []] := rfl

theorem copy_straight (name : FnId) : (copyPre name).all Stmt.straight = true := rfl

theorem copy_loads (name : FnId) :
    (copyPre name).filterMap Stmt.loadS = [(.n 4, 0), (.n 6, 0)] := rfl

theorem copy_calls (name : FnId) :
    (copyPre name).filterMap Stmt.callS = [(some (.n 9), name, [.n 11, .n 1, .n 2, .n 3], [])] :=
  rfl

/-- An iteration's valuation at `x`, copying `v`. -/
noncomputable def copyStepσ (x N dst src v : E) : Val :=
  B1.Val.ofArgs [x, N, dst, src, src * x, v, dst * x, word 2 0, x * word 2 0,
    x * word 2 0 + N, word 2 0, x * word 2 0]

/-- **One iteration on its loads' region**, the next one (if any) given. -/
theorem copyLoop_relIn_step {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = copyLoopT name)
    (hpar : fn.params = [.n (val% «verify_keccak_loop0» "xt"), .n (val% «verify_keccak_loop0» "bound"), .n 2, .n 3])
    {rd : Reader} {R : ℕ → Prop} {dst src : E} {m k : ℕ} (hk : k < m)
    (hcp : ∃ v, LoadHolds rd (src * gen ^ k) 0 v ∧ LoadHolds rd (dst * gen ^ k) 0 v)
    (hR : InR R (src * gen ^ k) 0 ∧ InR R (dst * gen ^ k) 0)
    (hnext : k + 1 < m → coreProgram.RelIn rd R name [gen ^ (k + 1), gen ^ m, dst, src] []) :
    coreProgram.RelIn rd R name [gen ^ k, gen ^ m, dst, src] [] := by
  obtain ⟨v, hs, hd⟩ := hcp
  set σ := copyStepσ (gen ^ k) (gen ^ m) dst src v with hσ
  have hw : walk σ fn.body = .ret ((copyPre name).flatMap (slEvs σ)) [] := by
    rw [hb, copyLoopT_split]
    exact walk_straight σ [] _ (copy_straight name)
  have e2 : word 2 0 = gen := word_gen
  refine relIn_of_walk coreProgram_wf hf (by rw [hpar]; rfl) hw rfl
    (fun e he ↦ ?_) (fun A hA ↦ ?_) (fun c hc ht ↦ ?_)
  · simp only [copyPre, copyLoopT, List.dropLast, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, slEvs, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · show σ (.n (val% «verify_keccak_loop0» "s0#0")) = σ (.n 3) * σ (.n (val% «verify_keccak_loop0» "xt")); rfl
    · show LoadHolds rd (σ (.n (val% «verify_keccak_loop0» "s0#0"))) 0 (σ (.n (val% «verify_keccak_loop0» "s0#1")))
      exact hs
    · show σ (.n (val% «verify_keccak_loop0» "s0#2")) = σ (.n 2) * σ (.n (val% «verify_keccak_loop0» "xt")); rfl
    · show LoadHolds rd (σ (.n (val% «verify_keccak_loop0» "s0#2"))) 0 (σ (.n (val% «verify_keccak_loop0» "s0#1")))
      exact hd
    · rfl
    · show σ (.n (val% «verify_keccak_loop0» "s2#1")) =
        σ (.n (val% «verify_keccak_loop0» "xt")) * σ (.n (val% «verify_keccak_loop0» "s2#0")); rfl
    · show σ (.n (val% «verify_keccak_loop0» "s2#2")) =
        σ (.n (val% «verify_keccak_loop0» "s2#1")) + σ (.n (val% «verify_keccak_loop0» "bound")); rfl
    · rfl
    · show σ (.n (val% «verify_keccak_loop0» "s2#4")) =
        σ (.n (val% «verify_keccak_loop0» "xt")) * σ (.n (val% «verify_keccak_loop0» "s2#3")); rfl
    · show IsInK (σ (.n (val% «verify_keccak_loop0» "s2#2")))
      show IsInK (gen ^ k * word 2 0 + gen ^ m)
      rw [e2, ← pow_succ]
      exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _)
    · split <;> trivial
  · rw [loadAddrs_straight σ _ (copy_straight name), copy_loads] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · exact hR.1
    · exact hR.2
  · rw [(straight_parts σ _ (copy_straight name)).2.2.2, copy_calls] at hc
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hc
    subst hc
    simp only [mkCall, decide_eq_true_eq] at ht
    have hk1 : k + 1 < m := by
      by_contra hge
      apply ht
      show gen ^ k * word 2 0 + gen ^ m = 0
      rw [e2, ← pow_succ, show k + 1 = m by omega]
      exact e_add_eq_zero_iff.mpr rfl
    show coreProgram.RelIn rd R name [gen ^ k * word 2 0, gen ^ m, dst, src] []
    rw [e2, ← pow_succ]
    exact hnext hk1

/-- **The copy loop runs on its loads' region** from `x = 1`, with `N = g^m`. -/
theorem copyLoop_relIn {name : FnId} {fn : Fn} (hf : coreProgram.find? name = some fn)
    (hb : fn.body = copyLoopT name)
    (hpar : fn.params = [.n (val% «verify_keccak_loop0» "xt"), .n (val% «verify_keccak_loop0» "bound"), .n 2, .n 3])
    {rd : Reader} {R : ℕ → Prop} {dst src : E} {m : ℕ}
    (hcp : ∀ j < m, ∃ v, LoadHolds rd (src * gen ^ j) 0 v ∧ LoadHolds rd (dst * gen ^ j) 0 v)
    (hR : ∀ j < m, InR R (src * gen ^ j) 0 ∧ InR R (dst * gen ^ j) 0) :
    IsInK (1 + gen ^ m) ∧
      (1 + gen ^ m ≠ 0 → coreProgram.RelIn rd R name [1, gen ^ m, dst, src] []) := by
  refine ⟨by rw [← pow_zero gen]; exact isInK_add (gen_pow_isInK _) (gen_pow_isInK _), fun hne ↦ ?_⟩
  have key : ∀ t k, k + 1 + t = m →
      coreProgram.RelIn rd R name [gen ^ k, gen ^ m, dst, src] [] := by
    intro t
    induction t with
    | zero =>
      intro k hk
      exact copyLoop_relIn_step hf hb hpar (by omega) (hcp k (by omega)) (hR k (by omega))
        (fun h ↦ absurd h (by omega))
    | succ t ih =>
      intro k hk
      exact copyLoop_relIn_step hf hb hpar (by omega) (hcp k (by omega)) (hR k (by omega))
        (fun _ ↦ ih (k + 1) (by omega))
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact absurd (e_add_eq_zero_iff.mpr (pow_zero gen).symm) hne
  · have := key (m - 1) 0 (by omega)
    rwa [pow_zero] at this

/-- `verify_keccak`'s loadless callees. -/
def vkKidS : List FnId :=
  [fn_idx% «verify_keccak_loop0», fn_idx% «keccak_plain_rounds__L4», fn_idx% «keccak_plain_rounds__L5»]

theorem vkKidS_pure : coreProgram.PureIn vkKidS := Tables.pureIn_of_pureInB (by decide +kernel)

end

open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public noncomputable section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- `KidsGB` from the calls and their bounds, pairwise. -/
theorem kidsGB_of_zip {κ : ℕ} : ∀ {ks : List KidG} {Bs : List ℕ}, ks.length = Bs.length →
    (∀ kb ∈ ks.zip Bs, kb.1.taken = true → ∀ ps, CompleteAtFB fs cert κ kb.1.f
      (fun p ↦ kb.1.Lin (ps ++ [p])) (kb.1.args ps) (fun p ↦ kb.1.Out (ps ++ [p])) kb.2) →
    KidsGB fs cert κ ks Bs
  | [], _, _, _ => trivial
  | _ :: _, [], hl, _ => by simp at hl
  | k :: ks, B :: Bs, hl, h =>
    ⟨fun ht ps ↦ h (k, B) (by simp) ht ps,
      kidsGB_of_zip (by simpa using hl) fun kb hkb ↦ h kb (List.mem_cons_of_mem _ hkb)⟩

/-- Every call entered, the callees' words are at most the bounds' sum. -/
theorem kidsGBound_le_sum : ∀ (ks : List KidG) (Bs : List ℕ), (∀ k ∈ ks, k.taken = true) →
    kidsGBound fs ks Bs ≤ Bs.sum
  | [], _, _ => Nat.zero_le _
  | k :: ks, [], h => by
    have := kidsGBound_le_sum ks [] fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')
    simp only [kidsGBound, h k List.mem_cons_self, ↓reduceIte, List.headD_nil, List.tail_nil,
      List.sum_nil] at this ⊢
    omega
  | k :: ks, B :: Bs, h => by
    have := kidsGBound_le_sum ks Bs fun k' hk' ↦ h k' (List.mem_cons_of_mem _ hk')
    simp only [kidsGBound, h k List.mem_cons_self, ↓reduceIte, List.headD_cons, List.tail_cons,
      List.sum_cons]
    omega

/-- **The copy loop, complete within `m * KC` and its frame**: its run's words per iteration and
its one phantom frame. -/
theorem loop_completeB {KC : ℕ}
    (hT : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (κ : ℕ) {L : Main.Layout} {m : ℕ} (hm1 : 0 < m) (hm2 : m < ordG)
    {db sb dj sj : ℕ} {dw sw : List E} (hd : (db, dw) ∈ L) (hs : (sb, sw) ∈ L)
    (hdl : dj + m ≤ dw.length) (hsl : sj + m ≤ sw.length)
    (heq : ∀ j < m, dw.getD (dj + j) 0 = sw.getD (sj + j) 0) {dst src : E}
    (hdst : dst = ptr db * gen ^ dj) (hsrc : src = ptr sb * gen ^ sj) :
    CompleteAtB fs cert κ fn_idx% «verify_keccak_loop0» L [1, gen ^ m, dst, src] (Returns [])
      (m * KC + fs fn_idx% «verify_keccak_loop0») := by
  refine CompleteAtDTB.toCompleteAtB (completeAtDTB_of_relIn vkKidS_pure (by simp [vkKidS])
    (fun rd t rets' hn hv hb' ↦ ?_) fun rd _ hmem ↦ ?_)
  · have h1 := hT rd t _ rets' hn (loopPre_gen hm1 (by unfold ordG at hm2; omega) _) hv hb'
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
    rwa [gen_pow_eq_ofK, logG_spec (by unfold ordG at hm2; omega)] at h1
  have hD := memL_entry hmem hd
  have hS' := memL_entry hmem hs
  subst hdst hsrc
  refine (copyLoop_relIn find_copyLoop copyLoop_body rfl (m := m) (fun j hj ↦ ⟨dw.getD (dj + j) 0, ?_, ?_⟩)
    (fun j hj ↦ ⟨?_, ?_⟩)).2 (gen_pow_ne_one hm1 hm2)
  · rw [mul_assoc, ← pow_add, loadHolds_mul_gen_pow, heq j hj, add_zero]
    exact ClaimLay.getD_load hS' (by omega)
  · rw [mul_assoc, ← pow_add, loadHolds_mul_gen_pow, add_zero]
    exact ClaimLay.getD_load hD (by omega)
  · rw [mul_assoc, ← pow_add]; exact inR_entry hs (by omega)
  · rw [mul_assoc, ← pow_add]; exact inR_entry hd (by omega)

/-- **The plain rounds over `n ∈ [4, 5]` coordinates, complete within `K`.** -/
theorem plain_completeB {n : ℕ} (hn : n ∈ [4, 5]) {K : ℕ}
    (hT : TotalLe coreProgram fs (plainName n) fun _ ↦ K) (κ : ℕ) {L : Main.Layout}
    {args rets : List E} (hm : ∀ rd, MemL rd L → MeaningPlainRounds n rd args rets)
    (hcur : ∀ k < 2 * n, InR (RegionL L) (args.getD 5 0) k)
    (hpt : ∀ k < n, InR (RegionL L) (args.getD 7 0) k) :
    CompleteAtB fs cert κ (plainName n) L args (Returns rets) K :=
  CompleteAtDTB.toCompleteAtB (completeAtDTB_of_relIn vkKidS_pure
    (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl <;> simp [vkKidS, plainName])
    (fun rd t rets' hn' hv hb ↦ hT rd t args rets' hn' hv hb)
    fun rd _ hmem ↦ keccak_plain_rounds_relIn hn (hm rd hmem) hcur hpt)

end
end LeanVM.Guest.B1.VerifySub

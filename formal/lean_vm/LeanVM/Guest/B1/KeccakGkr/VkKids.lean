/-
  LeanVM.Guest.B1.KeccakGkr.VkKids

  `verify_keccak`'s callees, complete where it places them, within their bounds.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.VkLay
public import LeanVM.Guest.B1.KeccakGkr.OpenFree
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
public import LeanVM.Guest.Memory.LoopPre
public import LeanVM.Guest.Memory.SizeTotal
public import LeanVM.Guest.Memory.Size
import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.Protocol.Keccak.Rmfe
import LeanVM.Guest.B1.KeccakGkr.LayerW
import LeanVM.Guest.B1.KeccakGkr.Algebra
import LeanVM.Guest.B1.KeccakGkr.PlainCompleteIn
import LeanVM.Guest.Exact.FreeVk
import LeanVM.Guest.B1.Fwd.PureIn
import LeanVM.Guest.Memory.Straight
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# `verify_keccak`'s callees

On a `VkData` `D`, the opening's records at `OB`, the claims' records at `OB + 5y`:

* `kids`: the twelve layers (`layKid`), the plain rounds over the pack's first four coordinates
  (`plain4K`), the opening's loop (`loop0K`, its records `openRec`, the last claim's point in
  layer `11`'s buffers) and the plain rounds over the slot (`plain6K`);
* `kidsB`: their bounds, `layerWords` a layer, `62`, `(τ - 4)·KC` and the loop's frame, `86`;
* `kids_complete`: each complete where it is placed, within its bound, by trees exact at every
  node (`KidsGBT`); `kids_bound`: their words at most the bounds' sum.

The memory facts: the stream's parts (`xs_ms`), the opening's records (`openW_load`), the plain
rounds' challenges and claims as prefixes of the opening's (`run_take`, `run_succ`, `run_drop`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Guest.Memory LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

theorem kSum_eq_range : ∀ (l : List E), l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0
  | [] => by simp
  | a :: l => by
    rw [List.sum_cons, kSum_eq_range l, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-- The equality weights sum to `1`. -/
theorem sumE_eqKernel' (pt : List E) : sumE (eqKernel pt) = 1 := by
  have h : ∀ (l : List E) a, l.foldl (· + ·) a = a + l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih => intro a; simp [ih, add_assoc]
  rw [show sumE (eqKernel pt) = (eqKernel pt).sum by simpa [sumE] using h _ 0, kSum_eq_range,
    eqKernel_length, ← sum_eqAt pt]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [eqKernel_getD]
  simp only [Finset.mem_range.1 hw, ↓reduceIte]

theorem ptr_gen_pow (b j : ℕ) : ptr b * gen ^ j = ptr (b + j) := by
  rw [gen_pow_eq_ofK, ← ofK_mul]
  unfold Parameters.addressOfIndex
  rw [← pow_add]

/-- Word `m·j + e` of blocks of `m` words. -/
theorem flatMap_range_getD (f : ℕ → List E) (m : ℕ) (hf : ∀ j, (f j).length = m) :
    ∀ n j e, j < n → e < m → ((List.range n).flatMap f).getD (m * j + e) 0 = (f j).getD e 0
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, j, e, hj, he => by
    have hl : ((List.range n).flatMap f).length = m * n := by
      simp [List.length_flatMap, hf, mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_or_ge j n with h | h
    · rw [List.getD_append _ _ _ _ (by rw [hl]; nlinarith), flatMap_range_getD f m hf n j e h he]
    · obtain rfl : j = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, Nat.add_sub_cancel_left]

theorem pairs_split {rd : Reader} {p : E} {ms : List (E × E)} {k : ℕ} (hk : k ≤ ms.length)
    (h : ReadsAt rd p (ms.flatMap fun m ↦ [m.1, m.2])) :
    ReadsAt rd p ((ms.take k).flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (p * gen ^ (2 * k)) ((ms.drop k).flatMap fun m ↦ [m.1, m.2]) := by
  rw [← List.take_append_drop k ms, List.flatMap_append, readsAt_append, pairs_length,
    List.length_take, min_eq_left hk] at h
  exact h

theorem list_split {rd : Reader} {p : E} {l : List E} {k : ℕ} (hk : k ≤ l.length)
    (h : ReadsAt rd p l) : ReadsAt rd p (l.take k) ∧ ReadsAt rd (p * gen ^ k) (l.drop k) := by
  rw [← List.take_append_drop k l, readsAt_append, List.length_take, min_eq_left hk] at h
  exact h

theorem readsAt_load {rd : Reader} {p : E} {l : List E} {k : ℕ} (h : ReadsAt rd p l)
    (hk : k < l.length) : LoadHolds rd (p * gen ^ k) 0 (l.getD k 0) := by
  rw [loadHolds_mul_gen_pow, add_zero, List.getD_eq_getElem _ _ hk]
  exact h k hk

namespace VkData

variable {D : VkData}

theorem c0_mu (h : D.Ok) : D.c0.mu.length = 16 := by
  have h1 := h.1
  have h2 := h.2.2.1
  have hl : (D.inst.take 4).length = 4 := by simp only [inst, List.length_take]; omega
  simp only [c0, keccakFirstClaim, eqKernel_length, hl]
  rfl

theorem locPt_length (h : D.Ok) {k : ℕ} (hk : k < 12) :
    ((D.layer k).locPt (firstOf k)).length = 11 := by
  rw [LayerData.locPt, LayerData.loc, layerLocal, localRunF_length, (D.layer_ok h hk).local_len]

theorem layer_succ_c (h : D.Ok) {k : ℕ} (hk : k < 12) :
    (D.layer (k + 1)).c = (D.layer k).next (firstOf k) := by
  show (D.chain (k + 1)).1 = _
  rw [D.layer_succ h hk]

theorem L_eq (h : D.Ok) : D.L = D.chain 12 := by
  simp only [chain, L, keccakDepth]
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [ok_Ts h])]

/-- The last claim's point: layer `11`'s pack challenges. -/
theorem L_point (h : D.Ok) : D.L.1.point = (D.layer 11).chs (firstOf 11) := by
  rw [L_eq h, D.layer_succ h (by norm_num : 11 < 12)]
  rfl

/-- **Claim `k`'s layout holds what `ClaimLay.Ok` asks.** -/
theorem CLk_ok (h : D.Ok) (fs : FnId → ℕ) (B rhoE wtsE : ℕ) {k : ℕ} (hk : k < 12) (pp : ℕ) :
    (D.CLk fs B rhoE wtsE k pp).Ok (firstOf k) (D.layer k).c (D.layer k).y := by
  rcases k with _ | k
  · have hmu := c0_mu h
    simp only [CLk, ClaimLay.Ok, firstOf, ↓reduceIte, show (D.layer 0).c = D.c0 from rfl]
    refine ⟨cw0_length D h rhoE wtsE, hmu, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [cw0]
    · simp [cw0, c0, keccakFirstClaim, sumE_eqKernel']
    · simp [cw0]
    · simp [cw0]
    · intro i hi; simp [cw0, show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega]
    · exact ⟨h.2.2.2.1, by simp only [c0, keccakFirstClaim, output, firstWeights]⟩
  · have hk' : k < 12 := by omega
    have hc := layer_succ_c h hk'
    have hlocL := locPt_length h hk'
    have hmu : ((D.layer k).next (firstOf k)).mu.length = 16 := keccakInstanceWeights_length _
    have hf : firstOf (k + 1) = 0 := rfl
    simp only [CLk, ClaimLay.Ok, hf, hc, outRec, LayerData.outW]
    refine ⟨by simp [hmu], hmu, ?_, by simp, by simp, by simp, by simp,
      fun i hi ↦ by simp [show 6 + i = i + 1 + 1 + 1 + 1 + 1 + 1 by omega], ?_⟩
    · simp only [LayerData.y, hc]
    · simp only [show (0 : ℕ) = 1 ↔ False by decide, ↓reduceIte]
      refine ⟨lanesOut_length _ _, by simp, by simp, hlocL, ?_⟩
      simp only [LayerData.next, layerClaim]
      rw [laterWeights]
      exact congrArg keccakLinearTranspose (batch_factor _ hlocL _)

/-! ## The honest data's lists -/

theorem ms_length (h : D.Ok) : D.ms.length = D.τ + 6 := h.2.2.2.2.2.2.1

theorem point_length (h : D.Ok) : D.point.length = D.τ + 6 := by
  rw [point, P, plainRun_length, ms_length h]

theorem inst_length (h : D.Ok) : D.inst.length = D.τ := by
  have := h.2.2.1; simp only [inst, List.length_take]; omega

/-- The opening's rounds, cut after `n`. -/
theorem run_split (n : ℕ) : D.P = ((plainRun (D.ms.take n) D.v0 D.g.2).1 ++
      (plainRun (D.ms.drop n) (plainRun (D.ms.take n) D.v0 D.g.2).2.1
        (plainRun (D.ms.take n) D.v0 D.g.2).2.2).1,
    (plainRun (D.ms.drop n) (plainRun (D.ms.take n) D.v0 D.g.2).2.1
      (plainRun (D.ms.take n) D.v0 D.g.2).2.2).2.1,
    (plainRun (D.ms.drop n) (plainRun (D.ms.take n) D.v0 D.g.2).2.1
      (plainRun (D.ms.take n) D.v0 D.g.2).2.2).2.2) := by
  rw [P, show D.L.1.value + D.g.1 * (D.committed + D.g.1 * D.inv) = D.v0 from rfl]
  conv_lhs => rw [← List.take_append_drop n D.ms]
  exact plainRun_append _ _ _ _

theorem run_take_length (h : D.Ok) {n : ℕ} (hn : n ≤ D.τ + 6) :
    (plainRun (D.ms.take n) D.v0 D.g.2).1.length = n := by
  rw [plainRun_length, List.length_take, ms_length h]; omega

/-- **The first `n` rounds' challenges** are the point's first `n` coordinates. -/
theorem run_take (h : D.Ok) {n : ℕ} (hn : n ≤ D.τ + 6) :
    (plainRun (D.ms.take n) D.v0 D.g.2).1 = D.point.take n := by
  rw [point, run_split n, List.take_left' (run_take_length h hn)]

/-- **The rounds after `n`**: their challenges are the point's rest, their claim the opening's. -/
theorem run_drop (h : D.Ok) {n : ℕ} (hn : n ≤ D.τ + 6) :
    (plainRun (D.ms.drop n) (plainRun (D.ms.take n) D.v0 D.g.2).2.1
        (plainRun (D.ms.take n) D.v0 D.g.2).2.2).1 = D.point.drop n ∧
      (plainRun (D.ms.drop n) (plainRun (D.ms.take n) D.v0 D.g.2).2.1
        (plainRun (D.ms.take n) D.v0 D.g.2).2.2).2.1 = D.P.2.1 := by
  refine ⟨?_, by rw [run_split n]⟩
  rw [point, run_split n, List.drop_left' (run_take_length h hn)]

/-- **Round `n`**: its challenge is the point's coordinate `n`, its claim the plain round's. -/
theorem run_succ (h : D.Ok) {n : ℕ} (hn : n < D.τ + 6) :
    (plainRun (D.ms.take (n + 1)) D.v0 D.g.2).1 =
        (plainRun (D.ms.take n) D.v0 D.g.2).1 ++ [D.point.getD n 0] ∧
      (plainRun (D.ms.take (n + 1)) D.v0 D.g.2).2.1 = (D.ms.getD n (0, 0)).1 +
        D.point.getD n 0 * (((plainRun (D.ms.take n) D.v0 D.g.2).2.1 + (D.ms.getD n (0, 0)).2) +
          D.point.getD n 0 * (D.ms.getD n (0, 0)).2) := by
  have hml := ms_length h
  have hl := run_take_length h (n := n) (by omega)
  have hp : D.point.getD n 0 = (plainRun (D.ms.take (n + 1)) D.v0 D.g.2).1.getD n 0 := by
    rw [run_take h (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by omega)]
  have e1 : D.ms.take (n + 1) = D.ms.take n ++ [D.ms.getD n (0, 0)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  rw [hp, e1, plainRun_append]
  generalize D.ms.getD n (0, 0) = m
  obtain ⟨c0, c2⟩ := m
  simp only [plainRun]
  refine ⟨?_, ?_⟩ <;> simp [hl]

/-- The point of layer `k`'s first claim... the layers' words: `84 + 2y` a layer. -/
theorem Ts_xs_length (h : D.Ok) : (D.Ts.flatMap ltXs).length = 12 * (84 + 2 * (D.τ - 3)) := by
  have hc : ∀ T ∈ D.Ts, (ltXs T).length = 84 + 2 * (D.τ - 3) := by
    intro T hT
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
    have hi' : i < 12 := by rw [← ok_Ts h]; exact hi
    have hok := D.layer_ok h hi'
    have e : (D.layer i).xs = ltXs D.Ts[i] := by
      rw [show D.Ts[i] = D.T i by
        simp only [T, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]]
      rfl
    rw [← e, LayerData.xs_length hok.product_len hok.pack_len hok.local_len, D.layer_y h hi'.le]
    omega
  rw [List.length_flatMap, List.map_congr_left hc, List.map_const', List.sum_replicate, ok_Ts h,
    smul_eq_mul]

theorem xs_length (h : D.Ok) : D.xs.length = D.lcur 12 + 2 * (D.τ + 6) + 64 := by
  have hsl : D.slices.length = 64 := h.2.2.2.2.2.2.2.1
  simp only [xs, List.length_append, List.length_singleton, Ts_xs_length h, pairs_length,
    ms_length h, hsl, lcur]

/-- **The stream's opening part**: the rounds' words after the layers', then the slices. -/
theorem xs_ms (h : D.Ok) {rd : Reader} {curE : ℕ} (hr : ReadsAt rd (ptr curE) D.xs) :
    ReadsAt rd (ptr (curE + D.lcur 12)) (D.ms.flatMap fun m ↦ [m.1, m.2]) ∧
      ReadsAt rd (ptr (curE + D.lcur 12 + 2 * (D.τ + 6))) D.slices := by
  rw [xs, readsAt_append, readsAt_append] at hr
  obtain ⟨⟨-, h1⟩, h2⟩ := hr
  have hl : ([D.committed] ++ D.Ts.flatMap ltXs).length = D.lcur 12 := by
    simp only [List.length_append, List.length_singleton, Ts_xs_length h, lcur]
  rw [hl, ptr_gen_pow] at h1
  rw [List.length_append, hl, pairs_length, ms_length h, ptr_gen_pow, ← Nat.add_assoc] at h2
  exact ⟨h1, h2⟩

/-- **The opening's record `j`** in memory. -/
theorem openW_load {rd : Reader} {OB curE j i : ℕ} (hr : ReadsAt rd (ptr OB) (D.openW curE))
    (hj : j < D.τ - 3) (hi : i < 5) :
    LoadHolds rd (ptr OB * gen ^ (5 * j)) i ((D.openRec curE j).getD i 0) := by
  have hf : ∀ j, (D.openRec curE j).length = 5 := fun _ ↦ by simp [openRec]
  rw [loadHolds_mul_gen_pow, ← flatMap_range_getD (D.openRec curE) 5 hf (D.τ - 3) j i hj hi]
  have hl : 5 * j + i < (D.openW curE).length := by
    simp only [openW, List.length_flatMap, hf, List.map_const', List.length_range,
      List.sum_replicate, smul_eq_mul]
    nlinarith
  rw [show (List.range (D.τ - 3)).flatMap (D.openRec curE) = D.openW curE from rfl,
    List.getD_eq_getElem _ _ hl]
  exact hr _ hl

/-! ## The opening's rounds -/

/-- **The opening's coordinate `n`** is the challenge of round `n`: the sponge after the first `n` rounds, its two
words absorbed, squeezed. -/
theorem point_getD_squeeze (h : D.Ok) {n : ℕ} (hn : n < D.τ + 6) :
    D.point.getD n 0 = (((plainRun (D.ms.take n) D.v0 D.g.2).2.2.absorb (D.ms.getD n (0, 0)).1 dsObserve).absorb
      (D.ms.getD n (0, 0)).2 dsObserve).squeeze.1 := by
  have hml := ms_length h
  have e1 : D.ms.take (n + 1) = D.ms.take n ++ [D.ms.getD n (0, 0)] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  have hs := (run_succ h hn).1
  rw [e1, plainRun_append] at hs
  generalize D.ms.getD n (0, 0) = m at hs ⊢
  obtain ⟨c0, c2⟩ := m
  simp only [plainRun, List.append_cancel_left_eq, List.cons.injEq, and_true] at hs
  exact hs.symm

/-- **The Spec's sponge state iteration `j` of the opening's loop permutes**: after the opening's first `4 + j`
rounds. -/
noncomputable def openState (j : ℕ) : KeccakState := (plainRun (D.ms.take (4 + j)) D.v0 D.g.2).2.2.state

/-- **The words iteration `j` reads**: its cursor in the record, the round's two stream words there, the
coordinate `4 + j` at `z_pack·g^j`. -/
theorem open_words_at (h : D.Ok) {rd : Reader} {OB curE rhoE zvE LB j : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) (hj : j < D.τ - 4) :
    LoadHolds rd (ptr OB * (gen ^ j) ^ 5) 1 (ptr (curE + D.lcur 12 + 8 + 2 * j)) ∧
      LoadHolds rd (ptr (curE + D.lcur 12 + 8 + 2 * j)) 0 (D.ms.getD (4 + j) (0, 0)).1 ∧
      LoadHolds rd (ptr (curE + D.lcur 12 + 8 + 2 * j)) 1 (D.ms.getD (4 + j) (0, 0)).2 ∧
      LoadHolds rd (ptr zvE * gen ^ 4 * gen ^ j) 0 (D.point.getD (4 + j) 0) := by
  have hτ := h.1
  have hml := ms_length h
  have hR := memL_entry hm (b := OB) (ws := D.openW curE) (by simp)
  have hX := memL_entry hm (b := curE) (ws := D.xs) (by simp)
  have hZ := memL_entry hm (b := zvE) (ws := D.point) (by simp)
  have hpl := point_length h
  have hpairs := (pairs_split (k := 4 + j) (by omega) (xs_ms h hX).1).2
  rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons, readsAt_append] at hpairs
  have hm4 : D.ms[4 + j]'(by omega) = D.ms.getD (4 + j) (0, 0) :=
    (List.getD_eq_getElem _ _ (by omega)).symm
  rw [hm4] at hpairs
  have hcur : ptr (curE + D.lcur 12) * gen ^ (2 * (4 + j)) = ptr (curE + D.lcur 12 + 8 + 2 * j) := by
    rw [ptr_gen_pow]; congr 1; omega
  rw [hcur] at hpairs
  have lc0 := hpairs.1 0 (by simp)
  have lc2 := hpairs.1 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at lc0 lc2
  refine ⟨?_, lc0, lc2, ?_⟩
  · rw [← pow_mul, mul_comm j 5]
    exact openW_load hR (by omega) (by norm_num)
  · rw [mul_assoc, ← pow_add]
    exact readsAt_load hZ (by omega)

end VkData

/-! ## The callees -/

/-- `verify_keccak`'s other callees: the opening's loop and the two plain rounds. -/
def vkCallS : List FnId := [fn_idx% «verify_keccak_loop0», fn_idx% «keccak_plain_rounds__L4»,
  fn_idx% «keccak_plain_rounds__L6»]

theorem vkCallS_pure : coreProgram.PureIn vkCallS := Tables.pureIn_of_pureInB (by decide +kernel)

/-- `CompleteAtDTBR` at every frame pointer. -/
theorem CompleteAtDTBR.toFBT {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : Main.Layout}
    {args : List E} {Out : List E → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) :
    CompleteAtFBT fs cert k f (fun _ ↦ Lin) args (fun _ ↦ Out) T B := fun fp ↦ h fp

namespace VkData

variable {D : VkData}

/-- **An iteration of the opening's loop**, as a memory holding its words holds it. -/
theorem open_free_at (h : D.Ok) {rd : Reader} {OB curE rhoE zvE LB j : ℕ}
    (hm : MemL rd [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
      (LB, (D.layer 11).chs (firstOf 11))]) (hj : j < D.τ - 4) :
    OpenFree rd (ptr OB) (ptr zvE * gen ^ 4) (ptr LB) (ptr rhoE * gen ^ 4) (gen ^ j) := by
  have hτ := h.1
  have hml := ms_length h
  have hR := memL_entry hm (b := OB) (ws := D.openW curE) (by simp)
  have hX := memL_entry hm (b := curE) (ws := D.xs) (by simp)
  have hZ := memL_entry hm (b := zvE) (ws := D.point) (by simp)
  have hRho := memL_entry hm (b := rhoE) (ws := D.inst ++ D.q.1) (by simp)
  have hLB := memL_entry hm (b := LB) (ws := (D.layer 11).chs (firstOf 11)) (by simp)
  have hpl := point_length h
  have hil := inst_length h
  have hchs : ((D.layer 11).chs (firstOf 11)).length = D.τ - 3 := by
    rw [LayerData.chs_length (D.layer_ok h (by norm_num)).pack_len, D.layer_y h (by norm_num)]
  have hrec : ∀ i < 5, LoadHolds rd (ptr OB * (gen ^ j) ^ 5) i ((D.openRec curE j).getD i 0) :=
    fun i hi ↦ by rw [← pow_mul, mul_comm j 5]; exact openW_load hR (by omega) hi
  have hrec' : ∀ i < 5, LoadHolds rd (ptr OB * (gen ^ j) ^ 5) (5 + i)
      ((D.openRec curE (j + 1)).getD i 0) := fun i hi ↦ by
    have := openW_load hR (j := j + 1) (by omega) hi
    rw [loadHolds_mul_gen_pow] at this
    rw [← pow_mul, loadHolds_mul_gen_pow, show j * 5 + (5 + i) = 5 * (j + 1) + i by ring]
    exact this
  -- the round's stream words
  have hpairs := (pairs_split (k := 4 + j) (by omega) (xs_ms h hX).1).2
  rw [List.drop_eq_getElem_cons (by omega), List.flatMap_cons, readsAt_append] at hpairs
  have hm4 : D.ms[4 + j]'(by omega) = D.ms.getD (4 + j) (0, 0) :=
    (List.getD_eq_getElem _ _ (by omega)).symm
  rw [hm4] at hpairs
  have hcur : ptr (curE + D.lcur 12) * gen ^ (2 * (4 + j)) = ptr (curE + D.lcur 12 + 8 + 2 * j) := by
    rw [ptr_gen_pow]; congr 1; omega
  rw [hcur] at hpairs
  have lc0 := hpairs.1 0 (by simp)
  have lc2 := hpairs.1 1 (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at lc0 lc2
  -- the challenge, the coordinates
  have lch : LoadHolds rd (ptr zvE * gen ^ 4 * gen ^ j) 0 (D.point.getD (4 + j) 0) := by
    rw [mul_assoc, ← pow_add]; exact readsAt_load hZ (by omega)
  have llv : LoadHolds rd (ptr LB * gen ^ j) 0 (((D.layer 11).chs (firstOf 11)).getD j 0) :=
    readsAt_load hLB (by omega)
  have lpv : LoadHolds rd (ptr rhoE * gen ^ 4 * gen ^ j) 0 (D.inst.getD (4 + j) 0) := by
    rw [mul_assoc, ← pow_add]
    have := readsAt_load hRho (k := 4 + j) (by simp; omega)
    rwa [List.getD_append _ _ _ _ (by omega)] at this
  -- the next record
  obtain ⟨hs1, hs2⟩ := run_succ h (n := 4 + j) (by omega)
  have hrl := run_take_length h (n := 4 + j) (by omega)
  set r := plainRun (D.ms.take (4 + j)) D.v0 D.g.2 with hr
  set ch := D.point.getD (4 + j) 0
  have hLp : D.L.1.point.getD j 0 = ((D.layer 11).chs (firstOf 11)).getD j 0 := by rw [L_point h]
  have hLl : D.L.1.point.length = D.τ - 3 := by rw [L_point h, hchs]
  have hd4 : (r.1 ++ [ch]).drop 4 = r.1.drop 4 ++ [ch] := List.drop_append_of_le_length (by omega)
  have ht4 : (r.1 ++ [ch]).take 4 = r.1.take 4 := List.take_append_of_le_length (by omega)
  have hid : (D.inst.drop 4).take (j + 1) = (D.inst.drop 4).take j ++ [D.inst.getD (4 + j) 0] := by
    rw [take_succ_getD _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, Nat.add_comm]
  have hdl : (r.1.drop 4).length = j := by simp; omega
  refine ⟨0, ptr (curE + D.lcur 12 + 8 + 2 * j), r.2.1,
    eqEval (D.L.1.point.take j) (r.1.drop 4),
    eqEval (D.inst.take 4) (r.1.take 4) * eqEval ((D.inst.drop 4).take j) (r.1.drop 4),
    (D.ms.getD (4 + j) (0, 0)).1, (D.ms.getD (4 + j) (0, 0)).2, ch,
    ((D.layer 11).chs (firstOf 11)).getD j 0, D.inst.getD (4 + j) 0, 0,
    hrec 0 (by norm_num), hrec 1 (by norm_num), hrec 2 (by norm_num), hrec 3 (by norm_num),
    hrec 4 (by norm_num), lc0, lc2, lch, llv, lpv, hrec' 0 (by norm_num), ?_, ?_, ?_, ?_⟩
  · have := hrec' 1 (by norm_num)
    convert this using 1
    show _ = ptr (curE + D.lcur 12 + 8 + 2 * (j + 1))
    rw [ptr_gen_pow, show curE + D.lcur 12 + 8 + 2 * j + 2 = curE + D.lcur 12 + 8 + 2 * (j + 1) by
      omega]
  · have := hrec' 2 (by norm_num)
    convert this using 1
    show _ = (plainRun (D.ms.take (4 + (j + 1))) D.v0 D.g.2).2.1
    rw [show 4 + (j + 1) = 4 + j + 1 by omega, hs2]
    ring
  · have := hrec' 3 (by norm_num)
    convert this using 1
    show _ = eqEval (D.L.1.point.take (j + 1)) ((plainRun (D.ms.take (4 + (j + 1))) D.v0 D.g.2).1.drop 4)
    rw [show 4 + (j + 1) = 4 + j + 1 by omega, hs1, hd4, take_succ_getD _ (by omega),
      eqEval_snoc' _ _ _ _ (by simp [hdl]; omega), hLp]
    ring
  · have := hrec' 4 (by norm_num)
    convert this using 1
    show _ = eqEval (D.inst.take 4) ((plainRun (D.ms.take (4 + (j + 1))) D.v0 D.g.2).1.take 4) *
      eqEval ((D.inst.drop 4).take (j + 1)) ((plainRun (D.ms.take (4 + (j + 1))) D.v0 D.g.2).1.drop 4)
    rw [show 4 + (j + 1) = 4 + j + 1 by omega, hs1, hd4, ht4, hid,
      eqEval_snoc' _ _ _ _ (by simp [hdl]; omega)]
    ring

/-! ## The callees placed -/

/-- **The plain rounds over the pack's first four coordinates**: from the token `0` and the
cursor after the layers' words, on the batched claim `v0`. -/
noncomputable def plain4K (curE rhoE wtsE zvE slE tbE : ℕ) : KidG where
  f := plainName 4
  taken := true
  args _ := [0, ptr (curE + D.lcur 12), D.v0, ptr zvE, ptr tbE]
  Lin _ := D.lin curE rhoE wtsE zvE slE tbE
  Out _ := Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * 0), (plainRun (D.ms.take (4 + 0)) D.v0 D.g.2).2.1]

/-- **The opening's loop**: its records at `OB`, the last claim's point in layer `11`'s buffers
(the frame pointer before the loop's twelfth). -/
noncomputable def loop0K (fs : FnId → ℕ) (OB curE rhoE zvE tbE : ℕ) : KidG where
  f := fn_idx% «verify_keccak_loop0»
  taken := true
  args ps := [1, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr (lb fs 11 (ps.getD 11 0)),
    ptr rhoE * gen ^ 4]
  Lin qs := [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
    (lb fs 11 (qs.dropLast.getD 11 0), (D.layer 11).chs (firstOf 11))]
  Out _ := Returns []

/-- **The plain rounds over the slot**, from the opening's last record. -/
noncomputable def plain6K (curE rhoE wtsE zvE slE tbE : ℕ) : KidG where
  f := plainName 6
  taken := true
  args _ := [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)),
    (plainRun (D.ms.take (4 + (D.τ - 4))) D.v0 D.g.2).2.1, ptr zvE * gen ^ D.τ, ptr tbE]
  Lin _ := D.lin curE rhoE wtsE zvE slE tbE
  Out _ := Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12, D.P.2.1]

/-- **The calls**, in order: the twelve layers, the claims' records after the opening's
(`OB + 5y`), then the opening's plain rounds, loop and slot rounds. -/
noncomputable def kids (fs : FnId → ℕ) (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E) :
    List KidG :=
  (List.range 12).map (D.layKid fs (OB + 5 * (D.τ - 3)) rhoE wtsE curE tbE stream) ++
    [D.plain4K curE rhoE wtsE zvE slE tbE, D.loop0K fs OB curE rhoE zvE tbE,
      D.plain6K curE rhoE wtsE zvE slE tbE]

end VkData

/-- **The calls' bounds**: a layer's words, the plain rounds' `K4` and `K6`, the loop's `KC` an
iteration and its frame. -/
def vkKidsB (fs : FnId → ℕ) (τ KP KR KC K4 K6 : ℕ) : List ℕ :=
  (List.range 12).map (fun k ↦ layerWords fs (firstOf k) (τ - 3) KP KR) ++
    [K4, (τ - 4) * KC + fs fn_idx% «verify_keccak_loop0», K6]

namespace VkData

variable {D : VkData} {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem lin_mem {curE rhoE wtsE zvE slE tbE : ℕ} :
    (curE, D.xs) ∈ D.lin curE rhoE wtsE zvE slE tbE ∧ (zvE, D.point) ∈ D.lin curE rhoE wtsE zvE slE tbE :=
  ⟨by simp [lin], by simp [lin]⟩

/-- **The plain rounds over the pack's first four coordinates, complete.** -/
theorem plain4_complete (h : D.Ok) {K : ℕ} (hT : TotalLe coreProgram fs (plainName 4) fun _ ↦ K)
    (κ curE rhoE wtsE zvE slE tbE : ℕ) :
    CompleteAtDTBR fs cert κ (plainName 4) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12), D.v0, ptr zvE, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * 0), (plainRun (D.ms.take (4 + 0)) D.v0 D.g.2).2.1])
      exT K := by
  have hτ := h.1
  have hxl := xs_length h
  have hpl := point_length h
  have hml := ms_length h
  refine CompleteAtB.toDTBE (CompleteAtDTB.toCompleteAtB (completeAtDTB_of_relIn vkCallS_pure
    (by simp [vkCallS, plainName]) (fun rd t rets' hn hv hb ↦ hT rd t _ rets' hn hv hb)
    fun rd hlow hmem ↦ keccak_plain_rounds_relIn (n := 4) (by simp) ?_ (fun k hk ↦ ?_)
      (fun k hk ↦ ?_))) (.free plain4_exactFree)
  · have hX := memL_entry hmem lin_mem.1
    have hZ := memL_entry hmem lin_mem.2
    have h1 := (pairs_split (k := 4) (by omega) (xs_ms h hX).1).1
    have h2 := (list_split (k := 4) (by omega) hZ).1
    rw [← run_take h (by omega)] at h2
    have H := plainRunR_free hlow.free_eq (cur := ptr (curE + D.lcur 12)) (point := ptr zvE)
      (D.ms.take 4) 0 D.v0 D.g.2 0 (fun t' v' ↦ [0, ptr (curE + D.lcur 12 + 8 + 2 * 0),
        (plainRun (D.ms.take (4 + 0)) D.v0 D.g.2).2.1] = [t', ptr (curE + D.lcur 12) * gen ^ (2 * 4), v'])
      (by simpa using h1) (by simpa using h2) (by simp [ptr_gen_pow])
    rw [List.length_take, min_eq_left (by omega)] at H
    exact H
  · show InR _ (ptr (curE + D.lcur 12)) k
    rw [← ptr_gen_pow]
    exact inR_entry lin_mem.1 (by omega)
  · show InR _ (ptr zvE) k
    rw [show ptr zvE = ptr zvE * gen ^ 0 by simp]
    exact inR_entry lin_mem.2 (by omega)

/-- **The plain rounds over the slot, complete.** -/
theorem plain6_complete (h : D.Ok) {K : ℕ} (hT : TotalLe coreProgram fs (plainName 6) fun _ ↦ K)
    (κ curE rhoE wtsE zvE slE tbE : ℕ) :
    CompleteAtDTBR fs cert κ (plainName 6) (D.lin curE rhoE wtsE zvE slE tbE)
      [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)),
        (plainRun (D.ms.take (4 + (D.τ - 4))) D.v0 D.g.2).2.1, ptr zvE * gen ^ D.τ, ptr tbE]
      (Returns [0, ptr (curE + D.lcur 12 + 8 + 2 * (D.τ - 4)) * gen ^ 12, D.P.2.1]) exT K := by
  have hτ := h.1
  have hxl := xs_length h
  have hpl := point_length h
  have hml := ms_length h
  rw [show 4 + (D.τ - 4) = D.τ by omega,
    show curE + D.lcur 12 + 8 + 2 * (D.τ - 4) = curE + D.lcur 12 + 2 * D.τ by omega]
  refine CompleteAtB.toDTBE (CompleteAtDTB.toCompleteAtB (completeAtDTB_of_relIn vkCallS_pure
    (by simp [vkCallS, plainName]) (fun rd t rets' hn hv hb ↦ hT rd t _ rets' hn hv hb)
    fun rd hlow hmem ↦ keccak_plain_rounds_relIn (n := 6) (by simp) ?_ (fun k hk ↦ ?_)
      (fun k hk ↦ ?_))) (.free plain6_exactFree)
  · have hX := memL_entry hmem lin_mem.1
    have hZ := memL_entry hmem lin_mem.2
    have h1 := (pairs_split (k := D.τ) (by omega) (xs_ms h hX).1).2
    rw [ptr_gen_pow] at h1
    have h2 := (list_split (k := D.τ) (by omega) hZ).2
    obtain ⟨hd1, hd2⟩ := run_drop h (n := D.τ) (by omega)
    rw [← hd1] at h2
    have H := plainRunR_free hlow.free_eq (cur := ptr (curE + D.lcur 12 + 2 * D.τ))
      (point := ptr zvE * gen ^ D.τ) (D.ms.drop D.τ) 0 _ _ 0
      (fun t' v' ↦ [0, ptr (curE + D.lcur 12 + 2 * D.τ) * gen ^ 12, D.P.2.1] =
        [t', ptr (curE + D.lcur 12 + 2 * D.τ) * gen ^ (2 * 6), v'])
      (by simpa using h1) (by simpa using h2) (by rw [hd2]; simp [ite_self])
    rw [List.length_drop, show D.ms.length - D.τ = 6 by omega] at H
    exact H
  · show InR _ (ptr (curE + D.lcur 12 + 2 * D.τ)) k
    rw [show curE + D.lcur 12 + 2 * D.τ = curE + (D.lcur 12 + 2 * D.τ) by omega, ← ptr_gen_pow]
    exact inR_entry lin_mem.1 (by omega)
  · show InR _ (ptr zvE * gen ^ D.τ) k
    exact inR_entry lin_mem.2 (by omega)

/-- **The opening's loop, complete**, within `KC` an iteration and its frame. -/
theorem loop0_complete (h : D.Ok) {KC : ℕ}
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (κ OB curE rhoE zvE tbE LB : ℕ) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_keccak_loop0»
      [(OB, D.openW curE), (curE, D.xs), (zvE, D.point), (rhoE, D.inst ++ D.q.1),
        (LB, (D.layer 11).chs (firstOf 11))]
      [1, gen ^ (D.τ - 4), ptr OB, ptr tbE, ptr zvE * gen ^ 4, ptr LB, ptr rhoE * gen ^ 4]
      (Returns []) exT ((D.τ - 4) * KC + fs fn_idx% «verify_keccak_loop0») := by
  have hτ := h.1
  have hτ2 := h.2.1
  have hm0 : 0 < D.τ - 4 := by omega
  have hlt : D.τ - 4 < 2 ^ 64 - 1 := by omega
  refine CompleteAtB.toDTBE (completeAt_of_rel_pureBatF vkCallS_pure (by simp [vkCallS])
    (fun rd hfr hm ↦ openLoop_rel hfr hm0 fun j hj ↦ D.open_free_at h hm hj) κ
    (fun rd t hn hv hb ↦ ?_)) (.free vk_loop0_exactFree)
  have := hC rd t _ _ hn (loopPre_gen hm0 hlt _) hv hb
  simp only [List.getD_cons_succ, List.getD_cons_zero] at this
  rwa [Memory.logG_gen_pow hlt] at this

/-- **`verify_keccak`'s calls, complete where it places them**, within `vkKidsB`, by trees exact at
every node. -/
theorem kids_complete (h : D.Ok) {κ : ℕ} (hκ : 11 ≤ κ) {KP KR KC K4 K6 : ℕ}
    (hP : ∀ first < 2, TotalLeOn coreProgram fs (packLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KP + fs (packLoopName first))
    (hR : ∀ first < 2, TotalLeOn coreProgram fs (remLoopName first) LoopPre
      fun a ↦ logG (a.getD 1 0) * KR + fs (remLoopName first))
    (hC : TotalLeOn coreProgram fs fn_idx% «verify_keccak_loop0» LoopPre
      fun a ↦ logG (a.getD 1 0) * KC + fs fn_idx% «verify_keccak_loop0»)
    (h4 : TotalLe coreProgram fs (plainName 4) fun _ ↦ K4)
    (h6 : TotalLe coreProgram fs (plainName 6) fun _ ↦ K6) (htk : ∀ f, fs (tailKey f) ≤ fs f)
    (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E) :
    KidsGBT fs cert κ exT (D.kids fs OB curE rhoE wtsE zvE slE tbE stream)
      (vkKidsB fs D.τ KP KR KC K4 K6) := by
  refine kidsGBT_of_zip (by simp [kids, vkKidsB]) fun kb hkb _ ps ↦ ?_
  rw [kids, vkKidsB, List.zip_append (by simp), List.zip_map'] at hkb
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_append, List.mem_cons,
    List.mem_map, List.mem_range, List.not_mem_nil, or_false] at hkb
  rcases hkb with ⟨s, hs, rfl⟩ | rfl | rfl | rfl
  · -- layer `s`
    have hy := D.layer_y h (k := s) (by omega)
    have hf2 : firstOf s < 2 := by unfold firstOf; split <;> omega
    have H := layer_completeAtFBE (fs := fs) (cert := cert) hf2 hκ (D.layer s)
      (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE s (ps.getLast?.getD 0)) (curE + D.lcur s)
      (OB + 5 * (D.τ - 3) + 22 * (s + 1)) tbE (fs0 := 0)
      (p0 := if s = 0 then D.committed else 0) (p1 := if s = 0 then word 0 dsObserve else 0)
      (iota := keccakIota D.τ s (D.layer s).c) (st := stream) (t' := 0) (hP _ hf2) (hR _ hf2)
      (D.layer_ok h hs) (CLk_ok h fs _ rhoE wtsE hs _) htk
    have hb : (D.CLk fs (OB + 5 * (D.τ - 3)) rhoE wtsE s (ps.getLast?.getD 0)).bclaim =
        OB + 5 * (D.τ - 3) + 22 * s := by
      cases s <;> rfl
    rw [hb, hy] at H
    simp only [layKid, List.dropLast_concat, List.getLast?_concat, Option.getD_some, lb]
    exact H
  · exact CompleteAtDTBR.toFBT (plain4_complete h h4 κ curE rhoE wtsE zvE slE tbE)
  · have H := CompleteAtDTBR.toFBT (loop0_complete (cert := cert) h hC κ OB curE rhoE zvE tbE
      (lb fs 11 (ps.getD 11 0)))
    simp only [loop0K, List.dropLast_concat]
    exact H
  · exact CompleteAtDTBR.toFBT (plain6_complete h h6 κ curE rhoE wtsE zvE slE tbE)

/-- **The calls' words are at most their bounds' sum.** -/
theorem kids_bound (fs : FnId → ℕ) (OB curE rhoE wtsE zvE slE tbE : ℕ) (stream : E)
    (KP KR KC K4 K6 : ℕ) :
    kidsGBound fs (D.kids fs OB curE rhoE wtsE zvE slE tbE stream) (vkKidsB fs D.τ KP KR KC K4 K6) ≤
      (vkKidsB fs D.τ KP KR KC K4 K6).sum :=
  kidsGBound_le_sum _ _ fun k hk ↦ by
    simp only [kids, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with ⟨s, -, rfl⟩ | rfl | rfl | rfl <;> rfl

end VkData

end
end LeanVM.Guest.B1.VerifySub

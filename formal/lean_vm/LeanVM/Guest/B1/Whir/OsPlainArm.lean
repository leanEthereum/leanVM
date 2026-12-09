/-
  LeanVM.Guest.B1.Whir.OsPlainArm

  `open_stacked`'s node from its arm reads in the caller's words or off its token cells, its point buffers off them.
-/

module

public import LeanVM.Guest.B1.Whir.OsKSpecArm
public import LeanVM.Guest.B1.Place.ArmPlain
public import LeanVM.Guest.Memory.RetokPlainApart
import LeanVM.Guest.B1.Main.PlainKids
import LeanVM.Guest.B1.Place.LpPlain
import LeanVM.Guest.B1.Place.LpProof
import LeanVM.Guest.B1.Whir.HelperAll
import LeanVM.Guest.Memory.GuestHints
import LeanVM.Guest.Memory.HintsLocal
import LeanVM.Guest.CoreIds
import LeanVM.Parameters.Generator

/-!
# `open_stacked`'s plain reads

`osPlain_of_arm`: a node of `open_stacked__L{m}` built by its arm (`OsNodeAt` from `fp`, its callees satisfying
`Arm.armTsR`), placed with at most `2^64 - 1` words, reads in the caller's words or off its token cells
(`Tree.PlainIn`), and its results `1` and `2` point at `pointCap` words no token access of it takes. Its own reads are
its loads (in the caller's words or its buffers), its heap hints' words and its runs' cells; a callee's are those of
its region (`KidG`, by its role: `os_arm_g2`): the caller's words and the buffers, at a level after its positions its
window pointers and its `level_positions`' decoders' runs, which that `level_positions` (`kidsT_lvTs_sq`), placed where
the window pointers name (`winW_tie`, `regionL_lpRuns_shift`), claims off its rows (`LpPlain.claim_off`); a
`level_positions`' own its records' and window table's words (`LpPlain`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-! ## Callees loading no token -/

theorem ownNoLoad_of_nodeK {f : FnId} {σ : Val} (h : NodeK coreProgram guestTk f σ) : OwnNoLoad guestTk f σ := by
  intro e he
  unfold Tree.events at he
  simp only [Tree.name, Tree.val] at he
  split at he
  · next fn hf =>
    split at he
    · next es vs hw =>
      cases e with
      | atom a =>
        cases a with
        | load x p off => exact NodeK.noTokLoad h fn es vs hf hw x p off he
        | _ => trivial
      | _ => trivial
    · simp at he
  · simp at he

theorem ownNoLoad_of_noTok {f : FnId} {σ : Val} (h : ∀ v, guestTk f v = false) : OwnNoLoad guestTk f σ := by
  intro e _
  cases e with
  | atom a =>
    cases a with
    | load x p off => exact h x
    | _ => trivial
  | _ => trivial

/-- **A tree of a plain callee loads no token.** -/
theorem os_plain_noLoad {i : ℕ} (hi : i ∈ osPlainRoots) {rd : Reader} {t : Memory.Tree} {args rets : List E}
    (hn : t.name = i + 1) (hv : t.Valid coreProgram rd args rets) : t.Every (OwnNoLoad guestTk) := by
  have h := osPlain_ok
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hM, hLM⟩, hL⟩, hR⟩ := h
  have hlt := hR i hi
  simp only [Nat.blt_eq] at hlt
  exact (every_of_everyIn (coreProgram_plainIn hM hLM hL rd) t hv ⟨i, List.mem_append_left _ hi, hlt, hn⟩).mono
    fun _ _ hf => ownNoLoad_of_noTok hf.1

/-- **A tree of an honest named callee loads no token.** -/
theorem os_leaf_noLoad {f : FnId} (hf : f ∈ osLeafFns) {rd : Reader} {t : Memory.Tree} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) (hn : t.name = f) : t.Every (OwnNoLoad guestTk) :=
  every_of_everyIn (coreProgram_noLoadIn osLeaf_cover osLeaf_sub osLeaf_noLoad rd) t hv
    ⟨f - 1, List.mem_map_of_mem hf, (osLeaf_fns f hf).1, hn.trans (osLeaf_fns f hf).2⟩

theorem leaf_of_msg {f : FnId} (hk : isMsgKind f = true) : f ∈ osLeafFns := by
  obtain ⟨n, nonce, hK⟩ : ∃ n nonce, osKindOf f = some (.msg n nonce) := by
    unfold isMsgKind at hk
    split at hk
    · next n nonce h => exact ⟨n, nonce, h⟩
    · cases hk
  have he := osKindEntry_ok hK
  simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
  rw [he.2]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he.1))

theorem leaf_of_spf {f : FnId} {n : ℕ} (hk : osKindOf f = some (.spf n)) : f ∈ osLeafFns := by
  have he := osKindEntry_ok hk
  simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
  rw [he.2]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he.1))

/-! ## The callees by their roles -/

/-- **What a node's plain reads take of a callee entered at a call**: covered, and accessing no token cell, placed
loading from a region within `G`, or satisfying `Lp`. -/
def KidG (fs : FnId → ℕ) (cert : FnId → V → ℕ) (rd : Reader) (G : ℕ → Prop) (Lp : Tree → Prop) (c : Call)
    (T : Tree → Prop) : Prop :=
  ∀ k, T k → k.name = c.f → (∃ a r, k.Valid coreProgram rd a r) →
    k.TokCover coreProgram guestTk ∧ ((k.accs coreProgram guestTk = [] ∧
      ∃ R, k.PlacedIn coreProgram fs cert R ∧ ∀ i, R i → G i) ∨ Lp k)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {rd : Reader} {G : ℕ → Prop} {Lp : Tree → Prop}

theorem kidG_noLoad {c' : Call} {P : Tree → Prop}
    (hP : ∀ k, P k → k.name = c'.f → (∃ a r, k.Valid coreProgram rd a r) → k.Every (OwnNoLoad guestTk))
    (hR : ∀ k, P k → ∃ R, k.PlacedIn coreProgram fs cert R ∧ ∀ i, R i → G i) : KidG fs cert rd G Lp c' P :=
  fun k hT hn ⟨a, r, hv⟩ =>
    let he := hP k hT hn ⟨a, r, hv⟩
    ⟨tokCover_of_every k he, Or.inl ⟨Main.accs_nil_of_every k a r hv he, hR k hT⟩⟩

/-- **The entered callees against their calls' relation.** -/
theorem kidsT_zipR {R : Call → (Tree → Prop) → Prop} : ∀ {cs : List Call} {Ts : List (Tree → Prop)}
    {ks : List Tree}, List.Forall₂ R cs Ts → KidsT cs Ts ks → ∀ c k, (c, k) ∈ cs.zip ks → c.taken = true →
      ∃ T, R c T ∧ T k
  | [], [], _, .nil, _ => fun _ _ h => by simp at h
  | _ :: _, _ :: _, [], .cons _ _, _ => fun _ _ h => by simp at h
  | _ :: _, T :: _, _ :: _, .cons h1 h2, hK => fun c' k' h ht => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with e | h
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      subst e1 e2
      exact ⟨T, h1, hK.1 ht⟩
    · exact kidsT_zipR h2 hK.2 c' k' h ht

/-! ## The levels' positions among the callees -/

theorem kidsT_nil {cs : List Call} {Ts : List (Tree → Prop)} : KidsT cs Ts [] := by
  cases cs <;> cases Ts <;> trivial

theorem kidsT_drop : ∀ {cs1 cs2 : List Call} {Ts1 Ts2 : List (Tree → Prop)} {ks : List Tree},
    Ts1.length = cs1.length → KidsT (cs1 ++ cs2) (Ts1 ++ Ts2) ks → KidsT cs2 Ts2 (ks.drop cs1.length)
  | [], _, [], _, _, _, h => h
  | _ :: _, _, _ :: _, _, [], _, _ => kidsT_nil
  | _ :: cs1, _, _ :: Ts1, _, _ :: _, hl, h => kidsT_drop (cs1 := cs1) (Ts1 := Ts1) (by simpa using hl) h.2
  | [], _, _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, _, [], _, _, hl, _ => by simp at hl

/-- **Each level's positions' callee satisfies its predicate**, entered. -/
theorem kidsT_lvTs_sq {TA TS TB : ℕ → Reader → Tree → Prop} : ∀ (lks : List OsLvK) (l0 : ℕ) (ks : List Tree),
    KidsT (lks.flatMap OsLvK.calls) (lvTs TA TS TB rd l0 lks) ks → (lks.flatMap OsLvK.calls).length ≤ ks.length →
      ∀ i (h : i < lks.length), lks[i].sq.taken = true →
        ∃ k ∈ ks, (lks[i].sq, k) ∈ (lks.flatMap OsLvK.calls).zip ks ∧ TS (l0 + i) rd k
  | [], _, _, _, _, i, h, _ => by simp at h
  | k :: lks, l0, ks, hK, hl, i, hi, ht => by
    have e1 : (k :: lks).flatMap OsLvK.calls = k.A ++ (k.sq :: (k.B ++ lks.flatMap OsLvK.calls)) := by
      simp [List.flatMap_cons, OsLvK.calls]
    have e2 : lvTs TA TS TB rd l0 (k :: lks) =
        k.A.map (fun _ => TA l0 rd) ++
          (TS l0 rd :: (k.B.map (fun _ => TB l0 rd) ++ lvTs TA TS TB rd (l0 + 1) lks)) := by
      simp [lvTs]
    rw [e1, e2] at hK
    rw [e1] at hl ⊢
    have hK1 := kidsT_drop (by simp) hK
    simp only [List.length_append, List.length_cons] at hl
    obtain ⟨k0, ks1, hks⟩ : ∃ k0 ks1, ks.drop k.A.length = k0 :: ks1 := by
      cases h : ks.drop k.A.length with
      | nil => have := congrArg List.length h; simp at this; omega
      | cons k0 ks1 => exact ⟨k0, ks1, rfl⟩
    rw [hks] at hK1
    have hzip : ∀ k' x, (x, k') ∈ (k.sq :: (k.B ++ lks.flatMap OsLvK.calls)).zip (ks.drop k.A.length) →
        (x, k') ∈ (k.A ++ (k.sq :: (k.B ++ lks.flatMap OsLvK.calls))).zip ks := by
      intro k' x h
      have hk := List.zip_append (l₁ := k.A) (l₂ := ks.take k.A.length) (r₁ := k.sq :: (k.B ++ lks.flatMap OsLvK.calls))
        (r₂ := ks.drop k.A.length) (by simp; omega)
      rw [List.take_append_drop] at hk
      rw [hk]
      exact List.mem_append_right _ h
    cases i with
    | zero =>
      refine ⟨k0, List.mem_of_mem_drop (hks ▸ List.mem_cons_self), ?_, hK1.1 ht⟩
      exact hzip k0 k.sq (by rw [hks]; exact List.mem_cons_self)
    | succ i =>
      have hK2 := kidsT_drop (by simp) hK1.2
      have hi' : i < lks.length := by simp at hi; omega
      have hlen : (lks.flatMap OsLvK.calls).length ≤ (ks1.drop k.B.length).length := by
        have := congrArg List.length hks
        simp only [List.length_drop, List.length_cons] at this ⊢
        omega
      obtain ⟨k', hk', hz, hT⟩ := kidsT_lvTs_sq lks (l0 + 1) _ hK2 hlen i hi' ht
      refine ⟨k', ?_, ?_, by rw [show l0 + (i + 1) = l0 + 1 + i by omega]; exact hT⟩
      · exact List.mem_of_mem_drop (hks ▸ List.mem_cons_of_mem _ (List.mem_of_mem_drop hk'))
      · refine hzip k' _ ?_
        rw [hks, List.zip_cons_cons]
        refine List.mem_cons_of_mem _ ?_
        have hk := List.zip_append (l₁ := k.B) (l₂ := ks1.take k.B.length) (r₁ := lks.flatMap OsLvK.calls)
          (r₂ := ks1.drop k.B.length) (by
            have := congrArg List.length hks
            simp only [List.length_drop, List.length_cons, List.length_take] at this ⊢
            omega)
        rw [List.take_append_drop] at hk
        rw [hk]
        exact List.mem_append_right _ hz

/-! ## Where a level's positions are placed -/

/-- **Two frames of level `l`'s positions whose window pointers a memory holds** are at the same address. -/
theorem winW_tie {c : OsCfg} {b0 l p p0 : ℕ} {L L' : Layout}
    (h : MemL rd (L ++ Arm.winW fs cert c b0 l p)) (h0 : MemL rd (L' ++ Arm.winW fs cert c b0 l p0))
    (hS : 0 < (osLvA c l).squeezes * (128 / (osLvA c l).depth)) : addressOfIndex p = addressOfIndex p0 := by
  have hk : 0 < (Arm.winPtrsA fs cert c l p).length := by rw [Arm.winPtrsA_length]; exact hS
  have hk0 : 0 < (Arm.winPtrsA fs cert c l p0).length := by rw [Arm.winPtrsA_length]; exact hS
  have e1 := (Arm.winW_load (Main.memL_append.mp h).2 hk).2
  have e2 := (Arm.winW_load (Main.memL_append.mp h0).2 hk0).2
  rw [e1, Option.some.injEq] at e2
  simp only [Arm.winPtrsA, sqWinPtrs, List.getElem_map, List.getElem_range, Nat.zero_div, Nat.zero_mod, sqDecPos,
    ↓reduceIte, qwPtrAt, lpKidsAt, zero_mul, pow_zero, mul_one] at e2
  have e3 := ofK_injective e2
  simp only [Nat.add_assoc] at e3
  obtain ⟨X, hX⟩ : ∃ X, addressOfIndex (p + X) = addressOfIndex (p0 + X) := ⟨_, e3⟩
  have e4 : g ^ p * g ^ X = g ^ p0 * g ^ X := by rw [← pow_add, ← pow_add]; exact hX
  exact mul_right_cancel₀ (gpow_ne_zero X) e4

/-- **A cell of the decoders' runs, `level_positions` at `p`**, past `p`, at the same place past `p0` one of them at
`p0`. -/
theorem regionL_lpRuns_shift {name loop : FnId} {S d cd : ℕ} {w : ℕ → E} {p : ℕ} (p0 : ℕ) {i : ℕ}
    (h : RegionL (lpRuns fs cert name loop S d cd w p) i) :
    p ≤ i ∧ RegionL (lpRuns fs cert name loop S d cd w p0) (i - p + p0) := by
  unfold lpRuns sqGroupRuns at h ⊢
  rcases os_regionL_append h with h | h
  · obtain ⟨q, hq, h1, h2⟩ := h
    simp only [qwRunL, List.mem_singleton] at hq
    subst hq
    simp only [lpKidsAt] at h1 h2
    refine ⟨by omega, Arm.regionL_append_left ⟨_, List.mem_singleton_self _, ?_, ?_⟩⟩ <;> simp only [lpKidsAt] <;> omega
  · obtain ⟨t', h0, ht, q, hq, h1, h2⟩ := regionL_sqRuns.mp h
    simp only [qwRunL, List.mem_singleton] at hq
    subst hq
    simp only [sqDecAt, lpKidsAt] at h1 h2
    refine ⟨by omega, Arm.regionL_append_right
      (regionL_sqRuns.mpr ⟨t', h0, ht, _, List.mem_singleton_self _, ?_, ?_⟩)⟩ <;>
      simp only [sqDecAt, lpKidsAt] <;> omega

/-! ## The arm's callees by their roles -/

section Roles

variable {c : OsCfg} {keys : List ℕ} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
  {pt pt1 : List E}

/-- **What the arm's callees read**: the callees' words, or at level `l` after its positions the words its frame
reads there. -/
def OsGood (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (Lin : Layout) (b0 : ℕ) (rd : Reader) (i : ℕ) : Prop :=
  RegionL (Arm.osLkA c b0 H.own Lin) i ∨ ∃ l < c.levels.length, ∃ p,
    MemL rd (Arm.osLkA c b0 H.own Lin ++ Arm.winW fs cert c b0 l p ++ Arm.runsS fs cert c H.D l p) ∧
    RegionL (Arm.osLkA c b0 H.own Lin ++ Arm.winW fs cert c b0 l p ++ Arm.runsS fs cert c H.D l p) i

/-- **A level's `level_positions` callee of the arm.** -/
def OsLpK (fs : FnId → ℕ) (cert : FnId → V → ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (Lin : Layout) (b0 : ℕ) (rd : Reader) (k : Tree) : Prop :=
  ∃ l < c.levels.length, Arm.armLpT H l rd k ∧ Arm.OsLpAt fs cert H Lin b0 l rd k

theorem kidG_plain (T : OsTokOk c keys) {c' : Call} {P : Tree → Prop} (hf : c'.f ∈ osPlainNames c)
    (hR : ∀ k, P k → ∃ R, k.PlacedIn coreProgram fs cert R ∧ ∀ i, R i → G i) : KidG fs cert rd G Lp c' P :=
  kidG_noLoad (fun k _ hn ⟨_, _, hv⟩ => by
    obtain ⟨hi, hpos⟩ := T.plain _ hf
    exact os_plain_noLoad hi (by rw [hn]; omega) hv) hR

theorem kidG_nodeK (T : OsTokOk c keys) {c' : Call} {P : Tree → Prop}
    (hP : ∀ t, P t → t.name ≠ fn_idx% «is_zero» → t.Every (NodeK coreProgram guestTk))
    (hR : ∀ k, P k → ∃ R, k.PlacedIn coreProgram fs cert R ∧ ∀ i, R i → G i) : KidG fs cert rd G Lp c' P :=
  kidG_noLoad (fun k hT _ ⟨_, _, hv⟩ => by
    by_cases hz : k.name = fn_idx% «is_zero»
    · obtain ⟨hi, hpos⟩ := T.plain _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact os_plain_noLoad hi (by omega) hv
    · exact (hP k hT hz).mono fun _ _ h => ownNoLoad_of_nodeK h) hR

/-- **The arm's calls against their predicates**: each callee covered, and accessing no token cell, placed loading
from a region the arm's callees read (`OsGood`), or a level's `level_positions` (`OsLpK`). -/
theorem os_arm_g2 (T : OsTokOk c keys) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (Lin : Layout)
    (b0 : ℕ) (σ : Val) {Bk : FnId → ℕ} :
    List.Forall₂ (KidG fs cert rd (OsGood fs cert H Lin b0 rd) (OsLpK fs cert H Lin b0 rd))
      ((Arm.headFrames c).map (Main.mkCall σ) ++
        ((Arm.osLvKOf σ c 0 c.levels (osHead c).2).flatMap OsLvK.calls ++
          (((Arm.osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
            (Arm.finFrames σ c).map (Main.mkCall σ))))
      (Arm.armTsR (fs := fs) (cert := cert) (Bd := some Bk) Lin b0 H σ rd) := by
  unfold Arm.armTsR
  refine f2_append (f2_map fun x hx => ?_) (f2_append (f2_lvTs _ _ _ rd _ 0 fun i hi => ?_) ?_)
  · -- the head's `assert_small_g_power`s
    refine kidG_plain T ?_ fun k hT => ⟨_, (hT Bk rfl).1.2, fun _ h => Or.inl h⟩
    simp only [Arm.headFrames, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact List.mem_cons_self
  · -- level `i`
    have hi' : i < c.levels.length := Arm.osLvKOf_length σ c 0 c.levels (osHead c).2 ▸ hi
    have hk : (Arm.osLvKOf σ c 0 c.levels (osHead c).2)[i] = Arm.lvK σ c i (osLvA c i) (osLvSt c i) := by
      have e := Arm.osLvKOf_get σ c 0 c.levels (osHead c).2 i hi'
      rw [Nat.zero_add, Arm.levels_getElem_eq hi'] at e
      exact e
    rw [hk, Nat.zero_add]
    have hA : ∀ c' ∈ (Arm.lvK σ c i (osLvA c i) (osLvSt c i)).A, c'.f ∈ osLeafFns := by
      intro c' hc'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
      rw [Arm.mkCall_f']
      have hN := T.names i hi'
      unfold osPreNamesOk at hN
      change x ∈ (osPreA c i).filterMap Main.Stmt.callS at hx
      by_cases hfin : i = c.yrLevel
      · simp only [hfin, ↓reduceIte] at hN
        obtain ⟨a1, r1, e, -⟩ := osPreA_calls_fin hfin
        rw [e, List.mem_singleton] at hx
        subst hx
        exact leaf_of_msg (hfin ▸ hN)
      · simp only [hfin, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hN
        obtain ⟨a1, r1, a2, e, -⟩ := osPreA_calls_mid hfin
        rw [e, List.mem_cons, List.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact leaf_of_msg hN.1
        · exact leaf_of_spf hN.2
    refine ⟨fun c' hc' => kidG_noLoad (fun k _ hn ⟨_, _, hv⟩ => os_leaf_noLoad (hA c' hc') hv hn)
        fun k hT => ⟨_, (hT Bk rfl).1.2, fun _ h => Or.inl h⟩,
      fun k hT _ _ => ⟨((hT Bk rfl).1.1.2.1).2, Or.inr ⟨i, hi', (hT Bk rfl).1.1, (hT Bk rfl).1.2⟩⟩,
      fun c' _ => kidG_nodeK T (fun t ht hz => ((ht Bk rfl).1.1.1 hz).2) fun k hT => ?_⟩
    obtain ⟨p, hm, hpl⟩ := (hT Bk rfl).1.2
    exact ⟨_, hpl, fun j hj => Or.inr ⟨i, hi', p, hm, hj⟩⟩
  · -- the closing rounds and the finish
    refine f2_range' _ (Arm.armRest σ c) 0 fun j x hx => ?_
    rw [Nat.zero_add]
    have hR : ∀ k, bdT fs (some Bk) (fun rd t ↦ Arm.armRestT H j rd t ∧
        t.PlacedIn coreProgram fs cert (RegionL (Arm.osLkA c b0 H.own Lin))) rd k →
        ∃ R, k.PlacedIn coreProgram fs cert R ∧ ∀ i, R i → OsGood fs cert H Lin b0 rd i :=
      fun k hT => ⟨_, (hT Bk rfl).1.2, fun _ h => Or.inl h⟩
    have hlen : (((Arm.osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ)).length = c.yrLog := by
      rw [List.length_map]; exact (Arm.osTlA_callS c).1
    unfold Arm.armRest at hx
    by_cases hj : j < c.yrLog
    · rw [List.getElem?_append_left (hlen ▸ hj), List.getElem?_map] at hx
      have e : ((Arm.osTlA c).filterMap Main.Stmt.callS)[j]? = some (tlFrame (osTlSt c j)) := osTl_get hj
      rw [e, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact kidG_noLoad (fun k _ hn ⟨_, _, hv⟩ => os_leaf_noLoad
        (show (Main.mkCall σ (tlFrame (osTlSt c j))).f ∈ osLeafFns from
          List.mem_append_right _ List.mem_cons_self) hv hn) hR
    · rw [List.getElem?_append_right (by omega)] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
      refine kidG_plain T ?_ hR
      rw [Arm.mkCall_f']
      exact finFrames_plain hy

end Roles

/-! ## Small facts -/

theorem kidsValid_length {σ : Val} : ∀ {cs : List Call} {ks : List Tree},
    Tree.KidsValid coreProgram rd σ cs ks → cs.length = ks.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, _, h⟩ => by simp [kidsValid_length h]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem kidsValid_ph {σ : Val} : ∀ {cs : List Call} {ks : List Tree} {c : Call} {k : Tree},
    Tree.KidsValid coreProgram rd σ cs ks → (c, k) ∈ cs.zip ks → c.taken = false → ∃ g σ', k = .phantom g σ'
  | [], [], _, _, _, h, _ => by simp at h
  | _ :: _, _ :: _, c', k', ⟨_, hkv, hv⟩, h, ht => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with e | h
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      subst e1 e2
      simp only [ht, Bool.false_eq_true, ↓reduceIte] at hkv
      exact hkv.1
    · exact kidsValid_ph hv h ht
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim

theorem kidsT_take : ∀ {cs1 cs2 : List Call} {Ts1 Ts2 : List (Tree → Prop)} {ks : List Tree},
    Ts1.length = cs1.length → KidsT (cs1 ++ cs2) (Ts1 ++ Ts2) ks → KidsT cs1 Ts1 ks
  | [], _, [], _, _, _, _ => trivial
  | _ :: _, _, _ :: _, _, [], _, _ => trivial
  | _ :: cs1, _, _ :: Ts1, _, _ :: _, hl, h => ⟨h.1, kidsT_take (cs1 := cs1) (Ts1 := Ts1) (by simpa using hl) h.2⟩
  | [], _, _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, _, [], _, _, hl, _ => by simp at hl

theorem mem_zip_drop {α β : Type} {l1 l2 : List α} {l3 : List β} (hl : l1.length ≤ l3.length) {x : α × β}
    (h : x ∈ l2.zip (l3.drop l1.length)) : x ∈ (l1 ++ l2).zip l3 := by
  have hk := List.zip_append (l₁ := l1) (l₂ := l3.take l1.length) (r₁ := l2) (r₂ := l3.drop l1.length)
    (by simp; omega)
  rw [List.take_append_drop] at hk
  rw [hk]
  exact List.mem_append_right _ h

theorem mem_zip_append_left {α β : Type} {l1 l2 : List α} {l3 : List β} {x : α × β} (h : x ∈ l1.zip l3) :
    x ∈ (l1 ++ l2).zip l3 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_zip] at hi
  refine List.mem_iff_getElem.mpr ⟨i, by simp; omega, ?_⟩
  simp [List.getElem_append_left (show i < l1.length by omega)]

theorem mem_zip_bases {b : ℕ} {sizes : List ℕ} {j : ℕ} (hj : j < sizes.length) :
    (sizes.getD j 0, (bases b sizes).getD j 0) ∈ sizes.zip (bases b sizes) := by
  have hl : (bases b sizes).length = sizes.length := os_length_bases b sizes
  refine List.mem_iff_getElem.mpr ⟨j, by simp [hl]; exact hj, ?_⟩
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by omega)]
  simp

/-- **The buffers' sizes**: the records' buffer, the point buffers holding `pointCap` words. -/
theorem os_bufs_ok : ∀ m < 11, ∀ ri < 4, osIxQposA < (osSizesL (osCfgR m ri)).length ∧
    osIxPtA (osCfgR m ri) < (osSizesL (osCfgR m ri)).length ∧ osIxPt1A (osCfgR m ri) < (osSizesL (osCfgR m ri)).length ∧
    pointCap ≤ (osSizesL (osCfgR m ri)).getD (osIxPtA (osCfgR m ri)) 0 ∧
    pointCap ≤ (osSizesL (osCfgR m ri)).getD (osIxPt1A (osCfgR m ri)) 0 := by
  decide +kernel

theorem os_hintsS {m : ℕ} (hm : m < 11) : HintsS (openStackedName m) := by
  have h : ∀ m < 11, openStackedName m ∉ hintsX ∧ openStackedName m ≠ fn_idx% «main» := by decide +kernel
  exact h m hm

/-! ## The node -/

/-- **`open_stacked`'s node from its arm reads in the caller's words or off its token cells**, and its results `1`
and `2` point at `pointCap` words no token access of it takes: placed from `fp` (`OsNodeAt`), its callees satisfying
`Arm.armTsR`, with at most `2^64 - 1` words, on a memory holding the caller's words. -/
theorem osPlain_of_arm {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1)
    {Bk : FnId → ℕ} {κ : ℕ} {Lin : Layout}
    (hLin : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs) (hlow : LowDef κ rd)
    (hmem : MemL rd Lin) {fn : Fn} (hf : coreProgram.find? (openStackedName m) = some fn)
    (hbody : fn.body = osBody (osCfgR m ri)) {Q : Val → Prop} {Ot : List E → Layout → Prop}
    (hOut : ∀ rets Lout, Ot rets Lout → ∃ b b1 : ℕ, rets.getD 1 0 = ofK (addressOfIndex b) ∧
      rets.getD 2 0 = ofK (addressOfIndex b1) ∧ Lout.map Prod.fst = [b, b1])
    {fp : ℕ} {t : Tree} {a r : List E}
    (hNA : OsNodeAt fs cert (openStackedName m) fn Lin Ot (osSizesL (osCfgR m ri))
      [osIxPtA (osCfgR m ri), osIxPt1A (osCfgR m ri)] fp t)
    (hT : FlatNodeT (openStackedName m) fn (osBodyA (osCfgR m ri)) Q
      (Arm.armTsR (fs := fs) (cert := cert) (Bd := some Bk) Lin (fp + fs (openStackedName m)) H) rd t)
    (hv : t.Valid coreProgram rd a r) (hb : t.BufsOk coreProgram) (htot : t.total fs ≤ 2 ^ 64 - 1)
    (hfit : t.Every (RunsFitAt coreProgram fs cert)) :
    t.PlainIn coreProgram guestTk (RegionL Lin) ∧ ∀ args rets, t.Valid coreProgram rd args rets →
      ∀ j ∈ [1, 2], ∀ b, rets.getD j 0 = ofK (addressOfIndex b) →
        ∀ k < pointCap, (true, addressOfIndex (b + k)) ∉ t.accs coreProgram guestTk := by
  have T := osTokOk_of hm hri
  have hLv := Arm.armLv_ok hm hri
  have hqw := Arm.armPos_ok m hm ri hri
  obtain ⟨h10, hpt, hpt1, hcap, hcap1⟩ := os_bufs_ok m hm ri hri
  generalize osCfgR m ri = c at *
  set f := openStackedName m with hfd
  obtain ⟨σ, bufs, ks, es, vs, rfl, hw, hcs, hQσ, hK⟩ := hT
  obtain ⟨hp, σ', ks', es', vs', own, he, hw', hld, hown, hout⟩ := hNA
  simp only [Memory.Tree.node.injEq] at he
  obtain ⟨-, rfl, rfl, rfl⟩ := he
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  have hm' : m < ligNSizes := by simp only [ligNSizes]; omega
  have hev : (Memory.Tree.node f σ (osSizesL c) ks).events coreProgram = es := Memory.events_node hf hw
  have hbA : fn.body = osBodyA c ⧺ [.ret (osBodyRet c)] := hbody.trans (osBody_eq c)
  have hloop : coreProgram.loop f = false := by
    obtain ⟨a', l', he'⟩ : ∃ a l, osBodyRet c = a :: l := ⟨_, _, rfl⟩
    rw [Program.loop_of_find? hf, Fn.loop, hbA, he']
    simp [List.reverse_append]
  have hblk : (Memory.Tree.node f σ (osSizesL c) ks).block fs coreProgram.loop = fs f := by
    rw [block_node]; simp [nodeBlock, hloop]
  rw [hblk] at hp
  set b0 := fp + fs f with hb0
  set nd := Memory.Tree.node f σ (osSizesL c) ks with hnd
  have hW : ∀ i, InReg (nd.sz fs coreProgram.loop) (fp, b0) i → fp ≤ i ∧ i < fp + (2 ^ 64 - 1) :=
    fun i hi => inReg_win htot (by rw [hblk]; exact hi)
  have hpb : fp + nd.block fs coreProgram.loop ≤ b0 := by rw [hblk]
  have htot' : nd.total fs ≤ 2 ^ 64 - 1 + nd.block fs coreProgram.loop := le_trans htot (Nat.le_add_right _ _)
  have hn : ∀ e ∈ nd.events coreProgram, NoTokLoad (guestTk f) e := by
    rw [hev]
    intro e he
    cases e with
    | atom a' =>
      cases a' with
      | load x p' off => exact os_noTokLoad hm' hf hw x p' off he
      | _ => trivial
    | _ => trivial
  obtain ⟨fn0, hf0, -, es0, vs0, hw0, -, -, hkv⟩ := id hv
  rw [hf, Option.some.injEq] at hf0
  subst hf0
  rw [hw, Out.ret.injEq] at hw0
  obtain ⟨rfl, rfl⟩ := hw0
  have hcalls := hcs.trans (Arm.osBodyA_calls σ c)
  rw [hcalls] at hK
  have hlenK := kidsValid_length hkv
  rw [hcalls] at hlenK
  have hG2 := os_arm_g2 (fs := fs) (cert := cert) (rd := rd) T H Lin b0 σ (Bk := Bk)
  have hS0 : HintsS f := os_hintsS hm
  -- each callee: a phantom, or covered and accessing no token cell, or a level's positions
  have hkid : ∀ k ∈ ks, (∃ g σ', k = .phantom g σ') ∨ (HintsS k.name ∧ k.TokCover coreProgram guestTk ∧
      ((k.accs coreProgram guestTk = [] ∧ ∃ R, k.PlacedIn coreProgram fs cert R ∧
        ∀ i, R i → OsGood fs cert H Lin b0 rd i) ∨ OsLpK fs cert H Lin b0 rd k)) := by
    intro k hk
    have hl := kidsValid_length hkv
    obtain ⟨c', hx⟩ := exists_zip_of_mem (l2 := calls es) (by omega) hk
    have hck : (c', k) ∈ (calls es).zip ks := by
      rw [← List.zip_swap]; exact List.mem_map.mpr ⟨_, hx, rfl⟩
    obtain ⟨hn', hvk⟩ := kidsValid_zip hkv hck
    cases ht : c'.taken with
    | false => exact Or.inl (kidsValid_ph hkv hck ht)
    | true =>
      have hS : HintsS k.name := by
        rw [hn']
        exact (coreProgram_hintsClosed f hS0 fn hf).2 c'.f
          (walk_callees (σ := σ) fn.body (by rw [hw]; exact (List.of_mem_zip hck).1))
      rw [hcalls] at hck
      obtain ⟨T', hRT, hT'⟩ := kidsT_zipR hG2 hK c' k hck ht
      exact Or.inr ⟨hS, hRT k hT' hn' ⟨_, _, hvk ht⟩⟩
  have hkc : ∀ k ∈ ks, k.TokCover coreProgram guestTk := by
    intro k hk
    rcases hkid k hk with ⟨g, σ', rfl⟩ | ⟨-, hc', -⟩
    · simp [Tree.TokCover]
    · exact hc'
  have hNT := node_tok_win (tk := guestTk) hv hb hp hpb htot' hW hfit hn hkc
  -- the buffers' cells, own data
  have hbuf : ∀ j < (osSizesL c).length, ∀ t' < (osSizesL c).getD j 0,
      ownData cert fp b0 f (osSizesL c) (nd.events coreProgram) (Arm.baseA c b0 j + t') :=
    fun j hj t' ht' => Or.inl ⟨_, mem_zip_bases hj, Nat.le_add_right _ _, Nat.add_lt_add_left ht' _⟩
  have hl := H.own_len.length_eq
  have hLk : ∀ i, RegionL (Arm.osLkA c b0 H.own Lin) i →
      RegionL Lin i ∨ ownData cert fp b0 f (osSizesL c) (nd.events coreProgram) i := by
    intro i hi
    rcases Arm.regionL_osLkA hl h10 (q := H.own.getD osIxQposA []) rfl hi with h | h
    · exact Or.inl h
    · right
      have hset : H.own.set osIxQposA (H.own.getD osIxQposA []) = H.own := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.set_getElem_self _
      rw [hset] at h
      exact Or.inl (bufL_region b0 (osSizesL c) H.own (H.own_len.imp fun _ _ h => le_of_eq h) i h)
  have hWF : qWins ≤ qFold := by decide
  have hqsz : (osSizesL c).getD osIxQposA 0 = osPosTotal c + qFold := rfl
  have hWin : ∀ l < c.levels.length, ∀ p i, RegionL (Arm.winW fs cert c b0 l p) i →
      ownData cert fp b0 f (osSizesL c) (nd.events coreProgram) i := by
    intro l hl p i hi
    rw [Arm.winW_eq] at hi
    obtain ⟨x, hx, h1, h2⟩ := hi
    rw [List.mem_singleton] at hx
    subst hx
    dsimp only at h1 h2
    rw [Arm.winPtrsA_length] at h2
    obtain ⟨-, -, -, hpo, -⟩ := hLv l hl
    have hk := Arm.posOff_add_lt (k := i - (Arm.baseA c b0 osIxQposA + qWins + (osLvA c l).posOff)) hl
      hpo      (show _ < (osLvA c l).squeezes * (128 / (osLvA c l).depth) by omega)
    have e : i = Arm.baseA c b0 osIxQposA + (qWins + ((osLvA c l).posOff +
        (i - (Arm.baseA c b0 osIxQposA + qWins + (osLvA c l).posOff)))) := by omega
    rw [e]
    exact hbuf osIxQposA h10 _ (by rw [hqsz]; omega)
  -- the levels' positions among the callees
  have hloc : ∀ l < c.levels.length, ∃ k ∈ ks, Arm.armLpT H l rd k ∧ Arm.OsLpAt fs cert H Lin b0 l rd k := by
    intro l hl
    have hK1 := kidsT_drop (by simp) hK
    have hK2 := kidsT_take (Arm.lvTs_length _ _ _ rd 0 _) hK1
    have hlen2 : ((Arm.osLvKOf σ c 0 c.levels (osHead c).2).flatMap OsLvK.calls).length ≤
        (ks.drop ((Arm.headFrames c).map (Main.mkCall σ)).length).length := by
      rw [List.length_drop]; simp only [List.length_append] at hlenK; omega
    have hll : l < (Arm.osLvKOf σ c 0 c.levels (osHead c).2).length := by
      rw [Arm.osLvKOf_length]; exact hl
    have hks : (Arm.osLvKOf σ c 0 c.levels (osHead c).2)[l] = Arm.lvK σ c l (osLvA c l) (osLvSt c l) := by
      have e := Arm.osLvKOf_get σ c 0 c.levels (osHead c).2 l hl
      rw [Nat.zero_add, Arm.levels_getElem_eq hl] at e
      exact e
    obtain ⟨k, hk, -, hTk⟩ := kidsT_lvTs_sq _ 0 _ hK2 hlen2 l hll (by rw [hks]; rfl)
    refine ⟨k, List.mem_of_mem_drop hk, ?_⟩
    simpa only [Nat.zero_add] using (hTk Bk rfl).1
  -- a cell of a level's decoders' runs read after its positions: data of its positions off their rows
  set C : ℕ → Prop := fun i => nd.DataAddrs coreProgram (addressOfIndex i) ∧
    (true, addressOfIndex i) ∉ nd.accs coreProgram guestTk with hC
  have hScell : ∀ l < c.levels.length, ∀ p,
      MemL rd (Arm.osLkA c b0 H.own Lin ++ Arm.winW fs cert c b0 l p ++ Arm.runsS fs cert c H.D l p) →
      ∀ i, RegionL (Arm.runsS fs cert c H.D l p) i → ∃ j, addressOfIndex i = addressOfIndex j ∧ C j := by
    intro l hl p hm i hi
    obtain ⟨k, hk, hLp, hnk, p0, hm0, hpl0, hd0, -, -⟩ := hloc l hl
    obtain ⟨he, -, -, -, -, h128, hS1, -⟩ := hLv l hl
    have htie : addressOfIndex p = addressOfIndex p0 :=
      winW_tie (Main.memL_append.mp hm).1 hm0 (Nat.mul_pos (by omega) h128)
    obtain ⟨hpi, hi'⟩ := regionL_lpRuns_shift (fs := fs) (cert := cert) p0 hi
    refine ⟨i - p + p0, ?_, ?_⟩
    · have e1 : addressOfIndex i = addressOfIndex p * addressOfIndex (i - p) := by
        rw [← pow_add, show p + (i - p) = i by omega]
      have e2 : addressOfIndex (i - p + p0) = addressOfIndex p0 * addressOfIndex (i - p) := by
        rw [← pow_add, Nat.add_comm p0]
      rw [e1, e2, htie]
    · obtain ⟨hdat, hlt⟩ := hd0 _ hi'
      obtain ⟨q, -, -, -, -, hktot, -⟩ := kid_place_win hp hb hpb htot' hk
      cases k with
      | phantom g σk => exact (data_phantom hdat).elim
      | node g σk bk kk =>
        simp only [Tree.name] at hnk
        subst hnk
        obtain ⟨⟨fn1, hf1, -, hb1⟩, -⟩ := lpTable_ok _ he
        have hkl : coreProgram.loop (osPositionsName (osLvA c l)) = false := lp_notLoop hf1 hb1
        have hblk' : (Memory.Tree.node (osPositionsName (osLvA c l)) σk bk kk).block fs coreProgram.loop =
            fs (osPositionsName (osLvA c l)) := by
          rw [block_node]; unfold nodeBlock; rw [hkl]; simp
        have hDA := dataAddrs_of_data _ _ hpl0 _ hdat
        have hge := lpRuns_ge hi'
        refine ⟨dataAddrs_kid hk hDA, hNT.2 _ hk _ hDA (hLp.2.2.claim_off hpl0 ?_ ?_)⟩
        · rw [hblk']; omega
        · rw [hblk'] at hktot ⊢; omega
  have hGood : ∀ i, OsGood fs cert H Lin b0 rd i → ∃ j, addressOfIndex i = addressOfIndex j ∧
      (RegionL Lin j ∨ C j ∨ ownData cert fp b0 f (osSizesL c) (nd.events coreProgram) j) := by
    rintro i (hi | ⟨l, hl, p, hm, hi⟩)
    · exact ⟨i, rfl, (hLk i hi).imp_right Or.inr⟩
    · rcases os_regionL_append hi with hi | hi
      · rcases os_regionL_append hi with hi | hi
        · exact ⟨i, rfl, (hLk i hi).imp_right Or.inr⟩
        · exact ⟨i, rfl, Or.inr (Or.inr (hWin l hl p i hi))⟩
      · obtain ⟨j, hj, hCj⟩ := hScell l hl p hm i hi
        exact ⟨j, hj, Or.inr (Or.inl hCj)⟩
  -- a level's positions read its records' words, own data, and the window table, the caller's words
  have hCells : ∀ l < c.levels.length, ∀ k : Tree,
      k.val (.n 2) = osPtrA c b0 osIxQposA * gen ^ (osLvA c l).posOff → k.val (.n 3) = tabs →
      ∀ i, lpCellsV (k.val (.n 2)) (k.val (.n 3)) (osLvA c l).squeezes (osLvA c l).depth i →
        ∃ j, addressOfIndex i = addressOfIndex j ∧
          (RegionL Lin j ∨ C j ∨ ownData cert fp b0 f (osSizesL c) (nd.events coreProgram) j) := by
    intro l hl k h2 h3 i hi
    rw [h2, h3, Arm.osPtrA_mul] at hi
    obtain ⟨-, -, -, hpo, -⟩ := hLv l hl
    rcases hi with ⟨t', ht', hc' | hc'⟩ | ⟨j, hj, hc'⟩
    · rw [Main.addr_ofK, Nat.add_assoc] at hc'
      have := Arm.posOff_add_lt hl hpo (show t' < (osLvA c l).squeezes * (128 / (osLvA c l).depth) from ht')
      exact ⟨_, hc'.symm, Or.inr (Or.inr (hbuf osIxQposA h10 _ (by rw [hqsz]; omega)))⟩
    · rw [Main.addr_ofK, Nat.add_assoc] at hc'
      have := Arm.posOff_add_lt hl hpo (show t' < (osLvA c l).squeezes * (128 / (osLvA c l).depth) from ht')
      exact ⟨_, hc'.symm, Or.inr (Or.inr (hbuf osIxQposA h10 _ (by rw [hqsz]; omega)))⟩
    · obtain ⟨i', hi', hR⟩ := os_addr_in_regionL
        (fun rd' hl' hm' ↦ ((hLin rd' hl' hm').2 j (lt_of_lt_of_le hj (by norm_num [winTabBits]))).2) hlow hmem
      exact ⟨i', hc'.symm.trans hi', Or.inl hR⟩
  refine ⟨plainIn_node_win (R := RegionL Lin) (C := C) (a := fp) hv hb hp hpb htot' hW hfit hn hkc
    (fun i h => h) ?_ ?_, ?_⟩
  · -- the node's own reads: its loads, its heap hints' words, its runs' cells
    have hNodeAt := (placed_node.mp hp).1
    have hsh : ∀ e ∈ nd.events coreProgram, e.PlainShaped (guestTk f) σ :=
      (Tree.every_node.mp (plainShapedAll guestTk rd _ a r hv)).1
    have hHQ := (hintsQ_node.mp (hintsQ_of_closed coreProgram_hintsClosed (fun _ => False) _ (fp, b0) hv hb hp
      hS0)).1
    intro e he A hA
    obtain ⟨i, hi, hX⟩ := own_plain_loc
      (X := fun i => RegionL Lin i ∨ ownData cert fp b0 f (osSizesL c) (nd.events coreProgram) i) hNodeAt hsh
      (fun A hA => by
        rw [hev] at hA
        obtain ⟨i, hi, hR⟩ := hld A hA
        exact ⟨i, hi, hR.imp_right fun h => Or.inl h⟩)
      (fun A hA => (hHQ A hA).imp_right fun ⟨i, hi, hR⟩ => ⟨i, hi, Or.inr (hR.resolve_right id)⟩)
      (fun i h => Or.inr h) e he A hA
    exact ⟨i, hi, hX.imp_right Or.inr⟩
  · -- a callee's reads: its region's words, or a level's positions' records and window table
    intro k q hx hkp hkb hkpb hktot _
    refine ⟨fun i => RegionL Lin i ∨ C i ∨ ownData cert fp b0 f (osSizesL c) (nd.events coreProgram) i, ?_,
      fun i h => h⟩
    rcases hkid k (List.of_mem_zip hx).1 with ⟨g, σ', rfl⟩ | ⟨hS, -, ⟨hacc, R, hpl, hRG⟩ | ⟨l, hl, hLp, -, -, -, -, -,
      h2, h3⟩⟩
    · intro A hA
      rw [plainAddrs_phantom] at hA
      exact absurd hA List.not_mem_nil
    · exact (hpl.plainIn hS hacc).reindex fun i hi => hGood i (hRG i hi)
    · exact (hLp.2.2.2 fs cert q hkp hkpb hktot
        (Tree.everyKids_mem (Tree.every_node.mp hfit).2 k (List.of_mem_zip hx).1)).reindex (hCells l hl k h2 h3)
  · -- the point buffers' cells, own data
    intro a' r' hv' j hj b hb' k' hk'
    obtain ⟨fn1, hf1, -, es1, vs1, hw1, hr1, -⟩ := hv'
    rw [hf, Option.some.injEq] at hf1
    subst hf1
    rw [hw, Out.ret.injEq] at hw1
    obtain ⟨rfl, rfl⟩ := hw1
    subst hr1
    obtain ⟨b1, b2, e1, e2, hL⟩ := hOut _ _ hout
    simp only [osLoutJ, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hL
    have hcell : ∀ jx bx, jx < (osSizesL c).length → pointCap ≤ (osSizesL c).getD jx 0 →
        ofK (addressOfIndex b) = ofK (addressOfIndex bx) → bx = b0 + ((osSizesL c).take jx).sum →
        (true, addressOfIndex (b + k')) ∉ nd.accs coreProgram guestTk := by
      intro jx bx hjx hcp hbx hbe
      have ha := ofK_injective hbx
      have e : addressOfIndex (b + k') = addressOfIndex (Arm.baseA c b0 jx + k') := by
        rw [Arm.baseA_eq c b0 hjx, ← hbe]
        simp only [addressOfIndex, pow_add] at ha ⊢
        rw [ha]
      rw [e]
      exact hNT.1 _ (hbuf jx hjx k' (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact hcell _ b1 hpt hcap (hb'.symm.trans e1) hL.1.symm
    · exact hcell _ b2 hpt1 hcap1 (hb'.symm.trans e2) hL.2.symm

end
end LeanVM.Guest.B1.Whir

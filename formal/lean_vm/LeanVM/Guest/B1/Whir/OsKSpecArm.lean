/-
  LeanVM.Guest.B1.Whir.OsKSpecArm

  `open_stacked`'s node from its arm decorated at its incoming state, from its callees' trees.
-/

module

public import LeanVM.Guest.B1.Whir.OsKSpecArmE
public import LeanVM.Guest.B1.Whir.OsRunK
public import LeanVM.Guest.B1.Place.ArmLift
public import LeanVM.Guest.B1.Place.ArmNamed
public import LeanVM.Guest.B1.Whir.WhKinds
import LeanVM.Guest.CoreIds

/-!
# `open_stacked`'s node, decorated

`osKSpecT_of_arm`: a placed node of `open_stacked__L{m}` built by its arm (`FlatNodeT`'s walk, frames and callees'
predicates `Arm.armTs`, its sites' words their sponges') from the honest data `H` is `OsKSpecT H.A0`, on the run's
sponges at the positions and the closing rounds (`OsRunK`). The decoration names the sites' sponges and gives the
values no site names (`osE`) their states (`osSpOf_spec`); each entered callee is decorated at its call's values
(`KidOk`, through `kidsT_zip`): the head's and the finish's plain callees and `is_zero` at any states (`kidOk_plain`,
`kidOk_nodeK`, with `level_queries`), `opening_message` from the state after the level's rounds to the state its
message leaves (`kidOk_om`), `squeeze_point_from` from that state to the commitment's (`kidOk_spf`, `OsHonestA.spP`),
`level_positions` from the state it samples to the level's `λ` state (`kidOk_pos`, `OsRunK`), closing round `j` from
`osTailStA j` to `osTailStA (j + 1)` (`kidOk_tl`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.EndExec

@[expose] public section

/-! ## Callees against their predicates -/

/-- **A call's callee decorated at the call's values** under `sp`, and covered: whenever its tree satisfies `T`, is
named the call's callee and is valid. -/
def KidOk (rd : Reader) (sp : V → KeccakState) (c : Call) (T : Tree → Prop) : Prop :=
  ∀ k : Tree, c.taken = true → T k → k.name = c.f → (∃ a r, k.Valid coreProgram rd a r) →
    k.KSpecAcc coreProgram guestTk (spAt sp c.args) (spAt sp c.rets) ∧ k.TokCover coreProgram guestTk

/-- **The entered callees decorated**, each call's predicate giving `KidOk`. -/
theorem kidsT_zip {rd : Reader} {sp : V → KeccakState} : ∀ {cs : List Call} {Ts : List (Tree → Prop)}
    {ks : List Tree}, List.Forall₂ (KidOk rd sp) cs Ts → KidsT cs Ts ks → ∀ c k, (c, k) ∈ cs.zip ks →
      c.taken = true → k.name = c.f → (∃ a r, k.Valid coreProgram rd a r) →
        k.KSpecAcc coreProgram guestTk (spAt sp c.args) (spAt sp c.rets) ∧ k.TokCover coreProgram guestTk
  | [], [], _, .nil, _ => fun _ _ h => by simp at h
  | _ :: _, _ :: _, [], .cons _ _, _ => fun _ _ h => by simp at h
  | _ :: _, _ :: _, _ :: _, .cons h1 h2, hK => fun c' k' h ht => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with e | h
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      subst e1 e2
      exact h1 _ ht (hK.1 ht)
    · exact kidsT_zip h2 hK.2 c' k' h ht

theorem kidsValid_zip {rd : Reader} {σ : Val} : ∀ {cs : List Call} {ks : List Tree} {c : Call} {k : Tree},
    Tree.KidsValid coreProgram rd σ cs ks → (c, k) ∈ cs.zip ks →
      k.name = c.f ∧ (c.taken = true → k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ))
  | [], [], _, _, _, h => by simp at h
  | _ :: _, _ :: _, c', k', ⟨hn, hkv, hv⟩, h => by
    rw [List.zip_cons_cons, List.mem_cons] at h
    rcases h with e | h
    · obtain ⟨e1, e2⟩ := Prod.mk.inj e
      rw [e1, e2]
      refine ⟨hn, fun ht => ?_⟩
      simp only [ht, ↓reduceIte] at hkv
      exact hkv
    · exact kidsValid_zip hv h
  | [], _ :: _, _, _, hv, _ => hv.elim
  | _ :: _, [], _, _, hv, _ => hv.elim

theorem f2_append {α β : Type} {R : α → β → Prop} : ∀ {a : List α} {b : List β} {c : List α} {d : List β},
    List.Forall₂ R a b → List.Forall₂ R c d → List.Forall₂ R (a ++ c) (b ++ d)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (f2_append h2 h)

theorem f2_map {α β γ : Type} {R : α → β → Prop} {f : γ → α} {g : γ → β} :
    ∀ {l : List γ}, (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: _, h => .cons (h x List.mem_cons_self) (f2_map fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem f2_const {α β : Type} {R : α → β → Prop} {t : β} :
    ∀ {l : List α}, (∀ x ∈ l, R x t) → List.Forall₂ R l (l.map fun _ => t)
  | [], _ => .nil
  | x :: _, h => .cons (h x List.mem_cons_self) (f2_const fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem f2_range' {α β : Type} {R : α → β → Prop} (g : ℕ → β) : ∀ (l : List α) (s : ℕ),
    (∀ j x, l[j]? = some x → R x (g (s + j))) → List.Forall₂ R l ((List.range' s l.length).map g)
  | [], _, _ => .nil
  | x :: l, s, h => .cons (h 0 x rfl) (f2_range' g l (s + 1) fun j y hy => by
      have := h (j + 1) y hy
      rwa [show s + (j + 1) = s + 1 + j by omega] at this)

theorem f2_lvTs {R : Call → (Tree → Prop) → Prop} (TA TS TB : ℕ → Reader → Tree → Prop) (rd : Reader) :
    ∀ (ks : List OsLvK) (l : ℕ), (∀ i (h : i < ks.length), (∀ c ∈ ks[i].A, R c (TA (l + i) rd)) ∧
      R ks[i].sq (TS (l + i) rd) ∧ ∀ c ∈ ks[i].B, R c (TB (l + i) rd)) →
      List.Forall₂ R (ks.flatMap OsLvK.calls) (lvTs TA TS TB rd l ks)
  | [], _, _ => .nil
  | k :: ks, l, h => by
    obtain ⟨hA, hS, hB⟩ := h 0 (by simp)
    simp only [List.flatMap_cons, OsLvK.calls, lvTs]
    refine f2_append (f2_append (f2_const hA) (.cons hS (f2_const hB))) (f2_lvTs TA TS TB rd ks (l + 1) fun i hi => ?_)
    have := h (i + 1) (by simp only [List.length_cons]; omega)
    rw [show l + (i + 1) = l + 1 + i by omega] at this
    exact this

theorem spAt_of {sp : V → KeccakState} {vs : List V} {i : ℕ} {v : V} (h : vs[i]? = some v) :
    spAt sp vs i = sp v := by
  simp only [spAt, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some, Option.getD_some]

theorem osKindOf_otr : osKindOf fn_idx% «opening_tail_round» = some .tail := by decide +kernel

theorem osTailStA_succ (c : OsCfg) (sp : ℕ → OsLvSp) {tw : List (E × E)} {j : ℕ} (hj : j < tw.length) :
    osTailStA c sp tw (j + 1) = osTailStepA (osTailStA c sp tw j) (tw.getD j (0, 0)) := by
  simp only [osTailStA, List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hj, Option.toList_some,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD, Option.getD_some]

/-! ## The callees by their roles -/

section

variable {c : OsCfg} {keys : List ℕ} {sp : V → KeccakState} {rd : Reader}

/-- **A plain callee** is decorated at any states. -/
theorem kidOk_plain (T : OsTokOk c keys) {c' : Call} {P : Tree → Prop} (hf : c'.f ∈ osPlainNames c) :
    KidOk rd sp c' P := by
  intro k _ _ hn ⟨a, r, hv⟩
  obtain ⟨hi, hpos⟩ := T.plain _ hf
  exact os_plain_kid hi (by rw [hn]; omega) hv _ _

/-- **`is_zero` or a callee every node of which is decorated on its own** is decorated at any states. -/
theorem kidOk_nodeK (T : OsTokOk c keys) {c' : Call} {P : Tree → Prop}
    (hP : ∀ t, P t → t.name ≠ fn_idx% «is_zero» → t.Every (NodeK coreProgram guestTk)) : KidOk rd sp c' P := by
  intro k _ hT _ ⟨a, r, hv⟩
  by_cases hz : k.name = fn_idx% «is_zero»
  · obtain ⟨hi, hpos⟩ := T.plain _ (List.mem_cons_of_mem _ List.mem_cons_self)
    exact os_plain_kid hi (by omega) hv _ _
  · exact kid_of_nodeK hv (hP k hT hz) _ _

theorem finFrames_plain {σ : Val} {y : Option V × FnId × List V × List V} (hy : y ∈ Arm.finFrames σ c) :
    y.2.1 ∈ osPlainNames c := by
  rcases Arm.mem_finFrames hy with rfl | hz | ⟨j, hj, rfl | rfl⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · rw [hz]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · have hj' : j < c.yrLevel := by simp only [List.length_take] at hj; omega
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj', List.mem_cons_self⟩)))
  · have hj' : j < c.yrLevel := by simp only [List.length_take] at hj; omega
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj', List.mem_cons_of_mem _ List.mem_cons_self⟩)))

variable {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
  {H : OsHonestA c args cur tabs xs tgt inn res pt pt1}

theorem osE_om (hE : ∀ q ∈ osE c H.A0 H.sp H.msg H.tw, sp q.1 = q.2) {l : ℕ} (hl : l < c.levels.length) :
    sp (.n (osOmRetN c l)) = osMsgOutA c H.A0 H.sp (H.msg l) l :=
  hE _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, List.mem_range.mpr hl, rfl⟩))

theorem osE_pos (hE : ∀ q ∈ osE c H.A0 H.sp H.msg H.tw, sp q.1 = q.2) :
    sp (.n (osPosSt c c.yrLevel).k) = (H.sp c.yrLevel).Q :=
  hE _ (List.mem_append_right _ List.mem_cons_self)

theorem osE_tl (hE : ∀ q ∈ osE c H.A0 H.sp H.msg H.tw, sp q.1 = q.2) {j : ℕ} (hj : j < c.yrLog) :
    sp (.n (osTlRetN c j)) = osTailStA c H.sp H.tw (j + 1) :=
  hE _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)))

variable (T : OsTokOk c keys) (hsp : OsSp sp c H.A0 H.sp) (hE : ∀ q ∈ osE c H.A0 H.sp H.msg H.tw, sp q.1 = q.2)
  {fs : FnId → ℕ} {Bk : FnId → ℕ}
include T hsp hE

/-- **Level `l`'s `opening_message`** from the state after the level's rounds to the state its message leaves. -/
theorem kidOk_om {l : ℕ} (hl : l < c.levels.length) {f : FnId} (hk : isMsgKind f = true) {a r : List V}
    (ha : a[0]? = some (.n (osRndEnd c l).tok)) (hr : r[2]? = some (.n (osOmRetN c l))) :
    KidOk rd sp ⟨f, a, r, true⟩ (lvTB fs (some Bk) (Arm.armPreT H) l rd) := by
  intro k _ hT hn ⟨a', r', hv⟩
  obtain ⟨⟨-, hom, -⟩, -⟩ := hT Bk rfl
  obtain ⟨n, nonce, hK⟩ : ∃ n nonce, osKindOf f = some (.msg n nonce) := by
    unfold isMsgKind at hk
    split at hk
    · next n nonce h => exact ⟨n, nonce, h⟩
    · cases hk
  have hK' : osKindOf k.name = some (.msg n nonce) := by rw [hn]; exact hK
  obtain ⟨σ', hke, hD⟩ := hom n nonce hK'
  have he := osKindEntry_ok hK'
  simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
  obtain ⟨hp, hnm⟩ := he
  have hf0 : 0 < (osLvA c l).folds := T.folds _ (Arm.levels_getElem_eq hl ▸ List.getElem_mem hl)
  obtain ⟨y, hy, ht, hpm⟩ := msgIn_site H.A0 H.sp hl hf0
  refine ⟨?_, os_cover_leaf hv (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hp))) hnm⟩
  rw [hke, hnm]
  refine ⟨fun _ => none, fun _ h => by simp at h, fun Hx _ => ⟨_, om_kspec hp (om_kinds _ hp) hD ?_ ?_⟩⟩
  · rw [spAt_of ha, ht, (hsp.2 y hy).1, hpm]
  · rw [spAt_of hr, osE_om hE hl]
    rfl

/-- **A non-final level's `squeeze_point_from`** from the state the level's message leaves to the commitment's. -/
theorem kidOk_spf {l : ℕ} (hl : l < c.levels.length) (hfin : l ≠ c.yrLevel) {f : FnId}
    (hk : osKindOf f = some (.spf (osLvA c l).logCols)) {a : List V} (ha : a[0]? = some (.n (osOmRetN c l))) :
    KidOk rd sp ⟨f, a, [.n (osCommitQ c l (osRndEnd c l))], true⟩ (lvTB fs (some Bk) (Arm.armPreT H) l rd) := by
  intro k _ hT hn ⟨a', r', hv⟩
  obtain ⟨⟨-, -, hspf⟩, -⟩ := hT Bk rfl
  have hK' : osKindOf k.name = some (.spf (osLvA c l).logCols) := by rw [hn]; exact hk
  obtain ⟨σ', hke, hD⟩ := hspf _ hK'
  have he := osKindEntry_ok hK'
  simp only [osKindEntryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at he
  obtain ⟨hnD, hnm⟩ := he
  have hlt : l < c.yrLevel := by have := T.last; omega
  have hq : sp (.n (osCommitQ c l (osRndEnd c l))) = (H.sp l).P :=
    (hsp.2 _ (commit_site H.A0 H.sp hl hfin)).2 rfl
  refine ⟨?_, os_cover_leaf hv (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hnD))) hnm⟩
  rw [hke, hnm]
  refine ⟨fun _ => none, fun _ h => by simp at h, fun Hx _ => ⟨_, spf_kspec hnD (spf_kinds _ hnD) hD ?_ ?_⟩⟩
  · rw [spAt_of ha, osE_om hE hl]
  · rw [spAt_of (show [V.n (osCommitQ c l (osRndEnd c l))][0]? = some _ from rfl), hq, H.spP l hlt]
    rfl

/-- **Level `l`'s `level_positions`** from the state it samples to the level's `λ` state. -/
theorem kidOk_pos (hH : OsRunK H) {l : ℕ} (hl : l < c.levels.length) {f : FnId} :
    KidOk rd sp ⟨f, (Arm.posCall (osPosSt c l)).1, (Arm.posCall (osPosSt c l)).2, true⟩
      (lvTB fs (some Bk) (Arm.armLpT H) l rd) := by
  intro k _ hT _ _
  obtain ⟨⟨-, hLp, -⟩, -⟩ := hT Bk rfl
  refine ⟨hLp.1 _ _ ?_ ?_, hLp.2⟩
  · rw [spAt_of (show (Arm.posCall (osPosSt c l)).1[1]? = some (.n (osPosSt c l).tok) from rfl)]
    by_cases hfin : l = c.yrLevel
    · rw [hfin, osPosSt_tok_fin, osE_om hE (by have := T.last; omega)]
      exact hH.fin.symm
    · have hlt : l < c.yrLevel := by have := T.last; omega
      rw [osPosSt_tok_mid hfin (H.sp l), (hsp.2 _ (commit_site H.A0 H.sp hl hfin)).1]
      exact (hH.commit l hlt).symm
  · rw [spAt_of (show (Arm.posCall (osPosSt c l)).2[0]? = some (.n (osPosSt c l).k) from rfl), ← hH.lam l hl]
    by_cases hfin : l = c.yrLevel
    · rw [hfin]
      exact osE_pos hE
    · rw [← osLamSite_tok hfin (H.sp l)]
      exact (hsp.2 _ (lam_site H.A0 H.sp hl hfin)).2 rfl

omit hsp in
/-- **Closing round `j`'s `opening_tail_round`** from `osTailStA j` to `osTailStA (j + 1)`. -/
theorem kidOk_tl (hH : OsRunK H) {σ : Val} {j : ℕ} (hj : j < c.yrLog) :
    KidOk rd sp (Main.mkCall σ (tlFrame (osTlSt c j))) (bdT fs (some Bk) (Arm.armRestT H j) rd) := by
  intro k _ hT hn ⟨a, r, hv⟩
  obtain ⟨⟨-, hO⟩, -⟩ := hT Bk rfl
  have hnm : k.name = fn_idx% «opening_tail_round» := hn
  obtain ⟨σ', hke, hD⟩ := hO hj (by rw [hnm]; exact osKindOf_otr)
  refine ⟨?_, os_cover_leaf hv (List.mem_append_right _ List.mem_cons_self) hnm⟩
  rw [hke, hnm]
  refine ⟨fun _ => none, fun _ h => by simp at h, fun Hx _ => ⟨_, otr_kspec otr_kinds hD ?_ ?_⟩⟩
  · rw [spAt_of (show (Main.mkCall σ (tlFrame (osTlSt c j))).args[0]? = some (.n (osTlSt c j).tok) from rfl)]
    cases j with
    | zero =>
      rw [osTlSt_zero_tok, osLvsEnd_tok T.last, osE_pos hE]
      rfl
    | succ j => rw [osTlSt_succ_tok, osE_tl hE (by omega)]
  · rw [spAt_of (show (Main.mkCall σ (tlFrame (osTlSt c j))).rets[0]? = some (.n (osTlRetN c j)) from rfl),
      osE_tl hE hj, osTailStA_succ c H.sp (hH.tw_len ▸ hj)]
    rfl

/-- **The arm's calls against their predicates**: each callee decorated at its call's values. -/
theorem os_arm_f2 (hH : OsRunK H) (σ : Val) :
    List.Forall₂ (KidOk rd sp) ((Arm.headFrames c).map (Main.mkCall σ) ++
        ((Arm.osLvKOf σ c 0 c.levels (osHead c).2).flatMap OsLvK.calls ++
          (((Arm.osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
            (Arm.finFrames σ c).map (Main.mkCall σ))))
      (Arm.armTs (fs := fs) (Bd := some Bk) H σ rd) := by
  unfold Arm.armTs
  refine f2_append (f2_map fun x hx => ?_) (f2_append (f2_lvTs _ _ _ rd _ 0 fun i hi => ?_) ?_)
  · -- the head's `assert_small_g_power`s
    refine kidOk_plain T ?_
    simp only [Arm.headFrames, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact List.mem_cons_self
  · -- level `i`
    have hi' : i < c.levels.length := Arm.osLvKOf_length σ c 0 c.levels (osHead c).2 ▸ hi
    have hk : (Arm.osLvKOf σ c 0 c.levels (osHead c).2)[i] = Arm.lvK σ c i (osLvA c i) (osLvSt c i) := by
      have e := Arm.osLvKOf_get σ c 0 c.levels (osHead c).2 i hi'
      rw [Nat.zero_add, Arm.levels_getElem_eq hi'] at e
      exact e
    rw [hk, Nat.zero_add]
    refine ⟨fun c' hc' => ?_, kidOk_pos T hsp hE hH hi', fun c' _ => kidOk_nodeK T fun t ht hz => ((ht Bk rfl).1.1 hz).2⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
    have hN := T.names i hi'
    unfold osPreNamesOk at hN
    change x ∈ (osPreA c i).filterMap Main.Stmt.callS at hx
    by_cases hfin : i = c.yrLevel
    · simp only [hfin, ↓reduceIte] at hN
      obtain ⟨a1, r1, e, hr⟩ := osPreA_calls_fin hfin
      rw [e, List.mem_singleton] at hx
      subst hx
      exact kidOk_om T hsp hE hi' (hfin ▸ hN) rfl hr
    · simp only [hfin, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hN
      obtain ⟨a1, r1, a2, e, hr⟩ := osPreA_calls_mid hfin
      rw [e, List.mem_cons, List.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact kidOk_om T hsp hE hi' hN.1 rfl hr
      · exact kidOk_spf T hsp hE hi' hfin hN.2 rfl
  · -- the closing rounds and the finish
    refine f2_range' _ (Arm.armRest σ c) 0 fun j x hx => ?_
    rw [Nat.zero_add]
    have hlen : (((Arm.osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ)).length = c.yrLog := by
      rw [List.length_map]; exact (Arm.osTlA_callS c).1
    unfold Arm.armRest at hx
    by_cases hj : j < c.yrLog
    · rw [List.getElem?_append_left (hlen ▸ hj), List.getElem?_map] at hx
      have e : ((Arm.osTlA c).filterMap Main.Stmt.callS)[j]? = some (tlFrame (osTlSt c j)) := osTl_get hj
      rw [e, Option.map_some, Option.some.injEq] at hx
      subst hx
      exact kidOk_tl T hE hH hj
    · rw [List.getElem?_append_right (by omega)] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hx)
      refine kidOk_plain T ?_
      rw [Arm.mkCall_f']
      exact finFrames_plain hy

end

/-! ## The node -/

/-- **A placed node of `open_stacked__L{m}` built by its arm from the honest data `H` is decorated at `H`'s
incoming state**, on the run's sponges at the positions and the closing rounds. -/
theorem osKSpecT_of_arm {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1)
    (hH : OsRunK H) {fs : FnId → ℕ} {cert : FnId → V → ℕ} {Bk : FnId → ℕ} {rd : Reader} {σ : Val}
    {bufs : List ℕ} {ks : List Memory.Tree} {argsE rets : List E} {fn : Fn} {es : List Ev} {vs : List V}
    {p : ℕ × ℕ} (hf : coreProgram.find? (openStackedName m) = some fn) (hw : walk σ fn.body = .ret es vs)
    (hcs : calls es = ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
    (hK : KidsT (calls es) (Arm.armTs (fs := fs) (Bd := some Bk) H σ rd) ks)
    (hv : (Memory.Tree.node (openStackedName m) σ bufs ks).Valid coreProgram rd argsE rets)
    (hb : (Memory.Tree.node (openStackedName m) σ bufs ks).BufsOk coreProgram)
    (hp : (Memory.Tree.node (openStackedName m) σ bufs ks).Placed coreProgram fs cert p)
    (hpb : p.1 + (Memory.Tree.node (openStackedName m) σ bufs ks).block fs coreProgram.loop ≤ p.2)
    (htot : (Memory.Tree.node (openStackedName m) σ bufs ks).total fs ≤
      2 ^ 64 - 1 + (Memory.Tree.node (openStackedName m) σ bufs ks).block fs coreProgram.loop)
    (hd : ∀ x ∈ osSites (osCfgR m ri) H.A0 H.sp, PermD σ x) :
    OsKSpecT H.A0 (Memory.Tree.node (openStackedName m) σ bufs ks) := by
  have T := osTokOk_of hm hri
  have hnd : (keysVals (osSpKeys m ri) ++ (osE (osCfgR m ri) H.A0 H.sp H.msg H.tw).map Prod.fst).Nodup := by
    rw [osE_fst, keysVals, ← List.map_append]
    exact T.nodup.map fun a b h => by cases h; rfl
  obtain ⟨hsp, hE⟩ := osSpOf_spec hm hri H.A0 H.sp _ hnd
  refine osKSpecT_of_placed hm hv hb hp hpb htot hd hsp fun fn' es' vs' hf' hw' c' k hck ht => ?_
  obtain rfl : fn' = fn := Option.some.inj (hf'.symm.trans hf)
  have e := hw'.symm.trans hw
  injection e with e1 e2
  subst e1 e2
  obtain ⟨fn0, hf0, -, es0, vs0, hw0, -, -, hkv⟩ := hv
  obtain rfl : fn0 = fn' := Option.some.inj (hf0.symm.trans hf)
  have e0 := hw0.symm.trans hw'
  injection e0 with e3 e4
  subst e3 e4
  obtain ⟨hn, hvk⟩ := kidsValid_zip hkv hck
  rw [hcs, Arm.osBodyA_calls] at hK hck
  exact kidsT_zip (os_arm_f2 T hsp hE hH σ) hK c' k hck ht hn ⟨_, _, hvk ht⟩

end
end LeanVM.Guest.B1.Whir

/-
  LeanVM.Guest.B1.Tables.VtLoopKeccakT

  The table sumcheck's iterations exact given their tokens, on `verify_tables`' honest tree re-chosen.
-/

module

public import LeanVM.Guest.B1.Tables.VtKeccakT
public import LeanVM.Guest.B1.KeccakGkr.Reout
public import LeanVM.Guest.B1.Tables.VtC.ZBase
import LeanVM.Guest.B1.Tables.Kids.Loop10
import LeanVM.Guest.B1.Tables.VtC.ARelIn
import LeanVM.Guest.B1.Tables.VtC.Lift
import LeanVM.Guest.B1.Tables.VtC.Calls
import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.CoreLemmas
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_tables
import LeanVM.Guest.Value.FieldBits
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-!
# The table sumcheck's iterations

`verify_tables_loop0`'s iteration at the counter `g^j` (round `j` of the table sumcheck) loads round record `j`'s
token, absorbs the round's three stream words and permutes once (`vtL0P`), storing its challenge cell into `rk`.
The trees `verify_tables_completeAtWWR` builds come from the relation: the second cell (`.n 25`) holds a word nobody
chose. The body reads it nowhere (`vtL0U_outOnly`), so `Tree.reout` re-chooses it in every iteration as the Spec's
(`VtHonest.l0Nu`): round `j` permutes the sponge state after the first `j` rounds (`VtHonest.zcS`), whose challenge is
the memory's `rk[j]` (`zcCh`).

`VtHonest.LTok H rd σ`: the token iteration `j` loads from record `j` (written by the previous iteration, or for
`j = 0` by `verify_tables` before the loop) names `H.zcS j`, and the token it stores into record `j + 1` names its
output.
`verify_tables_completeAtWWRK`: `verify_tables_completeAtWWR` by re-chosen trees whose `verify_tables` node is exact
given `VtHonest.VtTok` and whose `verify_tables_loop0` nodes are exact given `VtHonest.LTok`.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.EndExec
open LeanVM.Guest.B1.Main (Layout MemL)

@[expose] public section

/-! ## The value re-chosen -/

/-- `verify_tables_loop0`'s value its body reads only as its permutation's output: the second cell. -/
def vtL0U (g : FnId) : List V := if g = fn_idx% «verify_tables_loop0» then [.n 25] else []

/-- The iteration's permutation (`vtLoop0Chains`). -/
def vtL0P : PermSpec :=
  ⟨[(.n 13, .n 14, 1), (.n 16, .n 17, 1), (.n 19, .n 20, 1)], [.n 22, .n 23, .n 22], .n 11, .n 24, .n 25, .n 26⟩

theorem vtLoop0Chains_eq : vtLoop0Chains = [[vtL0P]] := by decide +kernel

theorem find_l10 : coreProgram.find? fn_idx% «verify_tables_loop0» = some fn% «verify_tables_loop0» :=
  coreProgram_find?_at (j := idx% «verify_tables_loop0») rfl

theorem l10_fn : (fn% «verify_tables_loop0»).params = (List.range 6).map V.n ∧
    (fn% «verify_tables_loop0»).body = l10Body := by
  obtain ⟨fn, hf, hp, hb⟩ := l10Found
  rw [find_l10, Option.some.injEq] at hf
  subst hf
  exact ⟨hp, hb⟩

theorem vtL0U_outOnly : ∀ g fn, coreProgram.find? g = some fn → outOnly (vtL0U g) fn = true := by
  intro g fn hf
  unfold vtL0U
  split_ifs with hg
  · subst hg
    rw [find_l10, Option.some.injEq] at hf
    subst hf
    unfold outOnly
    rw [l10_fn.1, l10_fn.2]
    decide +kernel
  · exact outOnly_nil fn

theorem vtL0_dataOk : dataOk vtLoop0Chains (vtL0U fn_idx% «verify_tables_loop0») = true := by decide +kernel

/-! ## The Spec's sponge -/

namespace VtHonest

variable (H : VtHonest)

/-- **The sponge state round `j` of the table sumcheck permutes from**: after the first `j` rounds. -/
noncomputable def zcS (j : ℕ) : KeccakState := (zcRec H.Sz H.target H.xsR j).1

/-- The iteration's chain state on a node: its counter `g^j` names round `j`. -/
noncomputable def l0S (σ : Val) : ℕ → KeccakState := fun _ => H.zcS (logG (σ (.n 0)))

/-- **The table sumcheck's tokens on a table**: at the counter `g^j`, the token loaded from record `j` (written by
the previous iteration, or by `verify_tables` for `j = 0`) names `H.zcS j`, the token stored into record `j + 1`
names the permutation's output. -/
def LTok (rd : Reader) (σ : Val) : Prop := ChainsTok rd σ (H.l0S σ) vtLoop0Chains

/-- **The Spec's words of the iteration's permutation**, on a node. -/
noncomputable def l0Nu (_ : FnId) (σ : Val) : V → E := specOut σ (H.l0S σ) vtLoop0Chains

/-- **What an iteration gives its permutation**, on the reader `rd` of its memory: its path holds, and its
challenge cell holds the challenge of the Spec's permutation. -/
def L0Q (rd : Reader) (g : FnId) (σ : Val) : Prop :=
  g = fn_idx% «verify_tables_loop0» →
    (∃ es vs, walk σ (fn% «verify_tables_loop0»).body = .ret es vs ∧ ∀ e ∈ es, e.Holds rd σ) ∧
      σ (.n 24) = challengeOf (vtL0P.out σ (H.l0S σ 0))

end VtHonest

/-- **An iteration re-chosen is exact given its tokens**, on a free reader of its memory. -/
theorem l0Q_reout {H : VtHonest} {rd : Reader} (hfree : rd.free = true) {g : FnId} {σ : Val}
    (h : H.L0Q rd g σ) : g = fn_idx% «verify_tables_loop0» → ∀ rd', H.LTok rd' (reoutVal vtL0U H.l0Nu g σ) →
      KeccakExactAt coreProgram rd' g (reoutVal vtL0U H.l0Nu g σ) := by
  rintro rfl rd' htok
  obtain ⟨⟨es, vs, hw, hes⟩, h24⟩ := h rfl
  have hO := vtL0U_outOnly _ _ find_l10
  have hA := allK_reout (ν := H.l0Nu) (σ := σ) hO
  rw [hw] at hA
  have h0 : reoutVal vtL0U H.l0Nu fn_idx% «verify_tables_loop0» σ (.n 0) = σ (.n 0) :=
    reoutVal_eq (by simp [vtL0U])
  have hS : H.l0S (reoutVal vtL0U H.l0Nu fn_idx% «verify_tables_loop0» σ) = H.l0S σ := by
    unfold VtHonest.l0S; rw [h0]
  unfold VtHonest.LTok at htok
  rw [hS] at htok
  refine verify_tables_loop0_keccakExact (by rw [walk_reout hO]; exact hw) (events_holds_keep hfree hA.1 hes)
    (chainsOut_of (chainsData_reoutVal vtL0_dataOk (fun _ _ => rfl) fun q hq hu => ?_) htok)
  rw [vtLoop0Chains_eq] at hq
  simp only [specWords, specWordsFrom, chainSpecWords, List.append_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hq
  rcases hq with rfl | rfl
  · exact h24
  · exact absurd (by simp [vtL0U, vtL0P]) hu

/-! ## An iteration -/

/-- **What an iteration's path gives**: the record's cursor, the three words it absorbs, the challenge it stores,
its guard and next counter. -/
theorem l10_facts {rd : Reader} {σ : Val} {es : List Memory.Ev} {vs : List V}
    (hw : walk σ (fn% «verify_tables_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    LoadHolds rd (σ (.n 2) * σ (.n 0) ^ 3) 1 (σ (.n 9)) ∧ LoadHolds rd (σ (.n 9)) 0 (σ (.n 13)) ∧
      LoadHolds rd (σ (.n 9)) 1 (σ (.n 16)) ∧ LoadHolds rd (σ (.n 9)) 2 (σ (.n 19)) ∧
      LoadHolds rd (σ (.n 4) * σ (.n 0)) 0 (σ (.n 24)) ∧ σ (.n 44) = σ (.n 0) * gen + σ (.n 1) ∧
      σ (.n 46) = σ (.n 0) * gen := by
  have hbody : Stmt.HoldsList (fun _ _ _ => True) rd σ l10Body False (fun _ => True) := by
    rw [← l10_fn.2]
    exact holdsList_of_walk _ (by rw [hw]; exact ⟨fun e he => ⟨hes e he, fun _ _ _ _ => trivial⟩, trivial⟩)
  rw [l10Body, holdsList_append, holdsList_atoms l10_atoms] at hbody
  have A : ∀ a, Stmt.atom a ∈ l10Atoms → a.Holds rd σ := hbody.1
  have m6 := A (.mul (.n 6) (.n 0) (.n 0)) (by simp [l10Atoms])
  have m7 := A (.mul (.n 7) (.n 6) (.n 0)) (by simp [l10Atoms])
  have m8 := A (.mul (.n 8) (.n 2) (.n 7)) (by simp [l10Atoms])
  have l9 := A (.load (.n 9) (.n 8) 1) (by simp [l10Atoms])
  have l12 := A (.load (.n 12) (.n 9) 0) (by simp [l10Atoms])
  have c13 := A (.copy (.n 13) (.n 12)) (by simp [l10Atoms])
  have l15 := A (.load (.n 15) (.n 9) 1) (by simp [l10Atoms])
  have c16 := A (.copy (.n 16) (.n 15)) (by simp [l10Atoms])
  have l18 := A (.load (.n 18) (.n 9) 2) (by simp [l10Atoms])
  have c19 := A (.copy (.n 19) (.n 18)) (by simp [l10Atoms])
  have m35 := A (.mul (.n 35) (.n 4) (.n 0)) (by simp [l10Atoms])
  have l24 := A (.load (.n 24) (.n 35) 0) (by simp [l10Atoms])
  have c42 := A (.const (.n 42) (word 2 0)) (by simp [l10Atoms])
  have m43 := A (.mul (.n 43) (.n 0) (.n 42)) (by simp [l10Atoms])
  have a44 := A (.add (.n 44) (.n 43) (.n 1)) (by simp [l10Atoms])
  have c45 := A (.const (.n 45) (word 2 0)) (by simp [l10Atoms])
  have m46 := A (.mul (.n 46) (.n 0) (.n 45)) (by simp [l10Atoms])
  simp only [Atom.Holds] at m6 m7 m8 l9 l12 c13 l15 c16 l18 c19 m35 l24 c42 m43 a44 c45 m46
  rw [B1.word_gen] at c42 c45
  have e8 : σ (.n 8) = σ (.n 2) * σ (.n 0) ^ 3 := by rw [m8, m7, m6]; ring
  exact ⟨by rw [← e8]; exact l9, by rw [c13]; exact l12, by rw [c16]; exact l15, by rw [c19]; exact l18,
    by rw [← m35]; exact l24, by rw [a44, m43, c42], by rw [m46, c45]⟩

/-- Three scalars absorbed into a sponge with nothing waiting wait together. -/
theorem absorb3_nil (S : KeccakState) (a b c : E) (t : ℕ) :
    (⟨S, []⟩ : Fs).absorbAll [a, b, c] t = ⟨S, [(a, t), (b, t), (c, t)]⟩ := by
  simp [Fs.absorbAll, Fs.absorb, rateScalars]

section Loop

variable {H : VtHonest} {rd : Reader} {R K cur0 tabs P : E}

/-- **An iteration's challenge cell holds the Spec's challenge**: at the counter `g^j`, its records at `R`, the
stream at `cur0` and the challenges at `K` the honest ones. -/
theorem l10_challenge (hR : ReadsAt rd R (zcRoundsW (fun _ ↦ 0) H.Sz H.target cur0 H.xsR H.n))
    (hK : ReadsAt rd K (zcRkW H.Sz H.target H.xsR H.n)) (hX : ReadsAt rd cur0 H.xsR)
    (hxl : H.xsR.length = 3 * H.n) {j : ℕ} (hj : j < H.n) (hjb : j < 2 ^ 64 - 1) {σ : Val}
    {es : List Memory.Ev} {vs : List V} (h0 : σ (.n 0) = gen ^ j) (h2 : σ (.n 2) = R) (h4 : σ (.n 4) = K)
    (hw : walk σ (fn% «verify_tables_loop0»).body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rd σ) :
    σ (.n 24) = challengeOf (vtL0P.out σ (H.l0S σ 0)) := by
  obtain ⟨l9, l13, l16, l19, l24, -, -⟩ := l10_facts hw hes
  rw [h2, h0, ← pow_mul, mul_comm j 3] at l9
  have r := zcRoundsW_reads hR j hj.le
  have v9 := loadHolds_unique l9 (tb_load_of r (k := 1) (by simp [zcRecW_len]))
  simp only [zcRecW, List.getD_cons_succ, List.getD_cons_zero] at v9
  rw [v9] at l13 l16 l19
  have hx : ∀ k < 3, LoadHolds rd (cur0 * gen ^ (3 * j)) k (H.xsR.getD (3 * j + k) 0) := fun k hk => by
    rw [loadHolds_mul_gen_pow, List.getD_eq_getElem _ _ (by omega)]
    exact hX _ (by omega)
  have v13 := loadHolds_unique l13 (hx 0 (by norm_num))
  have v16 := loadHolds_unique l16 (hx 1 (by norm_num))
  have v19 := loadHolds_unique l19 (hx 2 (by norm_num))
  rw [h4, h0] at l24
  have hk : LoadHolds rd (K * gen ^ j) 0 ((zcRkW H.Sz H.target H.xsR H.n).getD j 0) := by
    have hl : j < (zcRkW H.Sz H.target H.xsR H.n).length := by
      simp only [zcRkW, List.length_map, List.length_range]; exact hj
    rw [loadHolds_mul_gen_pow, add_zero, List.getD_eq_getElem _ _ hl]
    exact hK j hl
  have v24 := loadHolds_unique l24 hk
  rw [v24]
  simp only [zcRkW, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, zcCh, absorb3_nil, Fs.squeeze, PermSpec.out, PermSpec.pend, vtL0P, VtHonest.l0S,
    VtHonest.zcS, List.map_cons, List.map_nil, h0, Memory.logG_gen_pow hjb, v13, v16, v19, Nat.add_zero]
  rfl

/-- **Every iteration gives its permutation the Spec's challenge**: the loop's tree from round `j` on, `d + 1`
rounds left. -/
theorem l10_every (hR : ReadsAt rd R (zcRoundsW (fun _ ↦ 0) H.Sz H.target cur0 H.xsR H.n))
    (hK : ReadsAt rd K (zcRkW H.Sz H.target H.xsR H.n)) (hX : ReadsAt rd cur0 H.xsR)
    (hxl : H.xsR.length = 3 * H.n) (hn : H.n < 2 ^ 64 - 1) :
    ∀ (d j : ℕ) (t : Memory.Tree) {rets : List E}, j + d + 1 = H.n → t.name = fn_idx% «verify_tables_loop0» →
      t.Valid coreProgram rd [gen ^ j, gen ^ H.n, R, tabs, K, P] rets → t.Every (H.L0Q rd) := by
  intro d
  induction d with
  | zero => ?_
  | succ d ih => ?_
  all_goals
    intro j t rets hjd hn' hv
    cases t with
    | phantom => exact hv.elim
    | node f σ bufs kids => ?_
    obtain ⟨fn, hf, hp, es, vs, hw, -, hes, hk⟩ := hv
    simp only [Memory.Tree.name] at hn'
    subst hn'
    rw [find_l10, Option.some.injEq] at hf
    subst hf
    rw [l10_fn.1] at hp
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.cons.injEq, and_true] at hp
    obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hp
    have hq : H.L0Q rd fn_idx% «verify_tables_loop0» σ := fun _ =>
      ⟨⟨es, vs, hw, hes⟩, l10_challenge hR hK hX hxl (j := j) (by omega) (by omega) p0 p2 p4 hw hes⟩
    obtain ⟨-, -, -, -, -, e44, e46⟩ := l10_facts hw hes
    rw [calls_of_walk_flat find_l10 (by rw [l10_fn.2, l10Body_eq]) l10_flat
      (fun s hs => dispOk_of_noDisp (List.all_eq_true.mp l10_noDisp s hs)) _ es vs find_l10 hw, flatCalls,
      filterMap_callSF l10_noDisp, l10_calls] at hk
    simp only [List.map_cons, List.map_nil, mkCall] at hk
    rw [Memory.Tree.every_node]
    refine ⟨hq, ?_⟩
    obtain _ | ⟨k, _ | ⟨k', ks⟩⟩ := kids
    · exact hk.elim
    · obtain ⟨hkn, hkv, -⟩ := hk
      rw [Memory.Tree.EveryKids, Memory.Tree.EveryKids]
      refine ⟨?_, trivial⟩
      by_cases h44 : σ (.n 44) = 0
      · simp only [h44, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv
        obtain ⟨⟨g, σk, rfl⟩, -⟩ := hkv
        exact Memory.Tree.every_phantom
      · simp only [h44, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil] at hkv
        rw [e46, p0, ← pow_succ, p1, p2, p3, p4, p5] at hkv
        first
          | exact ih (j + 1) k (by omega) hkn hkv
          | exact absurd (by
              rw [e44, p0, p1, ← pow_succ, show j + 1 = H.n by omega]; exact e_add_eq_zero_iff.mpr rfl) h44
    · exact hk.2.2.elim

end Loop

/-! ## `verify_tables`' tree -/

/-- `verify_tables`' callees but the table sumcheck's loop. -/
noncomputable def vtBelowL0 : List ℕ := vtBelow.filter (· != idx% «verify_tables_loop0»)

theorem vt_belowL0 : subIn vtBelowL0 vtReach = true := by decide +kernel

theorem vt_avoidL0 : avoidIn fn_idx% «verify_tables_loop0» vtBelowL0 = true := by decide +kernel

theorem vt_calleesInL0 : calleesInEx idx% «verify_tables» fn_idx% «verify_tables_loop0» vtBelowL0 = true := by
  decide +kernel

/-- Callees of functions of a set avoiding `f`, or of `f` with trees satisfying `Q`, given their call: their trees
satisfy `Q`. -/
theorem everyKids_calls {Q : FnId → Val → Prop} {f : FnId} {L M : List ℕ} (hM : coverIn M = true)
    (hLM : subIn L M = true) (hL : avoidIn f L = true) (hQ : ∀ g σ, g ≠ f → Q g σ) {rd : Reader} {σ : Val} :
    ∀ (cs : List Call) (ks : List Memory.Tree), Memory.Tree.KidsValid coreProgram rd σ cs ks →
      (∀ c ∈ cs, c.f = f ∨ InL L c.f) →
      (∀ c ∈ cs, c.f = f → c.taken = true → ∀ k : Memory.Tree, k.name = f →
        k.Valid coreProgram rd (c.args.map σ) (c.rets.map σ) → k.Every Q) →
      Memory.Tree.EveryKids Q ks
  | [], [], _, _, _ => by rw [Memory.Tree.EveryKids]; trivial
  | c :: cs, k :: ks, ⟨hn, hc, hks⟩, hC, hK => by
    rw [Memory.Tree.EveryKids]
    refine ⟨?_, everyKids_calls hM hLM hL hQ cs ks hks (fun c' h => hC c' (List.mem_cons_of_mem _ h))
      fun c' h => hK c' (List.mem_cons_of_mem _ h)⟩
    by_cases ht : c.taken = true
    · rw [ite_eq_left ht] at hc
      rcases hC c List.mem_cons_self with he | hin
      · exact hK c List.mem_cons_self he ht k (hn.trans he) hc
      · exact (every_ne_of_avoid hM hLM hL hc (hn ▸ hin)).mono fun g σ hg => hQ g σ hg
    · rw [ite_eq_right ht] at hc
      obtain ⟨⟨_, _, rfl⟩, -⟩ := hc
      exact Memory.Tree.every_phantom
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

/-- **`verify_tables`' calls of the table sumcheck's loop** are its one conditional call. -/
theorem vt_flatCalls_l0 {σ : Val} {c : Call} (hc : c ∈ flatCalls vtPre σ)
    (hf : c.f = fn_idx% «verify_tables_loop0») :
    c.args = [.n (val% «verify_tables» "s67#2"), .n (val% «verify_tables» "g_zc_n"),
      .n (val% «verify_tables» "zc_rounds"), .n (val% «verify_tables» "tabs"), .n (val% «verify_tables» "zc_rk"),
      .n (val% «verify_tables» "zc_cprod")] ∧
      c.taken = decide (σ (.n (val% «verify_tables» "s67#1")) ≠ 0) := by
  unfold flatCalls at hc
  obtain ⟨tup, hm, rfl⟩ := List.mem_map.mp hc
  obtain ⟨s, hs, hst⟩ := List.mem_filterMap.mp hm
  have hkind := List.all_eq_true.mp vt_callKinds s hs
  cases s with
  | call g a r =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simp only [vtCallKindB, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
    exact absurd hf hkind.1.1
  | callIf cnd g a =>
    simp only [Stmt.callSF, Main.Stmt.callS, Option.some.injEq] at hst
    subst hst
    simp only [vtCallKindB, Bool.and_eq_true, beq_iff_eq] at hkind
    obtain ⟨⟨-, rfl⟩, rfl⟩ := hkind
    exact ⟨rfl, rfl⟩
  | dispatch x gs a r =>
    simp only [Stmt.callSF, Option.some.injEq] at hst
    subst hst
    simp only [vtCallKindB, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hkind
    simp only [mkCall] at hf
    rw [List.getD_eq_getElem?_getD] at hf
    cases hg : gs[logG (σ x)]? with
    | none => rw [hg] at hf; exact absurd hf (by decide)
    | some g => rw [hg] at hf; exact absurd hf (hkind g (List.mem_of_getElem? hg)).1.1
  | _ => simp [Stmt.callSF, Main.Stmt.callS] at hst

section Root

variable {H : VtHonest} {B : VtBases} {rd : Reader}

/-- **`verify_tables`' honest node's callees give their iterations the Spec's challenges.** -/
theorem vt_kids_l0Q (h : H.Ok) (hs : VtShape H) (hlow : LowDef 14 rd) (hm : MemLay rd (H.linL B ++ H.ownL B))
    {bufs : List ℕ} {ks : List Memory.Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H B) (H.args B)) bufs ks).Valid coreProgram rd
      args rets) :
    Memory.Tree.EveryKids (H.L0Q rd) ks := by
  have hvsh := (vt_rel_completeF h hs B hlow hm).1.1
  obtain ⟨v17, v20, v21⟩ := vt_loopVals H B B rd
  obtain ⟨z0, -, z2, -⟩ := vtAllocVars_Z
  have aR : vtσ rd (vtW H B) (H.args B) (.n (val% «verify_tables» "zc_rounds")) =
      vtW H B (val% «verify_tables» "zc_rounds") := by
    rw [← z0]; exact vt_allocJ (by norm_num)
  have aK : vtσ rd (vtW H B) (H.args B) (.n (val% «verify_tables» "zc_rk")) =
      vtW H B (val% «verify_tables» "zc_rk") := by
    rw [← z2]; exact vt_allocJ (by norm_num)
  generalize vtσ rd (vtW H B) (H.args B) = σ at hv hvsh v17 v20 v21 aR aK
  obtain ⟨fn, hf, -, es, vs, hw, -, -, hk⟩ := hv
  have hdo : ∀ s ∈ vtPre, DispOk σ s := fun s hs' => by
    cases s with
    | dispatch x gs a r =>
      obtain ⟨jj, hj, hxj, -⟩ := hvsh _ hs'
      have hok := List.all_eq_true.mp vtFlat.hcall _ hs'
      simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨jj, hj, by omega, hxj⟩
    | _ => trivial
  have hcs := calls_of_walk_flat vtFlat.hf vtFlat.hb vtFlat.hflat hdo fn es vs hf hw
  have hC : ∀ c ∈ calls es, c.f = fn_idx% «verify_tables_loop0» ∨ InL vtBelowL0 c.f := by
    have hb : coreProgram[idx% «verify_tables»]? = some fn% «verify_tables» := rfl
    have hcal := calleesInEx_sound (L := vtBelowL0) vt_cover List.mem_cons_self vt_calleesInL0
    rw [hb, Option.get!_some] at hcal
    rw [find_vtT, Option.some.injEq] at hf
    subst hf
    exact fun c hc => hcal c.f (walk_callees (σ := σ) _ (by rw [hw]; exact hc))
  rw [hcs, show vtFlat.pre = vtPre from rfl] at hk hC
  -- the calls as a variable: elaborating against `flatCalls vtPre σ` unfolds the body
  generalize hcsE : flatCalls vtPre σ = cs at hk hC
  refine everyKids_calls vt_cover vt_belowL0 vt_avoidL0 (fun _ _ hg he => absurd he hg) cs ks hk hC
    fun c hc hcf ht k hkn hkv => ?_
  rw [← hcsE] at hc
  obtain ⟨ha, htk⟩ := vt_flatCalls_l0 hc hcf
  have hnn : H.n ≠ 0 := fun h0 => by
    rw [htk, decide_eq_true_eq, v20, h0, pow_zero] at ht
    exact ht (e_add_eq_zero_iff.mpr rfl)
  rw [ha] at hkv
  simp only [List.map_cons, List.map_nil] at hkv
  rw [v21, v17, aR, aK, ← pow_zero gen] at hkv
  have hnμ : H.n ≤ H.μ := by
    obtain ⟨t, ht', e⟩ := vt_n_ex hs.hr
    rw [← e]; exact hs.hτμ t ht'
  have hμ : H.μ < 33 := hs.hμ33
  have hR : ReadsAt rd (vtW H B (val% «verify_tables» "zc_rounds"))
      (zcRoundsW (fun _ ↦ 0) H.Sz H.target (vtCurZ B) H.xsR H.n) := by
    have e := ownW_getD_Z H B (k := 0) (by norm_num)
    simp only [Nat.add_zero, List.getD_cons_zero] at e
    exact tbReads_unpad (vt_own_reads' hm (j := 91) (by norm_num) z0 e) (by rw [zcRoundsW_len]; omega)
  have hK : ReadsAt rd (vtW H B (val% «verify_tables» "zc_rk")) (zcRkW H.Sz H.target H.xsR H.n) := by
    have e := ownW_getD_Z H B (k := 2) (by norm_num)
    simp only [List.getD_cons_succ, List.getD_cons_zero] at e
    exact tbReads_unpad (vt_own_reads' hm (j := 93) (by norm_num) z2 e)
      (by simp only [zcRkW, List.length_map, List.length_range]; omega)
  have hX : ReadsAt rd (vtCurZ B) H.xsR := by
    have mW : ReadsAt rd (ofK (addressOfIndex B.cur)) H.curW :=
      vt_lin_reads (q := (B.cur, H.curW)) hm (by simp [VtHonest.linL])
    rw [VtHonest.curW, VtHonest.words, tbReadsAt_append, tbReadsAt_append, tbReadsAt_append,
      tbReadsAt_append] at mW
    obtain ⟨⟨⟨⟨-, -⟩, -⟩, mX⟩, -⟩ := mW
    simp only [List.length_append, h.hx4, h.hbcW, List.length_cons, List.length_nil] at mX
    rw [vtCurZ, mul_assoc, ← pow_add]
    exact mX
  exact l10_every hR hK hX h.hxR (by omega) (H.n - 1) 0 k (by omega) hkn hkv

end Root

/-! ## The re-chosen tree -/

section Weight

variable {U : FnId → List V} {ν : FnId → Val → V → E} {P : Core.Program}

mutual
theorem weight_reout (ω : FnId → ℕ) : ∀ t : Memory.Tree, (t.reout U ν).weight ω = t.weight ω
  | .node f σ bufs kids => by
      rw [reout_node', Memory.Tree.weight, Memory.Tree.weight, weightKids_reout ω kids]
  | .phantom .. => by rw [reout_phantom]

theorem weightKids_reout (ω : FnId → ℕ) : ∀ ks : List Memory.Tree,
    Memory.Tree.weightKids ω (Memory.Tree.reoutKids U ν ks) = Memory.Tree.weightKids ω ks
  | [] => by rw [Memory.Tree.reoutKids]
  | k :: ks => by
      rw [Memory.Tree.reoutKids, Memory.Tree.weightKids, Memory.Tree.weightKids, weight_reout ω k,
        weightKids_reout ω ks]
end

mutual
theorem bufsOk_of_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ t : Memory.Tree, (t.reout U ν).BufsOk P → t.BufsOk P
  | .node f σ bufs kids, hb => by
      rw [reout_node', Memory.Tree.BufsOk, events_reout hU (bufs' := bufs) (ks' := kids),
        allocs_congrK (events_agree hU)] at hb
      rw [Memory.Tree.BufsOk]
      exact ⟨hb.1, bufsOkKids_of_reout hU kids hb.2⟩
  | .phantom .., _ => by rw [Memory.Tree.BufsOk]; trivial

theorem bufsOkKids_of_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) :
    ∀ ks : List Memory.Tree, Memory.Tree.BufsOkKids P (Memory.Tree.reoutKids U ν ks) → Memory.Tree.BufsOkKids P ks
  | [], _ => by rw [Memory.Tree.BufsOkKids]; trivial
  | k :: ks, hb => by
      rw [Memory.Tree.reoutKids, Memory.Tree.BufsOkKids] at hb
      rw [Memory.Tree.BufsOkKids]
      exact ⟨bufsOk_of_reout hU k hb.1, bufsOkKids_of_reout hU ks hb.2⟩
end

/-- **A weight bound of a tree valid on some reader holds of its re-choice.** -/
theorem weighsLe_reout (hU : ∀ g fn, P.find? g = some fn → outOnly (U g) fn = true) {ω : FnId → ℕ} {W : ℕ}
    {t : Memory.Tree} {rd : Reader} {args rets : List E} (hv : t.Valid P rd args rets) (h : Budget.WeighsLe P ω W t) :
    Budget.WeighsLe P ω W (t.reout U ν) := fun _ _ _ _ hb => by
  rw [weight_reout]
  exact h rd args rets hv (bufsOk_of_reout hU t hb)

end Weight

theorem reoutVal_vt {H : VtHonest} {σ : Val} : reoutVal vtL0U H.l0Nu fn_idx% «verify_tables» σ = σ :=
  funext fun v => reoutVal_eq (by simp [vtL0U])

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`verify_tables_completeAtWWR` with its `KECCAK`s and its table sumcheck's exact given their tokens**, by trees
whose iterations' second cells are re-chosen as the Spec's. -/
theorem verify_tables_completeAtWWRK {κ : ℕ} (hκ : 14 ≤ κ) {H : VtHonest} (h : H.Ok) (hs : VtShape H)
    (hμ : H.μ < 32) (hn : H.n < 31) (B : VtBases) (W : VtWords fs) {ω : Opcode → FnId → ℕ}
    (Ww : VtWeights ω) :
    CompleteAtDTBR fs cert κ fn_idx% «verify_tables» (H.linL B) (H.args B) (Returns (H.retsH B))
      (fun rd t ↦ ((∀ op, Budget.WeighsLe coreProgram (ω op) (vtWeightB Ww op) t) ∧
        ∃ σ ks, t = .node fn_idx% «verify_tables» σ H.sizes ks ∧ vtQn H B rd σ) ∧
        KeccakTokFn H.VtTok t fn_idx% «verify_tables» ∧ KeccakTokFn H.LTok t fn_idx% «verify_tables_loop0»)
      (vtMax fs W) :=
  (verify_tables_completeAtWWR hκ h hs hμ hn B W Ww).reout (U := vtL0U) (ν := H.l0Nu) vtL0U_outOnly
    fun rd t _ hlow hL _ hv ⟨hw, σ, ks, e, hq⟩ => by
      subst e
      have hq' := hq
      obtain ⟨o, rfl, hB, -⟩ := hq
      have hm : MemLay rd (H.linL (B.at o) ++ H.ownL (B.at o)) := fun q hq ↦
        (List.mem_append.mp hq).elim (hL q) (hB q)
      have hE : (Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H (B.at o)) (H.args B)) H.sizes ks).Every
          (H.L0Q rd) :=
        Memory.Tree.every_node.mpr ⟨fun he => absurd he (by decide :
          ¬fn_idx% «verify_tables» = fn_idx% «verify_tables_loop0»),
          vt_kids_l0Q (B := B.at o) h hs (hlow.mono hκ) hm hv⟩
      have hT : KeccakTokFn H.LTok ((Memory.Tree.node fn_idx% «verify_tables» (vtσ rd (vtW H (B.at o)) (H.args B))
          H.sizes ks).reout vtL0U H.l0Nu) fn_idx% «verify_tables_loop0» :=
        every_reout _ hE fun _ _ hq => l0Q_reout hlow.free_eq hq
      have hW := fun op => weighsLe_reout (ν := H.l0Nu) vtL0U_outOnly hv (hw op)
      have hv' := valid_reout (ν := H.l0Nu) vtL0U_outOnly hlow.free_eq _ hv
      rw [reout_node', reoutVal_vt] at hv' hT hW ⊢
      exact ⟨⟨hW, _, _, rfl, hq'⟩, vt_keccakTokFn h hs hB hL hv', hT⟩

end
end LeanVM.Guest.B1.Tables

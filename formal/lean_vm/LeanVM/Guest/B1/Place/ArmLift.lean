/-
  LeanVM.Guest.B1.Place.ArmLift

  An arm of `open_stacked` at the merged template is complete placed, at an optional words bound,
  from the body's completeness at honest values and its callees' placed statements.
-/

module

public import LeanVM.Guest.B1.Place.ArmKids
public import LeanVM.Guest.B1.Place.ArmPlain
public import LeanVM.Guest.B1.Place.OsPlaceR
public import LeanVM.Guest.B1.Bits.Log2Placed
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Place.OsSpec
import LeanVM.Guest.Budget.BoundedR
import LeanVM.Guest.B1.Whir.Flatness
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# An arm, placed

**`arm_completeAtO`**: a function whose body is `osBody (osCfgR m ri)`, called on arguments whose
first is the rate's selector `g^ri`, with the body's honest data (`OsHonestA`) and the caller's
words holding the cursor's words, the window table and the split tables (`SplitAt`), is `CompleteAtOT` returning
the claim, the point buffers' pointers, the glued weight and the residual's value, the buffers `pt`, `pt1`, within
`osBos` words at a bound: from the named callees' placed statements (`hnamed`, and within a bound by trees
satisfying `armXT`, `hnamedT`, or their bounds `hnamedB` for the honest nodes) and the helpers' (`LpAtOK`, `LqAtOP`,
`LrAtO`). Its tree is its node (`FlatNodeT`)
at a valuation on the rate's selector with the body's window hints exact (`WinEx`), passing every callee the
arguments `osArgsOk` asks (`arm_argsOk`), its permutations' data words the honest data's (`PermD` at `osSites`), the
callees' trees satisfying `armTs`: within each bound, every one `armXT` (`armTs_xt`), level `l`'s `level_queries`
popping `osLvPops`, every node decorated on its own (`NodeK`), its `opening_message` and `squeeze_point_from` and
the closing rounds' `opening_tail_round` their honest nodes at their sponges' states (`armPreT`, `armRestT`, from the
body's `OsNamedA`).

The proof (`os_completeAt_placeR`, the body at the rate's arm, a valuation per memory): the buffers at `osSizesL`
after the frame; on each memory holding the callees' words its own honest valuation from `OsHonestA.body`, all of
them agreeing on the call statements (`CallAg`, from `CV`) and loading words the caller's memory facts fix
(`OsLoadsIn`); the callees placed once at one of them, after the buffers, the levels' by `os_levels_kidsOT`
(`arm_lv_ok`), then the rest by `os_kids_blockOTI` (`arm_rest_ok`, `arm_rest_okTI`), and moved to each memory's
valuation (`kidsFromInT_congr`, `armTs_congr`); the queries' cells then hold, `qWins` past the positions, the
windows' pointers into the decoders where each `level_positions` was placed (`qbpA`, `cellsSet`). When no memory
holds the callees' words, every obligation on a memory is void.

`kidsT_mono`, `lvTs_forall₂`, `forall₂_range'`: callees' trees of stronger predicates satisfy weaker ones.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ}

/-- **The body's statements are selected at the rate**: atoms, calls, the rate's dispatches and
`match`es of quiet arms, four arms each. -/
theorem selOk_body {c : OsCfg} {ri : ℕ} (hri : ri < 4)
    (hB : (osBodyA c).all (fun s ↦ bodyOkS s || isLrCall s) = true) :
    (osBodyA c).all (SelOk osRate ri 4) = true := by
  refine List.all_eq_true.mpr fun s hs ↦ ?_
  have hf := List.all_eq_true.mp (osBodyA_flat c) s hs
  have hb := List.all_eq_true.mp hB s hs
  match s, hf, hb with
  | .atom _, _, _ => rfl
  | .call .., _, _ => rfl
  | .callIf .., _, _ => rfl
  | .dispatch x fs' a r, _, hb =>
    have hb' : bodyOkS (.dispatch x fs' a r) = true := by simpa [isLrCall] using hb
    obtain ⟨rfl, h4⟩ := bodyOkS_dispatch hb'
    simp [SelOk, selIs, h4, hri]
  | .match_ x arms, _, hb =>
    have hb' : bodyOkS (.match_ x arms) = true := by simpa [isLrCall] using hb
    obtain ⟨rfl, h4, hq⟩ := bodyOkS_match hb'
    simp [SelOk, selIs, h4, hq, hri]

/-- **Callees' trees by level don't depend on the valuation**, only on how many frames each level sets up. -/
theorem lvTs_osLvKOf (TA TS TB : ℕ → Reader → Tree → Prop)
    (rd : Reader) (σ σ' : Val)
    (c : OsCfg) : ∀ (l : ℕ) (lvs : List OsLv) (st : OsSt),
      lvTs TA TS TB rd l (osLvKOf σ' c l lvs st) = lvTs TA TS TB rd l (osLvKOf σ c l lvs st)
  | _, [], _ => rfl
  | l, lv :: rest, st => by
    simp only [osLvKOf, lvTs, lvK, List.map_map, List.map_append, List.map_cons, List.map_nil, Function.comp_def]
    rw [lvTs_osLvKOf TA TS TB rd σ σ' c (l + 1) rest]

theorem filterMap_callSF_length (σ σ' : Val) (l : List Stmt) :
    (l.filterMap (Stmt.callSF σ')).length = (l.filterMap (Stmt.callSF σ)).length := by
  have h : ∀ s : Stmt, (Stmt.callSF σ' s).isSome = (Stmt.callSF σ s).isSome := fun s ↦ by cases s <;> rfl
  simp only [List.length_filterMap_eq_countP, h]

/-- **A dispatch on the rate's selector `g^ri`** enters the rate's row's callee. -/
theorem selName_rate {σ : Val} {m ri : ℕ} (hri : ri < 4)
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) (l : ℕ) (f : OsLv → FnId) :
    selName σ (osCfgR m ri) l f = f (osLvA (osCfgR m ri) l) := by
  have h4 : ri < ((osCfgR m ri).lvAt l).length := by rw [osCfgR_lvAt_length]; exact hri
  unfold selName
  rw [hR, logG_spec (by omega), List.getD_eq_getElem _ _ (by simpa using h4), List.getElem_map,
    ← List.getD_eq_getElem _ default h4, osCfgR_lvAt_getD l hri]

/-- The cells `W` with the words `w` written from cell `n`. -/
def cellsSet (n : ℕ) (W w : List E) : List E := W.take n ++ w ++ W.drop (n + w.length)

theorem cellsSet_length {n : ℕ} {W w : List E} (h : n + w.length ≤ W.length) :
    (cellsSet n W w).length = W.length := by
  simp only [cellsSet, List.length_append, List.length_take, List.length_drop]
  omega

theorem cellsSet_take {n : ℕ} {W w : List E} (h : n ≤ W.length) : (cellsSet n W w).take n = W.take n := by
  unfold cellsSet
  rw [List.append_assoc]
  exact List.take_left' (by rw [List.length_take]; omega)

theorem cellsSet_drop {n m : ℕ} {W w : List E} (h : n ≤ W.length) (hm : n + w.length ≤ m) :
    (cellsSet n W w).drop m = W.drop m := by
  have hA : (W.take n ++ w).length = n + w.length := by
    rw [List.length_append, List.length_take]; omega
  unfold cellsSet
  rw [show m = n + w.length + (m - (n + w.length)) by omega, ← List.drop_drop, List.drop_left' hA,
    List.drop_drop]

/-- The words written, read from cell `n`. -/
theorem cellsSet_reads {rd : Reader} {e n : ℕ} {W w : List E} (h : n ≤ W.length)
    (hr : ReadsAt rd (ofK (addressOfIndex e)) (cellsSet n W w)) :
    ReadsAt rd (ofK (addressOfIndex (e + n))) w := fun k hk ↦ by
  have hA : (W.take n).length = n := by rw [List.length_take]; omega
  have hlt : n + k < (cellsSet n W w).length := by
    simp only [cellsSet, List.length_append, hA]; omega
  have hv : (cellsSet n W w)[n + k] = w[k] := by
    simp only [cellsSet]
    rw [List.getElem_append_left (by rw [List.length_append, hA]; omega),
      List.getElem_append_right (by rw [hA]; omega)]
    simp only [hA, Nat.add_sub_cancel_left]
  have := hr (n + k) hlt
  rw [hv] at this
  exact (loadHolds_ofK_iff (by omega)).mp this

/-- The frames after the levels: the closing rounds' and the finish's. -/
noncomputable def armRest (σ : Val) (c : OsCfg) : List Call :=
  ((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++ (finFrames σ c).map (Main.mkCall σ)

/-- The arm's callees' predicates: within each bound, every callee's tree satisfying `armXT` (the head's two
`assert_small_g_power` first) and of at most its name's bound of words, level `l`'s `opening_message` and
`squeeze_point_from` their honest nodes (`armPreT`), its `level_queries`' popping its honest entries (`osLvPops`), every
node decorated on its own (`NodeK`), but `is_zero`'s, closing round `j`'s `opening_tail_round` its honest node
(`armRestT`). -/
noncomputable def armTs {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ : Val)
    (rd : Reader) : List (Tree → Prop) :=
  (headFrames c).map (fun _ ↦ bdT fs Bd armXT rd) ++ (lvTs (lvTB fs Bd (armPreT H)) (lvTB fs Bd (armLpT H))
    (lvTB fs Bd fun l rd t ↦ (t.name ≠ fn_idx% «is_zero» → t.pops coreProgram rd = osLvPops H l ∧
      t.Every (NodeK coreProgram EndExec.guestTk)) ∧ armXT rd t)
    rd 0 (osLvKOf σ c 0 c.levels (osHead c).2) ++
    (List.range' 0 (armRest σ c).length).map fun j ↦ bdT fs Bd (armRestT H j) rd)

/-- **The arm's callees' predicates don't depend on the valuation.** -/
theorem armTs_congr {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ σ' : Val)
    (rd : Reader) : armTs (fs := fs) (Bd := Bd) H σ' rd = armTs (fs := fs) (Bd := Bd) H σ rd := by
  have e : (armRest σ' c).length = (armRest σ c).length := by
    simp only [armRest, finFrames, List.length_append, List.length_map, filterMap_callSF_length σ σ']
  unfold armTs
  rw [lvTs_osLvKOf _ _ _ rd σ σ' c 0 c.levels (osHead c).2, e]

/-- **The arm's callees' predicates, each callee also placed loading from the words its frame reads**: `armTs`'s,
the head's, the levels' calls before their positions and the calls after the levels also placed loading from the
callees' words `osLkA c b0 H.own Lin`, level `l`'s `level_positions` placed at its frame (`OsLpAt`), its calls after it
loading from the words there (`OsQIn`). -/
noncomputable def armTsR {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (Lin : Layout) (b0 : ℕ) (H : OsHonestA c args cur tabs xs tgt inn res pt pt1)
    (σ : Val) (rd : Reader) : List (Tree → Prop) :=
  (headFrames c).map (fun _ ↦ bdT fs Bd (fun rd t ↦ armXT rd t ∧
    t.PlacedIn coreProgram fs cert (RegionL (osLkA c b0 H.own Lin))) rd) ++
  (lvTs (lvTB fs Bd fun l rd t ↦ armPreT H l rd t ∧ t.PlacedIn coreProgram fs cert (RegionL (osLkA c b0 H.own Lin)))
    (lvTB fs Bd fun l rd t ↦ armLpT H l rd t ∧ OsLpAt fs cert H Lin b0 l rd t)
    (lvTB fs Bd fun l rd t ↦ ((t.name ≠ fn_idx% «is_zero» → t.pops coreProgram rd = osLvPops H l ∧
      t.Every (NodeK coreProgram EndExec.guestTk)) ∧ armXT rd t) ∧ OsQIn fs cert H Lin b0 l rd t)
    rd 0 (osLvKOf σ c 0 c.levels (osHead c).2) ++
    (List.range' 0 (armRest σ c).length).map fun j ↦ bdT fs Bd (fun rd t ↦ armRestT H j rd t ∧
      t.PlacedIn coreProgram fs cert (RegionL (osLkA c b0 H.own Lin))) rd)

/-- **`armTsR` doesn't depend on the valuation.** -/
theorem armTsR_congr {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (Lin : Layout) (b0 : ℕ)
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ σ' : Val) (rd : Reader) :
    armTsR (fs := fs) (cert := cert) (Bd := Bd) Lin b0 H σ' rd =
      armTsR (fs := fs) (cert := cert) (Bd := Bd) Lin b0 H σ rd := by
  have e : (armRest σ' c).length = (armRest σ c).length := by
    simp only [armRest, finFrames, List.length_append, List.length_map, filterMap_callSF_length σ σ']
  unfold armTsR
  rw [lvTs_osLvKOf _ _ _ rd σ σ' c 0 c.levels (osHead c).2, e]

/-- **The callees at a valuation agreeing on their arguments and returns.** -/
theorem kidsFromInT_congr {rd : Reader} {σ σ' : Val} {R : ℕ → Prop} :
    ∀ (cs : List Call) (Ts : List (Tree → Prop)) (Dacc : ℕ → Prop) (b n : ℕ) (D : ℕ → Prop),
      (∀ c ∈ cs, c.args.map σ' = c.args.map σ ∧ c.rets.map σ' = c.rets.map σ) →
      KidsFromInT coreProgram fs cert rd σ R Dacc cs Ts b n D → KidsFromInT coreProgram fs cert rd σ' R Dacc cs Ts b n D
  | [], _, _, _, _, _, _, h => h
  | c :: cs, Ts, _, _, _, _, hag, ⟨m, n', Rk, Dk, hn, hR, hc, hk⟩ => by
    refine ⟨m, n', Rk, Dk, hn, hR, ?_, kidsFromInT_congr cs Ts.tail _ _ _ _
      (fun c' hc' ↦ hag c' (List.mem_cons_of_mem _ hc')) hk⟩
    obtain ⟨e1, e2⟩ := hag c List.mem_cons_self
    rw [e1, e2]
    exact hc

theorem lvTs_length (TA TS TB : ℕ → Reader → Tree → Prop)
    (rd : Reader) :
    ∀ (l : ℕ) (ks : List OsLvK), (lvTs TA TS TB rd l ks).length = (ks.flatMap OsLvK.calls).length
  | _, [] => rfl
  | l, k :: ks => by
    simp only [lvTs, List.flatMap_cons, OsLvK.calls, List.length_append, List.length_map, List.length_cons,
      lvTs_length TA TS TB rd (l + 1) ks]

/-- **Every predicate of `lvTs` implies `X`** when each of its three does. -/
theorem lvTs_imp {TA TS TB : ℕ → Reader → Tree → Prop}
    {rd : Reader} {X : Tree → Prop}
    (hA : ∀ l t, TA l rd t → X t) (hS : ∀ l t, TS l rd t → X t) (hB : ∀ l t, TB l rd t → X t) :
    ∀ (l : ℕ) (ks : List OsLvK), ∀ T ∈ lvTs TA TS TB rd l ks, ∀ t, T t → X t
  | _, [] => fun _ h' => by simp [lvTs] at h'
  | l, k :: ks => fun T hT t => by
    simp only [lvTs, List.mem_append, List.mem_map, List.mem_cons] at hT
    rcases hT with (⟨_, -, rfl⟩ | rfl | ⟨_, -, rfl⟩) | hT
    · exact hA l t
    · exact hS l t
    · exact hB l t
    · exact lvTs_imp hA hS hB (l + 1) ks T hT t

/-- **Within a bound, the arm's callees' trees satisfy `armXT`.** -/
theorem armTs_xt {Bk : FnId → ℕ} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ : Val) (rd : Reader) :
    ∀ T ∈ armTs (fs := fs) (Bd := some Bk) H σ rd, ∀ t, T t → armXT rd t := by
  intro T hT t ht
  rcases List.mem_append.mp hT with hT | hT
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact (ht Bk rfl).1
  rcases List.mem_append.mp hT with hT | hT
  · exact lvTs_imp (fun _ _ h ↦ (h Bk rfl).1.1) (fun _ _ h ↦ (h Bk rfl).1.1) (fun _ _ h ↦ (h Bk rfl).1.2) 0 _ T hT
      t ht
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact (ht Bk rfl).1.1

/-- **Within a bound, each of the arm's callees' trees has at most its name's bound of words.** -/
theorem armTs_total {Bk : FnId → ℕ} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ : Val) (rd : Reader) :
    ∀ T ∈ armTs (fs := fs) (Bd := some Bk) H σ rd, ∀ t, T t → t.total fs ≤ Bk t.name := by
  intro T hT t ht
  rcases List.mem_append.mp hT with hT | hT
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact (ht Bk rfl).2
  rcases List.mem_append.mp hT with hT | hT
  · exact lvTs_imp (X := fun t ↦ t.total fs ≤ Bk t.name) (fun _ _ h ↦ (h Bk rfl).2) (fun _ _ h ↦ (h Bk rfl).2)
      (fun _ _ h ↦ (h Bk rfl).2) 0 _ T hT t ht
  · obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact (ht Bk rfl).2

/-- **Callees' trees satisfying stronger predicates satisfy weaker ones.** -/
theorem kidsT_mono : ∀ {cs : List Call} {Ts Ts' : List (Tree → Prop)} {ks : List Tree},
    List.Forall₂ (fun T T' : Tree → Prop ↦ ∀ t, T t → T' t) Ts Ts' → KidsT cs Ts ks → KidsT cs Ts' ks
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, _, [], .nil, _ => trivial
  | _ :: _, _, _, _ :: _, .nil, _ => trivial
  | _ :: _, _, _, [], .cons _ _, _ => trivial
  | _ :: _, _, _, _ :: _, .cons h hs, ⟨h1, h2⟩ => ⟨fun ht ↦ h _ (h1 ht), kidsT_mono hs h2⟩

theorem forall₂_map_same {α : Type} {R : (Tree → Prop) → (Tree → Prop) → Prop} {f g : α → Tree → Prop} :
    ∀ (l : List α), (∀ x ∈ l, R (f x) (g x)) → List.Forall₂ R (l.map f) (l.map g)
  | [], _ => .nil
  | x :: l, h => .cons (h x List.mem_cons_self) (forall₂_map_same l fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

theorem forall₂_range' {α : Type} {R : (Tree → Prop) → (Tree → Prop) → Prop} {f : ℕ → Tree → Prop}
    {g : α → Tree → Prop} : ∀ (l : List α) (j0 : ℕ), (∀ j x, R (f j) (g x)) →
      List.Forall₂ R ((List.range' j0 l.length).map f) (l.map g)
  | [], _, _ => .nil
  | x :: l, j0, h => .cons (h j0 x) (forall₂_range' l (j0 + 1) h)

/-- **`lvTs` at stronger predicates is pointwise stronger.** -/
theorem lvTs_forall₂ {TA TA' TS TS' TB TB' : ℕ → Reader → Tree → Prop} {rd : Reader}
    (hA : ∀ l t, TA l rd t → TA' l rd t) (hS : ∀ l t, TS l rd t → TS' l rd t) (hB : ∀ l t, TB l rd t → TB' l rd t) :
    ∀ (l : ℕ) (ks : List OsLvK), List.Forall₂ (fun T T' : Tree → Prop ↦ ∀ t, T t → T' t)
      (lvTs TA TS TB rd l ks) (lvTs TA' TS' TB' rd l ks)
  | _, [] => .nil
  | l, k :: ks => by
    simp only [lvTs]
    exact List.rel_append (List.rel_append (forall₂_map_same _ fun _ _ ↦ hA l)
      (.cons (hS l) (forall₂_map_same _ fun _ _ ↦ hB l))) (lvTs_forall₂ hA hS hB (l + 1) ks)

/-- **`armTsR`'s predicates are pointwise stronger than `armTs`'s.** -/
theorem armTsR_imp {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (Lin : Layout) (b0 : ℕ)
    (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (σ : Val) (rd : Reader) :
    List.Forall₂ (fun T T' : Tree → Prop ↦ ∀ t, T t → T' t)
      (armTsR (fs := fs) (cert := cert) (Bd := Bd) Lin b0 H σ rd) (armTs (fs := fs) (Bd := Bd) H σ rd) := by
  unfold armTsR armTs
  exact List.rel_append (forall₂_map_same _ fun _ _ _ h Bk hB ↦ ⟨(h Bk hB).1.1, (h Bk hB).2⟩)
    (List.rel_append (lvTs_forall₂ (fun _ _ h Bk hB ↦ ⟨(h Bk hB).1.1, (h Bk hB).2⟩)
      (fun _ _ h Bk hB ↦ ⟨(h Bk hB).1.1, (h Bk hB).2⟩) (fun _ _ h Bk hB ↦ ⟨(h Bk hB).1.1, (h Bk hB).2⟩) 0 _)
      (forall₂_map_same _ fun _ _ _ h Bk hB ↦ ⟨(h Bk hB).1.1, (h Bk hB).2⟩))

/-- **A node whose callees satisfy `armTsR`'s predicates satisfies `armTs`'s.** -/
theorem flatNodeT_armTs {Bd : Option (FnId → ℕ)} {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} {f : FnId} {fn : Fn} {pre : List Stmt} {Q : Val → Prop} {Lin : Layout}
    {b0 : ℕ} {H : OsHonestA c args cur tabs xs tgt inn res pt pt1} {rd : Reader} {t : Tree}
    (h : FlatNodeT f fn pre Q (armTsR (fs := fs) (cert := cert) (Bd := Bd) Lin b0 H) rd t) :
    FlatNodeT f fn pre Q (armTs (fs := fs) (Bd := Bd) H) rd t :=
  let ⟨σ, bufs, ks, es, vs, ht, hw, hc, hQ, hK⟩ := h
  ⟨σ, bufs, ks, es, vs, ht, hw, hc, hQ, kidsT_mono (armTsR_imp Lin b0 H σ rd) hK⟩

/-- **Arm `m`'s callees' ids**: a `level_residual` specialization is no `level_positions` one, a
`level_residual_slow` specialization neither, and none of them is a named callee or a `level_queries` specialization. -/
def NamesOk (m : ℕ) : Prop :=
  (∀ f ∈ osResNames m, f ∉ osPosNames m) ∧
  (∀ f ∈ osSlowNames m, f ∉ osPosNames m ∧ f ∉ osResNames m) ∧
  ∀ f ∈ osPosNames m ++ osResNames m ++ osSlowNames m,
    f ∉ osKindTable.map (·.1) ∧ f ∉ lqTable.map (·.1)

/-- `f` is not among `l`, by raw comparisons and the list's recursor (`ListK.anyK`). -/
noncomputable def notInB (l : List FnId) (f : FnId) : Bool := !ListK.anyK l (Nat.beq f)

theorem notIn_of {l : List FnId} {f : FnId} (h : notInB l f = true) : f ∉ l := fun hf ↦ by
  simp only [notInB, ListK.anyK_eq, Bool.not_eq_true', List.any_eq_false] at h
  exact h f hf (Nat.beq_refl f)

/-- `NamesOk` by raw comparisons, for the kernel (`namesOk_of`). -/
noncomputable def namesOkB (m : ℕ) : Bool :=
  (osResNames m).all (notInB (osPosNames m)) &&
    (osSlowNames m).all (fun f ↦ notInB (osPosNames m) f && notInB (osResNames m) f) &&
    (osPosNames m ++ osResNames m ++ osSlowNames m).all fun f ↦
      notInB (osKindTable.map (·.1)) f && notInB (lqTable.map (·.1)) f

theorem namesOk_of {m : ℕ} (h : namesOkB m = true) : NamesOk m := by
  simp only [namesOkB, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun f hf ↦ notIn_of (h.1.1 f hf), fun f hf ↦ ⟨notIn_of (h.1.2 f hf).1, notIn_of (h.1.2 f hf).2⟩,
    fun f hf ↦ ⟨notIn_of (h.2 f hf).1, notIn_of (h.2 f hf).2⟩⟩

/-- `assert_small_g_power` is none of arm `m`'s `level_positions`, `level_residual` and `level_residual_slow`
specializations, by raw comparisons. -/
private noncomputable def asgFreeB (m : ℕ) : Bool :=
  notInB (osPosNames m) fn_idx% «assert_small_g_power» && notInB (osResNames m) fn_idx% «assert_small_g_power» &&
    notInB (osSlowNames m) fn_idx% «assert_small_g_power»

/-- Both checks of every arm, decided together: they read the same names. -/
private theorem arms_namesB : (List.range osArms).all (fun m ↦ namesOkB m && asgFreeB m) = true := by
  decide +kernel

private theorem arm_namesB {m : ℕ} (hm : m < osArms) : namesOkB m = true ∧ asgFreeB m = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp arms_namesB m (List.mem_range.mpr hm))

theorem namesOk_all : ∀ m < osArms, NamesOk m := fun _ hm ↦ namesOk_of (arm_namesB hm).1

/-- **`assert_small_g_power` is no `level_positions`, `level_residual` or `level_residual_slow` specialization**, by
the kernel over each arm's names. -/
theorem asg_free : ∀ m < osArms, fn_idx% «assert_small_g_power» ∉ osPosNames m ∧
    fn_idx% «assert_small_g_power» ∉ osResNames m ∧ fn_idx% «assert_small_g_power» ∉ osSlowNames m := fun _ hm ↦ by
  have h := (arm_namesB hm).2
  simp only [asgFreeB, Bool.and_eq_true] at h
  exact ⟨notIn_of h.1.1, notIn_of h.1.2, notIn_of h.2⟩

/-- A named callee or a `level_queries` specialization is no `level_positions`, `level_residual` or
`level_residual_slow` one. -/
theorem NamesOk.free {m : ℕ} (h : NamesOk m) {f : FnId}
    (hk : (osKindOf f).isSome = true ∨ f ∈ lqTable.map Prod.fst) :
    f ∉ osPosNames m ∧ f ∉ osResNames m ∧ f ∉ osSlowNames m := by
  have key : f ∉ osPosNames m ++ osResNames m ++ osSlowNames m := fun hf ↦ by
    obtain ⟨h1, h2⟩ := h.2.2 f hf
    rcases hk with hk | hk
    · obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hk
      exact h1 (List.mem_map.mpr ⟨(f, K), os_mem_of_lookup _ hK, rfl⟩)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hk
      exact h2 (List.mem_map.mpr ⟨e, he, rfl⟩)
  simpa only [List.mem_append, not_or, and_assoc] using key

/-- `osArgsOk` at a `level_positions` specialization, a `level_residual` one, a `level_residual_slow` one, and
at any other callee. -/
theorem osArgsOk_pos {m : ℕ} {f : FnId} {a : List E} (h : f ∈ osPosNames m)
    (h' : ∃ r < ligNRates, ∃ l < osNLevels m, f = osPositionsName (osLvR m r l) ∧
      a.getD 4 0 = ofK (addressOfIndex (osLvR m r l).squeezes)) : osArgsOk m f a := by
  simp only [osArgsOk, h, ↓reduceIte]
  exact h'

theorem osArgsOk_res {m : ℕ} {f : FnId} {a : List E} (h1 : f ∉ osPosNames m) (h : f ∈ osResNames m)
    (h' : ∃ r < ligNRates, ∃ l < (osCfg m).yrLevel, f = osResidualName (osLvR m 0 l) ∧
      a.getD 4 0 = ofK (addressOfIndex ((osLvR m r l).queries / resBatch)) ∧
      a.getD 5 0 = ofK (addressOfIndex ((osLvR m r l).queries % resBatch))) : osArgsOk m f a := by
  simp only [osArgsOk, h1, h, ↓reduceIte]
  exact h'

theorem osArgsOk_slow {m : ℕ} {f : FnId} {a : List E} (h1 : f ∉ osPosNames m) (h2 : f ∉ osResNames m)
    (h : f ∈ osSlowNames m)
    (h' : ∃ r < ligNRates, ∃ l < (osCfg m).yrLevel, f = osSlowName (osCfg m) (osLvR m 0 l) ∧
      a.getD 5 0 = ofK (addressOfIndex ((osLvR m r l).queries / resBatch)) ∧
      a.getD 6 0 = ofK (addressOfIndex ((osLvR m r l).queries % resBatch))) : osArgsOk m f a := by
  simp only [osArgsOk, h1, h2, h, ↓reduceIte]
  exact h'

theorem osArgsOk_free {m : ℕ} {f : FnId} {a : List E} (h1 : f ∉ osPosNames m) (h2 : f ∉ osResNames m)
    (h3 : f ∉ osSlowNames m) : osArgsOk m f a := by
  simp only [osArgsOk, h1, h2, h3, ↓reduceIte]

/-- **The arm passes every callee the arguments `osArgsOk` asks**, at a valuation on the rate's selector with the
helpers' dispatches at their honest values: `level_positions` its squeezes, the residuals their batches. -/
theorem arm_argsOk {m ri : ℕ} (hm : m < 11) (hri : ri < 4) {σ : Val}
    (hR : σ (.n osRate) = ofK (addressOfIndex ri)) {args : List E} {cur tabs : E} {xs : List E}
    {tgt inn res : E} {pt pt1 : List E} (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1)
    {b0 : ℕ} (hHV : OsHelperVals (osCfgR m ri) b0 tabs H.own H.D H.z σ) :
    ∀ c' ∈ ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
      osArgsOk m c'.f (c'.args.map σ) := by
  intro c' hc'
  obtain ⟨-, hB, hffm, -, hyr⟩ := armBody_ok ri hm
  have hLv : ∀ l < (osCfgR m ri).levels.length, LvFacts (osCfgR m ri) l := armLv_ok hm hri
  have hN := namesOk_all m hm
  have hlen : (osCfgR m ri).levels.length = osNLevels m := osCfgR_levels_length m ri
  have hrow : ∀ l < (osCfgR m ri).levels.length, osLvA (osCfgR m ri) l = osLvR m ri l :=
    fun l hl ↦ (osLvR_eq_getD (hlen ▸ hl)).symm
  have hyrm : (osCfgR m ri).yrLevel = (osCfg m).yrLevel := rfl
  -- a callee that is no specialization of the positions or the residuals is asked nothing
  have hfree : ∀ f, (f ∉ osPosNames m ∧ f ∉ osResNames m ∧ f ∉ osSlowNames m) → ∀ a, osArgsOk m f a :=
    fun f h a ↦ osArgsOk_free h.1 h.2.1 h.2.2
  have hkind : ∀ f K, osKindOf f = some K → ∀ a, osArgsOk m f a := fun f K hK ↦
    hfree f (hN.free (Or.inl (by rw [hK]; rfl)))
  rw [osBodyA_calls] at hc'
  rcases List.mem_append.mp hc' with hc' | hc'
  · -- the head's two `assert_small_g_power`
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
    simp only [headFrames, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hfree _ (asg_free m hm) _
  rcases List.mem_append.mp hc' with hc' | hc'
  · -- a level's frames
    obtain ⟨k, hk, hck⟩ := List.mem_flatMap.mp hc'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
    have hi' : i < (osCfgR m ri).levels.length := osLvKOf_length σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2 ▸ hi
    have hk' : (osLvKOf σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2)[i] = lvK σ (osCfgR m ri) i (osLvA (osCfgR m ri) i) (osLvSt (osCfgR m ri) i) := by
      have e := osLvKOf_get σ (osCfgR m ri) 0 (osCfgR m ri).levels (osHead (osCfgR m ri)).2 i hi'
      rw [Nat.zero_add, levels_getElem_eq hi'] at e
      exact e
    rw [hk'] at hck
    rcases List.mem_append.mp hck with hA | hsB
    · obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ lvPre_sub_body hi' hs) hA
      exact hkind _ K hK _
    rcases List.mem_cons.mp hsB with rfl | hBm
    · -- `level_positions`, its squeezes at argument `4`
      show osArgsOk m (selName σ (osCfgR m ri) i osPositionsName) ((osLpCallOf (osCfgR m ri) i).1.map σ)
      have hmem : osPositionsName (osLvA (osCfgR m ri) i) ∈ osPosNames m := by
        rw [hrow i hi']
        exact List.mem_flatMap.mpr ⟨ri, List.mem_range.mpr (by unfold ligNRates; omega),
          List.mem_map.mpr ⟨i, List.mem_range.mpr (hlen ▸ hi'), rfl⟩⟩
      obtain ⟨t, ha, -⟩ := (hHV i hi').1
      rw [selName_rate hri hR, ha]
      refine osArgsOk_pos hmem ⟨ri, by unfold ligNRates; omega, i, hlen ▸ hi', by rw [hrow i hi'], ?_⟩
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      rw [← hrow i hi', gen_pow_eq_ofK]
    · rcases mem_lvK_B hBm with hiz | rfl
      · exact hkind _ .iz (by rw [hiz]; exact osKindOf_isZero) _
      · show osArgsOk m (selName σ (osCfgR m ri) i (osQueriesName (osCfgR m ri) i)) _
        rw [selName_rate hri hR]
        exact hfree _ (hN.free (Or.inr (List.mem_map.mpr ⟨_, (hLv i hi').2.1, rfl⟩))) _
  rcases List.mem_append.mp hc' with hc' | hc'
  · obtain ⟨K, hK⟩ := named_of_plain hB (fun s hs ↦ tl_sub_body hs) hc'
    exact hkind _ K hK _
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
  rcases mem_finFrames hx with rfl | hiz | ⟨j, hj, rfl | rfl⟩
  · obtain ⟨K, hK⟩ := Option.isSome_iff_exists.mp hffm
    exact hkind _ K hK _
  · exact hkind _ .iz (by rw [mkCall_f', hiz]; exact osKindOf_isZero) _
  · -- a residual, its batches at arguments `4` and `5`
    have hjy : j < (osCfgR m ri).yrLevel :=
      lt_of_lt_of_le hj (by rw [List.length_take]; exact min_le_left _ _)
    have hjl : j < (osCfgR m ri).levels.length := by omega
    show osArgsOk m (osResidualName (osLvA (osCfgR m ri) j)) (((osLrCalls (osCfgR m ri)).getD j ([], [])).1.map σ)
    have hmem : osResidualName (osLvA (osCfgR m ri) j) ∈ osResNames m := by
      rw [hrow j hjl, osResidualName_rate]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr (hyrm ▸ hjy), rfl⟩
    rw [((hHV j hjl).2.2.2 hjy).1]
    exact osArgsOk_res (hN.1 _ hmem) hmem ⟨ri, by unfold ligNRates; omega, j, hyrm ▸ hjy, by rw [hrow j hjl, osResidualName_rate],
      by rw [← hrow j hjl, ← gen_pow_eq_ofK]; rfl, by rw [← hrow j hjl, ← gen_pow_eq_ofK]; rfl⟩
  · -- a slow residual, its batches at arguments `5` and `6`
    have hjy : j < (osCfgR m ri).yrLevel :=
      lt_of_lt_of_le hj (by rw [List.length_take]; exact min_le_left _ _)
    have hjl : j < (osCfgR m ri).levels.length := by omega
    show osArgsOk m (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)) (((osSlowCalls (osCfgR m ri)).getD j ([], [])).1.map σ)
    have hname : osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) = osSlowName (osCfg m) (osLvR m 0 j) := by
      rw [hrow j hjl]
      rfl
    have hmem : osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) ∈ osSlowNames m := by
      rw [hname]
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr (hyrm ▸ hjy), rfl⟩
    obtain ⟨hp, hr⟩ := hN.2.1 _ hmem
    rw [((hHV j hjl).2.2.2 hjy).2.2.1]
    exact osArgsOk_slow hp hr hmem ⟨ri, by unfold ligNRates; omega, j, hyrm ▸ hjy, hname,
      by rw [← hrow j hjl, ← gen_pow_eq_ofK]; rfl, by rw [← hrow j hjl, ← gen_pow_eq_ofK]; rfl⟩

/-- **An arm at a configuration and rate is complete placed**, at an optional words bound, by its node,
within each bound its levels' `level_queries` popping their honest entries, every node `NodeK`. -/
theorem arm_completeAtO {Bd : Option (FnId → ℕ)} {m ri : ℕ} (hm : m < 11) (hri : ri < 4) (hκ : 11 ≤ κ)
    (htl : ∀ Bk ∈ Bd, ∀ f, fs (tailKey f) ≤ fs f)
    {name : FnId} {fn : Fn} (hfind : coreProgram.find? name = some fn)
    (hp : fn.params = osParams 9) (hb : fn.body = osBody (osCfgR m ri))
    (hasg : ∀ Bk ∈ Bd, fn_idx% «assert_small_g_power» ∈ osCalleeNames (osCfgR m ri) →
      TotalLe coreProgram fs fn_idx% «assert_small_g_power» (fun _ ↦ Bk fn_idx% «assert_small_g_power»))
    (hnamed : ∀ f ∈ osCalleeNames (osCfgR m ri), ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtO fs cert κ f L' args (Returns rets) (Bd.map (· f)))
    (hnamedT : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames (osCfgR m ri), ∀ K, osKindOf f = some K → ∀ (args rets : List E)
      (L' : Layout), RegPtrs K.spec args (RegionL L') →
      (∀ rd, LowDef κ rd → MemL rd L' → K.Pre rd args rets) →
      CompleteAtDTBR fs cert κ f L' args (Returns rets) armXT (Bk f))
    (hnamedB : ∀ Bk ∈ Bd, ∀ f ∈ osCalleeNames (osCfgR m ri), (osKindOf f).isSome = true →
      TotalLe coreProgram fs f (fun _ ↦ Bk f))
    (hlp : ∀ l < (osCfgR m ri).levels.length, osPositionsName (osLvA (osCfgR m ri) l) ∈ osCalleeNames (osCfgR m ri) →
      LpAtOK fs cert κ (osPositionsName (osLvA (osCfgR m ri) l))
      (lpLoopA (osCfgR m ri) l) (osLvA (osCfgR m ri) l).squeezes (osLvA (osCfgR m ri) l).depth
      (osLvA (osCfgR m ri) l).capDepth (Bd.map (· (osPositionsName (osLvA (osCfgR m ri) l)))))
    (hlq : ∀ e ∈ lqTable, e.1 ∈ osCalleeNames (osCfgR m ri) →
      LqAtOPE fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1
      e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2.1
      e.2.2.2.2.2.2.2.2.2.2 (Bd.map (· e.1)) (NodeK coreProgram EndExec.guestTk))
    (hlr : ∀ j < (osCfgR m ri).yrLevel, osResidualName (osLvA (osCfgR m ri) j) ∈ osCalleeNames (osCfgR m ri) →
      LrAtOq fs cert κ (osResidualName (osLvA (osCfgR m ri) j))
      (osLvA (osCfgR m ri) j).logCols (osLvA (osCfgR m ri) j).folds (osLvA (osCfgR m ri) j).highBits
      (osLvA (osCfgR m ri) j).queries (Bd.map (· (osResidualName (osLvA (osCfgR m ri) j)))))
    (hls : ∀ j < (osCfgR m ri).yrLevel,
      osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j) ∈ osCalleeNames (osCfgR m ri) →
      LsAtO fs cert κ (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)) (osLvA (osCfgR m ri) j).queries
        (osLvA (osCfgR m ri) j).prefixLen (osCfgR m ri).yrLog (osLvA (osCfgR m ri) j).vanish
        (Bd.map (· (osSlowName (osCfgR m ri) (osLvA (osCfgR m ri) j)))))
    {args : List E} (hargs : args.length = 9) (hsel0 : args.getD 0 0 = ofK (addressOfIndex ri))
    {sqE : ℕ} (hsq : args.getD 8 0 = ofK (addressOfIndex sqE))
    {cur tabs : E} {xs : List E} {tgt inn res : E} {pt pt1 : List E}
    (H : OsHonestA (osCfgR m ri) args cur tabs xs tgt inn res pt pt1) {Lin : Layout}
    (hLin : ∀ rd, LowDef κ rd → MemL rd Lin → ReadsAt rd cur xs ∧ WinTabs rd tabs)
    {etabs : ℕ} (hTabs : SplitAt κ Lin tabs etabs)
    (hLsq : ∀ rd, MemL rd Lin → MemL rd (log2Lin sqE))
    (hRsq : ∀ i, RegionL (log2Lin sqE) i → RegionL Lin i) :
    CompleteAtOT fs cert κ name Lin args
      (fun rets Lout ↦ ∃ b b1 : ℕ,
        rets = [tgt, ofK (addressOfIndex b), ofK (addressOfIndex b1), inn, res] ∧
          Lout = [(b, pt), (b1, pt1)])
      (Bd.map fun Bk ↦ osBos fs Bk name (osCfgR m ri))
      (fun rd t ↦ ∃ fp, OsNodeAt fs cert name fn Lin
        (fun rets Lout ↦ ∃ b b1 : ℕ,
          rets = [tgt, ofK (addressOfIndex b), ofK (addressOfIndex b1), inn, res] ∧
            Lout = [(b, pt), (b1, pt1)])
        (osSizesL (osCfgR m ri)) [osIxPtA (osCfgR m ri), osIxPt1A (osCfgR m ri)] fp t ∧
        FlatNodeT name fn (osBodyA (osCfgR m ri))
          (fun σ ↦ σ (.n osRate) = ofK (addressOfIndex ri) ∧ WinEx (osBodyA (osCfgR m ri)) σ ∧
            (∀ c' ∈ ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
              osArgsOk m c'.f (c'.args.map σ)) ∧ ∀ x ∈ osSites (osCfgR m ri) H.A0 H.sp, PermD σ x)
          (armTsR (fs := fs) (cert := cert) (Bd := Bd) Lin (fp + fs name) H) rd t) := by
  revert H
  set c := osCfgR m ri with hc
  intro H
  obtain ⟨hBall, hB, hffm, haddrs, hyr⟩ := armBody_ok ri hm
  have hLv : ∀ l < c.levels.length, LvFacts c l := armLv_ok hm hri
  have hsf : SlowFacts c := armSlow_ok hm hri
  have hl : H.own.length = (osSizesL c).length := H.own_len.length_eq
  have hSL := osSizesL_length (c := c) hyr.le
  have hqw : osPosTotal c ≤ qWins := armPos_ok m hm ri hri
  have h10 : osIxQposA < (osSizesL c).length := by simp only [osIxQposA]; omega
  have hlenQ : (H.own.getD osIxQposA []).length = osPosTotal c + qFold := by
    rw [forall₂_getD_len H.own_len h10]; rfl
  have hWF : qWins ≤ qFold := by decide
  have hWM : qWins + qWins ≤ qMark := by decide
  have hbA : fn.body = osBodyA c ⧺ [.ret (osBodyRet c)] := hb.trans (osBody_eq c)
  have hloop : coreProgram.loop name = false := by
    obtain ⟨a, l, he⟩ : ∃ a l, osBodyRet c = a :: l := ⟨_, _, rfl⟩
    rw [Program.loop_of_find? hfind, Fn.loop, hbA, he]
    simp [List.reverse_append]
  have hjs : [osIxPtA c, osIxPt1A c].Nodup := by simp [osIxPtA, osIxPt1A]
  have hjl : ∀ j ∈ [osIxPtA c, osIxPt1A c], j < (osSizesL c).length := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> simp only [osIxPtA, osIxPt1A] <;> omega
  have hselB := selOk_body (c := c) hri hBall
  refine os_completeAt_placeR hfind hloop κ Lin args _ (Bd.map fun Bk ↦ osBos fs Bk name c) hbA osRate ri 4 hri
    (by norm_num) hselB haddrs (osSizesL c) [osIxPtA c, osIxPt1A c] hjs hjl (C := fun _ _ _ ↦ True) _
    (fun fp ↦ armTsR (fs := fs) (cert := cert) (Bd := Bd) Lin (fp + fs name) H) fun fp ↦ ?_
  set b0 := fp + fs name with hb0
  obtain ⟨CV, hbody⟩ := H.body b0
  set Lk := osLkA c b0 H.own Lin with hLk
  -- the valuation on each memory holding the callees' words
  have hfl : ∀ s ∈ osBodyA c, ∀ x fs' a r, s = .dispatch x fs' a r → fs'.length < 2 ^ 64 - 1 := by
    intro s hs x fs' a r he
    subst he
    have hb' : bodyOkS (.dispatch x fs' a r) = true := by
      simpa [isLrCall] using List.all_eq_true.mp hBall _ hs
    have := (bodyOkS_dispatch hb').2
    omega
  have hσ : ∀ rd, LowDef κ rd → MemL rd Lk → ∃ σ : Val,
      σ (.n osRate) = ofK (addressOfIndex ri) ∧ fn.params.map σ = args ∧ (∀ s ∈ osBodyA c, DispOk σ s) ∧
      Whir.AllOk (osCR rd (fun _ _ _ ↦ True) (OsXOk κ Lk)) rd σ (osBodyA c) ∧
      OsOutA c b0 tabs tgt inn res H.own H.D H.z H.e1 H.e2 σ ∧
      ((osBodyA c).filterMap Stmt.callVarsS).map (·.map σ) = CV ∧ OsLoadsIn c b0 H.own cur tabs xs σ ∧
      WinEx (osBodyA c) σ ∧ (∀ x ∈ osSites c H.A0 H.sp, PermD σ x) ∧
      OsNamedA c b0 H.own cur tabs xs H.A0 H.sp H.msg H.tw σ := by
    intro rd hlow hm
    obtain ⟨kEnd, f, hf⟩ := hbody rd (hlow.mono hκ)
    set σ := fill (Val.ofArgs args) 9 kEnd f with hσd
    obtain ⟨hA, hO, hCV, hLd, hWx, hPD, hNm⟩ := hf _ rd (osHA_of_lk hl hLin hlow hm) (fun _ _ ↦ rfl) σ
      (agree_fill _ _ _ _) (range_fill _ _ _ _)
    have hR : σ (.n osRate) = ofK (addressOfIndex ri) := by
      rw [hσd, fill_lt (by decide), ofArgs_n]; exact hsel0
    refine ⟨σ, hR, ?_, fun s hs ↦ ?_, hA, hO, hCV, hLd, hWx, hPD, hNm⟩
    · rw [hp]
      refine List.ext_getElem (by simp [osParams, hargs]) fun j h1 h2 ↦ ?_
      have hj : j < 9 := by simpa [osParams] using h1
      simp only [osParams, List.getElem_map, List.getElem_range]
      rw [hσd, fill_lt hj, ofArgs_n, List.getD_eq_getElem _ _ h2]
    · match s, hs with
      | .dispatch x fs' a r, hs =>
        have hb' : bodyOkS (.dispatch x fs' a r) = true := by
          simpa [isLrCall] using List.all_eq_true.mp hBall _ hs
        obtain ⟨hx, hl4⟩ := bodyOkS_dispatch hb'
        subst hx
        exact ⟨ri, by omega, by omega, hR⟩
      | .atom _, _ => trivial
      | .call .., _ => trivial
      | .callIf .., _ => trivial
      | .ite .., _ => trivial
      | .match_ .., _ => trivial
      | .ret _, _ => trivial
  -- the queries' cells, the windows' pointers where the levels' `level_positions` are placed at `ps`
  set own' : List ℕ → List (List E) := fun ps ↦
    H.own.set osIxQposA (cellsSet qWins (H.own.getD osIxQposA [])
      (qbpA c fun l ↦ winPtrsA fs cert c l (ps.getD l 0))) with hown'
  have hqb : (osSizesL c).getD osIxQposA 0 = osPosTotal c + qFold := rfl
  have hQlen : ∀ ps : List ℕ, (cellsSet qWins (H.own.getD osIxQposA [])
      (qbpA c fun l ↦ winPtrsA fs cert c l (ps.getD l 0))).length = (H.own.getD osIxQposA []).length :=
    fun ps ↦ cellsSet_length (by rw [qbpA_length, hlenQ]; omega)
  have hfit : ∀ ps, List.Forall₂ (fun w s ↦ w.length ≤ s) (own' ps) (osSizesL c) := fun ps ↦
    forall₂_set (H.own_len.imp fun _ _ h ↦ le_of_eq h) (by rw [hqb, hQlen, hlenQ])
  have hgetD : ∀ ps j, j ≠ osIxQposA → (own' ps).getD j [] = H.own.getD j [] := fun ps j hj ↦ by
    simp only [hown', List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hj)]
  have hmemLk : ∀ ps rd, MemL rd (bufL b0 (osSizesL c) (own' ps)) → MemL rd Lin → MemL rd Lk :=
    fun ps rd hBm hLin' ↦ memL_osLkA hl h10 (cellsSet_take (by rw [hlenQ]; omega))
      (cellsSet_drop (by rw [hlenQ]; omega) (by rw [qbpA_length]; omega)) hBm hLin'
  have hRk : ∀ ps i, RegionL Lk i →
      RegionL Lin i ∨ RegionL (bufL b0 (osSizesL c) (own' ps)) i :=
    fun ps i hi ↦ regionL_osLkA hl h10 (hQlen ps) hi
  have hpt : H.own.getD (osIxPtA c) [] = pt := H.own_pt
  have hpt1 : H.own.getD (osIxPt1A c) [] = pt1 := H.own_pt1
  have hOut : ∀ ps, ∃ b b1 : ℕ,
      [tgt, osPtrA c b0 (osIxPtA c), osPtrA c b0 (osIxPt1A c), inn, res] =
        [tgt, ofK (addressOfIndex b), ofK (addressOfIndex b1), inn, res] ∧
      osLoutJ b0 (osSizesL c) (own' ps) [osIxPtA c, osIxPt1A c] = [(b, pt), (b1, pt1)] := fun ps ↦ by
    refine ⟨b0 + ((osSizesL c).take (osIxPtA c)).sum, b0 + ((osSizesL c).take (osIxPt1A c)).sum,
      ?_, ?_⟩
    · rw [osPtrA_eq, osPtrA_eq, baseA_eq c b0 (hjl _ (by simp)), baseA_eq c b0 (hjl _ (by simp))]
    · simp only [osLoutJ, List.map_cons, List.map_nil]
      rw [hgetD ps _ (by simp only [osIxPtA, osIxQposA]; omega),
        hgetD ps _ (by simp only [osIxPt1A, osIxQposA]; omega), hpt, hpt1]
  -- the body's statements on a memory, from its valuation there
  have hbodyAt : ∀ rd σ, Whir.AllOk (osCR rd (fun _ _ _ ↦ True) (OsXOk κ Lk)) rd σ (osBodyA c) →
      OsOutA c b0 tabs tgt inn res H.own H.D H.z H.e1 H.e2 σ →
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ fn.body False
        (fun r ↦ r = [tgt, osPtrA c b0 (osIxPtA c), osPtrA c b0 (osIxPt1A c), inn, res]) := by
    intro rd σ hA hO
    rw [hbA, holdsList_flat_ret _ (osBodyA_flat c)]
    exact ⟨os_allOk_mono (fun _ _ _ _ ↦ trivial) hA, hO.1⟩
  -- the loads, in the caller's words or the buffers
  have hloads : ∀ ps rd σ, LowDef κ rd → MemL rd Lk → OsLoadsIn c b0 H.own cur tabs xs σ →
      ∀ q ∈ (osBodyA c).filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
        (RegionL Lin i ∨ RegionL (bufL b0 (osSizesL c) (own' ps)) i) := by
    intro ps rd σ hlow hm hLd q hq
    obtain ⟨v, hv⟩ := hLd q hq
    have hall : ∀ rd', LowDef κ rd' → MemL rd' Lk → rd' ((σ q.1).limb 0 * addressOfIndex q.2) = some v :=
      fun rd' hl' hm' ↦ by
        obtain ⟨g1, g2⟩ := hLin rd' hl' (memL_lin_of_lkA hm')
        exact (hv rd' g1 g2 (osMemA_of_lk hl hm')).2
    obtain ⟨i, hi, hR⟩ := os_addr_in_regionL hall hlow hm
    exact ⟨i, hi, hRk ps i hR⟩
  have hcalls := osBodyA_calls
  by_cases hex : ∃ rd0, LowDef κ rd0 ∧ MemL rd0 Lk
  swap
  · -- no memory holds the callees' words: every obligation on a memory is void
    refine ⟨own' [], [tgt, osPtrA c b0 (osIxPtA c), osPtrA c b0 (osIxPt1A c), inn, res], 0, [],
      fun _ ↦ False, [], hfit _, hOut _, fun q hq ↦ by simp at hq, disj_nil, ?_,
      fun rd hlow hBm hLin' ↦ absurd ⟨rd, hlow, hmemLk _ rd hBm hLin'⟩ hex⟩
    intro B hB'
    obtain ⟨Bk, -, rfl⟩ := Option.mem_map.mp hB'
    unfold osBos
    omega
  obtain ⟨rd0, hl0, hm0⟩ := hex
  obtain ⟨σ, hR, hparams, hdo, -, hO0, hCV0, -, -, -, hNm0⟩ := hσ rd0 hl0 hm0
  have hM : ∀ rd, LowDef κ rd → MemL rd Lk → OsMemQ c b0 H.own cur tabs xs rd := fun rd hlow hm ↦
    ⟨(hLin rd hlow (memL_lin_of_lkA hm)).1, (hLin rd hlow (memL_lin_of_lkA hm)).2, osMemA_of_lk hl hm⟩
  have hHV : OsHelperVals c b0 tabs H.own H.D H.z σ := hO0.2.2.2.1
  have hag : ∀ σ', ((osBodyA c).filterMap Stmt.callVarsS).map (·.map σ') = CV → CallAg (osBodyA c) σ' σ :=
    fun σ' h ↦ callAg_of_eq (h.trans hCV0.symm)
  have hall : ∀ rd, LowDef κ rd → MemL rd Lk → ∃ σ',
      Whir.AllOk (osCR rd (fun _ _ _ ↦ True) (OsXOk κ Lk)) rd σ' (osBodyA c) ∧ CallAg (osBodyA c) σ' σ :=
    fun rd hlow hm ↦
      let ⟨σ', _, _, _, hA, _, hCV, _, _, _, _⟩ := hσ rd hlow hm
      ⟨σ', hA, hag σ' hCV⟩
  have hsel : ∀ l (g : OsLv → FnId), selName σ c l g = g (osLvA c l) := selName_rate hri hR
  set hd := (headFrames c).map (Main.mkCall σ) with hhd
  set ks := osLvKOf σ c 0 c.levels (osHead c).2 with hks
  set rest := ((osTlA c).filterMap Main.Stmt.callS).map (Main.mkCall σ) ++
    (finFrames σ c).map (Main.mkCall σ) with hrest
  have hbound : ∀ N0 N1 N2 : ℕ,
      (∀ Bk ∈ Bd, N0 ≤ (hd.map fun c' ↦ max (fs (tailKey c'.f)) (Bk c'.f)).sum) →
      (∀ Bk ∈ Bd, N1 ≤ ((ks.flatMap OsLvK.calls).map fun c' ↦ max (fs (tailKey c'.f)) (Bk c'.f)).sum) →
      (∀ Bk ∈ Bd, N2 ≤ (rest.map fun c' ↦ max (fs (tailKey c'.f)) (Bk c'.f)).sum) →
      ∀ B ∈ Bd.map (fun Bk ↦ osBos fs Bk name c), fs name + (osSizesL c).sum + (N0 + (N1 + N2)) ≤ B := by
    intro N0 N1 N2 h0 h1 h2 B hB'
    obtain ⟨Bk, hBk, rfl⟩ := Option.mem_map.mp hB'
    have hk := osKids_bound fs Bk hdo (σ := σ)
    have ht := sum_max_tailKey_le (htl Bk hBk) Bk (((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
    rw [hcalls] at hk ht
    simp only [← hhd, ← hks, ← hrest] at hk ht
    simp only [List.map_append, List.sum_append] at hk ht
    have := h0 Bk hBk
    have := h1 Bk hBk
    have := h2 Bk hBk
    unfold osBos
    omega
  have hksl : ks.length = c.levels.length := osLvKOf_length σ c 0 c.levels _
  have hks_get : ∀ i (h : i < ks.length), ks[i] = lvK σ c i (osLvA c i) (osLvSt c i) := fun i h ↦ by
    have hi : i < c.levels.length := hksl ▸ h
    have e := osLvKOf_get σ c 0 c.levels (osHead c).2 i hi
    rw [Nat.zero_add, levels_getElem_eq hi] at e
    exact e
  -- the head's two bounds, on the exponent table in the caller's words
  have hκ4 : 4 ≤ κ := by omega
  have hsqv : σ (.n osGSq) = ofK (addressOfIndex sqE) := by
    rw [← hsq, ← hparams, hp]
    simp [osParams]
  have hmSq : ∀ rd, MemL rd Lk → MemL rd (log2Lin sqE) := fun rd hm ↦ hLsq rd (memL_lin_of_lkA hm)
  have hrSq : ∀ i, RegionL (log2Lin sqE) i → RegionL Lk i := fun i hi ↦ regionL_lkA_lin (hRsq i hi)
  have hasgN : fn_idx% «assert_small_g_power» ∈ osCalleeNames (osCfgR m ri) :=
    osKids_names hdo (Main.mkCall σ (none, fn_idx% «assert_small_g_power», [.n (osRest _), .n osGSq], []))
      (by rw [osBodyA_calls]; exact List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self))
  have hfsB : ∀ Bk ∈ Bd, fs fn_idx% «assert_small_g_power» ≤ Bk fn_idx% «assert_small_g_power» :=
    fun Bk hBk ↦ asg_fs_le hκ4 (hasg Bk hBk hasgN) ⟨rd0, hl0, hmSq rd0 hm0⟩
  have hhdA : ∀ c' ∈ hd, c'.f = fn_idx% «assert_small_g_power» ∧ ∃ e < 2 ^ 36,
      c'.args.map σ = [gen ^ e, ofK (addressOfIndex sqE)] ∧ c'.rets.map σ = [] := by
    intro c' hc'
    simp only [hhd, headFrames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hc'
    rcases hc' with rfl | rfl
    · exact ⟨rfl, H.e1, H.e1_lt, by simp [Main.mkCall, hO0.2.2.2.2.1, hsqv], rfl⟩
    · exact ⟨rfl, H.e2, H.e2_lt, by simp [Main.mkCall, hO0.2.2.2.2.2, hsqv], rfl⟩
  have hasgD : ∀ e < 2 ^ 36, CompleteAtDTBR fs cert κ fn_idx% «assert_small_g_power» Lk
      [gen ^ e, ofK (addressOfIndex sqE)] (Returns [])
      (fun rd t ↦ t.pops coreProgram rd = [] ∧ t.Every (ExactAt coreProgram rd))
      (fs fn_idx% «assert_small_g_power») :=
    fun e he ↦ (asg_completeAtBE κ hκ4 sqE e he).linMono hmSq hrSq
  obtain ⟨N0, L0, hW0, hD0, hB0, hK0⟩ := os_kids_blockOT (fs := fs) (cert := cert) (κ := κ) Lk σ hd Bd
    (fun rd t ↦ armXT rd t ∧ t.PlacedIn coreProgram fs cert (RegionL Lk))
    (fun c' hc' _ ↦ by
      obtain ⟨hf', e, he, ha, hr⟩ := hhdA c' hc'
      rw [hf', ha, hr]
      intro fp'
      obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd', hR⟩ := hasgD e he fp'
      refine ⟨n, Lown, rets, Lout, ho, hw, hd', fun B hB ↦ ?_, fun rd hl hm ↦ ?_⟩
      · obtain ⟨Bk, hBk, rfl⟩ := Option.mem_map.mp hB
        exact hn.trans (hfsB Bk hBk)
      · obtain ⟨t, ht, -⟩ := hR rd hl hm
        exact ⟨t, ht⟩)
    (fun Bk hBk c' hc' _ ↦ by
      obtain ⟨hf', e, he, ha, hr⟩ := hhdA c' hc'
      rw [hf', ha, hr]
      exact ((hasgD e he).mono (T' := armXT) (hfsB Bk hBk) fun rd t h _ ↦ h.2).placedIn.mono le_rfl
        fun _ _ h ↦ ⟨h.1, h.2.2⟩)
    (b0 + (osSizesL c).sum)
  -- the levels
  obtain ⟨N1, L1, ps, hps, hW1, hD1, hB1, hK1⟩ := os_levels_kidsOT (fs := fs) (cert := cert)
    (κ := κ) σ Lk (winW fs cert c b0) (runsS fs cert c H.D) Bd
    (fun l rd t ↦ armPreT H l rd t ∧ t.PlacedIn coreProgram fs cert (RegionL Lk))
    (fun l rd t ↦ armLpT H l rd t ∧ OsLpAt fs cert H Lin b0 l rd t)
    (fun l rd t ↦ ((t.name ≠ fn_idx% «is_zero» → t.pops coreProgram rd = osLvPops H l ∧
      t.Every (NodeK coreProgram EndExec.guestTk)) ∧ armXT rd t) ∧ OsQIn fs cert H Lin b0 l rd t) ks 0
    (fun i hi ↦ by
      have hi' : i < c.levels.length := hksl ▸ hi
      rw [hks_get i hi, Nat.zero_add]
      refine (arm_lv_ok H hLin hTabs hall hdo hfl hB ⟨rd0, hl0, hm0⟩ hHV hsel hyr hqw hnamed hnamedT hnamedB hM hNm0
        hlp hlq hi'
        (hLv i hi') fun c' hc' ↦ by
          rw [hcalls]
          refine List.mem_append_right _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, ?_⟩))
          rw [hks_get i hi]
          exact hc').region.monoS fun rd t ⟨hT, p, hm, hn, hv, hp, hd⟩ ↦
        ⟨hT, hn.trans (hsel i osPositionsName), p, hm, hp, hd, ?_⟩
      -- the positions' arguments `2` and `3`: the records' pointer and the window table
      obtain ⟨⟨tk, ha, -⟩, -⟩ := hHV i hi'
      have he := (hLv i hi').1
      have hn' : t.name = osPositionsName (osLvA c i) := hn.trans (hsel i osPositionsName)
      have hv' : t.Valid coreProgram rd [(H.D i).w0, tk, osPtrA c b0 osIxQposA * gen ^ (osLvA c i).posOff, tabs,
          gen ^ (osLvA c i).squeezes] ((lvK σ c i (osLvA c i) (osLvSt c i)).sq.rets.map σ) := by
        rw [← ha]; exact hv
      exact ⟨lp_val he hv' hn' (by norm_num), lp_val he hv' hn' (by norm_num)⟩)
    (b0 + (osSizesL c).sum + N0)
  -- the closing rounds, `fold_final_msg`, the residuals
  obtain ⟨N2, L2, hW2, hD2, hB2, hK2⟩ := os_kids_blockOTI (fs := fs) (cert := cert) (κ := κ) Lk σ
    rest Bd (fun j rd t ↦ armRestT H j rd t ∧ t.PlacedIn coreProgram fs cert (RegionL Lk)) 0
    (fun c' hc' ht ↦ arm_rest_ok H hall hdo hfl hB ⟨rd0, hl0, hm0⟩ hHV hyr hqw hLv hnamed
      hlr hffm hsf hls hc' (by rw [hcalls]; exact List.mem_append_right _ (List.mem_append_right _ hc')) ht)
    (fun Bk hBk j hj ht ↦ by
      rw [Nat.zero_add]
      exact (arm_rest_okTI H hall hdo hfl hB ⟨rd0, hl0, hm0⟩ hHV hyr hqw hLv hnamed hnamedT hnamedB hM hNm0
        hlr hffm hsf hls hBk (fun c' hc' ↦ by
          rw [hcalls]; exact List.mem_append_right _ (List.mem_append_right _ hc')) j hj ht).placedIn.mono le_rfl
        fun _ _ h ↦ ⟨h.1, h.2.2⟩)
    (b0 + (osSizesL c).sum + N0 + N1)
  have hfit' := hfit ps
  have hW12 : Within (L1 ++ L2) (b0 + (osSizesL c).sum + N0) (N1 + N2) := by
    rw [within_append]
    exact ⟨hW1.mono le_rfl (by omega), hW2.mono (by omega) (by omega)⟩
  refine ⟨own' ps, [tgt, osPtrA c b0 (osIxPtA c), osPtrA c b0 (osIxPt1A c), inn, res], N0 + (N1 + N2),
    L0 ++ (L1 ++ L2), fun _ ↦ False, ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ), hfit',
    hOut _, ?_, disj_append hD0 (disj_append hD1 hD2 hW1 hW2 le_rfl) hW0 hW12 le_rfl,
    hbound N0 N1 N2 hB0 hB1 hB2, fun rd hlow hBm hLin' ↦ ?_⟩
  · rw [within_append]
    exact ⟨hW0.mono le_rfl (by omega), hW12.mono (by omega) (by omega)⟩
  have hmk : MemL rd Lk := hmemLk ps rd hBm hLin'
  obtain ⟨σ', hR', hparams', hdo', hA', hO', hCV', hLd', hWx', hPD', -⟩ := hσ rd hlow hmk
  have hag' := hag σ' hCV'
  refine ⟨σ', hR', ⟨hR', hWx', arm_argsOk hm hri hR' H hO'.2.2.2.1, hPD'⟩, hparams', hdo', calls_congr hag', hbodyAt rd σ' hA' hO', hO'.2.1, hO'.2.2.1,
    hloads ps rd σ' hlow hmk hLd', fun hL ↦ ?_⟩
  -- the callees, at the memory's valuation
  have hcs : ∀ c' ∈ ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
      c'.args.map σ' = c'.args.map σ ∧ c'.rets.map σ' = c'.rets.map σ := fun c' hc' ↦ by
    obtain ⟨s, hs, vs, hv, ha, hr⟩ := call_vars_mem hc'
    exact ⟨List.map_inj_left.mpr fun v hv' ↦ callAg_v hag' hs hv (ha v hv'),
      List.map_inj_left.mpr fun v hv' ↦ callAg_v hag' hs hv (hr v hv')⟩
  rw [armTsR_congr (fs := fs) (cert := cert) Lin b0 H σ σ' rd]
  -- the calls opaque, or unifying with the goal unfolds `KidsFromInT` over the body's calls
  generalize hcs0 : ((osBodyA c).filterMap (Stmt.callSF σ)).map (Main.mkCall σ) = cs at hcs ⊢
  refine kidsFromInT_congr _ _ _ _ _ _ hcs ?_
  subst hcs0
  have hL0 := (Main.memL_append.mp hL).1
  have hL1 := (Main.memL_append.mp (Main.memL_append.mp hL).2).1
  have hL2 := (Main.memL_append.mp (Main.memL_append.mp hL).2).2
  have hqbE : (baseA c b0 osIxQposA, cellsSet qWins (H.own.getD osIxQposA [])
      (qbpA c fun l ↦ winPtrsA fs cert c l (ps.getD l 0))) ∈ bufL b0 (osSizesL c) (own' ps) :=
    bufL_set_mem hl h10 _
  rw [hcalls]
  unfold armTsR
  refine kidsFromInT_append _ _ _ _ _ _ _ _ _ _ (by simp)
    (hK0 rd _ (fun _ ↦ False) hlow hL0 hmk fun i hi ↦ Or.inl (hRk ps i hi)) fun D0 _ ↦ ?_
  refine kidsFromInT_append _ _ _ _ _ _ _ _ _ _ (lvTs_length _ _ _ rd 0 ks) (hK1 rd _ D0 hlow hL1
    hmk (fun i hi ↦ ?_) (hRk ps) (fun l _ hl2 p i hi ↦ ?_)) fun D1 _ ↦
      hK2 rd _ D1 hlow hL2 hmk fun i hi ↦ Or.inl (hRk ps i hi)
  · -- the window pointers, where `level_positions` was placed
    have hi' : i < c.levels.length := by rw [hps, hksl] at hi; exact hi
    have hrd := cellsSet_reads (by rw [hlenQ]; omega) (hBm _ hqbE)
    have := memL_qbp_slice (ws := fun l ↦ winPtrsA fs cert c l (ps.getD l 0)) hrd hi' (by
      show (winPtrsA fs cert c i (ps.getD i 0)).length ≤ osPosN c i
      rw [winPtrsA_length fs cert])
    rw [← (hLv i hi').2.2.2.1] at this
    rw [Nat.zero_add, winW_eq, ← List.getD_eq_getElem _ 0 hi]
    exact this
  · -- their region, wherever placed
    have hl3 : l < c.levels.length := by rw [hksl] at hl2; omega
    rw [winW_eq] at hi
    obtain ⟨x, hx, h1, h2⟩ := hi
    rw [List.mem_singleton] at hx
    subst hx
    simp only [winPtrsA_length] at h2
    have hS := posOff_add_lt (k := 0) hl3 (hLv l hl3).2.2.2.1
    have hS' := osPos_take_add_le hl3
    rw [← (hLv l hl3).2.2.2.1] at hS'
    refine Or.inr ⟨_, hqbE, ?_, ?_⟩
    · simp only at h1 ⊢; omega
    · simp only [hQlen, hlenQ] at h2 ⊢
      simp only [osPosN] at hS'
      omega

end
end LeanVM.Guest.B1.Arm

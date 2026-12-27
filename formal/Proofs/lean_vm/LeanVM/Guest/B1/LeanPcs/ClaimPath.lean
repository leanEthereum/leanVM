/-
  LeanVM.Guest.B1.LeanPcs.ClaimPath

  `lean_pcs_claim`'s walk along its honest arm and branch: a flat list, and what it allocates, loads,
  calls and pops.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ObsNode
public import LeanVM.Guest.B1.LeanPcs.SelWalk
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.CoreData
public import LeanVM.Core.Find
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.Data.Consts

/-!
# The path of `lean_pcs_claim`

`lean_pcs_claim`'s body has one `match`, on its first parameter, of seventeen arms of constants, and one
branch, whose zero arm calls `lean_pcs_odd_value` and whose other arm copies the last carry and the
value. At a valuation whose selector is `g^r` and whose branch condition vanishes exactly when `b`
holds, the body walks the flat list `claimPath r b`: the `match` replaced by its arm `r`
(`Memory.selL`), the branch by its condition and its taken arm (`brPath`).

* `brPath`, `selL_brPath`, `walk_selBr`: a body with a selector and branches of one known
  condition walks its flat list;
* `obs_getD`: an observed value's word;
* `claim_walk`: `lean_pcs_claim`'s walk; `claim_flat`, `claim_allocs`, `claim_loads`, `claim_calls`,
  `claim_pops`: the flat list's facts, at every arm and both branches, in terms of the function's
  parameters and observed values (`co k`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Branches of one condition -/

/-- A statement at the decision `b` of its branch: the condition, then the zero arm if `b`. -/
def brS (b : Bool) : Stmt → List Stmt
  | .ite c z n => .ite c [] [] :: (bif b then z else n)
  | s => [s]

/-- A block at the decision `b` of its branches. -/
def brPath (b : Bool) (l : List Stmt) : List Stmt := l.flatMap (brS b)

/-- A branch on `cnd` whose arms hold no branch; any other statement. -/
def iteOkB (cnd : V) : Stmt → Bool
  | .ite c z n => decide (c = cnd) && z.all Digest.notIte && n.all Digest.notIte
  | _ => true

theorem selL_single {σ : Val} {b : Bool} {cnd : V} (hc : σ cnd = 0 ↔ b = true) :
    ∀ {s : Stmt}, iteOkB cnd s = true → Digest.selL σ [s] = brS b s
  | .ite c z n, h => by
    simp only [iteOkB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hz⟩, hn⟩ := h
    rw [Digest.selL_ite, brS]
    by_cases h0 : σ c = 0
    · rw [ite_pos' h0, Digest.selL_of_notIte σ z hz, hc.mp h0]
      rfl
    · have hb : b = false := by
        cases b with
        | false => rfl
        | true => exact absurd (hc.mpr rfl) h0
      rw [ite_neg' h0, Digest.selL_of_notIte σ n hn, hb]
      rfl
  | .atom _, _ | .call .., _ | .callIf .., _ | .dispatch .., _ | .match_ .., _ | .ret _, _ =>
    Digest.selL_of_notIte σ _ rfl

/-- **The statements a block runs, its branches all on one condition**, are its path at the
condition's decision. -/
theorem selL_brPath {σ : Val} {b : Bool} {cnd : V} (hc : σ cnd = 0 ↔ b = true) :
    ∀ l : List Stmt, l.all (iteOkB cnd) = true → Digest.selL σ l = brPath b l
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have e : Digest.selL σ (s :: l) = Digest.selL σ [s] ++ Digest.selL σ l :=
      Digest.selL_append σ [s] l
    rw [e, selL_single hc h.1, selL_brPath hc l h.2]
    rfl

/-- **A body with a selector and branches on one condition walks its flat list**: the selector's
word `g^r`, the condition zero exactly when `b`, where the body returns. -/
theorem walk_selBr {σ : Val} {C : CallRel} {rd : Reader} {x r n : ℕ} {b : Bool} {cnd : V}
    (hx : σ (V.n x) = ofK (addressOfIndex r)) (hrn : r < n) (hn : n < 2 ^ 64 - 1)
    {body pre : List Stmt} {vs : List V} (hb : body = pre ⧺ [.ret vs])
    (harm : Memory.armLeL x n pre = true) (hbr : Digest.brFlatL (Memory.selL x r pre) = true)
    (hite : (Memory.selL x r pre).all (iteOkB cnd) = true) (hc : σ cnd = 0 ↔ b = true)
    (hdo : (brPath b (Memory.selL x r pre)).all (dispIn []) = true) {next : Prop}
    {kret : List E → Prop} (hsat : (walk σ body).Sat C rd σ next kret) :
    walk σ body = .ret ((brPath b (Memory.selL x r pre)).flatMap (flEvs σ)) vs := by
  subst hb
  have hu : ∀ i < n, σ (V.n x) = ofK (addressOfIndex i) → i = r := fun i hi hxi ↦ by
    have he := congrArg logG (hxi.symm.trans hx)
    rwa [logG_spec (by omega), logG_spec (by omega)] at he
  have ho := Memory.outAg_seq (Memory.walk_sel hu pre harm) (Memory.outAg_refl (walk σ [.ret vs]))
  rw [← Memory.walk_append, ← Memory.walk_append] at ho
  have hsel := selL_brPath hc _ hite
  have hw := Digest.walk_selL_ret σ vs (Memory.selL x r pre) hbr
    (by rw [hsel]; exact dispOk_of_noDisp hdo)
  rw [hsel] at hw
  rcases ho with e | e
  · rw [← e, hw]
  · rw [e] at hsat
    exact hsat.elim

/-- An observed value's word. -/
theorem obs_getD {σ : Val} {l : List V} {R : List E} (h : l.map σ = R) {k : ℕ}
    (hk : k < l.length) : σ (l.getD k default) = R.getD k 0 := by
  subst h
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk),
    List.getElem_map]

/-! ## `lean_pcs_claim` -/

/-- `lean_pcs_claim`'s statements before its `ret`. -/
noncomputable def claimPre : List Stmt := (Fn.body fn% «lean_pcs_claim»).dropLast

/-- What `lean_pcs_claim`'s `ret` returns. -/
noncomputable def claimRet : List V := retOf (Fn.body fn% «lean_pcs_claim»)

theorem claim_split : Fn.body fn% «lean_pcs_claim» = claimPre ⧺ [.ret claimRet] :=
  body_split (by decide +kernel)

theorem claim_params : Fn.params fn% «lean_pcs_claim» = [.n 0, .n 1, .n 2, .n 3, .n 4] := rfl

theorem claim_obs_len : (fnObs fn% «lean_pcs_claim»).length = 33 := by decide +kernel

/-- `lean_pcs_claim`'s observed value `k`. -/
noncomputable def co (k : ℕ) : V := (fnObs fn% «lean_pcs_claim»).getD k default

/-- **`lean_pcs_claim`'s flat list** at the arm `r` of its `match`, its branch zero if `b`. -/
noncomputable def claimPath (r : ℕ) (b : Bool) : List Stmt := brPath b (Memory.selL 0 r claimPre)

theorem claim_arm : Memory.armLeL 0 17 claimPre = true := by decide +kernel

/-- At every arm, the body is branch-flat and its one branch is on the observed value `20`. -/
theorem claim_br : ((List.range 17).all fun r ↦ Digest.brFlatL (Memory.selL 0 r claimPre) &&
    (Memory.selL 0 r claimPre).all (iteOkB (co 20))) = true := by
  decide +kernel

/-- The flat list is flat, without a dispatch, a load in a branch or a `frameAddr`. -/
theorem claim_flat : ((List.range 17).all fun r ↦ [true, false].all fun b ↦
    (claimPath r b).all Core.Stmt.flat && (claimPath r b).all Digest.flatND &&
      (claimPath r b).all (dispIn []) && (claimPath r b).all noLoadIte &&
      ((claimPath r b).filterMap Main.Stmt.addrS).isEmpty) = true := by
  decide +kernel

/-- The three `HeapBuf`s: the elements, the message and the carries. -/
theorem claim_allocs : ((List.range 17).all fun r ↦ [true, false].all fun b ↦
    decide ((claimPath r b).filterMap Main.Stmt.allocSz =
      [(co 0, .inl (guest_const% LEAN_PCS_ELEMS_CAP)), (co 1, .inl (guest_const% LEAN_PCS_MSG_CELLS)),
        (co 2, .inl (guest_const% LEAN_PCS_PAIRS_CAP + 1))])) = true := by
  decide +kernel

/-- The loads of the flat list: the tag's cells, the root's lanes at `out`, `n`'s byte, the first
cells and carry, at an even size the last cell and the value copied to the record, the first
element and the record's cells. -/
noncomputable def claimLoadsL (b : Bool) : List (V × ℕ) :=
  [(co 1, 0), (co 1, 1), (.n 4, 0), (.n 4, 1), (.n 4, 2), (.n 4, 3), (.n 4, 4), (co 8, 0),
    (co 1, 2), (co 1, 3), (co 2, 0)] ++
  ((bif b then [] else [(co 22, 0), (co 23, 2), (co 24, 1), (.n 4, 6)]) ++
  [(co 0, 0), (.n 4, 5), (.n 4, 7), (.n 4, 8), (.n 4, 9), (.n 4, 10),
    (.n 4, 11), (.n 4, 12), (.n 4, 13), (.n 4, 14)])

theorem claim_loads : ((List.range 17).all fun r ↦ [true, false].all fun b ↦
    decide ((claimPath r b).filterMap B1.Stmt.loadS = claimLoadsL b)) = true := by
  decide +kernel

/-- The calls of the flat list, each its condition, callee and arguments: the five lanes, the
pairs' loop, `lean_pcs_odd_value` at an odd size, the two hashes and the points' loop. -/
noncomputable def claimCallsL (b : Bool) : List (Option V × FnId × List V) :=
  [(none, fn_idx% «lean_pcs_lane», [.n 1, co 3]), (none, fn_idx% «lean_pcs_lane», [.n 1, co 4]),
    (none, fn_idx% «lean_pcs_lane», [.n 1, co 5]), (none, fn_idx% «lean_pcs_lane», [.n 1, co 6]),
    (none, fn_idx% «lean_pcs_lane», [.n 1, co 7]),
    (some (co 17), fn_idx% lean_pcs_claim_loop0, [co 18, co 11, .n 1, co 0, co 19, co 2])] ++
  ((bif b then [(none, fn_idx% «lean_pcs_odd_value», [.n 1, co 21, co 22, co 23])] else []) ++
  [(none, fn_idx% «lean_pcs_shake», [co 1, co 13, co 14, co 10]),
    (none, fn_idx% «lean_pcs_shake», [co 25, co 15, co 16, co 10]),
    (some (co 26), fn_idx% lean_pcs_claim_loop1,
      [co 27, co 28, .n 2, co 0, .n 3, .n 1, co 29, co 30, co 31, co 32])])

theorem claim_calls : ((List.range 17).all fun r ↦ [true, false].all fun b ↦
    decide (((claimPath r b).filterMap Main.Stmt.callS).map (fun c ↦ (c.1, c.2.1, c.2.2.1)) =
      claimCallsL b)) = true := by
  decide +kernel

/-- The skeleton of the flat list: the root's hint, then a frame a call. -/
noncomputable def claimPopsL (b : Bool) : List (Option (String × Dest)) :=
  [some ("lean_pcs_root", .stack [co 3, co 4, co 5, co 6, co 7]), none, none, none, none, none, none] ++
    ((bif b then [none] else []) ++ [none, none, none])

theorem claim_pops : ((List.range 17).all fun r ↦ [true, false].all fun b ↦
    decide ((claimPath r b).filterMap Digest.popSD = claimPopsL b)) = true := by
  decide +kernel

/-- `lean_pcs_claim`'s computed hints, its four `limbs`, are pinned by the atoms around them. -/
theorem claim_pin : Stmt.blockPinOk isComputed pinsAll [] (Fn.body fn% «lean_pcs_claim») = true := by
  decide +kernel

/-- **`lean_pcs_claim`'s walk at its honest arm and branch**: its selector's word `g^r`, `r < 17`, its
branch condition zero exactly when `b`. -/
theorem claim_walk {σ : Val} {C : CallRel} {rd : Reader} {r : ℕ} (hr : r < 17) {b : Bool}
    (hx : σ (.n 0) = ofK (addressOfIndex r)) (hc : σ (co 20) = 0 ↔ b = true) {kret : List E → Prop}
    (hh : Stmt.HoldsList C rd σ (Fn.body fn% «lean_pcs_claim») False kret) :
    walk σ (Fn.body fn% «lean_pcs_claim») = .ret ((claimPath r b).flatMap (flEvs σ)) claimRet := by
  have hbr := List.all_eq_true.mp claim_br r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true] at hbr
  have hfl := List.all_eq_true.mp (List.all_eq_true.mp claim_flat r (List.mem_range.mpr hr)) b
    (by cases b <;> simp)
  simp only [Bool.and_eq_true] at hfl
  exact walk_selBr hx hr (by decide) claim_split claim_arm hbr.1 hbr.2 hc hfl.1.1.2
    (walk_sat (P := coreProgram) _
      (coreProgram_wf _ (List.mem_of_find?_eq_some (find% «lean_pcs_claim»))) hh)

end
end LeanVM.Guest.B1.LeanPcs

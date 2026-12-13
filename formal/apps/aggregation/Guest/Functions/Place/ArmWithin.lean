/-
  Guest.Functions.Place.ArmWithin

  An opening arm's flat node, its callees' trees within their names' bounds, is `OsWithin`.
-/

module

public import Guest.Functions.Place.OsWithin
public import Guest.Functions.Place.OsPlace
public import Guest.Functions.Whir.FinishSplit
import Guest.Functions.Whir.RateFree
import Guest.CoreIds
import Guest.CompletenessBounds.Weighs

/-!
# From an arm's flat node to its callees within their bounds

`callSF_calleesS`: the frame a flat statement sets up is of one of the statement's callees
(`Stmt.calleesS`), or of the function `0` (a dispatch whose selector names none). `kidsT_within`: the
callees of a flat block, valid, each within its name's bound and on arguments the arm passes it, are
`OneWithin` their statements' callees in order. `osWithin_of_flatNodeT`: an arm's valid flat node
(`FlatNodeT`) whose callees' predicates bound their trees' words, its frames' arguments the arm's
(`osArgsOk`), is `OsWithin`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Whir
open Common.Parameters

@[expose] public section

/-- A valid tree is a call of a function of the program, none of which is the function `0`. -/
theorem valid_name_ne_zero {rd : Reader} {t : Tree} {args rets : List E}
    (hv : t.Valid coreProgram rd args rets) : t.name ≠ 0 := by
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs ks =>
    obtain ⟨fn, hf, -⟩ := hv
    have hid : fn.id = f := by simpa using List.find?_some hf
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
    rw [coreProgram_getElem_id hj] at hid
    show f ≠ 0
    omega

/-- **A flat statement's frame is of one of its callees**, or of the function `0`. -/
theorem callSF_calleesS (σ : Val) (s : Stmt) :
    match Stmt.callSF σ s with
    | none => Stmt.calleesS s = none
    | some x => ∃ names, Stmt.calleesS s = some names ∧
        ((Main.mkCall σ x).f ∈ names ∨ (Main.mkCall σ x).f = 0) := by
  cases s with
  | dispatch x fs args rets =>
    refine ⟨fs, rfl, ?_⟩
    show fs.getD (logG (σ x)) 0 ∈ fs ∨ fs.getD (logG (σ x)) 0 = 0
    rw [List.getD_eq_getElem?_getD]
    cases h : fs[logG (σ x)]? with
    | none => exact Or.inr rfl
    | some f => exact Or.inl (List.mem_of_getElem? h)
  | call f args rets => exact ⟨[f], rfl, Or.inl List.mem_cons_self⟩
  | callIf c f args => exact ⟨[f], rfl, Or.inl List.mem_cons_self⟩
  | atom a => rfl
  | ite c z n => rfl
  | match_ x arms => rfl
  | ret vs => rfl

/-- **A flat block's callees within their bounds**: valid, each entered one's tree within its
name's bound, the frames' arguments the arm `m`'s, they are `OneWithin` their statements' callees,
in order. -/
theorem kidsT_within {fs Bk : FnId → ℕ} {m : ℕ} {rd : Reader} {σ : Val} :
    ∀ (pre : List Stmt) (Ts : List (Tree → Prop)) (ks : List Tree),
      Tree.KidsValid coreProgram rd σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) ks →
      KidsT ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) Ts ks →
      (pre.filterMap (Stmt.callSF σ)).length ≤ Ts.length →
      (∀ T ∈ Ts, ∀ k, T k → k.total fs ≤ Bk k.name) →
      (∀ c ∈ (pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ), osArgsOk m c.f (c.args.map σ)) →
      (pre.filterMap (Stmt.callSF σ)).length ≤ (pre.filterMap Stmt.calleesS).length ∧
        KidsT ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
          ((pre.filterMap Stmt.calleesS).map (OneWithin fs Bk m)) ks
  | [], _, _, _, _, _, _, _ => ⟨le_rfl, trivial⟩
  | s :: pre, Ts, ks, hk, hK, hlen, hT, hA => by
    have hs := callSF_calleesS σ s
    rw [List.filterMap_cons] at hk hK hlen hA ⊢
    rw [List.filterMap_cons (f := Stmt.calleesS)]
    cases hx : Stmt.callSF σ s with
    | none =>
      rw [hx] at hs hk hK hlen hA
      rw [hs]
      exact kidsT_within pre Ts ks hk hK hlen hT hA
    | some x =>
      rw [hx] at hs hk hK hlen hA
      obtain ⟨names, hn, hmem⟩ := hs
      rw [hn]
      simp only [List.map_cons, List.length_cons] at hk hK hlen hA ⊢
      match ks, Ts, hk, hK, hlen with
      | k :: ks, T :: Ts, ⟨hname, hkv, hk'⟩, ⟨hTk, hK'⟩, hlen =>
        obtain ⟨hl, hr⟩ := kidsT_within pre Ts ks hk' hK' (by simpa using hlen)
          (fun T' hT' ↦ hT T' (List.mem_cons_of_mem _ hT')) fun c hc ↦ hA c (List.mem_cons_of_mem _ hc)
        refine ⟨Nat.succ_le_succ hl, fun htk ↦ ⟨?_, hT T List.mem_cons_self k (hTk htk), ?_⟩, hr⟩
        · simp only [htk, ↓reduceIte] at hkv
          rcases hmem with h | h
          · rw [hname]; exact h
          · exact absurd (hname.trans h) (valid_name_ne_zero hkv)
        · intro rd' a r hv'
          simp only [htk, ↓reduceIte] at hkv
          rw [hname, Budget.valid_args_eq hv' hkv]
          exact hA _ List.mem_cons_self

/-- **An arm's valid flat node whose callees' trees are within `Bk` of their names, its frames' arguments the
arm's, is `OsWithin`.** -/
theorem osWithin_of_flatNodeT {fs Bk : FnId → ℕ} {m ri : ℕ} {fn : Fn}
    (hf : coreProgram.find? (openStackedName m) = some fn)
    {Q : Val → Prop} {Ts : Val → Reader → List (Tree → Prop)} {rd : Reader} {t : Tree}
    {args rets : List E}
    (h : FlatNodeT (openStackedName m) fn (osBodyA (osCfgR m ri)) Q Ts rd t)
    (hv : t.Valid coreProgram rd args rets)
    (hlen : ∀ σ, ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).length ≤ (Ts σ rd).length)
    (hT : ∀ σ, ∀ T ∈ Ts σ rd, ∀ k, T k → k.total fs ≤ Bk k.name)
    (hA : ∀ σ, Q σ → ∀ c ∈ ((osBodyA (osCfgR m ri)).filterMap (Stmt.callSF σ)).map (Main.mkCall σ),
      osArgsOk m c.f (c.args.map σ)) : OsWithin fs Bk m t := by
  obtain ⟨σ, bufs, ks, es, vs, rfl, hw, hc, hQ, hK⟩ := h
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hk⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  obtain ⟨rfl, rfl⟩ : es = es' ∧ vs = vs' := by
    have := hw.symm.trans hw'
    injection this with h1 h2
    exact ⟨h1, h2⟩
  have e : osCallees (osCfg m) = (osBodyA (osCfgR m ri)).filterMap Stmt.calleesS := by
    unfold osCallees
    rw [osBody_rate m ri, osBody_eq, List.filterMap_append]
    simp [Stmt.calleesS]
  refine ⟨σ, bufs, ks, rfl, fun fn2 es2 vs2 hf2 hw2 ↦ ?_⟩
  obtain rfl : fn = fn2 := Option.some.inj (hf.symm.trans hf2)
  obtain ⟨rfl, -⟩ : es = es2 ∧ vs = vs2 := by
    have := hw.symm.trans hw2
    injection this with h1 h2
    exact ⟨h1, h2⟩
  rw [hc] at hk hK ⊢
  obtain ⟨hl, hr⟩ := kidsT_within (fs := fs) (Bk := Bk) _ (Ts σ rd) ks hk hK (hlen σ) (hT σ) (hA σ hQ)
  rw [e, List.length_map, List.length_map]
  exact ⟨hl, hr⟩

end
end LeanVM.Guest.Functions

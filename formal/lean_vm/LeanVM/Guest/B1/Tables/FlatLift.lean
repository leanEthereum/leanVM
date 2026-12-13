/-
  LeanVM.Guest.B1.Tables.FlatLift

  A flat function evaluated forward (`Fwd.ev`), placed: from its honest valuation on every memory
  holding its layout, the uniform placed form (`CompleteAtD`).
-/

module

public import LeanVM.Guest.B1.Tables.VtC.Calls
public import LeanVM.Guest.B1.Tables.VtC.Agree
public import LeanVM.Guest.B1.Fwd.FlatIte
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Tables.FlatAt
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# Flat functions, placed

`FlatFn`: a function's kernel facts: found, not a loop, its parameters `.n 0 .. .n (k-1)`, its
body `pre ++ [ret rets]` of flat statements (`Stmt.flat`) with no `frameAddr`, its `ite`s of
straight branches without loads, its evaluation list `evL = (flatIte pre).map fixNe` accepted by
the checker, its range checks' reads (`aux`) used by nothing else (`deadS`), its callees in a set
`kids` placing nothing (`Program.PureIn`) with short dispatch lists. `F.σ rd w args`: the honest
valuation, `Fwd.ev` on the memory `rd` and the oracle `w` from `args`.

`F` is complete on the caller's words `Lin` (`FlatLiftT`) when, at every frame pointer,
its own buffers' words `own fp` (the allocator's sizes `sizes` from `fp + fs F.name`) and an oracle
`w fp` make the honest valuation satisfy every statement (`VSH`, calls by relations loading from
the caller's words and the buffers) on every memory defined below `2^κ` holding `Lin` and the buffers, its loads
inside listed buffers of that layout (`LoadsInBuf`), its allocations the allocator's, its returns
`rets`. The callees' arguments and returns are the same on every such memory, the evaluations
agreeing off the range checks' reads (`FlatFn.agree`, `ev_agree`).
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- A statement's callees are in `kids` and its dispatches are short. -/
def callOk (kids : List FnId) : Stmt → Bool
  | .call f _ _ | .callIf _ f _ => kids.contains f
  | .dispatch _ fs _ _ => fs.all kids.contains && decide (fs.length < 2 ^ 64 - 1)
  | _ => true

/-- **A flat function's kernel facts.** -/
structure FlatFn where
  name : FnId
  fn : Fn
  k : ℕ
  pre : List Stmt
  rets : List V
  evL : List Stmt
  aux : ℕ → Bool
  kids : List FnId
  hf : coreProgram.find? name = some fn
  hloop : coreProgram.loop name = false
  hp : fn.params = (List.range k).map V.n
  hb : fn.body = pre ⧺ [.ret rets]
  hevL : evL = (flatIte pre).map fixNe
  hchk : ∃ c, chk k evL = some c
  hdead : evL.all (deadS aux) = true
  haux : ∀ i ∈ auxIdx evL, aux i = true
  hflat : pre.all Stmt.flat = true
  haddrs : pre.filterMap Main.Stmt.addrS = []
  hiteOk : pre.all iteOk = true
  hcall : pre.all (callOk kids) = true
  hpure : coreProgram.PureIn kids

/-- **The honest valuation** of a flat function. -/
noncomputable def FlatFn.σ (F : FlatFn) (rd : Reader) (w : ℕ → E) (args : List E) : Val :=
  B1.Val.ofArgs (ev rd w args F.evL)

namespace FlatFn

variable (F : FlatFn)

theorem params {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = F.k) :
    (List.range F.k).map (fun k ↦ F.σ rd w args (.n k)) = args := by
  obtain ⟨c, hc⟩ := F.hchk
  apply List.ext_getElem (by simp [hl])
  intro i h1 _
  simp only [List.getElem_map, List.getElem_range]
  have hi : i < F.k := by simpa using h1
  rw [← List.getD_eq_getElem _ 0 (by omega)]
  exact ev_params rd w (by rw [hl]; exact hc) (by rw [hl]; exact hi)

theorem evL_mem {s : Stmt} (hs : s ∈ F.pre) (hni : ∀ c z n, s ≠ .ite c z n) : fixNe s ∈ F.evL := by
  rw [F.hevL]; exact List.mem_map_of_mem (mem_flatIte_of hni hs)

/-- A load the walk makes is a load of the evaluation list. -/
theorem loadsEv_mem {σ : Val} {q : V × ℕ} (h : q ∈ F.pre.flatMap (loadsEv σ)) :
    ∃ d, Stmt.atom (.load d q.1 q.2) ∈ F.evL := by
  obtain ⟨s, hs, hq⟩ := List.mem_flatMap.mp h
  have hld : ∀ t : Stmt, Stmt.loadS t = some q → ∃ d, t = .atom (.load d q.1 q.2) := by
    intro t ht
    cases t with
    | atom a =>
      cases a <;> simp only [Stmt.loadS, reduceCtorEq] at ht
      simp only [Option.some.injEq] at ht
      subst ht; exact ⟨_, rfl⟩
    | _ => simp only [Stmt.loadS, reduceCtorEq] at ht
  rw [F.hevL]
  cases s with
  | ite c z n =>
    simp only [loadsEv] at hq
    obtain ⟨t, ht, htq⟩ := List.mem_filterMap.mp hq
    have htm : t ∈ z ++ n := by split at ht <;> simp [ht]
    obtain ⟨d, rfl⟩ := hld t htq
    exact ⟨d, List.mem_map_of_mem (f := fixNe) (mem_flatIte_ite hs _ htm)⟩
  | _ =>
    simp only [loadsEv, Option.mem_toList] at hq
    obtain ⟨d, e⟩ := hld _ hq
    refine ⟨d, ?_⟩
    have := List.mem_map_of_mem (f := fixNe) (mem_flatIte_of (fun c z n h ↦ by cases h) hs)
    rw [e] at this
    exact this

end FlatFn

/-! ## Addresses -/

theorem limb_mul_gen (b j off : ℕ) :
    (ofK (addressOfIndex b) * gen ^ j).limb 0 * addressOfIndex off = addressOfIndex (b + j +
        off) := by
  have e : ofK (addressOfIndex b) * gen ^ j = ofK (addressOfIndex (b + j)) := by
    rw [gen_pow_eq_ofK, ← ofK_mul, addressOfIndex, addressOfIndex, addressOfIndex, pow_add]
  rw [e, Main.addr_ofK]

/-- A load inside a listed buffer of a layout reads inside the layout. -/
theorem inBuf_region {σ : Val} {bufs : List (E × ℕ)} {L : Layout}
    (hbufs : ∀ q ∈ bufs, ∃ b, q.1 = ofK (addressOfIndex b) ∧ ∀ i < q.2, RegionL L (b + i))
    {p : V} {off : ℕ} (h : InBuf σ bufs p off) :
    ∃ i, (σ p).limb 0 * addressOfIndex off = addressOfIndex i ∧ RegionL L i := by
  obtain ⟨q, hq, j, hp, hj⟩ := h
  obtain ⟨b, hb, hr⟩ := hbufs q hq
  refine ⟨b + j + off, by rw [hp, hb, limb_mul_gen], ?_⟩
  have := hr (j + off) hj
  rwa [← Nat.add_assoc] at this

/-! ## Calls -/

/-- A statement holds with calls by `C`, by the taken branch for an `ite`: mono in `C`. -/
theorem vsh_mono {C C' : CallRel} (hC : CallRel.Le C C') {rd : Reader} {σ : Val} :
    ∀ {s : Stmt}, VSH C rd σ s → VSH C' rd σ s
  | .atom _, h => h
  | .call .., h => hC _ _ _ h
  | .callIf .., h => ⟨h.1, fun hc ↦ hC _ _ _ (h.2 hc)⟩
  | .dispatch .., h => let ⟨j, hj, hx, hc⟩ := h; ⟨j, hj, hx, hC _ _ _ hc⟩
  | .ite .., h => ⟨h.1, fun hc t ht ↦ sholds_mono hC (h.2.1 hc t ht),
      fun hc t ht ↦ sholds_mono hC (h.2.2 hc t ht)⟩
  | .ret _, h => h
  | .match_ .., h => h
where
  sholds_mono {C C' : CallRel} (hC : CallRel.Le C C') {rd : Reader} {σ : Val} :
      ∀ {s : Stmt}, SHolds C rd σ s → SHolds C' rd σ s
    | .atom _, h => h
    | .call .., h => hC _ _ _ h
    | .callIf .., h => ⟨h.1, fun hc ↦ hC _ _ _ (h.2 hc)⟩
    | .dispatch .., h => let ⟨j, hj, hx, hc⟩ := h; ⟨j, hj, hx, hC _ _ _ hc⟩
    | .ite .., h => h
    | .ret _, h => h
    | .match_ .., h => h

/-- The callee an entered frame is, its arguments' and returns' words under `σ`, on the layout
`L`. -/
noncomputable def kidOf (σ : Val) (L : Layout) (c : Call) : Kid :=
  ⟨c.f, c.taken, c.args.map σ, L, Returns (c.rets.map σ)⟩

/-! ## The honest valuation on two memories -/

/-- **On two memories holding the layout, the honest valuations agree off the range checks'
reads**, when the first one's loads land inside the layout. -/
theorem FlatFn.agree (F : FlatFn) {rd1 rd2 : Reader} {w : ℕ → E} {args : List E}
    (hl : args.length = F.k)
    {L : Layout} (h1 : MemL rd1 L) (h2 : MemL rd2 L) {bufs : List (E × ℕ)}
    (hbufs : ∀ q ∈ bufs, ∃ b, q.1 = ofK (addressOfIndex b) ∧ ∀ i < q.2, RegionL L (b + i))
    (hld : LoadsInBuf (F.σ rd1 w args) bufs F.evL) {v : V} (hv : F.aux v.idx = false) :
    F.σ rd1 w args v = F.σ rd2 w args v := by
  have hrd : ∀ d p off, Stmt.atom (.load d p off) ∈ F.evL →
      rd1 ((B1.Val.ofArgs (ev rd1 w args F.evL) p).limb 0 * addressOfIndex off) =
        rd2 ((B1.Val.ofArgs (ev rd1 w args F.evL) p).limb 0 * addressOfIndex off) := by
    intro d p off hm
    obtain ⟨i, hi, hr⟩ := inBuf_region hbufs (hld d p off hm)
    have hi' : (B1.Val.ofArgs (ev rd1 w args F.evL) p).limb 0 * addressOfIndex off = addressOfIndex
        i := hi
    rw [hi']
    exact Main.memL_agree h1 h2 i hr
  obtain ⟨c, hc⟩ := F.hchk
  have hag := ev_agree rd1 rd2 w F.aux F.evL args args (by rw [hl]; exact hc) rfl
    (fun _ _ ↦ rfl) F.hdead F.haux hrd
  unfold FlatFn.σ B1.Val.ofArgs
  exact hag _ hv

/-- **A call statement's values are not range-check reads.** -/
theorem FlatFn.call_vals (F : FlatFn) {s : Stmt} (hs : s ∈ F.pre) (hc : callB s = true) :
    ∀ v ∈ s.vals, F.aux v.idx = false := by
  have hfix : fixNe s = s := by cases s <;> simp_all [callB, fixNe]
  have hm : s ∈ F.evL := by
    have := F.evL_mem hs (fun c z n h ↦ by subst h; simp [callB] at hc)
    rwa [hfix] at this
  have hd := List.all_eq_true.mp F.hdead s hm
  exact dead_vals hd (fun x y t1 t2 k h ↦ by subst h; simp [callB] at hc)
    (fun t p h ↦ by subst h; simp [callB] at hc)

theorem regionL_append {L L' : Layout} {i : ℕ} (h : RegionL (L ++ L') i) :
    RegionL L i ∨ RegionL L' i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl ⟨q, hq, h1, h2⟩
  · exact Or.inr ⟨q, hq, h1, h2⟩

theorem regionL_append_left {L L' : Layout} {i : ℕ} (h : RegionL L i) : RegionL (L ++ L') i :=
  let ⟨q, hq, h1, h2⟩ := h; ⟨q, List.mem_append_left _ hq, h1, h2⟩

theorem regionL_append_right {L L' : Layout} {i : ℕ} (h : RegionL L' i) : RegionL (L ++ L') i :=
  let ⟨q, hq, h1, h2⟩ := h; ⟨q, List.mem_append_right _ hq, h1, h2⟩

/-! ## Statements from a body's relation -/

/-! ## The body on one memory -/

/-- **The honest valuation satisfies the body** on a memory where it satisfies every statement:
its parameters are the arguments, its dispatches name callees, and the body's relation holds. -/
theorem FlatFn.holdsRel (F : FlatFn) {rd : Reader} {w : ℕ → E} {args rets : List E}
    (hl : args.length = F.k) (hvR : ∀ s ∈ F.pre, VSH (coreProgram.Rel rd) rd (F.σ rd w args) s)
    (hrt : F.rets.map (F.σ rd w args) = rets) :
    F.fn.params.map (F.σ rd w args) = args ∧ (∀ s ∈ F.pre, DispOk (F.σ rd w args) s) ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd (F.σ rd w args) F.fn.body False (fun r => r = rets) := by
  refine ⟨by rw [F.hp, List.map_map]; exact F.params hl, fun s hs ↦ ?_, ?_⟩
  · have hok := List.all_eq_true.mp F.hcall s hs
    cases s with
    | dispatch x fs' a r =>
      simp only [callOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨j, hj, hxj, -⟩ := hvR _ hs
      exact ⟨j, hj, by omega, hxj⟩
    | _ => exact True.intro
  · rw [F.hb, holdsList_append]
    exact holdsList_of_vsh F.pre F.hiteOk hvR hrt

/-- **The honest valuation satisfies the body** on a memory where it satisfies every statement, its calls'
relations loading from `R`. -/
theorem FlatFn.holds (F : FlatFn) {rd : Reader} {w : ℕ → E} {args rets : List E} {R : ℕ → Prop}
    (hl : args.length = F.k) (hv : ∀ s ∈ F.pre, VSH (coreProgram.RelIn rd R) rd (F.σ rd w args) s)
    (hrt : F.rets.map (F.σ rd w args) = rets) :
    F.fn.params.map (F.σ rd w args) = args ∧ (∀ s ∈ F.pre, DispOk (F.σ rd w args) s) ∧
      Stmt.HoldsList (coreProgram.Rel rd) rd (F.σ rd w args) F.fn.body False (fun r => r = rets) :=
  F.holdsRel hl (fun s hs ↦ vsh_mono (fun _ _ _ h ↦ Program.RelIn.rel h) (hv s hs)) hrt

/-- The walk's loads, inside listed buffers of `L ++ L'`, read inside `L` or `L'`. -/
theorem FlatFn.loads_in (F : FlatFn) {σ : Val} {bufs : List (E × ℕ)} {L L' : Layout}
    (hbufs : ∀ q ∈ bufs, ∃ b, q.1 = ofK (addressOfIndex b) ∧ ∀ i < q.2, RegionL (L ++ L') (b + i))
    (hld : LoadsInBuf σ bufs F.evL) :
    ∀ q ∈ F.pre.flatMap (loadsEv σ), ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
      (RegionL L i ∨ RegionL L' i) := fun q hq ↦
  let ⟨d, hd⟩ := F.loadsEv_mem hq
  let ⟨i, hi, hr⟩ := inBuf_region hbufs (hld d q.1 q.2 hd)
  ⟨i, hi, regionL_append hr⟩

end
end LeanVM.Guest.B1.Tables

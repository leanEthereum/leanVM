/-
  Guest.Functions.Tables.FlatLiftT

  A flat function evaluated forward, placed by a tree of honest shape (`Budget.NodeHonest`).
-/

module

public import Guest.Functions.Tables.FlatLift
import LeanDa.Statement.LeanDa
public import Guest.CompletenessBounds.Bounded
public import Guest.CompletenessBounds.Kids
public import Guest.Memory.PlacedIn
import Guest.Functions.Tables.FlatAtT
import Guest.Memory.LiftPure
import Guest.Memory.GuestFresh
import Guest.Memory.Retemp

/-!
# Flat functions, placed, by a tree of honest shape

`flat_completeAtTBR`: `F` complete (`FlatLift`) by a tree `NodeHonest F.name (Q rd) (flatCalls F.pre)
(fun _ ↦ sizes) Ts` when the honest valuation satisfies `Q rd` on every memory `rd` holding the layout,
`Ts` covers the body's calls, and the predicate `Ts[i]` holds of every valid tree of call `i`'s
callee at its honest arguments, on every memory defined below `2^κ` holding the layout
(the callee's `Lift.completeAtD_of_relIn`). `flat_completeAtOutTB`: the function's buffers returned.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Functions.ForwardEval
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters
open Common.Parameters (gen)

@[expose] public section

theorem flatCalls_length (pre : List Stmt) (σ : Val) :
    (flatCalls pre σ).length = (pre.filter callB).length := by
  unfold flatCalls
  rw [List.length_map]
  induction pre with
  | nil => rfl
  | cons s ss ih =>
    cases s <;> simp [List.filterMap_cons, List.filter_cons, Stmt.callSF, Main.Stmt.callS, callB, ih]

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The callees' words, call by call: an entered call's bound, another's tail. -/
def callsBound (fs : FnId → ℕ) : List Call → List ℕ → ℕ
  | c :: cs, Bs => (if c.taken then Bs.headD 0 else fs (tailKey c.f)) + callsBound fs cs Bs.tail
  | [], _ => 0

theorem kidsBoundL_map {σS : Val} {L : Layout} :
    ∀ (cs : List Call) (Bs : List ℕ), kidsBoundL fs (cs.map (kidOf σS L)) Bs = callsBound fs cs Bs
  | [], _ => rfl
  | c :: cs, Bs => by
    simp only [List.map_cons, kidsBoundL, callsBound, kidsBoundL_map cs Bs.tail]
    rfl

/-- The tails of a body's conditional calls (the only calls a walk may skip). -/
def ifFrames (fs : FnId → ℕ) (pre : List Stmt) : ℕ :=
  (pre.filterMap fun s ↦ match s with
    | .callIf _ f _ => some (fs (tailKey f))
    | _ => none).sum

theorem sum_eq_headD_tail (Bs : List ℕ) : Bs.sum = Bs.headD 0 + Bs.tail.sum := by
  cases Bs <;> simp

/-- **The callees' words of a flat body are at most the bounds and the skipped tails.** -/
theorem callsBound_le (pre : List Stmt) (σ : Val) :
    ∀ Bs : List ℕ, callsBound fs (flatCalls pre σ) Bs ≤ Bs.sum + ifFrames fs pre := by
  induction pre with
  | nil => intro Bs; simp [flatCalls, callsBound]
  | cons s ss ih =>
    intro Bs
    cases s with
    | call f a r =>
      have := ih Bs.tail
      simp only [flatCalls, List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, List.map_cons,
        callsBound, Main.mkCall, ↓reduceIte, ifFrames] at this ⊢
      rw [sum_eq_headD_tail Bs]; omega
    | callIf c f a =>
      have := ih Bs.tail
      simp only [flatCalls, List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, List.map_cons,
        callsBound, Main.mkCall, ifFrames, List.sum_cons] at this ⊢
      rw [sum_eq_headD_tail Bs]
      split <;> omega
    | dispatch x fs' a r =>
      have := ih Bs.tail
      simp only [flatCalls, List.filterMap_cons, Stmt.callSF, List.map_cons,
        callsBound, Main.mkCall, ↓reduceIte, ifFrames] at this ⊢
      rw [sum_eq_headD_tail Bs]; omega
    | _ =>
      have := ih Bs
      simpa [flatCalls, List.filterMap_cons, Stmt.callSF, Main.Stmt.callS, ifFrames] using this

theorem kidsDTB_of_getElem {κ : ℕ} {σS : Val} {L : Layout} :
    ∀ (cs : List Call) (Ts : List (Tree → Prop)) (Bs : List ℕ),
      (∀ i (c : Call), cs[i]? = some c → c.taken = true →
        CompleteAtDTB fs cert κ c.f L (c.args.map σS) (Returns (c.rets.map σS))
          (Ts.getD i fun _ ↦ True) (Bs.getD i 0)) →
      KidsDTB fs cert κ (cs.map (kidOf σS L)) Ts Bs
  | [], _, _, _ => trivial
  | c :: cs, Ts, Bs, h => by
    refine ⟨fun ht ↦ ?_, kidsDTB_of_getElem cs Ts.tail Bs.tail fun i c' hc ht ↦ ?_⟩
    · have := h 0 c rfl ht
      cases Ts <;> cases Bs <;> exact this
    · have := h (i + 1) c' (by simpa using hc) ht
      cases Ts <;> cases Bs <;> simpa using this

/-- `completeAtDTB_of_relIn` with the callee's words bounded on the memories it runs on only (defined below `2^κ` and
holding `Lin`, its tree built on `lowLin rd1 κ Lin`), loading from a region `R` within `Lin`: its tree placed loading
from `R` (`Tree.PlacedIn`). -/
theorem completeAtDTB_of_relIn_onR {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId}
    (hg : g ∈ S) {κ : ℕ} {Lin : Layout} {args rets : List E} {B : ℕ} {R : ℕ → Prop}
    (hR : ∀ i, R i → RegionL Lin i)
    (hB : ∀ rd, LowDef κ rd → MemL rd Lin → ∀ (t : Tree) (rets' : List E), t.name = g →
      t.Valid coreProgram rd args rets' → t.BufsOk coreProgram → t.total fs ≤ B)
    (h : ∀ rd, LowDef κ rd → MemL rd Lin → coreProgram.RelIn rd R g args rets) :
    CompleteAtDTB fs cert κ g Lin args (Returns rets) (Tree.PlacedIn coreProgram fs cert R) B := by
  intro fp
  classical
  by_cases hex : ∃ rd1, LowDef κ rd1 ∧ MemL rd1 Lin
  swap
  · refine ⟨0, [], rets, [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hl hL => absurd ⟨rd, hl, ?_⟩ hex⟩
    simpa using hL
  obtain ⟨rd1, hl1, hL1⟩ := hex
  obtain ⟨t, hn, hv, hb, hlr⟩ := h _ (Lift.lowLin_low (Lin := Lin) hl1) (Lift.lowLin_memL hL1)
  refine ⟨t.total fs, [], rets, [], hB _ (Lift.lowLin_low (Lin := Lin) hl1) (Lift.lowLin_memL hL1)
    t rets hn hv hb, ⟨rfl, rfl⟩, by simp [Within], disj_nil, fun rd hl hL => ?_⟩
  have hL' : MemL rd Lin := by simpa using hL
  have hr := relAtIn_transfer (fs := fs) (cert := cert) (D := fun _ => False) (fp := fp)
    coreProgram_fresh hn hv hb (placed_of_pure hS t hv hb (hn ▸ hg) _)
    (loadsIn_of_loadsR t _ _ hlr) (fun _ h => h.elim) rd
    (fun i hi => hi.elim (fun hi => ?_) fun hd => (not_data_of_pure hS t hv hb (hn ▸ hg) _ i hd).elim)
    (fun A hA => ?_)
  · obtain ⟨t', hn', hv', hb', hp', ht', hl', -⟩ := hr
    exact ⟨t', ⟨hn', hv', hb', hp', ht', loadsIn_mono t' _ hR hl', fun i hi => by
      obtain ⟨q, hq, _⟩ := hi; simp at hq⟩, _, rd, args, rets, hv', hb', hp', hl'⟩
  · rw [Lift.lowLin, Functions.Main.restrict_of ⟨i, rfl, Or.inl (hR i hi)⟩, Functions.Main.memL_agree hL' hL1 i (hR i hi)]
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hA
    obtain ⟨i, rfl, hi | hi⟩ := Functions.Main.restrict_supp' rd1 _ _ _ hv
    · rw [Functions.Main.memL_agree hL' hL1 i hi, ← Functions.Main.restrict_of (rd := rd1)
        (S := fun i => RegionL Lin i ∨ i < 2 ^ κ) ⟨i, rfl, Or.inl hi⟩]
      exact Option.isSome_iff_exists.mpr ⟨v, hv⟩
    · exact hl i hi

/-- `completeAtDTB_of_relIn` with the callee's words bounded on the memories it runs on only:
defined below `2^κ` and holding `Lin` (its tree is built on `lowLin rd1 κ Lin`). -/
theorem completeAtDTB_of_relIn_on {S : List FnId} (hS : coreProgram.PureIn S) {g : FnId}
    (hg : g ∈ S) {κ : ℕ} {Lin : Layout} {args rets : List E} {B : ℕ}
    (hB : ∀ rd, LowDef κ rd → MemL rd Lin → ∀ (t : Tree) (rets' : List E), t.name = g →
      t.Valid coreProgram rd args rets' → t.BufsOk coreProgram → t.total fs ≤ B)
    (h : ∀ rd, LowDef κ rd → MemL rd Lin → coreProgram.RelIn rd (RegionL Lin) g args rets) :
    CompleteAtDTB fs cert κ g Lin args (Returns rets) (fun _ => True) B :=
  (completeAtDTB_of_relIn_onR (cert := cert) hS hg (fun _ h => h) hB h).mono le_rfl fun _ _ => trivial

/-- Callees complete by trees of stronger predicates are complete by trees of the weaker ones. -/
theorem kidsDTB_map_drop {κ : ℕ} {g : (Tree → Prop) → Tree → Prop} :
    ∀ {ks : List Kid} {Ts : List (Tree → Prop)} {Bs : List ℕ}, KidsDTB fs cert κ ks (Ts.map g) Bs →
      (∀ T t, g T t → T t) → KidsDTB fs cert κ ks Ts Bs
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, ⟨h1, h2⟩, hg => ⟨h1, kidsDTB_map_drop (Ts := []) h2 hg⟩
  | _ :: _, T :: _, _, ⟨h1, h2⟩, hg =>
    ⟨fun ht ↦ (h1 ht).mono le_rfl fun t h ↦ hg T t h, kidsDTB_map_drop h2 hg⟩

/-- Callees' trees satisfying stronger predicates satisfy the weaker ones. -/
theorem kidsT_map_imp {g h : (Tree → Prop) → Tree → Prop} (hg : ∀ T t, g T t → h T t) :
    ∀ {cs : List Call} {Ts : List (Tree → Prop)} {ks : List Tree}, KidsT cs (Ts.map g) ks → KidsT cs (Ts.map h) ks
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial
  | _ :: _, T :: _, _ :: _, ⟨h1, h2⟩ => ⟨fun ht ↦ hg T _ (h1 ht), kidsT_map_imp hg h2⟩

/-- Callees' trees satisfying stronger predicates satisfy the original ones. -/
theorem kidsT_map_drop {g : (Tree → Prop) → Tree → Prop} (hg : ∀ T t, g T t → T t) {cs : List Call}
    {Ts : List (Tree → Prop)} {ks : List Tree} (h : KidsT cs (Ts.map g) ks) : KidsT cs Ts ks := by
  simpa using kidsT_map_imp (h := fun T => T) hg h

/-- **The entered callees of fixed calls are complete, placed, by trees satisfying `Ts` within
the bounds `Bs`**, when every valid tree of call `i`'s callee at its honest arguments, on every
memory holding the layout, satisfies `Ts[i]` and is within `Bs[i]`; each callee's tree is placed loading from
the region `Rk fp g` of its function `g` (`Tree.PlacedIn`), where its relation loads from. -/
theorem FlatFn.kidsDTBK (F : FlatFn) {κ : ℕ} {args : List E} {L : ℕ → Layout}
    {Rk : ℕ → FnId → ℕ → Prop}
    {w : ℕ → ℕ → E} {σS : ℕ → Val} (hRk : ∀ fp g i, Rk fp g i → RegionL (L fp) i)
    (hS : ∀ fp rd, LowDef κ rd → MemL rd (L fp) →
      flatCalls F.pre (F.σ rd (w fp) args) = flatCalls F.pre (σS fp) ∧
      (∀ c ∈ flatCalls F.pre (σS fp), ∀ v ∈ c.args ++ c.rets, F.σ rd (w fp) args v = σS fp v) ∧
      ∀ c ∈ flatCalls F.pre (σS fp), c.taken = true → c.f ∈ F.kids ∧
        ∀ rd', LowDef κ rd' → MemL rd' (L fp) →
          coreProgram.RelIn rd' (Rk fp c.f) c.f (c.args.map (σS fp)) (c.rets.map (σS fp)))
    (Ts : List (Tree → Prop)) (Bs : List ℕ)
    (hT : ∀ fp rd, LowDef κ rd → MemL rd (L fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        (Ts.getD i fun _ ↦ True) t)
    (hB : ∀ fp rd, LowDef κ rd → MemL rd (L fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ rd', LowDef κ rd' → MemL rd' (L fp) → ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd' (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        t.total fs ≤ Bs.getD i 0) :
    ∀ fp, KidsDTB fs cert κ ((flatCalls F.pre (σS fp)).map (kidOf (σS fp) (L fp)))
      (Ts.map fun T t ↦ T t ∧ t.PlacedIn coreProgram fs cert (Rk fp t.name)) Bs := by
  intro fp
  refine kidsDTB_of_getElem _ _ Bs fun i c hc ht ↦ ?_
  by_cases hex : ∃ rd, LowDef κ rd ∧ MemL rd (L fp)
  swap
  · intro fp'
    exact ⟨0, [], c.rets.map (σS fp), [], Nat.zero_le _, ⟨rfl, rfl⟩, by simp [Within], disj_nil,
      fun rd hlow hL ↦ absurd ⟨rd, hlow, by simpa using hL⟩ hex⟩
  obtain ⟨rd0, hl0, hL0⟩ := hex
  have hcm : c ∈ flatCalls F.pre (σS fp) := List.mem_of_getElem? hc
  obtain ⟨hmem, hrel⟩ := (hS fp rd0 hl0 hL0).2.2 c hcm ht
  -- on each memory, the call is the `i`-th, at the same arguments
  have hc' : ∀ rd, LowDef κ rd → MemL rd (L fp) → (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c :=
    fun rd hlow hL ↦ by rw [(hS fp rd hlow hL).1]; exact hc
  have ha : ∀ rd, LowDef κ rd → MemL rd (L fp) →
      c.args.map (σS fp) = c.args.map (F.σ rd (w fp) args) := fun rd hlow hL ↦
    List.map_congr_left fun v hv ↦ ((hS fp rd hlow hL).2.1 c hcm v (List.mem_append_left _ hv)).symm
  have hBi : ∀ rd', LowDef κ rd' → MemL rd' (L fp) → ∀ (t : Tree) (r : List E), t.name = c.f →
      t.Valid coreProgram rd' (c.args.map (σS fp)) r → t.BufsOk coreProgram →
      t.total fs ≤ Bs.getD i 0 := by
    intro rd' hl' hL' t r hn hv hbo
    rw [ha rd0 hl0 hL0] at hv
    exact hB fp rd0 hl0 hL0 i c (hc' rd0 hl0 hL0) ht rd' hl' hL' t r hn hv hbo
  refine ((completeAtDTB_of_relIn_onR F.hpure hmem (hRk fp c.f) hBi hrel).and_valid_on
    (Q := fun t ↦ t.name = c.f ∧ (Ts.getD i fun _ ↦ True) t) fun rd hlow hL t r hn hv hbo ↦
      ⟨hn, ?_⟩).mono le_rfl fun t ⟨hP, hn, hT'⟩ ↦ ?_
  · rw [ha rd hlow hL] at hv
    exact hT fp rd hlow hL i c (hc' rd hlow hL) ht t r hn hv hbo
  · rw [List.getD_eq_getElem?_getD] at hT' ⊢
    rw [List.getElem?_map]
    cases e : Ts[i]? with
    | none => trivial
    | some T0 =>
      rw [e, Option.getD_some] at hT'
      rw [Option.map_some, Option.getD_some]
      exact ⟨hT', by rw [hn]; exact hP⟩

/-- **The entered callees of fixed calls are complete, placed, by trees satisfying `Ts` within
the bounds `Bs`**, when every valid tree of call `i`'s callee at its honest arguments, on every
memory holding the layout, satisfies `Ts[i]` and is within `Bs[i]`. -/
theorem FlatFn.kidsDTB (F : FlatFn) {κ : ℕ} {args : List E} {L : ℕ → Layout} {w : ℕ → ℕ → E}
    {σS : ℕ → Val}
    (hS : ∀ fp rd, LowDef κ rd → MemL rd (L fp) →
      flatCalls F.pre (F.σ rd (w fp) args) = flatCalls F.pre (σS fp) ∧
      (∀ c ∈ flatCalls F.pre (σS fp), ∀ v ∈ c.args ++ c.rets, F.σ rd (w fp) args v = σS fp v) ∧
      ∀ c ∈ flatCalls F.pre (σS fp), c.taken = true → c.f ∈ F.kids ∧
        ∀ rd', LowDef κ rd' → MemL rd' (L fp) →
          coreProgram.RelIn rd' (RegionL (L fp)) c.f (c.args.map (σS fp)) (c.rets.map (σS fp)))
    (Ts : List (Tree → Prop)) (Bs : List ℕ)
    (hT : ∀ fp rd, LowDef κ rd → MemL rd (L fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        (Ts.getD i fun _ ↦ True) t)
    (hB : ∀ fp rd, LowDef κ rd → MemL rd (L fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ rd', LowDef κ rd' → MemL rd' (L fp) → ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd' (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        t.total fs ≤ Bs.getD i 0) :
    ∀ fp, KidsDTB fs cert κ ((flatCalls F.pre (σS fp)).map (kidOf (σS fp) (L fp))) Ts Bs := fun fp ↦
  kidsDTB_map_drop (F.kidsDTBK (cert := cert) (Rk := fun fp _ => RegionL (L fp)) (fun _ _ _ h => h) hS Ts Bs hT hB fp)
    fun _ _ h ↦ h.1

/-- **A flat function is complete, placed, by a tree of honest shape, within its frame, its
buffers and its callees' bounds**, its valuation satisfying `Q fp rd` on each memory `rd` at the frame pointer `fp`,
each callee's relation loading from the region `Rk fp g` of its function `g`, and its tree placed loading from there
(`Tree.PlacedIn`). -/
theorem flat_completeAtTBRK (F : FlatFn) {κ : ℕ} (Lin : Layout) (args rets : List E)
    (hl : args.length = F.k)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (w : ℕ → ℕ → E) (bufs : ℕ → List (E × ℕ))
    (hbufs : ∀ fp, ∀ q ∈ bufs fp, ∃ b, q.1 = ofK (addressOfIndex b) ∧
      ∀ i < q.2, RegionL (flatL F.name Lin sizes own fs fp) (b + i))
    (Rk : ℕ → FnId → ℕ → Prop) (hRk : ∀ fp g i, Rk fp g i → RegionL (flatL F.name Lin sizes own fs fp) i)
    (hrun : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) →
      (∀ s ∈ F.pre, VSH (fun g => coreProgram.RelIn rd (Rk fp g) g) rd (F.σ rd (w fp) args) s) ∧
      LoadsInBuf (F.σ rd (w fp) args) (bufs fp) F.evL ∧
      (F.pre.filterMap Main.Stmt.allocSz).map
        (fun x => x.2.elim id fun s => logG (F.σ rd (w fp) args s)) = sizes ∧
      ((F.pre.filterMap Main.Stmt.allocSz).map Prod.fst).map (F.σ rd (w fp) args) =
        (bases (fp + fs F.name) sizes).map (fun b => ofK (addressOfIndex b)) ∧
      F.rets.map (F.σ rd (w fp) args) = rets)
    (Q : ℕ → Reader → Val → Prop) (Ts : List (Tree → Prop))
    (hQ : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) →
      Q fp rd (F.σ rd (w fp) args))
    (hTl : (F.pre.filter callB).length ≤ Ts.length)
    (hT : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        (Ts.getD i fun _ ↦ True) t)
    (Bs : List ℕ) (KB : ℕ)
    (hB : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ rd', LowDef κ rd' → MemL rd' (flatL F.name Lin sizes own fs fp) → ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd' (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        t.total fs ≤ Bs.getD i 0)
    (hKB : ∀ σ, callsBound fs (flatCalls F.pre σ) Bs ≤ KB) :
    CompleteAtDTBR fs cert κ F.name Lin args (Returns rets)
      (fun rd t ↦ ∃ fp, Budget.NodeHonest coreProgram F.name (Q fp rd) (flatCalls F.pre) (fun _ ↦ sizes)
        (Ts.map fun T k ↦ T k ∧ k.PlacedIn coreProgram fs cert (Rk fp k.name)) t)
      (fs F.name + sizes.sum + KB) := by
  obtain ⟨σS, hS⟩ := F.fixCallsK hl (flatL F.name Lin sizes own fs) Rk w bufs hbufs
    fun fp rd hlow hL ↦ ⟨(hrun fp rd hlow hL).1, (hrun fp rd hlow hL).2.1⟩
  refine completeAt_flatDTBRK F.hf F.hloop κ Lin args rets F.hb F.hflat F.haddrs sizes own hown
    (fun fp ↦ (flatCalls F.pre (σS fp)).map (kidOf (σS fp) (flatL F.name Lin sizes own fs fp)))
    Q (fun fp ↦ Ts.map fun T k ↦ T k ∧ k.PlacedIn coreProgram fs cert (Rk fp k.name)) Bs KB
    (F.kidsDTBK hRk hS Ts Bs hT hB) (fun fp ↦ by rw [kidsBoundL_map]; exact hKB (σS fp))
    (fun fp ↦ by rw [List.length_map, List.length_map, flatCalls_length]; exact hTl)
    (fun _ _ hk _ _ ↦ kidOf_region hk)
    (fun _ _ hBuf hLin _ hk ↦ kidOf_memL hk hLin hBuf) fun fp outs ho rd hlow hBuf hLin ↦ ?_
  have hL : MemL rd (flatL F.name Lin sizes own fs fp) := Main.memL_append.mpr ⟨hLin, hBuf⟩
  obtain ⟨hv, hld, hsz, hbs, hrt⟩ := hrun fp rd hlow hL
  obtain ⟨hcs, hag, -⟩ := hS fp rd hlow hL
  obtain ⟨hp, hdo, hh⟩ := F.holdsRel hl (fun s hs ↦ vsh_mono (fun _ _ _ h ↦ Program.RelIn.rel h) (hv s hs)) hrt
  refine ⟨_, hp, hdo, hh, hsz, hbs, ?_, F.loads_in (hbufs fp) hld, hQ fp rd hlow hL⟩
  rw [hcs]
  exact callsMatch_kids _ outs hag ho

/-- **A flat function is complete, placed, by a tree of honest shape, within its frame, its
buffers and its callees' bounds**, its valuation satisfying `Q rd` on each memory `rd`. -/
theorem flat_completeAtTBR (F : FlatFn) {κ : ℕ} (Lin : Layout) (args rets : List E)
    (hl : args.length = F.k)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (w : ℕ → ℕ → E) (bufs : ℕ → List (E × ℕ))
    (hbufs : ∀ fp, ∀ q ∈ bufs fp, ∃ b, q.1 = ofK (addressOfIndex b) ∧
      ∀ i < q.2, RegionL (flatL F.name Lin sizes own fs fp) (b + i))
    (hrun : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) →
      (∀ s ∈ F.pre, VSH (coreProgram.RelIn rd (RegionL (flatL F.name Lin sizes own fs fp))) rd
        (F.σ rd (w fp) args) s) ∧
      LoadsInBuf (F.σ rd (w fp) args) (bufs fp) F.evL ∧
      (F.pre.filterMap Main.Stmt.allocSz).map
        (fun x => x.2.elim id fun s => logG (F.σ rd (w fp) args s)) = sizes ∧
      ((F.pre.filterMap Main.Stmt.allocSz).map Prod.fst).map (F.σ rd (w fp) args) =
        (bases (fp + fs F.name) sizes).map (fun b => ofK (addressOfIndex b)) ∧
      F.rets.map (F.σ rd (w fp) args) = rets)
    (Q : Reader → Val → Prop) (Ts : List (Tree → Prop))
    (hQ : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) →
      Q rd (F.σ rd (w fp) args))
    (hTl : (F.pre.filter callB).length ≤ Ts.length)
    (hT : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        (Ts.getD i fun _ ↦ True) t)
    (Bs : List ℕ) (KB : ℕ)
    (hB : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ rd', LowDef κ rd' → MemL rd' (flatL F.name Lin sizes own fs fp) → ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd' (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        t.total fs ≤ Bs.getD i 0)
    (hKB : ∀ σ, callsBound fs (flatCalls F.pre σ) Bs ≤ KB) :
    CompleteAtDTBR fs cert κ F.name Lin args (Returns rets)
      (fun rd ↦ Budget.NodeHonest coreProgram F.name (Q rd) (flatCalls F.pre) (fun _ ↦ sizes) Ts)
      (fs F.name + sizes.sum + KB) :=
  (flat_completeAtTBRK F Lin args rets hl sizes own hown w bufs hbufs
    (fun fp _ => RegionL (flatL F.name Lin sizes own fs fp)) (fun _ _ _ h => h) hrun (fun _ ↦ Q) Ts hQ hTl hT Bs
    KB hB hKB).mono le_rfl fun _ _ ⟨_, σ, ks, e, hq, hc, hlen, hk⟩ ↦
      ⟨σ, ks, e, hq, hc, by simpa using hlen, kidsT_map_drop (fun _ _ h ↦ h.1) hk⟩

/-- **`flat_completeAtTBR` returning its buffers**, `Q` a property of the valuation only: the
returns `rets fp` at the frame pointer `fp`, the function's buffers its returned layout, of which
`Res` holds. -/
theorem flat_completeAtOutTB (F : FlatFn) {κ : ℕ} (Lin : Layout) (args : List E) (rets : ℕ → List E)
    (Res : List E → Layout → Prop) (hl : args.length = F.k)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (hout : ∀ fp, Res (rets fp) (bufL (fp + fs F.name) sizes (own fp)))
    (w : ℕ → ℕ → E) (bufs : ℕ → List (E × ℕ))
    (hbufs : ∀ fp, ∀ q ∈ bufs fp, ∃ b, q.1 = ofK (addressOfIndex b) ∧
      ∀ i < q.2, RegionL (flatL F.name Lin sizes own fs fp) (b + i))
    (hrun : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) →
      (∀ s ∈ F.pre, VSH (coreProgram.RelIn rd (RegionL (flatL F.name Lin sizes own fs fp))) rd
        (F.σ rd (w fp) args) s) ∧
      LoadsInBuf (F.σ rd (w fp) args) (bufs fp) F.evL ∧
      (F.pre.filterMap Main.Stmt.allocSz).map
        (fun x => x.2.elim id fun s => logG (F.σ rd (w fp) args s)) = sizes ∧
      ((F.pre.filterMap Main.Stmt.allocSz).map Prod.fst).map (F.σ rd (w fp) args) =
        (bases (fp + fs F.name) sizes).map (fun b => ofK (addressOfIndex b)) ∧
      F.rets.map (F.σ rd (w fp) args) = rets fp)
    (Q : Val → Prop) (Ts : List (Tree → Prop))
    (hQ : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) →
      Q (F.σ rd (w fp) args))
    (hTl : (F.pre.filter callB).length ≤ Ts.length)
    (hT : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        (Ts.getD i fun _ ↦ True) t)
    (Bs : List ℕ) (KB : ℕ)
    (hB : ∀ fp rd, LowDef κ rd → MemL rd (flatL F.name Lin sizes own fs fp) → ∀ i (c : Call),
      (flatCalls F.pre (F.σ rd (w fp) args))[i]? = some c → c.taken = true →
      ∀ rd', LowDef κ rd' → MemL rd' (flatL F.name Lin sizes own fs fp) → ∀ (t : Tree) (r : List E), t.name = c.f →
        t.Valid coreProgram rd' (c.args.map (F.σ rd (w fp) args)) r → t.BufsOk coreProgram →
        t.total fs ≤ Bs.getD i 0)
    (hKB : ∀ σ, callsBound fs (flatCalls F.pre σ) Bs ≤ KB) :
    CompleteAtDTB fs cert κ F.name Lin args Res
      (Budget.NodeHonest coreProgram F.name Q (flatCalls F.pre) (fun _ ↦ sizes) Ts)
      (fs F.name + sizes.sum + KB) := by
  obtain ⟨σS, hS⟩ := F.fixCalls hl (flatL F.name Lin sizes own fs) w bufs hbufs
    fun fp rd hlow hL ↦ ⟨(hrun fp rd hlow hL).1, (hrun fp rd hlow hL).2.1⟩
  refine completeAt_flatOutDTB F.hf F.hloop κ Lin args rets Res F.hb F.hflat F.haddrs sizes own hown hout
    (fun fp ↦ (flatCalls F.pre (σS fp)).map (kidOf (σS fp) (flatL F.name Lin sizes own fs fp)))
    Q Ts Bs KB (F.kidsDTB hS Ts Bs hT hB) (fun fp ↦ by rw [kidsBoundL_map]; exact hKB (σS fp))
    (fun fp ↦ by rw [List.length_map, flatCalls_length]; exact hTl) (fun _ _ hk _ _ ↦ kidOf_region hk)
    (fun _ _ hBuf hLin _ hk ↦ kidOf_memL hk hLin hBuf) fun fp outs ho rd hlow hBuf hLin ↦ ?_
  have hL : MemL rd (flatL F.name Lin sizes own fs fp) := Main.memL_append.mpr ⟨hLin, hBuf⟩
  obtain ⟨hv, hld, hsz, hbs, hrt⟩ := hrun fp rd hlow hL
  obtain ⟨hcs, hag, -⟩ := hS fp rd hlow hL
  obtain ⟨hp, hdo, hh⟩ := F.holds hl hv hrt
  refine ⟨_, hp, hdo, hh, hsz, hbs, ?_, F.loads_in (hbufs fp) hld, hQ fp rd hlow hL⟩
  rw [hcs]
  exact callsMatch_kids _ outs hag ho

end
end LeanVM.Guest.Functions.Tables

/-
  LeanVM.Guest.B1.Tables.FlatLiftT

  A flat function evaluated forward, placed by a tree of honest shape (`Budget.NodeHonest`).
-/

module

public import LeanVM.Guest.B1.Tables.FlatLift
import Statement.LeanDa
public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.Budget.Kids
public import LeanVM.Guest.Memory.PlacedIn
import LeanVM.Guest.B1.Tables.FlatAtT
import LeanVM.Guest.Memory.LiftPure
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Guest.Memory.Retemp

/-!
# A flat function's callees, placed

`FlatFn.kidsDTBK`: the entered callees of `F`'s fixed calls complete, placed, by trees of the given shapes within
the given bounds; `completeAtDTB_of_relIn_onR`: one callee, its tree loading from a region within its words.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Fwd
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Protocol.Verifier (gen)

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
  · rw [Lift.lowLin, B1.Main.restrict_of ⟨i, rfl, Or.inl (hR i hi)⟩, B1.Main.memL_agree hL' hL1 i (hR i hi)]
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hA
    obtain ⟨i, rfl, hi | hi⟩ := B1.Main.restrict_supp' rd1 _ _ _ hv
    · rw [B1.Main.memL_agree hL' hL1 i hi, ← B1.Main.restrict_of (rd := rd1)
        (S := fun i => RegionL Lin i ∨ i < 2 ^ κ) ⟨i, rfl, Or.inl hi⟩]
      exact Option.isSome_iff_exists.mpr ⟨v, hv⟩
    · exact hl i hi

/-- Callees' trees satisfying stronger predicates satisfy the weaker ones. -/
theorem kidsT_map_imp {g h : (Tree → Prop) → Tree → Prop} (hg : ∀ T t, g T t → h T t) :
    ∀ {cs : List Call} {Ts : List (Tree → Prop)} {ks : List Tree}, KidsT cs (Ts.map g) ks → KidsT cs (Ts.map h) ks
  | [], _, _, _ => trivial
  | _ :: _, [], _, _ => trivial
  | _ :: _, _ :: _, [], _ => trivial
  | _ :: _, T :: _, _ :: _, ⟨h1, h2⟩ => ⟨fun ht ↦ hg T _ (h1 ht), kidsT_map_imp hg h2⟩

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

end
end LeanVM.Guest.B1.Tables

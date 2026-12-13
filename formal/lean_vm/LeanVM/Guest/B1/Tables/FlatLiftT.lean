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

`completeAtDTB_of_relIn_onR`: one callee, its tree loading from a region within its words.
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

end
end LeanVM.Guest.B1.Tables

/-
  LeanVM.Guest.B1.Place.HelperAtP

  Placed completeness by a tree of exactly given words popping given entries, and such callees placed in sequence.
-/

module

import LeanVM.Guest.B1.Main.CompleteP
public import LeanVM.Guest.B1.Place.HelperAt
public import LeanVM.Guest.B1.Main.RelAtInP

/-!
# Exact callees in sequence

`kidsN fs ns ks`: the total of callees each complete at `ns k` words (an entered callee's `ns k`, a skipped one's
tail frame, `fs (tailKey f)`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- The callees' total: an entered callee's `ns k` words, a skipped one's tail frame. -/
def kidsN (fs : FnId → ℕ) (ns : Kid → ℕ) (ks : List Kid) : ℕ :=
  (ks.map fun k ↦ if k.taken then ns k else fs (tailKey k.f)).sum

end
end LeanVM.Guest.B1

/-!
# Exact trees with their pops

* `CompleteAtEP … n ps`: `CompleteAtE … n` by a tree popping `ps rd` on the memory `rd`;
* `CompleteAtOP … Bd ps`: `CompleteAtO … Bd` by a tree popping `ps rd` (`toO`, from `CompleteAtEP` within the bound);
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **`CompleteAtE … n` by a tree popping `ps rd` on the memory `rd`.** -/
def CompleteAtEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : Layout)
    (args : List E) (Out : List E → Layout → Prop) (n : ℕ) (ps : Reader → List Pop) : Prop :=
  ∀ fp, ∃ (Lown : Layout) (rets : List E) (Lout : Layout), Out rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ ∀ rd, LowDef k rd →
      MemL rd (Lout ++ Lown ++ Lin) →
      RelAtInP coreProgram fs cert rd (RegionL Lin) (RegionL Lout) fp n f args rets (ps rd)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
  {Out : List E → Layout → Prop} {n : ℕ} {ps : Reader → List Pop}

/-- `CompleteAtEP` from a tree whose size is shown equal to `B`. -/
theorem CompleteAtEP.of_eq {B : ℕ}
    (h : ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), Out rets Lout ∧
      Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ n = B ∧ ∀ rd, LowDef k rd →
        MemL rd (Lout ++ Lown ++ Lin) →
        RelAtInP coreProgram fs cert rd (RegionL Lin) (RegionL Lout) fp n f args rets (ps rd)) :
    CompleteAtEP fs cert k f Lin args Out B ps := fun fp =>
  let ⟨_, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  hn ▸ ⟨Lown, rets, Lout, ho, hw, hd, hr⟩

/-- **`CompleteAtO … Bd` by a tree popping `ps rd` on the memory `rd`.** -/
def CompleteAtOP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : Layout)
    (args : List E) (Out : List E → Layout → Prop) (Bd : Option ℕ) (ps : Reader → List Pop) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), Out rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ (∀ B ∈ Bd, n ≤ B) ∧ ∀ rd, LowDef k rd →
      MemL rd (Lout ++ Lown ++ Lin) →
      RelAtInP coreProgram fs cert rd (RegionL Lin) (RegionL Lout) fp n f args rets (ps rd)

theorem CompleteAtOP.toO {Bd : Option ℕ} (h : CompleteAtOP fs cert k f Lin args Out Bd ps) :
    CompleteAtO fs cert k f Lin args Out Bd := fun fp =>
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, ho, hw, hd, hn, fun rd hl hm => (hr rd hl hm).relAtIn⟩

theorem CompleteAtEP.toOP {Bd : Option ℕ} (h : CompleteAtEP fs cert k f Lin args Out n ps)
    (hn : ∀ B ∈ Bd, n ≤ B) : CompleteAtOP fs cert k f Lin args Out Bd ps := fun fp =>
  let ⟨Lown, rets, Lout, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩

/-- The entered callees are `CompleteAtEP` at `ns k` words and their entries, a skipped one's are `[]`. -/
def KidsEP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (ns : Kid → ℕ) :
    List Kid → List (Reader → List Pop) → Prop
  | k :: ks, p :: pss => (k.taken = true → CompleteAtEP fs cert κ k.f k.Lin k.args k.Out (ns k) p) ∧
      (k.taken = false → ∀ rd, p rd = []) ∧ KidsEP fs cert κ ns ks pss
  | [], [] => True
  | _, _ => False

end
end LeanVM.Guest.B1

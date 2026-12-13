/-
  Guest.Functions.Place.LpAtE

  `level_positions`' placed statement by a tree popping nothing whose every node is exact on the memory.
-/

module

public import Guest.Functions.Place.Lp
public import Guest.Functions.Main.RelAtInE
public import Guest.Functions.Place.HelperAt

/-!
# `level_positions`' exact statement

`CompleteAtPOE`: `CompleteAtPO` by a tree popping nothing whose every node is exact on the memory; `LpAtOE`: the
helper's placed statement so, at an optional words bound.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol LeanVM.Protocol.Compile
open Common.Transcript
open Common

@[expose] public section

/-- **`CompleteAtPO` by a tree popping nothing whose every node is exact on the memory.** -/
def CompleteAtPOE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId)
    (Lin : ℕ → Layout) (args : List E) (rets : ℕ → List E) (Lout : ℕ → Layout) (Bd : Option ℕ) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout), Within (Lout fp ++ Lown) fp n ∧ DisjL (Lout fp ++ Lown) ∧
    (∀ B ∈ Bd, n ≤ B) ∧ ∀ rd, LowDef k rd → MemL rd (Lout fp ++ Lown ++ Lin fp) →
      RelAtInPE coreProgram fs cert rd (ExactAt coreProgram rd) (RegionL (Lin fp)) (RegionL (Lout fp)) fp n f args
        (rets fp) []

theorem CompleteAtPOE.toPO {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : ℕ → Layout}
    {args : List E} {rets : ℕ → List E} {Lout : ℕ → Layout} {Bd : Option ℕ} (h : CompleteAtPOE fs cert k f Lin args rets Lout Bd) :
    CompleteAtPO fs cert k f Lin args rets Lout Bd := fun fp =>
  let ⟨n, Lown, hW, hD, hB, hr⟩ := h fp
  ⟨n, Lown, hW, hD, hB, fun rd hl hm => RelAtInT.relAtIn (hr rd hl hm)⟩

/-- **`level_positions` placed at an optional words bound, by a tree popping nothing whose every node is exact on
the memory**: from the sponge `S0` at `t0`, squeeze `j ≥ 1`'s word the challenge of the squeeze state `j`,
returning its last row's pointer. -/
def LpAtOE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name loop : FnId) (S d cd : ℕ)
    (Bd : Option ℕ) : Prop :=
  ∀ (w : ℕ → E) (t0 : E) (S0 : KeccakState) (eq : ℕ) (tabs : E) (Lin : ℕ → Layout),
    (∀ t < S - 1, w (1 + t) = challengeOf (sqStates S0 (t + 1))) →
    (∀ fp, ∀ k < S * (128 / d), RegionL (Lin fp) (eq + k) ∧ RegionL (Lin fp) (eq + (qWins + k))) →
    (∀ fp, ∀ t < 256, ∃ i, tabs.limb 0 * addressOfIndex t = addressOfIndex i ∧
      RegionL (Lin fp) i) →
    (∀ fp, ∀ o, 8 ≤ o → o < 13 → ∃ i, t0.limb 0 * addressOfIndex o = addressOfIndex i ∧
      RegionL (Lin fp) i) →
    (∀ fp rd, LowDef κ rd → MemL rd (Lin fp) → PtrAt rd t0 S0 ∧
      LpMem cert S d cd (lpDecPos fs name loop S d cd fp) w (ofK (addressOfIndex eq)) tabs rd) →
    CompleteAtPOE fs cert κ name Lin [w 0, t0, ofK (addressOfIndex eq), tabs, gen ^ S]
      (fun fp ↦ [lpLast fs cert name loop S d cd fp t0]) (lpRuns fs cert name loop S d cd S0 w) Bd

end
end LeanVM.Guest.Functions

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common

@[expose] public section

end
end LeanVM.Guest.Functions.Arm

module

public import ProverAsm.Model.Segments.MemInv
public import ProverAsm.Model.Segments.Preserve

/-!
# The serial run keeps nothing past `used`

Every operation of `Mem` keeps `Mem.Clean` (`MemInv`), so a pass of the loop does
(`walkStepM_pres`), and so does every state the serial run reaches (`reaches_clean`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Semantics
open ProverAsm.Model.Execute (Mem Plan Run WalkState GPowTable Machine Preserves walkStep
  walkStep_eq_M walkStepM_pres)

@[expose] public section

variable {T : Type} [GPowTable T]

/-- `Mem`'s operations keep nothing past `used`. -/
theorem mem_clean_preserves : Preserves (M := Mem T) Mem.Clean where
  ensure _ c h := h.ensure c
  written _ _ h := h
  get _ _ h := h
  read _ c h := h.read c
  put _ _ _ _ h hs := h.put hs
  bump _ c h := h.bump c
  derefCell _ _ _ _ h hs := h.derefCell hs
  row _ _ h := h
  gNote _ k h := h.gNote k
  gGrow _ k h := h.gGrow k
  gPow _ _ h := h
  gLogBelow _ x b h := h.gLogBelow x b

/-- A pass of the serial loop keeps nothing past `used`. -/
theorem walkStep_clean {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run}
    {y : Mem T × Run × Array KeccakState} (hm : m.Clean) (hy : walkStep plan ks m r = .ok y) :
    y.1.Clean :=
  walkStepM_pres mem_clean_preserves hm ((walkStep_eq_M plan ks m r).trans hy)

/-- **The serial run keeps nothing past `used`.** -/
theorem reaches_clean {plan : Plan} {x t : WalkState T} (h : Reaches (execInterp plan) x t)
    (hx : x.1.Clean) : t.1.Clean := by
  induction h with
  | refl => exact hx
  | step _ hst _ ih => exact ih (walkStep_clean hx hst)

/-- The serial walk keeps nothing past `used`. -/
theorem walk_clean {plan : Plan} {stop : Stop} {x : WalkState T} {b : Bool} {t : WalkState T}
    (h : Walk (execInterp plan) stop x (.ok (b, t))) (hx : x.1.Clean) : t.1.Clean := by
  generalize hr : (Except.ok (b, t) : Except Execute.ExecError (Bool × WalkState T)) = r at h
  induction h with
  | halt => cases hr; exact hx
  | fault => cases hr
  | stopped => cases hr; exact hx
  | fail => cases hr
  | next _ _ hst _ ih => exact ih (walkStep_clean hx hst) hr

end

end ProverAsm.Model.Segments

module

public import X86.Pilot.NC4BodyWalks4
public meta import X86.Pilot.NC4BodyWalks4

/-!
# The mixed points' loop (`New_call_4`): the last turn's leaves with their branch conditions

After turn 129: RBX nonzero to the next step (126), else the row count against 5: the next row (120) or the end (367).
-/

namespace X86.Pilot.NC4BodyWalks4

open X86.Sym

@[expose] public section

def cB : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).not
def c104 : SBool := (SBool.cmp .eq .W64 (.load 0 104 8) (.lit 5)).not

def condsF (lf : Leaf) : Bool :=
  (lf.stop == .at 126 && lf.conds == [(cB, true)]) || (lf.stop == .at 120 && lf.conds == [(c104, true), (cB, false)]) ||
    (lf.stop == .at 367 && lf.conds == [(c104, false), (cB, false)])

def mOkF : Bool :=
  match wM 129 with
  | some lv => lv.all fun lf => mLeaf 129 lf && condsF lf
  | none => false

theorem mOkF_ok : mOkF = true := by decide +kernel

theorem wMF_some : ∃ lv, wM 129 = some lv ∧ ∀ lf ∈ lv, mLeaf 129 lf = true ∧ condsF lf = true := by
  have h := mOkF_ok
  unfold mOkF at h
  split at h
  next lv hlv => exact ⟨lv, hlv, fun lf hlf => Bool.and_eq_true_iff.mp (List.all_eq_true.mp h lf hlf)⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC4BodyWalks4

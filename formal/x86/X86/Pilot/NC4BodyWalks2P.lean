module

public import X86.Pilot.NC4BodyWalks2
public import X86.Pilot.NC4BodyModel2
public meta import X86.Pilot.NC4BodyWalks2
public meta import X86.Pilot.NC4BodyModel2

/-!
# The walks of `skip::sums`' fold body (`New_call_4`), stage 2: the packs moved

Back from `embed_run` for run `q` (153): the 32 packs of `extended[q]` moved to their slots, the last first, with R14
and RBX concrete (one walk per run, `wP q`), to the next run's head (144) or, after the last, to 190 (`pOk`).
-/

namespace X86.Pilot.NC4BodyWalks2P

open X86.Sym X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4BodyModel2

@[expose] public section

def SP (q : Nat) : SState :=
  fr [] [(.r14, .ptr 0 (6752 + 10368 * q)), (.rbx, .ptr 0 (8736 + 10368 * q)), (.r15, .lit q), (.r12, .lit 0)]
def wP (q : Nat) : Option (List Leaf) := run code jumps [144, 190] 153 (SP q)

/-- At the next run's head, or 190: each pack at its slot. -/
def pLeaf (q : Nat) (lf : Leaf) : Bool :=
  lf.S.regions == [92032, 56] && frOk lf.S && kp lf.S [.r13] && lf.S.reg .r12 == some (.lit 0) &&
    (if q < 4 then lf.stop == .at 144 && lf.S.reg .r15 == some (.lit (q + 1)) &&
      lf.S.reg .rbx == some (.ptr 0 (8736 + 10368 * (q + 1))) else lf.stop == .at 190) &&
    ((List.range 32).all fun n => (List.range 8).all fun i =>
      loadSym lf.S.mem 0 (6752 + 10368 * q + 64 * tern n + 8 * i) 8 == .load 0 (6752 + 10368 * q + 64 * n + 8 * i) 8) &&
    writesWithin lf.S [(0, 6752 + 10368 * q, 6752 + 10368 * q + 10368)]

def pOk (q : Nat) : Bool :=
  match wP q with
  | some [lf] => pLeaf q lf
  | _ => false

theorem pOk0 : pOk 0 = true := by decide +kernel
theorem pOk1 : pOk 1 = true := by decide +kernel
theorem pOk2 : pOk 2 = true := by decide +kernel
theorem pOk3 : pOk 3 = true := by decide +kernel
theorem pOk4 : pOk 4 = true := by decide +kernel

theorem wP_some {q : Nat} (hq : q < 5) : ∃ lf, wP q = some [lf] ∧ pLeaf q lf = true := by
  have h : pOk q = true := by
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 by omega) with rfl | rfl | rfl | rfl | rfl
    · exact pOk0
    · exact pOk1
    · exact pOk2
    · exact pOk3
    · exact pOk4
  unfold pOk at h
  split at h
  next lf hlf => exact ⟨lf, hlf, h⟩
  next => exact absurd h Bool.false_ne_true

end

end X86.Pilot.NC4BodyWalks2P

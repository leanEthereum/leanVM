module

public import ProverAsm.Transcript.X64Tier.Grind.DispatchSite
public import ProverAsm.Witness.TranscriptTier
import ProverAsm.Heavy

/-!
# `grind`'s dispatch: its two placement facts can hold with its precondition

`grind_dispatch_pre_two`: one placement of the labels and one entry of `grind` with two threads (`grind_pre_two`) meet the
precondition and the two facts that `dispatch_spec` takes besides it.
-/

namespace ProverAsm.Transcript.X64Tier.Grind

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier ProverAsm.Witness.TranscriptTier

public section

/-- A byte apart from the GOT slots, from a region that is. -/
private theorem gotApart_one {a q : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 := fun l hl i hi hin ↦
  h l hl i hi (BarFix.one hin ▸ hq)

theorem staticsGot_two : StaticsGot := by
  rintro q ((hq | hq | hq) | hq)
  · rw [topo_eq] at hq
    exact gotApart_one (gotApart_below (by decide)) hq
  · rw [pool_eq] at hq
    exact gotApart_one (gotApart_below (by decide)) hq
  · rw [gpc_eq] at hq
    exact gotApart_one (gotApart_below (by decide)) hq
  · exact gotApart_one (gotApart_above (a := 0x1900) (n := 16) (by decide) (by decide)) (startStatics_w hq)

theorem inTask_two : ¬ ThreadRo (BitVec.ofNat 64 tbA + addrOf inTaskDtpoffLabel) := by
  rw [dtp_eq]
  rintro (h | ⟨l, hl, h⟩)
  · rcases threadGot_w h with h | h | h <;> exact absurd h (by unfold InRange; decide)
  · rw [threadIdx_w l hl] at h
    exact absurd h (by unfold InRange; decide)

/-- **`grind`'s precondition and the dispatch's two placement facts hold together** on two threads. -/
theorem grind_dispatch_pre_two :
    GrindPre (rtG 1) 16 (BitVec.ofNat 64 tbA) (BitVec.ofNat 64 cellA) (σG 1) 2 (BitVec.ofNat 64 poolA) (BitVec.ofNat 64 wpA) scW sponge0 [] []
      h0 (mG 1) ∧ StaticsGot ∧ ¬ ThreadRo (BitVec.ofNat 64 tbA + addrOf inTaskDtpoffLabel) :=
  ⟨grind_pre_two, staticsGot_two, inTask_two⟩

end

#guard_axioms grind_dispatch_pre_two

end ProverAsm.Transcript.X64Tier.Grind

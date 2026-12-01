module

public import X86.Auto.ProjNewJoin
public import X86.Auto.ViewLoop
public meta import X86.Auto.ProjNewJoin
public meta import X86.Sym

/-!
# `Projection::new`: the loop's head and one run
-/

namespace X86.Auto.ProjNew

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot X86.Code.F.New_354f5ef1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The first `i` runs of the block at `rp` are zero. -/
def Done (d : MachineData) (rp : BitVec 64) (i : Nat) : Prop :=
  ∀ j < i, runZero d.dmem (rp + BitVec.ofNat 64 (3136 * j))

/-- The loop's head (cut 5): ghost 24 the runs left, `rn - left` runs done. -/
def InvH (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Core m g d ∧ 0 < (g 24).toNat ∧ (g 24).toNat ≤ rn m ∧ Done d (g 23) (rn m - (g 24).toNat)

theorem step4 (hpl : Placed code k) (hp : PreV m) {J : List (BitVec 64 × Nat)}
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2H k m 96 (allocO m 96 cW ++ J) c4 (Core m) g st) :
    Eventually (stepX) (fun st2 => At2H k m 96 (allocO m 96 cW ++ J) c5 (InvH m) (edgeG ((24,
        .var 30) :: idN) c4 c5 w4.S1 (c4.envAt k g st.data)) st2) st := by
  refine hA.walk hpl w4 (by walk_ret) ?_
  auto_leaves ret
    (obtain ⟨d1, h1, hnz, h30, -⟩ := hA.p
     auto_no [])
    cut
    (auto_toH hA c5 (InvH m) [InvH] with ((24, .var 30) :: idN)
     case inv.left =>
       exact coreLeaf hp hA hA.p (by decide +kernel) hm (by decide +kernel)
         (edgeG_kept (js := [20, 21, 23, 30]) (by decide +kernel) (by simp))
         (edgeG_kept (js := [20, 21, 23, 30]) (by decide +kernel) (by simp))
         (edgeG_kept (js := [20, 21, 23, 30]) (by decide +kernel) (by simp))
         (edgeG_kept (js := [20, 21, 23, 30]) (by decide +kernel) (by simp))
     case inv.right.right.left =>
       obtain ⟨d1, h1, hnz, h30, -⟩ := hA.p
       omega_only [h30]
     case inv.right.right.right =>
       obtain ⟨d1, h1, hnz, h30, -⟩ := hA.p
       have : rn m - (g 30).toNat = 0 := by omega_only [h30]
       rw [this]
       intro j hj
       exact absurd hj (Nat.not_lt_zero _)
     case el =>
       intro q hq
       have : c5.hregs = [] := by decide +kernel
       rw [this] at hq
       cases hq)

end

end

end X86.Auto.ProjNew

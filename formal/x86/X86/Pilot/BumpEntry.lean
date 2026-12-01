module

public import X86.Pilot.BumpDefs

/-!
# `Mem::bump_access_counts`: the entry

`w0` pushes the callee-saved registers and reaches the loop head with turn 0's invariant.
-/

namespace X86.Pilot.Bump

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsKeep
  X86.Pilot.ExecScalarsMemCall X86.Pilot.PutStore X86.Pilot.Put X86.Pilot.ExecScalarsMemSpec
  X86.Pilot.ExecScalarsCuts X86.Code.F.Bump_access_counts_e4dfe3e1

@[expose] public section

variable [AllocModel] {m : MachineData}

/-- The frame inside the window. -/
theorem frame_ok (hp : P m) : Mapped m.dmem (F m) 72 ∧ NoWrap (F m) 72 := by
  obtain ⟨g1, g2, g3, g4⟩ := geo hp
  exact part_ok hp.mc.stk.wMap hp.mc.stk.wNw (Kept.refl _) (by rw [g1, g2]; omega_only [g3])
    (by rw [g1, g2, cStk_eq]; omega_only [g3])

theorem frame_win (hp : P m) {i : Nat} (hi : i < 72) : Win m (F m + BitVec.ofNat 64 i) := by
  obtain ⟨-, g2, g3, g4⟩ := geo hp
  exact win_of hp (by rw [g2]; omega_only [g3]) (by rw [g2]; omega_only [g3]) hi

omit [AllocModel] in
theorem f64 (m : MachineData) : F m + BitVec.ofNat 64 64 = rspOf m := below_add _ _

variable [XHostV]

theorem entry {k : Nat} (hp' : Placed code k) (hpre : BumpPre m) :
    Eventually (stepX) (Inv k m 0) ⟨m, Host.addrOf k⟩ := by
  have hp := P.of hpre
  obtain ⟨g1, g2, g3, g4⟩ := geo hp
  have mF := frame_ok hp
  let E := Env.ofMachine m [(F m, 72)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [mF] []
  have hm : Match E S0 m := by match_with using [S0] [f64] [g2, g3]
  ok_split w0_ok with hk0 hbx hsp h12 h13 h14 h15 h16 h24 h32 h40 h48 h56 hww hrg h64
  walk_open hp' w0 hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hFn : NoWrap (F m) 72 := mF.2
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (F m) 72) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      rw [inRange_iff hFn]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hY : ∀ q, InRange (F m) 72 q → Win m q := fun q h => by
    obtain ⟨hk, he⟩ := inRange_eq h; rw [← he]; exact frame_win hp hk
  have hMn := hp.mc.hNw
  have hNear : ∀ q, InRange (F m) 72 q → ¬Near m.dmem (MOf m) q := fun q h =>
    notNearW hp (eff_refl hp.mc.inv) (hY q h)
  obtain ⟨hi1, eB, eM⟩ := inv_keep hp.mc.inv hf1 hNear hMn hk1
  have hw : ∀ o, o + 8 ≤ 72 → word st1.data.dmem (F m + BitVec.ofNat 64 o) = (loadSym w0.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 72) (by rw [hrg]; rfl) rfl ho
  refine .done _ ⟨hpc1, hp.n0, by reg_fast [] [], by reg_fast [MOf] [], by reg_fast [] [], by reg_fast [] [],
    by reg_fast [pOf] [], by reg_fast [oOf] [], fun p hp => ?_, hm1.df,
    eff_keep hp.mc.inv hf1 hNear (fun q h => .inl (hY q h)) hMn hk1, hi1,
    fun b hb => by rw [eB] at hb; exact hp.mc.hdr b hb, eM, rfl⟩
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hw 16 (by decide)).trans (by rw [h16]; rfl)
  · exact (hw 24 (by decide)).trans (by rw [h24]; rfl)
  · exact (hw 32 (by decide)).trans (by rw [h32]; rfl)
  · exact (hw 40 (by decide)).trans (by rw [h40]; rfl)
  · exact (hw 48 (by decide)).trans (by rw [h48]; rfl)
  · exact (hw 56 (by decide)).trans (by rw [h56]; rfl)
  · refine (hw 64 (by decide)).trans ?_
    rw [h64]
    show E.load 0 64 8 = _
    rw [load_eq (r := 0) rfl mF.1 (by decide), f64]

end

end X86.Pilot.Bump

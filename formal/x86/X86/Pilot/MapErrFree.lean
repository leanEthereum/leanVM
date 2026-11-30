module

public import X86.Pilot.MapErrDefs

/-!
# `Result::map_err`: a call of `free`

From a call of `free` on the next block (`Cl m L b`), the point after it with `b` freed (`free_step`): `free`'s
precondition from the frame (`base_of`) and the block's ownership (`owned_of`), its effect composed with the blocks
freed before (`Eff.trans`), the frame's words and the error's copy outside `free`'s frame.
-/

namespace X86.Pilot.MapErr

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.DropKit

@[expose] public section

variable [AllocModel]

theorem mem_of_pfx {m : MachineData} {L r : List (BitVec 64 × Nat)} (h : blks m = L ++ r) {b : BitVec 64 × Nat}
    (hb : b ∈ L) : b ∈ blks m := by
  rw [h]
  exact List.mem_append_left _ hb

theorem win_eq {m d : MachineData} (hsp : rspOf d = R m) : win d = W m := by
  unfold win
  rw [hsp, R_eq, BitVec.add_sub_cancel]

/-- The blocks freed before `b` are apart from it and have other addresses. -/
theorem dis_pfx {m : MachineData} (hpre : Pre m) {L r : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (h : blks m = L ++ b :: r) : ∀ a ∈ L, a.1 ≠ b.1 ∧ Apart a.1 a.2 b.1 b.2 := by
  have hd := hpre.dis
  rw [h, List.pairwise_append] at hd
  exact fun a ha => hd.2.2 a ha b (List.mem_cons_self ..)

/-- A byte of the frame from offset 8 misses a block, the registry and `free`'s window. -/
theorem frame_out {m : MachineData} (hpre : Pre m) {b : BitVec 64 × Nat} (hb : b ∈ blks m) {q : BitVec 64}
    (hq1 : (R m).toNat + 8 ≤ q.toNat) (hq2 : q.toNat < (R m).toNat + 120) :
    ¬(InRange b.1 b.2 q ∨ InRange base size q ∨ InRange (W m) stack q) := by
  obtain ⟨hR, hW, h0, w0, -, -, -, -, -, -, wG, b0⟩ := geo hpre
  obtain ⟨-, -, -, bN, -, bW, -⟩ := hpre.own b hb
  have bN' := bN
  unfold NoWrap at bN'
  unfold Apart at bW
  rintro (h | h | h)
  · rw [inRange_iff bN] at h
    omega_only [h, bW, hR, hW, h0, hq1, hq2]
  · rw [inRange_iff b0] at h
    omega_only [h, wG, hR, hW, h0, hq1, hq2]
  · rw [inRange_iff (by omega_only [w0])] at h
    omega_only [h, hR, hW, h0, hq1, hq2]

theorem frame_byte {m : MachineData} (hpre : Pre m) {o j : Nat} (hj : 8 ≤ o + j) (hj' : o + j < 120) :
    (R m).toNat + 8 ≤ (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat ∧
      (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat < (R m).toNat + 120 := by
  obtain ⟨hR, hW, h0, w0, -, -, -, -, -, -, -, -⟩ := geo hpre
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega_only [hR, hW, h0, w0, hj'])]
  omega_only [hj, hj']

/-- **`free`'s precondition** at the call: its window, then the block owned. -/
theorem base_of {m d : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (hc : Cl m L b d) : Base d := by
  obtain ⟨hR, hW, h0, w0, -, -, -, -, -, -, -, -⟩ := geo hpre
  obtain ⟨r, hr⟩ := hc.pfx
  have hwin := win_eq hc.rsp
  have wM : Mapped m.dmem (W m) (stack + 112 + 8) := hpre.stk.wMap
  have wN : NoWrap (W m) (stack + 112 + 8) := hpre.stk.wNw
  have wG : Apart (W m) (stack + 112 + 8) base size := hpre.stk.wG
  refine ⟨by rw [hc.rsp, hR]; omega_only [h0], ?_, by rw [hwin]; exact wN.mono (by omega),
    by rw [hwin]; exact wG.mono (by omega) (Nat.le_refl _), hc.keep.eff.2.2.2.2.trans hpre.stk.df⟩
  rw [hwin]
  refine hc.keep.eff.mapped (wM.mono (by omega)) (wN.mono (by omega)) fun a ha => ?_
  obtain ⟨-, -, -, aN, -, aW, -⟩ := hpre.own a (mem_of_pfx hr ha)
  exact ⟨aN, (aW.mono (Nat.le_refl _) (by omega)).symm⟩

theorem owned_of {m d : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (hc : Cl m L b d) : Owned d (reg d .rdi) b.2 := by
  obtain ⟨r, hr⟩ := hc.pfx
  have hb : b ∈ blks m := by rw [hr]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨-, bl, bM, bN, bG, bW, -⟩ := hpre.own b hb
  have hd := dis_pfx hpre hr
  unfold Owned
  rw [hc.rdi, win_eq hc.rsp]
  refine ⟨?_, hc.keep.eff.mapped bM bN fun a ha => ?_, bN, bG, bW.mono (Nat.le_refl _) (by omega)⟩
  · rw [hc.keep.eff.2.1 _ fun a ha => (hd a ha).1.symm]
    exact bl
  · obtain ⟨-, -, -, aN, -, -, -⟩ := hpre.own a (mem_of_pfx hr ha)
    exact ⟨aN, (hd a ha).2.symm⟩

/-- **Back from `free`**: the point with `b` freed. -/
theorem after_free {m d d' : MachineData} (hpre : Pre m) {L : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}
    (hc : Cl m L b d) (hsp : rspOf d' = rspOf d + 8#64) (hq : FreePost d d') : Pt m (L ++ [b]) d' := by
  obtain ⟨r, hr⟩ := hc.pfx
  have hb : b ∈ blks m := by rw [hr]; exact List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨b0, bl, -, bN, -, -, -⟩ := hpre.own b hb
  have hd := dis_pfx hpre hr
  have hwin := win_eq hc.rsp
  have hl : live d.dmem (reg d .rdi) = some b.2 := by
    rw [hc.rdi, hc.keep.eff.2.1 _ fun a ha => (hd a ha).1.symm]
    exact bl
  have h0 : reg d .rdi ≠ 0 := by rw [hc.rdi]; exact b0
  obtain ⟨-, -, -, hF, hS⟩ := hq.2 b.2 hl h0
  unfold AFrame at hF
  rw [hc.rdi, hwin] at hF
  rw [hc.rdi] at hS
  have e1 := Eff.ofFree hq hl h0
  rw [hc.rdi, hwin] at e1
  have wN : NoWrap (W m) (stack + 112 + 8) := hpre.stk.wNw
  have e2 := Eff.trans hc.keep.eff (e1.widen fun q h => h.mono (by omega)) (wN.mono (by omega))
    (fun a ha => clear_of hpre (mem_of_pfx hr ha)) fun a ha c hc' => by
      rw [List.mem_singleton] at hc'
      subst hc'
      exact ⟨(hd a ha).1, bN, (hd a ha).2⟩
  have fo : ∀ o j, 8 ≤ o + j → o + j < 120 →
      ¬(InRange b.1 b.2 (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange base size (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) ∨
      InRange (W m) stack (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) := fun o j h1 h2 =>
    frame_out hpre hb (frame_byte hpre h1 h2).1 (frame_byte hpre h1 h2).2
  have k := hc.keep
  refine ⟨by rw [hsp, hc.rsp], ⟨(hS.1 _ rfl).trans k.rbx, (hS.1 _ rfl).trans k.rbp, (hS.1 _ rfl).trans k.r12,
    (hS.1 _ rfl).trans k.r13, (hS.1 _ rfl).trans k.r14, (hS.1 _ rfl).trans k.r15,
    (hF.word fun j hj => fo 104 j (by omega) (by omega)).trans k.push,
    (hF.word fun j hj => fo 112 j (by omega) (by omega)).trans k.ret, fun i hi => ?_, e2⟩,
    ⟨r, by rw [hr, List.append_assoc, List.singleton_append]⟩⟩
  have := fo 8 i (by omega) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
  rw [hF _ this]
  exact k.loc i hi

/-- **A call of `free`** on the next block: the point after it. -/
theorem free_step [Host] (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m)
    {env : Env} {k i : Nat} {st : MachineState} (hpc : Stop.Ok env k st (.call "free" i))
    {L : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat} (hc : Cl m L b st.data) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + i) ∧ Pt m (L ++ [b]) st'.data) st :=
  call_leaf hpc hfree ⟨base_of hpre hc, .inr ⟨b.2, owned_of hpre hc⟩⟩ fun _ hpc' hsp hq =>
    .done _ ⟨hpc', after_free hpre hc hsp hq⟩

end

end X86.Pilot.MapErr

module

public import X86.Pilot.TWPSetup

/-!
# `write_pairs`: `free(slots)`

From the XOR loop's last turn, the accumulated words stored at 40: `free` of the slots' block, then the reduction's
cut (`freeStep`).
-/

namespace X86.Pilot.TWP

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TWPWalks
open X86.Pilot.TransposeProg (mapped_in fresh_none inN)
open X86.Code.F.Table_write_pairs_5f5a922d
open X86.Pilot.DispatchKit (apart_of_notIn)

@[expose] public section

/-- The accumulated words at 40. -/
def accL (X : Ix) (m : MachineData) : List (Nat × BitVec 64) := (List.range 8).map fun w => (40 + 8 * w, accV X m w)

theorem accL_le {X : Ix} {m : MachineData} : ∀ p ∈ accL X m, 40 ≤ p.1 ∧ p.1 + 8 ≤ 104 := by
  intro p hp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
  have := List.mem_range.mp hw
  constructor <;> simp only <;> omega

section
variable [AllocModel] [XHostV]

/-- **`free(slots)`**, from the loop's last turn. -/
theorem freeStep {D k j : Nat} {X : Ix} (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost)
    {m : MachineData} (h : Pre D X m) {q : BitVec 64} {st : MachineState} (hH : H78 D k X m q j st) {E : Env}
    {st1 : MachineState} (hww : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 104))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hpc1 : Stop.Ok E k st1 (.call "free" 104))
    (hsp : rspOf st1.data = B0 m) (hdi : reg st1.data .rdi = q) (hacc : WordsAt st1.data.dmem (B0 m) (accL X m))
    (hcf1 : CallFrame m (B0 m) (wsC m q) st1.data) (hbx : reg st1.data .rbx = B0 m + BitVec.ofNat 64 168)
    (h15 : reg st1.data .r15 = B0 m + BitVec.ofNat 64 136) (h14 : reg st1.data .r14 = B0 m + BitVec.ofNat 64 216) :
    Eventually stepX (A104 D k X m) st1 := by
  have hN := nums h
  have zR := hN.zR
  have r16 := hN.r16
  have kN := hN.kN
  have bN := hN.bN
  have z336 := hN.z336
  have ho := hN.oN
  obtain ⟨b0m, b0n, b0g, -, b0o⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  have hw := h.wNw
  have hg := h.wG
  have oK := h.oK
  have oG := h.oG
  have bg := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hw bg
  unfold Apart at hg oK oG
  have hown := hH.own
  have pnw := hown.1
  have pnw' := pnw
  unfold NoWrap at pnw'
  have ht := hH.lt
  have hn0 : 0 < 64 * nT m := by omega
  have hb104 : ∀ p, InRange (B0 m) 104 p → InRange (K D X m) (Z D X) p := fun p hp => by
    have := inN (b0n.mono (by decide)) hp
    exact inK h ((inRange_iff (b0n.mono (by decide))).mpr (by omega))
  have hl1 : ∀ p, live st1.data.dmem p = live st.data.dmem p := live_eq hww fun i hi hx =>
    not_inRange_of_apart (b0g.mono (m := 104) (by decide) (Nat.le_refl _)).symm base_nw (b0n.mono (by decide)) hi hx
  have eWin : (Alloc.win st1.data).toNat = (B0 m).toNat - stack := by
    unfold Alloc.win
    rw [toNat_below (by rw [hsp, bN]; omega), hsp]
  have wM : Mapped m.dmem (Alloc.win st1.data) (stack + 8) :=
    mapped_sub h.wMap h.wNw (by rw [eWin, kN, bN]; omega) (by rw [eWin, kN, bN]; omega)
  have wNw : NoWrap (Alloc.win st1.data) (stack + 8) := by unfold NoWrap; rw [eWin, bN]; omega
  have wAp : Apart q (64 * nT m) (Alloc.win st1.data) (stack + 8) :=
    apart_of_notIn hn0 (by omega) fun p hp hk => RustAlloc.not_fresh hown (mapped_in wM hk) hp
  have hP : Alloc.FreePre st1.data := by
    refine ⟨⟨by rw [hsp, bN]; omega, wM.of_kept hcf1.kept, wNw, ?_, hcf1.df.trans h.df⟩, .inr ⟨64 * nT m, ?_⟩⟩
    · unfold Apart
      rw [eWin, bN]
      omega
    · rw [hdi]
      exact ⟨(hl1 q).trans hH.lvq, hown.2.2.1.of_kept hk1, pnw, hown.2.2.2, wAp⟩
  have hlv : live st1.data.dmem (reg st1.data .rdi) = some (64 * nT m) := by rw [hdi, hl1]; exact hH.lvq
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hH.q0
  have cfA : CallFrame m (B0 m) (wsS m ++ accL X m) st1.data := by
    refine ⟨fun w hw' => ?_, hcf1.df, hcf1.kept⟩
    rcases List.mem_append.mp hw' with hw' | hw'
    · exact hcf1.words w (List.mem_append_left _ hw')
    · exact hacc w hw'
  refine CallFrame.free cfA hpc1 hfree hP (X := fun p => InRange (reg st1.data .rdi) (64 * nT m) p ∨
    InRange base size p ∨ InRange (Alloc.win st1.data) stack p) (Rf := InRange (reg st1.data .rdi) (64 * nT m))
    (fun d' hq => ?_) (fun w hw' i hi hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 => .done _ ?_
  · have h' := hq.2 (64 * nT m) hlv hnz
    exact ⟨h'.2.2.2.1, h'.2.2.2.2⟩
  · have ho' : 40 ≤ w.1 ∧ w.1 + 8 ≤ 352 := by
      rcases List.mem_append.mp hw' with hw' | hw'
      · have := wsS_le w hw'
        omega
      · have := accL_le w hw'
        omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B0 m + BitVec.ofNat 64 (w.1 + i)).toNat = (B0 m).toNat + (w.1 + i) := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx | hx
    · rw [hdi] at hx
      exact RustAlloc.not_fresh hown (b0m _ (by omega)) hx
    · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
    · have := inN (by rw [eWin, bN]; omega) hx
      rw [hb, eWin] at this
      omega
  obtain ⟨-, hl2, hlq, hfr2, -⟩ := hq.2 (64 * nT m) hlv hnz
  have hinP : ∀ p, InRange (reg st1.data .rdi) (64 * nT m) p → m.dmem.get? p = none := fun p hp => by
    rw [hdi] at hp
    exact fresh_none hown hp
  have hkm2 : Kept m.dmem st2.data.dmem := fun p hp0 =>
    hcfo.kept p (fun hr => by rw [hinP p hr] at hp0; exact absurd hp0 (by decide)) hp0
  have cf2 := CallFrame.rebase hcfo rfl hkm2
  -- Everything the walk and `free` wrote: the stack and the slots' block.
  have hf2 : SameOutside st.data.dmem st2.data.dmem (fun p => InRange (B0 m) 104 p ∨
      InRange (reg st1.data .rdi) (64 * nT m) p ∨ InRange base size p ∨ InRange (Alloc.win st1.data) stack p) :=
    (hww.trans hfr2).mono fun p hp => by
      rcases hp with hp | hp
      · exact .inl hp
      · exact .inr hp
  have hwinK : ∀ p, InRange (Alloc.win st1.data) stack p → InRange (K D X m) (Z D X) p := fun p hp => by
    have := inN (wNw.mono (by omega)) hp
    rw [eWin, bN] at this
    exact (inRange_iff (by omega)).mpr (by omega)
  refine ⟨hpc2, by rw [hsp2, hsp], fun w hw' => ?_, fun i hi => X.loc m i _ _ (fun p hp => hf2 p fun hx => ?_)
    (hH.rows i hi), (hcs2 .rbx rfl).trans hbx, (hcs2 .r15 rfl).trans h15, (hcs2 .r14 rfl).trans h14,
    ⟨fun w hw' => cf2.words w (List.mem_append_left _ hw'), cf2.df, cf2.kept⟩, fun p hp => ?_,
    (hH.f.trans hf2).mono fun p hp => ?_⟩
  · exact cf2.words (40 + 8 * w, accV X m w)
      (List.mem_append_right _ (List.mem_map.mpr ⟨w, List.mem_range.mpr hw', rfl⟩))
  · have hpo := (inRange_iff ho).mp (rows_out ho hp)
    rcases hx with hx | hx | hx | hx
    · have := (inRange_iff (by omega)).mp (hb104 p hx)
      omega
    · have := mapped_in h.oMap (rows_out ho hp)
      rw [hinP p hx] at this
      exact absurd this (by decide)
    · have := (inRange_iff bg).mp hx
      omega
    · have := (inRange_iff (by omega)).mp (hwinK p hx)
      omega
  · have hne : p ≠ reg st1.data .rdi := fun e => by
      have := hown.2.1 0 hn0
      rw [BitVec.add_zero, ← hdi, ← e] at this
      rw [this] at hp
      exact absurd hp (by decide)
    rw [hlq p hne, hl1]
    exact hH.lv p hp
  · rcases hp with hp | hp | hp | hp | hp
    · exact hp
    · exact .inr (.inl (hb104 p hp))
    · exact .inr (.inr (.inr (hinP p hp)))
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inl (hwinK p hp))

end

end

end X86.Pilot.TWP

module

public import X86.Pilot.LayoutOfEntS34b
public import X86.Pilot.LayoutOfEntTau
public import X86.Pilot.ImageFacts
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfEntWalks

/-!
# `cpu::layout::layout_of`: the entry and `boundary_blocks(false)`

From the entry: the pushes, `table_logs` (six turns, `tauS_eval` and `tauBin_eq` each), the result's and `rows`'
pointers saved, `boundary_blocks(false)` into frame 272 (`stepE0`, to `B34`). `TABLE_LOG_FLOORS`' words (`floor_w`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

theorem floor_get (t : Nat) (ht : t < 6) :
    BitVec.ofNat 64 (Nat.ofBytes ((floorsBytes.drop (8 * t)).take 8)) = BitVec.ofNat 64 (floors.getD t 0) := by
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

variable [XHost] [AllocModel]

theorem floor_w {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < 6) :
    word m.dmem (lab floorsL + BitVec.ofNat 64 (8 * t)) = BitVec.ofNat 64 (floors.getD t 0) := by
  rw [ImageFacts.word_of_bytesAt (hpre.floorsAt.drop (8 * t)) (by
    show 8 ≤ (floorsBytes.drop (8 * t)).length
    rw [List.length_drop, show floorsBytes.length = 48 by decide]; omega)]
  exact floor_get t ht

/-- **The entry to `boundary_blocks(false)`.** -/
theorem stepE0 {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) Boundary.Pre BPost) {m : MachineData}
    (hpre : Pre m) : Eventually (stepX) (fun st' => ∃ G, B34 k m G st') ⟨m, Host.addrOf k⟩ := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk0 : Kept m.dmem m.dmem := fun _ h => h
  obtain ⟨hFm, hFn⟩ := frameM hpre hk0
  have hrm := hpre.rMap
  have hrn := hpre.rNw
  have hlm : Mapped m.dmem (lab floorsL) 48 := hpre.obMap .floors trivial
  have hln : NoWrap (lab floorsL) 48 := hpre.obNw .floors trivial
  have a1 := hpre.rW
  have a2 : Apart (lab floorsL) 48 (W m) (wN + 8) := hpre.obW .floors trivial
  have a3 : Apart (lab floorsL) 48 (rowsP m) 48 := hpre.obR .floors trivial
  unfold Apart at a1 a2 a3
  unfold NoWrap at hFn hrn hln
  let E := Env.ofMachine m [(Fb m, 960), (rowsP m, 48), (lab floorsL, 48)] (fun _ => 0) (Host.addrOf (k + 34)).toBitVec
  have hwf : E.WF := by env_with [⟨hFm, hFn⟩, ⟨hrm, hrn⟩, ⟨hlm, hln⟩] [a1, a2, a3, g0, g2, g3, g5, hFn, hrn, hln]
  have hrsp : m.regs.get64 .rsp = Fb m + BitVec.ofNat 64 952 := BitVec.eq_of_toNat_eq (by
    rw [toNat_add_ofNat _ _ (by omega), g2]; show (rspOf m).toNat = _; omega)
  have hrcx : m.regs.get64 .rcx = rowsP m + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]; rfl
  have hal := fb_al hpre
  have hm : Match E SE0 m := by
    match_with using [SE0] [hrsp, hrcx] [hal]
    exact Env.base_eq (r := 2) rfl
  walk_open hp e0 hwf (show Host.addrOf k = Host.addrOf (k + 0) from rfl) hm [] [] as st1 hm1 hc1 hpc1
  ok_split e0_ok with a1kp a1bx a1cx a1dx a1si a1di a1sp a1r14 a1r15 a1ra a1w144 a1w240 a1w904 a1w912 a1w920 a1w928
    a1w936 a1w944 a1tau a1ww a1rg
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hlim : ∀ a, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 144, 152), (0, 240, 248), (0, 472, 520),
      (0, 904, 952)], (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) →
      (m.dmem.get? a).isSome ∧ InRange (W m) wN a := fun a ha => by
    refine ⟨lim_some hpre (d0 := m.dmem) hk0 (by decide) ha, ?_⟩
    obtain ⟨p, hp', h1, h2⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [inRange_iff (by omega)]
    rcases hp' with rfl | rfl | rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hlv1 : ∀ x, live st1.data.dmem x = live m.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    rcases hp' with rfl | rfl | rfl | rfl | rfl <;> dsimp only at a b <;> omega
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hw1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym e0.S0.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  have hFr : F m + BitVec.ofNat 64 936 = rspOf m := by unfold F; exact BitVec.sub_add_cancel _ _
  have hcf1 : CallFrame m (F m) (ws m) st1.data := by
    refine ⟨fun p hp' => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hw1 888 (by omega), a1w904]; rfl
    · rw [hw1 896 (by omega), a1w912]; rfl
    · rw [hw1 904 (by omega), a1w920]; rfl
    · rw [hw1 912 (by omega), a1w928]; rfl
    · rw [hw1 920 (by omega), a1w936]; rfl
    · rw [hw1 928 (by omega), a1w944]; rfl
    · show word st1.data.dmem (F m + BitVec.ofNat 64 936) = _
      rw [f1.word fun i hi hx => by
        obtain ⟨x, hx', a, b⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
        rcases hx' with rfl | rfl | rfl | rfl | rfl <;> dsimp only at a b <;> omega, hFr]
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m) := f1.mono fun a ha => .inr (.inl (hlim a ha).2)
  have hfw1 : WordsAt st1.data.dmem (F m) (fwsE m) := by
    intro p hp'
    simp only [fwsE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl) | hp'
    · rw [hw1 128 (by omega), a1w144]; rfl
    · rw [hw1 224 (by omega), a1w240]; rfl
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp'
      have ht6 : t < 6 := List.mem_range.mp ht
      show word st1.data.dmem (F m + BitVec.ofNat 64 (456 + 8 * t)) = BitVec.ofNat 64 (tauOf m t)
      rw [hw1 (456 + 8 * t) (by omega), show 456 + 8 * t + 16 = 472 + 8 * t by omega,
        beq_iff_eq.mp (List.all_eq_true.mp a1tau t ht),
        tauS_eval (r := rowW m t) (fl := BitVec.ofNat 64 (floors.getD t 0))
          (by rw [load_eq (r := 1) rfl hrm (by omega)]; rfl)
          (by rw [load_eq (r := 2) rfl hlm (by omega)]; exact floor_w hpre ht6),
        tauBin_eq _ (by rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      rfl
  have hdi1 : reg st1.data .rdi = F m + BitVec.ofNat 64 272 :=
    ((reg_of hm1 a1di).trans (eval_ptr rfl 288)).trans (Fb_add m 272)
  have hdx1 : reg st1.data .rdx = lbOf m := reg_of hm1 a1dx
  have hcx1 : reg st1.data .rcx = lmOf m := reg_of hm1 a1cx
  have hP := bpre hpre hk1 hfr1 hcf1.df hsp1 (o := 272) (by omega) (by omega) hdi1
  have hWb : (Boundary.W st1.data).toNat = (F m).toNat - 8 - (stack + 200 + 128) := by
    unfold Boundary.W winBase; rw [toNat_below (by omega), hs1]
  let X : BitVec 64 → Prop := fun a => InRange (F m + BitVec.ofNat 64 272) 24 a ∨ st1.data.dmem.get? a = none ∨
    InRange base size a ∨ InRange (Boundary.W st1.data) (stack + 328) a
  have hF272 : (F m + BitVec.ofNat 64 272).toNat = (F m).toNat + 272 := toNat_add_ofNat _ _ (by omega)
  have hXf : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 272 ∨ 296 ≤ o) → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho h1 j hj hx => by
      rcases hx with hx | hx | hx | hx
      · rw [inRange_iff (by omega), hF272, off2, toNat_add_ofNat _ _ (by omega)] at hx; omega
      · have := frame_some hpre hk1 (o := o) (j := j) (by omega); rw [hx] at this
        exact absurd this (by decide)
      · exact word_reg hpre ho j hj hx
      · exact word_low hpre ho (by omega_only [hWb, g1, g3, g5]) j hj hx
  refine CallFrame.step hcf1 hpc1 hbb hP (X := X) (fun d' hq => ?_)
    (fun p hp' j hj => hXf p.1 (ws_off m p hp').2 (.inr (by have := ws_off m p hp'; omega)) j hj)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => ?_
  · obtain ⟨G', ⟨-, -, -, -, -, -, hbl, -, -, hso, hsv⟩, -⟩ := hq
    refine ⟨hso.mono fun a ha => ?_, hsv⟩
    rcases ha with ha | ⟨q, hq, ha⟩ | ha | ha
    · exact .inl (by unfold Boundary.outOf at ha; rwa [hdi1] at ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inr (.inl ((hbl q hq).2.2.2.2 i hi))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
  obtain ⟨G', hG', hap', hnz⟩ := hq
  have hG'' := hG'
  obtain ⟨hreg, -, -, -, hfl, -, hbl, -, hlk, hso, hsv⟩ := hG''
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := hso.mono fun a ha => by
    rcases ha with ha | ⟨q, hq, ha⟩ | ha | ha
    · exact .inl (by unfold Boundary.outOf at ha; rwa [hdi1] at ha)
    · obtain ⟨i, hi, rfl⟩ := in_off' ha
      exact .inr (.inl ((hbl q hq).2.2.2.2 i hi))
    · exact .inr (.inr (.inl ha))
    · exact .inr (.inr (.inr ha))
  have hfresh : ∀ q ∈ Boundary.blocks, ∀ i < q.2, m.dmem.get? (G' q.1 + BitVec.ofNat 64 i) = none :=
    fun q hq i hi => by
      cases hx : m.dmem.get? (G' q.1 + BitVec.ofNat 64 i) with
      | none => rfl
      | some y =>
        have := hk1 _ (by rw [hx]; rfl); rw [(hbl q hq).2.2.2.2 i hi] at this; exact absurd this (by decide)
  have hnp : ¬Boundary.pull st1.data := by
    have e : reg st1.data .rsi = BitVec.ofNat 64 0 := reg_of hm1 a1si
    show ¬((reg st1.data .rsi).toNat % 2 ^ 32 ≠ 0)
    rw [e]; decide
  obtain ⟨f21, f22, f23, f24⟩ := hfl.2 hnp
  have hst : (if false then Coord.const (fpcOf m) else Coord.const 1) = Coord.const (G' 24) := by
    show Coord.const 1 = _
    rw [f24]
  have hbb' := bblocks hG' (b := false) ⟨fun h => absurd h (by decide), fun _ => ⟨f21, f22, f23⟩⟩ hst
  obtain ⟨hc', hp', hl'⟩ := bhdr hG'
  have e3 : G' 3 = lbOf m := by have := hreg .rdx; simp only [Reg64.idx] at this; rw [this]; exact hdx1
  have e2 : G' 2 = lmOf m := by have := hreg .rcx; simp only [Reg64.idx] at this; rw [this]; exact hcx1
  rw [e3, e2, hdi1] at hbb'
  rw [hdi1] at hc' hp' hl'
  refine .done _ ⟨G', hpc2, ⟨by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _, hcf2,
    (hfr1.trans hf2).mono fun a ha => ha.elim id fun hx => ?_, fun q hq => ?_⟩,
    hfw1.keep hf2 fun p hp' j hj => hXf p.1 (by have := fwsE_off m p hp'; omega)
      (by have := fwsE_off m p hp'; omega) j hj,
    ⟨hbb', hc', hp', hl', hnz, fun q hq => ⟨(hbl q hq).1, (hbl q hq).2.1, (hbl q hq).2.2.1, (hbl q hq).2.2.2.1,
      hfresh q hq⟩, hap'⟩, ?_, ?_, ?_⟩
  · rcases hx with hx | hx | hx | hx
    · refine .inr (.inl ?_)
      rw [inRange_iff (by omega), hF272] at hx
      rw [inRange_iff (by omega)]; omega
    · refine .inr (.inr (.inr ?_))
      cases hy : m.dmem.get? a with
      | none => rfl
      | some y => have := hk1 a (by rw [hy]; rfl); rw [hx] at this; exact absurd this (by decide)
    · exact .inr (.inr (.inl hx))
    · refine .inr (.inl ?_)
      rw [inRange_iff (by omega_only [hWb, g1, g3, g4, g5]), hWb] at hx
      rw [inRange_iff (by omega_only [hwn])]; omega_only [hx, hWb, g0, g1, g3, g5]
  · refine (hlk q fun i hi => ?_).trans (hlv1 q)
    rw [show i = 0 by omega, BitVec.add_zero]; exact hk1 q hq
  · exact (hcs2 .rbx rfl).trans (reg_of hm1 a1bx)
  · exact (hcs2 .r14 rfl).trans (reg_of hm1 a1r14)
  · exact (hcs2 .r15 rfl).trans (reg_of hm1 a1r15)

end

end X86.Pilot.LayoutOf

module

public import X86.Pilot.LayoutOfEntS34
public import X86.Pilot.LayoutOfFinRetKit
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfEntWalks

/-!
# `cpu::layout::layout_of`: the step to `boundary_blocks(true)`

`stepE34`: from back at `boundary_blocks(false)` (34) to back at `boundary_blocks(true)` (`B41`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

variable [XHost] [AllocModel]

/-- **`boundary_blocks(true)`.** -/
theorem stepE34 {k : Nat} (hp : Placed code k) (hbb : Spec (Labels.label bbL) Boundary.Pre BPost) {m : MachineData}
    (hpre : Pre m) {G : Nat → BitVec 64} (st : MachineState) (h : B34 k m G st) :
    Eventually (stepX) (fun st' => ∃ G', B41 k m G G' st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.ek.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) (Host.addrOf (k + 41)).toBitVec
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.ek.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  walk_open hp e34 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split e34_ok with a1kp a1cx a1dx a1si a1di a1sp a1ra a1w248 a1w88 a1ww a1rg
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hlim : ∀ a, (∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 88, 96), (0, 248, 256)],
      (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) →
      (m.dmem.get? a).isSome ∧ InRange (W m) wN a := fun a ha => by
    refine ⟨lim_some hpre (d0 := m.dmem) (fun _ h => h) (by decide) ha, ?_⟩
    obtain ⟨p, hp', h1, h2⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [inRange_iff (by omega)]
    rcases hp' with rfl | rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    rcases hp' with rfl | rfl | rfl <;> dsimp only at a b <;> omega
  have hsp1 : rspOf st1.data = F m - 8#64 := ((reg_of hm1 a1sp).trans (eval_ptr rfl 8)).trans (fb8 hpre)
  have hs1 : (rspOf st1.data).toNat = (F m).toNat - 8 := by
    rw [hsp1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_below (by omega)]
  have hcf1 : CallFrame m (F m) (ws m) st1.data :=
    cf_unsh (CallFrame.walk1 (cf_sh h.ek.cf) hm1 hwf a1ww rfl (avoid_of (ws_off' m) (by omega) rfl) (by decide))
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m) :=
    (h.ek.fr.trans f1).mono fun a ha => ha.elim id fun hx => .inr (.inl (hlim a hx).2)
  have hdi1 : reg st1.data .rdi = F m + BitVec.ofNat 64 296 :=
    ((reg_of hm1 a1di).trans (eval_ptr rfl 312)).trans (Fb_add m 296)
  have hdx1 : reg st1.data .rdx = lbOf m := (reg_of hm1 a1dx).trans h.rbx
  have hcx1 : reg st1.data .rcx = lmOf m := (reg_of hm1 a1cx).trans h.r14
  have hP := bpre hpre (hk.trans hk1) hfr1 hcf1.df hsp1 (o := 296) (by omega) (by omega) hdi1
  have hw1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym e34.S0.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  -- The push side through the walk.
  have hbX : ∀ q ∈ Boundary.blocks, ∀ i < q.2, ¬∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), (0, 88, 96), (0, 248, 256)],
      (Fb m).toNat + p.2.1 ≤ (G q.1 + BitVec.ofNat 64 i).toNat ∧
      (G q.1 + BitVec.ofNat 64 i).toNat < (Fb m).toNat + p.2.2 := fun q hq i hi hx => by
    have := (hlim _ hx).1
    rw [((h.push.own q hq).2.2.2.2) i hi] at this; exact absurd this (by decide)
  have hpush1 := h.push.keep f1 hbX (fun i hi hx => by
    obtain ⟨x, hx', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [show F m + 272#64 = F m + BitVec.ofNat 64 272 from rfl, off2, toNat_add_ofNat _ _ (by omega)] at a b
    rcases hx' with rfl | rfl | rfl <;> dsimp only at a b <;> omega) fun q _ => hlv1 _
  have hWb : (Boundary.W st1.data).toNat = (F m).toNat - 8 - (stack + 200 + 128) := by
    unfold Boundary.W winBase; rw [toNat_below (by omega), hs1]
  let X : BitVec 64 → Prop := fun a => InRange (F m + BitVec.ofNat 64 296) 24 a ∨ st1.data.dmem.get? a = none ∨
    InRange base size a ∨ InRange (Boundary.W st1.data) (stack + 328) a
  have hF296 : (F m + BitVec.ofNat 64 296).toNat = (F m).toNat + 296 := toNat_add_ofNat _ _ (by omega)
  have hXf : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 296 ∨ 320 ≤ o) → ∀ j < 8, ¬X (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun o ho h1 j hj hx => by
      rcases hx with hx | hx | hx | hx
      · rw [inRange_iff (by omega), hF296, off2, toNat_add_ofNat _ _ (by omega)] at hx; omega
      · have := frame_some hpre (hk.trans hk1) (o := o) (j := j) (by omega); rw [hx] at this
        exact absurd this (by decide)
      · exact word_reg hpre ho j hj hx
      · exact word_low hpre ho (by omega) j hj hx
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
  have hkm1 : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hfresh : ∀ q ∈ Boundary.blocks, ∀ i < q.2, m.dmem.get? (G' q.1 + BitVec.ofNat 64 i) = none :=
    fun q hq i hi => by
      cases hx : m.dmem.get? (G' q.1 + BitVec.ofNat 64 i) with
      | none => rfl
      | some y =>
        have := hkm1 _ (by rw [hx]; rfl); rw [(hbl q hq).2.2.2.2 i hi] at this; exact absurd this (by decide)
  have hpull : (Boundary.pull st1.data) := by
    have e : reg st1.data .rsi = BitVec.ofNat 64 1 := reg_of hm1 a1si
    show (reg st1.data .rsi).toNat % 2 ^ 32 ≠ 0
    rw [e]; decide
  obtain ⟨f21, f22, f23, f24⟩ := hfl.1 hpull
  have hst : (if true then Coord.const (fpcOf m) else Coord.const 1) = Coord.const (G' 24) := by
    show Coord.const (fpcOf m) = _
    rw [f24]; unfold Boundary.stV
    split
    · rw [fpc_eq hpre hfr1 hdx1]
    · rename_i hn; exact absurd hpull hn
  have hbb' := bblocks hG' (b := true) ⟨fun _ => ⟨f21, f22, f23⟩, fun h => absurd h (by decide)⟩ hst
  obtain ⟨hc', hp', hl'⟩ := bhdr hG'
  have e3 : G' 3 = lbOf m := by have := hreg .rdx; simp only [Reg64.idx] at this; rw [this]; exact hdx1
  have e2 : G' 2 = lmOf m := by have := hreg .rcx; simp only [Reg64.idx] at this; rw [this]; exact hcx1
  rw [e3, e2, hdi1] at hbb'
  rw [hdi1] at hc' hp' hl'
  have hXm : ∀ {b : BitVec 64} {n : Nat}, Mapped st1.data.dmem b n → NoWrap b n → Apart b n base size →
      (∀ i < n, m.dmem.get? (b + BitVec.ofNat 64 i) = none) → ∀ i < n, ¬X (b + BitVec.ofNat 64 i) :=
    fun {b} {n} hmb hnb hgb hfb i hi hx => by
      rcases hx with hx | hx | hx | hx
      · obtain ⟨j, hj, he⟩ := in_off' hx
        have := frame_some hpre (d := m.dmem) (fun _ h => h) (o := 296) (j := j) (by omega)
        rw [← he, hfb i hi] at this; exact absurd this (by decide)
      · have := hmb i hi; rw [hx] at this; exact absurd this (by decide)
      · exact not_inRange_of_apart hgb hnb AllocModel.base_nw hi hx
      · rw [inRange_iff (by omega)] at hx
        have := win_some hpre (a := b + BitVec.ofNat 64 i) (by rw [inRange_iff (by omega)]; omega)
        rw [hfb i hi] at this; exact absurd this (by decide)
  have hpush2 := hpush1.keep hf2 (fun q hq i hi => by
      obtain ⟨o1, o2, o3, o4, o5⟩ := hpush1.own q hq
      exact hXm o2 o3 o4 o5 i hi) (fun i hi => by
      rw [show F m + 272#64 = F m + BitVec.ofNat 64 272 from rfl, off2]
      have := hXf (272 + 8 * (i / 8)) (by omega) (.inl (by omega)) (i % 8) (Nat.mod_lt _ (by decide))
      rwa [off2, show 272 + 8 * (i / 8) + i % 8 = 272 + i by omega] at this)
    fun q hq => hlk _ (by
      have := (hpush1.own q hq).2.1 0 (by have := blocks_mem hq; rcases this with h | h | h | h <;> rw [h] <;> decide)
      rw [BitVec.add_zero] at this
      exact fun i hi => by rw [show i = 0 by omega, BitVec.add_zero]; exact this)
  refine .done _ ⟨G', hpc2, ⟨by rw [hsp2, hsp1]; exact BitVec.sub_add_cancel _ _, hcf2,
    (hfr1.trans hf2).mono fun a ha => ha.elim id fun hx => ?_, fun q hq => ?_⟩, fun p hp' => ?_, hpush2,
    ⟨hbb', hc', hp', hl', hnz, fun q hq => ⟨(hbl q hq).1, (hbl q hq).2.1, (hbl q hq).2.2.1, (hbl q hq).2.2.2.1,
      hfresh q hq⟩, hap'⟩, fun q hq q' hq' => ?_, ?_⟩
  · rcases hx with hx | hx | hx | hx
    · refine .inr (.inl ?_)
      rw [inRange_iff (by omega), hF296] at hx
      rw [inRange_iff (by omega)]; omega
    · refine .inr (.inr (.inr ?_))
      cases hy : m.dmem.get? a with
      | none => rfl
      | some y => have := hkm1 a (by rw [hy]; rfl); rw [hx] at this; exact absurd this (by decide)
    · exact .inr (.inr (.inl hx))
    · refine .inr (.inl ?_)
      rw [inRange_iff (by omega), hWb] at hx
      rw [inRange_iff (by omega)]; omega
  · refine (hlk q fun i hi => ?_).trans ((hlv1 q).trans (h.ek.lv q hq))
    rw [show i = 0 by omega, BitVec.add_zero]; exact hkm1 q hq
  · -- The frame words: the end's kept, `log_bytecode` and `log_mem` written.
    have hk2 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ 296 ∨ 320 ≤ o) →
        word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st1.data.dmem (F m + BitVec.ofNat 64 o) :=
      fun o ho h1 => hf2.word (hXf o ho h1)
    simp only [fws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with (rfl | rfl | rfl | rfl) | hp'
    · rw [hk2 224 (by omega) (.inl (by omega))]
      have := of_wsh (WordsAt.walk1 (wsh_of h.fw) hm1 hwf a1ww rfl (avoidE m (by decide)) (by decide))
      exact this (224, outOf m) (by simp [fwsE])
    · rw [hk2 128 (by omega) (.inl (by omega))]
      have := of_wsh (WordsAt.walk1 (wsh_of h.fw) hm1 hwf a1ww rfl (avoidE m (by decide)) (by decide))
      exact this (128, rowsP m) (by simp [fwsE])
    · rw [hk2 72 (by omega) (.inl (by omega)), hw1 72 (by omega), a1w88]; exact h.rbx
    · rw [hk2 232 (by omega) (.inl (by omega)), hw1 232 (by omega), a1w248]; exact h.r14
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp'
      have ht6 : t < 6 := List.mem_range.mp ht
      rw [hk2 (456 + 8 * t) (by omega) (.inr (by omega))]
      have := of_wsh (WordsAt.walk1 (wsh_of h.fw) hm1 hwf a1ww rfl (avoidE m (by decide)) (by decide))
      exact this (456 + 8 * t, BitVec.ofNat 64 (tauOf m t)) (tau_mem m ht6)
  · obtain ⟨-, b2, -, -, -⟩ := hpush1.own q hq
    obtain ⟨-, -, b3', -, f'⟩ := hbl q' hq'
    have hq0 : 0 < q.2 := by rcases blocks_mem hq with h | h | h | h <;> rw [h] <;> decide
    have hq0' : 0 < q'.2 := by rcases blocks_mem hq' with h | h | h | h <;> rw [h] <;> decide
    exact (fresh_ap f' b3' hq0' b2 hq0).symm
  · exact (hcs2 .r15 rfl).trans ((reg_all hm1 a1kp (by simp)).trans h.r15)

end

end X86.Pilot.LayoutOf

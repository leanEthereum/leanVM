module

public import X86.Pilot.LayoutOfEntKit
public import X86.Pilot.LayoutOfEntWalks
import all X86.Pilot.LayoutOfFinWalks
import all X86.Pilot.LayoutOfEntWalks

/-!
# `cpu::layout::layout_of`: to the tables' loop

Back from `boundary_blocks(true)` (41): `count`'s empty header, the table order, to block 5 with the body at table 0
(`stepE41`, to `AtL3 k m 0`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit
open X86.Pilot.LayoutOfFinWalks
open X86.Code.F.Layout_layout_of (code)

@[expose] public section

theorem fws_off2 (m : MachineData) :
    ∀ p ∈ fws m, p.1 = 72 ∨ p.1 = 128 ∨ p.1 = 224 ∨ p.1 = 232 ∨ (456 ≤ p.1 ∧ p.1 + 8 ≤ 504) := by
  intro p hp
  simp only [fws, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hp
  rcases hp with (rfl | rfl | rfl | rfl) | ⟨t, ht, rfl⟩ <;> simp <;> omega

/-- A walk's writes in region 0 off the body's frame words. -/
theorem avoidF (m : MachineData) {lim : List (Nat × Nat × Nat)}
    (hl : lim.all (fun q => q.1 != 0 || decide (q.2.2 ≤ 88) || (decide (96 ≤ q.2.1) && decide (q.2.2 ≤ 144)) ||
      (decide (152 ≤ q.2.1) && decide (q.2.2 ≤ 240)) || (decide (256 ≤ q.2.1) && decide (q.2.2 ≤ 472)) ||
      decide (520 ≤ q.2.1)) = true) :
    wordsAvoid (wsh (fws m)) 0 960 lim = true := by
  refine List.all_eq_true.mpr fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hq' := fws_off2 m q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, List.all_eq_true.mpr fun r hr => ?_⟩
  have := List.all_eq_true.mp hl r hr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this ⊢
  omega

theorem pushOf_zero [XHost] (m : MachineData) : pushOf m 0 = boundary false (lbOf m) (lmOf m) (fpcOf m) := by
  simp [pushOf, pushM]

theorem pullOf_zero [XHost] (m : MachineData) : pullOf m 0 = boundary true (lbOf m) (lmOf m) (fpcOf m) := by
  simp [pullOf, pullM]

theorem countOf_zero [XHost] (m : MachineData) : countOf m 0 = [] := by
  simp [countOf, countM]

variable [XHost] [AllocModel]

/-- **To the tables' loop.** -/
theorem stepE41 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {G G' : Nat → BitVec 64}
    (st : MachineState) (h : B41 k m G G' st) : Eventually (stepX) (AtL3 k m 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hk := h.ek.cf.kept
  let E := Env.ofMachine st.data [(Fb m, 960)] (fun _ => 0) 0
  have hwf : E.WF := wf0 hpre hk
  have hrsp : st.data.regs.get64 .rsp = Fb m + BitVec.ofNat 64 16 := by rw [rsp_fold, h.ek.rsp, fb16]
  have hal := fb_al hpre
  have hm : Match E SF st.data := by match_with using [SF] [hrsp] [hal]
  walk_open hp e41 hwf h.pc hm [] [] as st1 hm1 hc1 hpc1
  ok_split e41_ok with a1kp a1bp a1sp a1r13 a1w336 a1w344 a1w352 a1w464 a1w456 a1w460 a1ww a1rg
  have f1 := frR hm1 hwf a1ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hwG := hpre.wG
  have hbw := AllocModel.base_nw
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold Apart at hwG
  unfold NoWrap at hbw hwn
  have hlim : ∀ a, (∃ p ∈ [((0 : Nat), (336 : Nat), (360 : Nat)), (0, 456, 472)],
      (Fb m).toNat + p.2.1 ≤ a.toNat ∧ a.toNat < (Fb m).toNat + p.2.2) →
      (m.dmem.get? a).isSome ∧ InRange (W m) wN a := fun a ha => by
    refine ⟨lim_some hpre (d0 := m.dmem) (fun _ h => h) (by decide) ha, ?_⟩
    obtain ⟨p, hp', h1, h2⟩ := ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [inRange_iff (by omega)]
    rcases hp' with rfl | rfl <;> dsimp only at h1 h2 <;> omega
  have hlv1 : ∀ x, live st1.data.dmem x = live st.data.dmem x := MallocKit.live_eq f1 fun i hi hx => by
    obtain ⟨p, hp', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [toNat_add_ofNat _ _ (by omega)] at a b
    rcases hp' with rfl | rfl <;> dsimp only at a b <;> omega
  have hfr : ∀ (o : Nat), o + 8 ≤ 944 → (o + 8 ≤ 320 ∨ 344 ≤ o) → (o + 8 ≤ 440 ∨ 456 ≤ o) →
      word st1.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho h1 h2 => f1.word fun i hi hx => by
      obtain ⟨x, hx', a, b⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
      rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
      rcases hx' with rfl | rfl <;> dsimp only at a b <;> omega
  have hw1 : ∀ o, o + 8 ≤ 944 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym e41.S0.mem 0 (o + 16) 8).eval E := fun o ho => by
    rw [← Fb_add]; exact hm1.word hwf (r := 0) (sz := 960) (by rw [a1rg]; rfl) rfl (by omega)
  -- The sides: their blocks fresh at the entry, the frame data memory there.
  have hbX : ∀ {H : Nat → BitVec 64} {v : BitVec 64} {b : Bool}, BSide m H v b st.data.dmem →
      ∀ q ∈ Boundary.blocks, ∀ i < q.2, ¬∃ p ∈ [((0 : Nat), (336 : Nat), (360 : Nat)), (0, 456, 472)],
        (Fb m).toNat + p.2.1 ≤ (H q.1 + BitVec.ofNat 64 i).toNat ∧
        (H q.1 + BitVec.ofNat 64 i).toNat < (Fb m).toNat + p.2.2 := fun hs q hq i hi hx => by
    have := (hlim _ hx).1
    rw [((hs.own q hq).2.2.2.2) i hi] at this; exact absurd this (by decide)
  have hvX : ∀ o, 272 ≤ o → o + 24 ≤ 320 → ∀ i < 24, ¬∃ p ∈ [((0 : Nat), (336 : Nat), (360 : Nat)), (0, 456, 472)],
      (Fb m).toNat + p.2.1 ≤ (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat ∧
      (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat < (Fb m).toNat + p.2.2 := fun o h1 h2 i hi hx => by
    obtain ⟨x, hx', a, b⟩ := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rw [off2, toNat_add_ofNat _ _ (by omega)] at a b
    rcases hx' with rfl | rfl <;> dsimp only at a b <;> omega
  have hP := h.push.keep f1 (hbX h.push) (hvX 272 (by omega) (by omega)) fun q _ => hlv1 _
  have hQ := h.pull.keep f1 (hbX h.pull) (hvX 296 (by omega) (by omega)) fun q _ => hlv1 _
  have hr15 : (Sym.reg .r15).eval E = 0 := h.r15
  have w320 : word st1.data.dmem (F m + 320#64) = 0 := by
    rw [show F m + 320#64 = F m + BitVec.ofNat 64 320 from rfl, hw1 320 (by omega), a1w336]; exact hr15
  have w328 : word st1.data.dmem (F m + 328#64) = 8#64 := by
    rw [show F m + 328#64 = F m + BitVec.ofNat 64 328 from rfl, hw1 328 (by omega), a1w344]; rfl
  have w336 : word st1.data.dmem (F m + 336#64) = 0 := by
    rw [show F m + 336#64 = F m + BitVec.ofNat 64 336 from rfl, hw1 336 (by omega), a1w352]; exact hr15
  have hc : capAt st1.data.dmem (F m + 320#64) = 0 := by unfold capAt; rw [w320]; rfl
  obtain ⟨y1, y2⟩ := yb_yc hP hQ h.ap hc
  have cpy : ∀ {v : BitVec 64} {H : Nat → BitVec 64} {bs : List BlockM},
      BlocksAt st1.data.dmem (YB H) v bs → (∀ a, YB H a → Yc m st1.data.dmem a) →
      BlocksAt st1.data.dmem (Yc m st1.data.dmem) v bs := fun hb hy =>
    ⟨hb.1, fun i hi => BlockAt.keep (X := fun _ => False) (fun _ _ => rfl) (hb.2 i hi) (fun _ _ h => h)
      (fun _ _ h => h) hy⟩
  have hbuf : ∀ {H : Nat → BitVec 64} {v : BitVec 64} {b : Bool}, BSide m H v b st1.data.dmem →
      BufOk m st1.data.dmem v :=
    fun hs => by
      obtain ⟨o1, o2, o3, o4, o5⟩ := hs.own (28, 240) (by simp [Boundary.blocks])
      refine ⟨by rw [hs.len, hs.cap]; exact Nat.le_refl _, by rw [hs.cap]; decide,
        fun h0 => absurd h0 (by rw [hs.cap]; decide), fun _ => ?_⟩
      rw [hs.cap, hs.ptr]
      exact ⟨hs.nz, o1, o2, o3, o4, o5⟩
  have hvh : ∀ v ∈ vH m, v = F m + 272#64 ∨ v = F m + 296#64 ∨ v = F m + 320#64 := by
    intro v hv; simpa [vH] using hv
  have hcf1 : CallFrame m (F m) (ws m) st1.data :=
    cf_unsh (CallFrame.walk1 (cf_sh h.ek.cf) hm1 hwf a1ww rfl (avoid_of (ws_off' m) (by omega) rfl) (by decide))
  refine .done _ ⟨hpc1, by decide, ((reg_of hm1 a1sp).trans (eval_ptr rfl 16)).trans (fb16 m), reg_of hm1 a1bp,
    ((reg_of hm1 a1r13).trans (eval_ptr rfl 176)).trans (Fb_add m 160), hcf1,
    of_wsh (WordsAt.walk1 (wsh_of h.fw) hm1 hwf a1ww rfl (avoidF m (by decide)) (by decide)), fun i hi => ?_,
    ⟨?_, ?_, ?_, fun v hv => ?_, fun v hv v' hv' hne hc1 hc2 => ?_,
      (h.ek.fr.trans f1).mono fun a ha => ha.elim id fun hx => .inr (.inl (hlim a hx).2), hk.trans hk1,
      fun q hq => (hlv1 q).trans (h.ek.lv q hq)⟩⟩
  · rw [← Fb_add m (440 + i), show 440 + i + 16 = 456 + i by omega, hm1.mem 0 (Fb m) 960 rfl (456 + i) (by omega)]
    have fw1 : ∀ j < 4, findWrite 0 (456 + j) e41.S0.mem = some (.lit 50462976, j) := by decide +kernel
    have fw2 : ∀ j < 2, findWrite 0 (460 + j) e41.S0.mem = some (.lit 1284, j) := by decide +kernel
    unfold memByte
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [fw1 0 (by omega)]; exact congrArg some (by decide : byteOf (BitVec.ofNat 64 50462976) 0 = UInt8.ofNat 0)
    · rw [fw1 1 (by omega)]; exact congrArg some (by decide : byteOf (BitVec.ofNat 64 50462976) 1 = UInt8.ofNat 1)
    · rw [fw1 2 (by omega)]; exact congrArg some (by decide : byteOf (BitVec.ofNat 64 50462976) 2 = UInt8.ofNat 2)
    · rw [fw1 3 (by omega)]; exact congrArg some (by decide : byteOf (BitVec.ofNat 64 50462976) 3 = UInt8.ofNat 3)
    · rw [show 456 + 4 = 460 + 0 from rfl, fw2 0 (by omega)]
      exact congrArg some (by decide : byteOf (BitVec.ofNat 64 1284) 0 = UInt8.ofNat 4)
    · rw [show 456 + 5 = 460 + 1 from rfl, fw2 1 (by omega)]
      exact congrArg some (by decide : byteOf (BitVec.ofNat 64 1284) 1 = UInt8.ofNat 5)
  · rw [pushOf_zero]; exact cpy hP.blks y1
  · rw [pullOf_zero]; exact cpy hQ.blks y2
  · rw [countOf_zero]
    refine ⟨?_, fun i hi => absurd hi (by simp)⟩
    have e16 : F m + 320#64 + BitVec.ofNat 64 16 = F m + 336#64 := by rw [off2]
    unfold lenAt
    rw [e16, w336]; rfl
  · rcases hvh v hv with rfl | rfl | rfl
    · exact hbuf hP
    · exact hbuf hQ
    · have e16 : F m + 320#64 + BitVec.ofNat 64 16 = F m + 336#64 := by rw [off2]
      have e8 : F m + 320#64 + BitVec.ofNat 64 8 = F m + 328#64 := by rw [off2]
      have hl0 : lenAt st1.data.dmem (F m + 320#64) = 0 := by unfold lenAt; rw [e16, w336]; rfl
      refine ⟨by rw [hl0, hc]; exact Nat.le_refl _, by rw [hc]; decide, fun _ => ?_, fun h0 => absurd hc h0⟩
      unfold PushKit.ptrAt
      rw [e8, w328]
  · have hcc : ∀ {v : BitVec 64}, v ∈ vH m → capAt st1.data.dmem v ≠ 0 → v = F m + 272#64 ∨ v = F m + 296#64 :=
      fun hv hc' => by
        rcases hvh _ hv with h' | h' | h'
        · exact .inl h'
        · exact .inr h'
        · rw [h'] at hc'; exact absurd hc hc'
    obtain ⟨-, -, a3, -, -⟩ := hP.own (28, 240) (by simp [Boundary.blocks])
    have hpq := h.ap (28, 240) (by simp [Boundary.blocks]) (28, 240) (by simp [Boundary.blocks])
    rcases hcc hv hc1 with rfl | rfl <;> rcases hcc hv' hc2 with rfl | rfl
    · exact absurd rfl hne
    · rw [hP.cap, hP.ptr, hQ.cap, hQ.ptr]; exact hpq
    · rw [hP.cap, hP.ptr, hQ.cap, hQ.ptr]; exact hpq.symm
    · exact absurd rfl hne

end

end X86.Pilot.LayoutOf

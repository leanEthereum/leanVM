module

public import X86.Pilot.DRdFoldKit

/-!
# `round`: a table's fold (`multilinear::fold`)

`fold_step`: from the call `fold(B + 80, v.ptr, v.len, 1, c)` (`c` the sampled challenge) 8 above the frame, with
`v`'s entry block among the layout's blocks and its bytes as at the entry: the result's header in the frame's 80
(`OutAt`), its block added to the layout, the frame, `Dty` and every other data byte outside the registry, `out` and
the stack below the frame's 16 kept. `G_SPILL`'s copy apart from the registry is a hypothesis (`round`'s `Pre` does
not state it).
-/

namespace X86.Pilot.DRd

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)
open X86.Pilot.DRd.F2

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

namespace F2

/-- A vector's entry block. -/
theorem blk_eq (hpre : Pre K m) {v : BitVec 64} (hv : v ∈ hdrs m) (hn2 : 2 ≤ lenAt m.dmem v) :
    blkR m.dmem v 16 = (ptrAt m.dmem v, capAt m.dmem v * 16) := by
  have hV := hpre.rd.vec v hv
  have := hV.le
  unfold blkR blkAt
  rw [ite_eq_right (show ¬capAt m.dmem v = 0 by omega)]

/-- **`fold`'s precondition** at the call. -/
theorem fold_pre (hpre : Pre K m) (hTG : Apart MlFold.T 16 base size) {d : MachineData} {ps : List (BitVec 64 × Nat)}
    {v : BitVec 64} (hv : v ∈ hdrs m) (hb : blkR m.dmem v 16 ∈ ps) (hn2 : 2 ≤ lenAt m.dmem v)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) (hdi : reg d .rdi = B m + BitVec.ofNat 64 80)
    (hsi : reg d .rsi = ptrAt m.dmem v) (hdx : (reg d .rdx).toNat = lenAt m.dmem v) (hcx : reg d .rcx = 1)
    (hdf : d.df = m.df) (hdty : SameOutside m.dmem d.dmem (Dty K m)) (hlay : Lay K m d.dmem ps) : MlFold.Pre d := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hspN : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hW : (MallocKit.W 144 d).toNat = (B m).toNat + 8 - (stack + 144) := by
    unfold MallocKit.W; rw [toNat_below (by omega), hspN]
  have hWm := hlay.fx (W K m, stack + K + 8) (by simp [Fx])
  dsimp only at hWm
  have hWn := hWm.2
  unfold NoWrap at hWn
  have hWG := hpre.rd.stk.wG
  have hV := hpre.rd.vec v hv
  have hle := hV.le
  have hco := hV.capOk
  obtain ⟨-, -, -, hpn, hpg, -⟩ := hV.own (by omega)
  have hbe := blk_eq hpre hv hn2
  have hbm := hlay.map _ hb
  rw [hbe] at hbm
  have hsep : Apart (W K m) (stack + K + 8) (ptrAt m.dmem v) (capAt m.dmem v * 16) := by
    have := lay_blk_sep hlay (a := (W K m, stack + K + 8)) (by simp [Fx]) hb
    rw [hbe] at this
    exact this (by show stack + K + 8 ≠ 0; omega) (by show capAt m.dmem v * 16 ≠ 0; omega)
  have hTw : Apart MlFold.T 16 (W K m) (stack + K + 8) :=
    ADEqT.apart_img lcpi298 (by decide) (by decide) hpre.rd.imgSep (r := (W K m, stack + K + 8)) (by simp) hWm.2
      (by show 0 < stack + K + 8; omega)
  have hO : (B m + BitVec.ofNat 64 80).toNat = (B m).toNat + 80 := toNat_add_ofNat _ _ (by omega)
  have e1 : MlFold.tabOf d = ptrAt m.dmem v := hsi
  have e2 : MlFold.nOf d = lenAt m.dmem v := hdx
  have e3 : MlFold.outOf d = B m + BitVec.ofNat 64 80 := hdi
  have hpn' := hpn
  unfold NoWrap at hpn'
  unfold Apart at hsep hWG hpg hTw
  refine ⟨⟨by rw [hspN]; omega, ?_, ?_, ?_, hdf.trans hpre.rd.stk.df⟩, img_dty hpre hdty,
    by show 1 ≤ (reg d .rcx).toNat; rw [hcx]; decide, by show 32 * (reg d .rcx).toNat < 2 ^ 64; rw [hcx]; decide,
    by rw [e2]; omega, by rw [e1, e2]; exact hbm.1.mono (by omega), by rw [e1, e2]; exact hbm.2.mono (by omega),
    by rw [e1, e2]; unfold Apart; rw [hW]; omega, by rw [e1, e2]; unfold Apart; omega,
    ?_, ?_, by rw [e3]; unfold Apart; rw [hO, hW]; omega, by rw [e3]; unfold Apart; rw [hO]; omega,
    by rw [e3, e1, e2]; unfold Apart; rw [hO]; omega, (hpre.rd.tbl ".LCPI.Leaves_4f5325c5.5" (by simp)).1,
    (hpre.rd.tbl ".LCPI.Leaves_4f5325c5.5" (by simp)).2, by unfold Apart; rw [hW]; omega, hTG⟩
  · exact (part_ok hWm.1 hWm.2 (Kept.refl _) (b := MallocKit.W 144 d) (n := stack + 144 + 8) (by rw [hW]; omega)
      (by rw [hW]; omega)).1
  · exact (part_ok hWm.1 hWm.2 (Kept.refl _) (b := MallocKit.W 144 d) (n := stack + 144 + 8) (by rw [hW]; omega)
      (by rw [hW]; omega)).2
  · unfold Apart; rw [hW]; omega
  · rw [e3]
    exact (part_ok hWm.1 hWm.2 (Kept.refl _) (b := B m + BitVec.ofNat 64 80) (n := 24) (by rw [hO]; omega)
      (by rw [hO]; omega)).1
  · rw [e3]
    exact (part_ok hWm.1 hWm.2 (Kept.refl _) (b := B m + BitVec.ofNat 64 80) (n := 24) (by rw [hO]; omega)
      (by rw [hO]; omega)).2

/-- `fold`'s written bytes: `out`, bytes not data memory, the registry, the stack below the frame's 8. -/
theorem fold_x (hpre : Pre K m) {d : MachineData} {d' : DataMem} (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    {blk : BitVec 64}
    {n : Nat} (hfr : Fresh d.dmem d' blk n) {q : BitVec 64}
    (hq : InRange (B m + BitVec.ofNat 64 80) 24 q ∨ InRange blk n q ∨ InRange base size q ∨
      InRange (MallocKit.W 144 d) (stack + 144) q) :
    InRange (B m + BitVec.ofNat 64 80) 24 q ∨ d.dmem.get? q = none ∨ InRange base size q ∨
      ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 8) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hspN : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hW : (MallocKit.W 144 d).toNat = (B m).toNat + 8 - (stack + 144) := by
    unfold MallocKit.W; rw [toNat_below (by omega), hspN]
  rcases hq with h | h | h | h
  · exact .inl h
  · refine .inr (.inl ?_)
    have e : blk + BitVec.ofNat 64 (q - blk).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← e]
    exact hfr.2.1 _ h
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ?_))
    rw [inRange_iff (by rw [hW]; omega), hW] at h
    omega

/-- The stack window's bytes above the frame's 8, outside `out`, miss `fold`'s writes. -/
theorem fold_notX (hpre : Pre K m) {d : MachineData} {d' : DataMem} {ps : List (BitVec 64 × Nat)}
    (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    (hlay : Lay K m d.dmem ps) {blk : BitVec 64} {n : Nat} (hfr : Fresh d.dmem d' blk n) {q : BitVec 64}
    (h1 : (W K m).toNat ≤ q.toNat) (h2 : q.toNat < (B m).toNat + 160) (h3 : (B m).toNat + 8 ≤ q.toNat)
    (h4 : ¬InRange (B m + BitVec.ofNat 64 80) 24 q) :
    ¬(InRange (B m + BitVec.ofNat 64 80) 24 q ∨ InRange blk n q ∨ InRange base size q ∨
      InRange (MallocKit.W 144 d) (stack + 144) q) := fun hx => by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hWm := hlay.fx (W K m, stack + K + 8) (by simp [Fx])
  dsimp only at hWm
  have hWn := hWm.2
  unfold NoWrap at hWn
  have hWG := hpre.rd.stk.wG
  unfold Apart at hWG
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  rcases fold_x hpre hsp hfr hx with h | h | h | h
  · exact h4 h
  · have := inRange_get (q := q) hWm.1 (by rw [inRange_iff hWn]; omega)
    rw [h] at this
    exact absurd this (by decide)
  · rw [inRange_iff b0] at h
    omega
  · omega

/-- **Back from `fold`**: its result as the round's facts. -/
theorem fold_post (hpre : Pre K m) {d d2 : MachineData} {ps : List (BitVec 64 × Nat)} {v : BitVec 64}
    (hv : v ∈ hdrs m) (hn2 : 2 ≤ lenAt m.dmem v)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) (hdi : reg d .rdi = B m + BitVec.ofNat 64 80)
    (hsi : reg d .rsi = ptrAt m.dmem v) (hdx : (reg d .rdx).toNat = lenAt m.dmem v) (hcx : reg d .rcx = 1)
    (h8 : reg d .r8 = ADModel.lo (smp m).2) (h9 : reg d .r9 = ADModel.hi (smp m).2)
    (hcf : CallFrameOut m (B m) (ws m) (InAny (blks m)) d) (hdty : SameOutside m.dmem d.dmem (Dty K m))
    (hlay : Lay K m d.dmem ps) (hut : UT m d.dmem [blkR m.dmem v 16]) (hq : MlFold.Post d d2) {G : Prop}
    (cont : CallFrameOut m (B m) (ws m) (InAny (blks m)) d2 → SameOutside m.dmem d2.dmem (Dty K m) →
      Lay K m d2.dmem (ps ++ [outB m d2.dmem v]) → OutAt m d2.dmem v →
      (∀ q, (d.dmem.get? q).isSome → ¬InRange base size q → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
        ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → d2.dmem.get? q = d.dmem.get? q) →
      (∀ q, q ≠ (outB m d2.dmem v).1 → live d2.dmem q = live d.dmem q) → Kept d.dmem d2.dmem →
      (∀ r, calleeSaved r = true → d2.regs.get64 r = d.regs.get64 r) → G) : G := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hV := hpre.rd.vec v hv
  have hle := hV.le
  have hbe := blk_eq hpre hv hn2
  have e1 : MlFold.tabOf d = ptrAt m.dmem v := hsi
  have e2 : MlFold.nOf d = lenAt m.dmem v := hdx
  have e3 : MlFold.outOf d = B m + BitVec.ofNat 64 80 := hdi
  have e4 : MlFold.wOf d = 1 := by show (reg d .rcx).toNat = 1; rw [hcx]; rfl
  have eC : MlFold.capOf d = lenAt m.dmem v / 2 := by unfold MlFold.capOf; rw [e2]
  have eL : MlFold.lenOf d = lenAt m.dmem v / 2 := by
    unfold MlFold.lenOf MlFold.pairsOf; rw [e2, e4, Nat.mul_one, Nat.mul_one]
  have e88 : MlFold.outOf d + BitVec.ofNat 64 8 = B m + BitVec.ofNat 64 88 := by rw [e3, BitVec.add_assoc]; rfl
  have e96 : MlFold.outOf d + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 96 := by rw [e3, BitVec.add_assoc]; rfl
  have hsz : 16 * (lenAt m.dmem v / 2) = lenAt m.dmem v / 2 * 16 := Nat.mul_comm _ _
  obtain ⟨hc, hl, hh, hdn, hfr, hsv⟩ := hq
  rw [e3, eC] at hc
  rw [e96, eL] at hl
  rw [e88, eL] at hdn
  rw [e88, e3, eC, hsz] at hfr
  have h1 := hh.h1
  rw [eC, e88, hsz] at h1
  obtain ⟨hb0, -, hF, hA⟩ := h1 (by omega)
  have hut' := hut _ (List.mem_singleton_self _)
  rw [hbe] at hut'
  have hte : ∀ o, o + 8 ≤ 16 * lenAt m.dmem v → word d.dmem (ptrAt m.dmem v + BitVec.ofNat 64 o) =
      word m.dmem (ptrAt m.dmem v + BitVec.ofNat 64 o) := fun o ho => word_congr fun j hj => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hut' (o + j) (by omega)
  have hel : elV d2.dmem (word d2.dmem (B m + BitVec.ofNat 64 88)) (lenAt m.dmem v / 2) =
      foldT gS (vecV m.dmem v) (smp m).2 := by
    refine fold_el fun q hq => ?_
    obtain ⟨a1, a2⟩ := hdn q hq
    have hf : MlFold.foldE d q = MlFold.interp (ADModel.lo (smp m).2) (ADModel.hi (smp m).2)
        (word m.dmem (ptrAt m.dmem v + BitVec.ofNat 64 (16 * (2 * q))))
        (word m.dmem (ptrAt m.dmem v + BitVec.ofNat 64 (16 * (2 * q) + 8)))
        (word m.dmem (ptrAt m.dmem v + BitVec.ofNat 64 (16 * (2 * q + 1))))
        (word m.dmem (ptrAt m.dmem v + BitVec.ofNat 64 (16 * (2 * q + 1) + 8))) := by
      unfold MlFold.foldE MlFold.loIx MlFold.tabW
      rw [show MlFold.t0Of d = _ from h8, show MlFold.t1Of d = _ from h9, e4, e1]
      simp only [Nat.mul_one, Nat.div_one, Nat.mod_one, Nat.add_zero, Nat.mul_zero]
      rw [hte _ (by omega), hte _ (by omega), hte _ (by omega), hte _ (by omega)]
    rw [hf] at a1 a2
    exact ⟨a1, a2⟩
  have hX : ∀ q, (InRange (B m + BitVec.ofNat 64 80) 24 q ∨
      InRange (word d2.dmem (B m + BitVec.ofNat 64 88)) (lenAt m.dmem v / 2 * 16) q ∨ InRange base size q ∨
      InRange (MallocKit.W 144 d) (stack + 144) q) →
      InRange (B m + BitVec.ofNat 64 80) 24 q ∨ d.dmem.get? q = none ∨ InRange base size q ∨
        ((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 8) := fun q hx => fold_x hpre hsp hF hx
  have hO : (B m + BitVec.ofNat 64 80).toNat = (B m).toNat + 80 := toNat_add_ofNat _ _ (by omega)
  have hWn := hpre.rd.stk.wNw
  unfold NoWrap at hWn
  refine cont ⟨hcf.words.keep hfr fun p hp j hj hx => ?_, hsv.2.2.trans hcf.df,
      fun q h1 h2 => hsv.2.1 q (hcf.kept q h1 h2)⟩ ((hdty.trans hfr).mono fun q hq => ?_)
    (hlay.add hcf.kept (r := outB m d2.dmem v) (by show 0 < lenAt m.dmem v / 2 * 16; omega) hF.1 hF.2.2.1
      hF.2.2.2 hF.2.1 hsv.2.1 hA.2 hA.1) ⟨hc, hl, hb0, hel, hF.2.2.2⟩ (fun q h1 h2 h3 h4 => hfr q fun hx => ?_) hA.2
    hsv.2.1 hsv.1
  · have ho : 32 ≤ p.1 ∧ p.1 ≤ 152 ∧ (p.1 + 8 ≤ 80 ∨ 104 ≤ p.1) := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ha : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    refine fold_notX hpre hsp hlay hF (by rw [ha]; omega) (by rw [ha]; omega) (by rw [ha]; omega) ?_ hx
    rw [inRange_iff (by rw [hO]; omega), hO, ha]
    omega
  · rcases hq with hq | hq
    · exact hq
    rcases hX q hq with h | h | h | h
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      rw [inRange_iff (by omega)]
      rw [inRange_iff (by rw [hO]; omega), hO] at h
      omega
    · by_cases hb' : InAny (blks m) q
      · exact .inr (.inr (.inl hb'))
      · refine .inr (.inr (.inr (.inr (.inr ?_))))
        cases hmq : m.dmem.get? q with
        | none => rfl
        | some _ =>
          have := hcf.kept q hb' (by rw [hmq]; rfl)
          rw [h] at this
          exact absurd this (by decide)
    · exact .inr (.inr (.inr (.inl h)))
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      rw [inRange_iff (by omega)]
      omega
  · rcases hX q hx with h | h | h | h
    · exact h3 h
    · rw [h] at h1
      exact absurd h1 (by decide)
    · exact h2 h
    · exact h4 ⟨h.1, by omega⟩

end F2

/-- **`fold(v)`** from a call leaf 8 above the frame: `OutAt`, the new block added to the layout, the frame and
`Dty` kept, every data byte outside the registry, `out` and the stack below the frame's 16 kept. -/
theorem fold_step {kk i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop}
    {ps : List (BitVec 64 × Nat)} {v : BitVec 64} (hpre : Pre K m) (hTG : Apart MlFold.T 16 base size)
    (hcl : Calls) (hpc : Stop.Ok env kk st (.call X86.Code.F.Multilinear_fold_85cb3a14.sym i)) (hv : v ∈ hdrs m)
    (hb : blkR m.dmem v 16 ∈ ps) (hn2 : 2 ≤ lenAt m.dmem v) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : reg st.data .rdi = B m + BitVec.ofNat 64 80) (hsi : reg st.data .rsi = ptrAt m.dmem v)
    (hdx : (reg st.data .rdx).toNat = lenAt m.dmem v) (hcx : reg st.data .rcx = 1)
    (h8 : reg st.data .r8 = ADModel.lo (smp m).2) (h9 : reg st.data .r9 = ADModel.hi (smp m).2)
    (hcf : CallFrameOut m (B m) (ws m) (InAny (blks m)) st.data) (hdty : SameOutside m.dmem st.data.dmem (Dty K m))
    (hlay : Lay K m st.data.dmem ps) (hut : UT m st.data.dmem [blkR m.dmem v 16])
    (cont : ∀ st2 : MachineState, st2.pc = Host.addrOf (kk + i) → rspOf st2.data = B m + BitVec.ofNat 64 16 →
      CallFrameOut m (B m) (ws m) (InAny (blks m)) st2.data → SameOutside m.dmem st2.data.dmem (Dty K m) →
      Lay K m st2.data.dmem (ps ++ [outB m st2.data.dmem v]) → OutAt m st2.data.dmem v →
      (∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
        ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → st2.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, q ≠ (outB m st2.data.dmem v).1 → live st2.data.dmem q = live st.data.dmem q) →
      Kept st.data.dmem st2.data.dmem →
      (∀ r, calleeSaved r = true → st2.data.regs.get64 r = st.data.regs.get64 r) → Eventually stepX R st2) :
    Eventually stepX R st := by
  have hP := F2.fold_pre hpre hTG hv hb hn2 hsp hdi hsi hdx hcx hcf.df hdty hlay
  refine call_leaf hpc hcl.fo hP fun st2 hpc2 hsp2 hq => ?_
  have hsp2' : rspOf st2.data = B m + BitVec.ofNat 64 16 := by rw [hsp2, hsp, ← add_ofNat_add]
  exact F2.fold_post hpre hv hn2 hsp hdi hsi hdx hcx h8 h9 hcf hdty hlay hut hq (cont st2 hpc2 hsp2')

end

end

end X86.Pilot.DRd

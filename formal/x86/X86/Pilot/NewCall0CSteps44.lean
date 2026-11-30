module

public import X86.Pilot.NewCall0CSteps43
public import X86.Pilot.NewCall0CLoTm
import all X86.Pilot.NewCall0CW1932
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: `[push, pull, count].map(leaf::layout)` (1946)

`s1946`: the layout's three `Vec<Block>`s as slices to frame 1184..1232, `try_map(&frame 2256, &frame 1184)`
(`tm_call`, under `TmPostS`), to 1957 with the summary (`GM`), the copy, the layout as `layout_of` returned it
(off `LoX`), the machine at the call (`TmIn`) and the three `leaf::Layout`s at frame 2256. `gmok_of`: `gsok_of` for
`GM`; `slice_ok`: a `Vec<Block>` the layout owns as `try_map`'s precondition reads it.
-/

namespace X86.Pilot.NewCall0CSteps44

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1932 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps39 X86.Pilot.NewCall0CSteps43

@[expose] public section

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A `Vec<Block>` the layout owns** (`VOwn` at `layout_of`'s return `d1`), as `try_map` reads it in `d`: memory
as at `d1` off `LoX`. -/
theorem slice_ok (hpre : Pre m) (hk0 : Kept m.dmem d0) {m1 : MachineData} (hkm1 : Kept d0 m1.dmem)
    {d1 d : DataMem} {v : BitVec 64} (hv : LayoutOf.VOwn m1 d1 v 80) (hfr : SameOutside d1 d (LoX m d1)) :
    8 * lenAt d1 v ≤ TmWalks.K ∧ Mapped d (ptrAt d1 v) (80 * lenAt d1 v) ∧ NoWrap (ptrAt d1 v) (80 * lenAt d1 v) ∧
      (lenAt d1 v ≠ 0 → Apart (ptrAt d1 v) (80 * lenAt d1 v) base size) ∧
      (lenAt d1 v ≠ 0 → ∀ j < 80 * lenAt d1 v, d0.get? (ptrAt d1 v + BitVec.ofNat 64 j) = none) := by
  obtain ⟨g0, -, g2, g3, g4, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hKK : TmWalks.K = 9223372036854775800 := rfl
  obtain ⟨hle, hcap, h0, hnz⟩ := hv
  by_cases hc : capAt d1 v = 0
  · have hn : lenAt d1 v = 0 := by omega
    rw [hn]
    have := (ptrAt d1 v).isLt
    exact ⟨by omega, fun j hj => absurd hj (by omega), by unfold NoWrap; omega, fun h => absurd rfl h,
      fun h => absurd rfl h⟩
  obtain ⟨-, -, hM, hN, hG, hF⟩ := hnz hc
  have hN' := hN
  have hG' := hG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hN' hbn
  unfold Apart at hG'
  have hz : Mapped m1.dmem (Z m) (stack + KS + 8) := hpre.kMap.of_kept (hk0.trans hkm1)
  have nx : ∀ j < capAt d1 v * 80, ¬LoX m d1 (ptrAt d1 v + BitVec.ofNat 64 j) := fun j hj hx => by
    have e : (ptrAt d1 v + BitVec.ofNat 64 j).toNat = (ptrAt d1 v).toNat + j := toNat_add_ofNat _ _ (by omega)
    have hf := hF j hj
    rcases hx with h | h | h | h
    · have := STKAt.mapped_in (a := ptrAt d1 v + BitVec.ofNat 64 j) hz
        (by rw [inRange_iff g4]; omega_only [h, g0, g2, g3, hK])
      rw [hf] at this
      exact absurd this (by decide)
    · have := STKAt.mapped_in (a := ptrAt d1 v + BitVec.ofNat 64 j) hz
        (by rw [inRange_iff g4]; omega_only [h, g0, g2, g3, hK])
      rw [hf] at this
      exact absurd this (by decide)
    · rw [inRange_iff hbn, e] at h
      omega
    · have := hM j hj
      rw [h] at this
      exact absurd this (by decide)
  refine ⟨by omega, fun j hj => ?_, by unfold NoWrap; omega, fun _ => by unfold Apart; omega,
    fun _ j hj => TryMap.noneOfKept hkm1 (hF j (by omega))⟩
  rw [hfr _ (nx j (by omega))]
  exact hM j (by omega)

variable [XHost]

/-- **`gsok_of` for `GM`**. -/
theorem gmok_of (hpre : Pre m) (hk0 : Kept m.dmem d0) {pt : List E} {d : DataMem}
    (hkm : Kept m.dmem d) (h : GM m i d0 pt d) {q : BitVec 64}
    (hq : d.get? q = none ∨ InRange base size q ∨
      ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        ¬((R m).toNat + 40 ≤ q.toNat ∧ q.toNat < (R m).toNat + 48 ∨ (R m).toNat + 56 ≤ q.toNat ∧
    q.toNat < (R m).toNat + 72) ∧
        ¬((R m).toNat + 336 ≤ q.toNat ∧ q.toNat < (R m).toNat + 400))) : GSok m d q := by
  obtain ⟨g0, -, g2, g3, g4, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have kG := hpre.kG
  unfold Apart at kG
  have hbn := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbn
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hnR' := hnR
  unfold NoWrap at hnR'
  have fz : ∀ {p : BitVec 64} {n : Nat}, (∀ j < n, d0.get? (p + BitVec.ofNat 64 j) = none) → InRange p n q →
      ¬((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392) := fun hf hin hz => by
    have hzq : InRange (Z m) (stack + KS + 8) q := by
      rw [inRange_iff g4]
      omega
    have := STKAt.mapped_in (hpre.kMap.of_kept hk0) hzq
    rw [fresh_at hf hin] at this
    exact absurd this (by decide)
  have rgo : ∀ {p : BitVec 64} {n : Nat}, NoWrap p n → Apart p n base size → InRange base size q →
      ¬InRange p n q := fun hnw ha hb hin => by
    unfold NoWrap at hnw
    unfold Apart at ha
    rw [inRange_iff hbn] at hb
    rw [inRange_iff hnw] at hin
    omega
  rcases hq with hq | hq | hq
  · have nm : ∀ {b : BitVec 64} {n : Nat}, Mapped d b n → ¬InRange b n q := fun hM hin => by
      have := STKAt.mapped_in hM hin
      rw [hq] at this
      exact absurd this (by decide)
    refine ⟨fun hc => nm hmR (by rw [inRange_iff hnR']; omega), fun hc => nm hmR (by rw [inRange_iff hnR']; omega),
      fun h0 => nm (h.vg.blk h0).map, nm h.blk.map⟩
  · have hq' := hq
    rw [inRange_iff hbn] at hq'
    refine ⟨fun hc => by omega_only [hc, hq', kG, g0, g2, g3, hK],
      fun hc => by omega_only [hc, hq', kG, g0, g2, g3, hK],
      fun h0 => rgo (h.vg.blk h0).nw (h.vg.blk h0).rg hq, rgo h.blk.nw h.blk.rg hq⟩
  · exact ⟨hq.2.2.1, hq.2.2.2, fun h0 hin => fz (h.vg.blk h0).fresh hin ⟨hq.1, hq.2.1⟩,
      fun hin => fz h.blk.fresh hin ⟨hq.1, hq.2.1⟩⟩


omit [XHost] in
/-- A byte `try_map` may change misses the copy (`CVok`). -/
theorem cvok_tm (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {pt : List E} {c : Nat} {d : DataMem}
    (hmR : Mapped d (R m) 3392) (hcv : CV m d0 pt c d) {q : BitVec 64} (hq : TmY m d q) : CVok m c d q := by
  obtain ⟨g0, -, g2, g3, g4, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hfr : ∀ q, (Z m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → c ≠ 0 →
      ¬InRange (word d (vA m 96)) (c * 16) q := fun q h1 h2 h0 hin =>
    fresh_Z hpre hB (hcv.blk h0).fresh hin ⟨h1, h2⟩
  rcases hq with h | h | h | h
  · exact ⟨by omega, by omega, hfr q h.1 (by omega)⟩
  · exact ⟨by omega, by omega, hfr q (by omega_only [h, g0, g2, g3, hK]) (by omega)⟩
  · have hn := nin_fr hpre hmR (.inl h)
    refine ⟨by omega, by omega, fun h0 hin => ?_⟩
    have hF := hcv.blk h0
    have hnw := hF.nw
    have hrg := hF.rg
    have hbn := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hnw hbn
    unfold Apart at hrg
    rw [inRange_iff hnw] at hin
    rw [inRange_iff hbn] at h
    omega
  · have hn := nin_fr hpre hmR (.inr h)
    refine ⟨by omega, by omega, fun h0 hin => ?_⟩
    have := STKAt.mapped_in (hcv.blk h0).map hin
    rw [h] at this
    exact absurd this (by decide)

/-- **From 1946**: the slices to frame 1184, `try_map`, to 1957. -/
theorem s1946 {k : Nat} (hp : Placed code k)
    (htm : Spec (Labels.label X86.Code.F.Try_map.sym) TryMap.Pre TmPostS) : S1946 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨pt, c, m1, d1, hG, hV, h15, hLo, hQ, hLK⟩ := hX.lo
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  have hkm1 : Kept m.dmem m1.dmem := hX.cb.k0.trans hLo.kp
  have hQ' := hQ
  obtain ⟨-, -, -, -, -, -, -, -, hown, -, -, hsv1⟩ := hQ'
  have hkd1 : Kept m.dmem d1.dmem := hkm1.trans hsv1.2.1
  have hmR1 : Mapped d1.dmem (R m) 3392 := (mapR hpre hkd1).1
  have kw : ∀ o, 1232 ≤ o → o + 8 ≤ 1440 → word st.data.dmem (vA m o) = word d1.dmem (vA m o) := fun o h1 h2 =>
    fw_keep hpre hLK (by omega) fun q hq => by
      rcases hq with h | h | h | h
      · omega
      · omega
      · have := nin_fr hpre hmR1 (.inl h)
        omega
      · have := nin_fr hpre hmR1 (.inr h)
        omega
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1957)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1946c st.data := by
    have h0' : Match E (init [3392] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1946c_ok with kp0 bx0 r120 si0 di0 sp0 ra0 y1184 y1192 y1200 y1208 y1216 y1224 rg0 ww0
  walk_open hp w1946c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hw => by
    have := inLim_two hw
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hr0 : w1946c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
  have w1 : ∀ a b, a + 8 ≤ 3392 → loadSym w1946c.S0.mem 0 a 8 = .load 0 b 8 → b + 8 ≤ 3392 → 1232 ≤ b →
      b + 8 ≤ 1440 → word st1.data.dmem (vA m a) = word d1.dmem (vA m b) := fun a b h1 hl h2 h3 h4 => by
    rw [show vA m a = R m + BitVec.ofNat 64 a from rfl, Sym.Match.word hm1 hwf hr0 rfl h1, hl]
    exact (load_eq (r := 0) rfl hmR h2).trans (kw b h3 h4)
  have ha : TryMap.arrOf st1.data = vA m 1184 := (reg_of hm1 si0).trans (eval_ptr rfl 1184)
  have hbp : ∀ t < 3, TryMap.bpT st1.data t = ptrAt d1.dmem (vA m (1232 + 24 * t)) ∧
      TryMap.nW st1.data t = word d1.dmem (vA m (1232 + 24 * t + 16)) := by
    intro t ht
    unfold TryMap.bpT TryMap.nW PushKit.ptrAt
    rw [ha]
    simp only [vA_add]
    match t, ht with
    | 0, _ => exact ⟨w1 1184 1240 (by decide) y1184 (by decide) (by decide) (by decide),
        w1 1192 1248 (by decide) y1192 (by decide) (by decide) (by decide)⟩
    | 1, _ => exact ⟨w1 1200 1264 (by decide) y1200 (by decide) (by decide) (by decide),
        w1 1208 1272 (by decide) y1208 (by decide) (by decide) (by decide)⟩
    | 2, _ => exact ⟨w1 1216 1288 (by decide) y1216 (by decide) (by decide) (by decide),
        w1 1224 1296 (by decide) y1224 (by decide) (by decide) (by decide)⟩
  have hsl : ∀ t < 3, TryMap.bpT st1.data t = ptrAt d1.dmem (vA m (1232 + 24 * t)) ∧
      TryMap.nT st1.data t = lenAt d1.dmem (vA m (1232 + 24 * t)) := fun t ht =>
    ⟨(hbp t ht).1, by unfold TryMap.nT lenAt; rw [(hbp t ht).2, vA_add]⟩
  have hvo : ∀ t < 3, LayoutOf.VOwn m1 d1.dmem (vA m (1232 + 24 * t)) 80 := fun t ht => by
    match t, ht with
    | 0, _ =>
      have e : vA m (1232 + 24 * 0) = LayoutOf.outOf m1 := hLo.out.symm
      rw [e]
      exact hown.1 _ List.mem_cons_self
    | 1, _ =>
      have e : vA m (1232 + 24 * 1) = LayoutOf.outOf m1 + 24#64 := by rw [hLo.out, vA_add]
      rw [e]
      exact hown.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
    | 2, _ =>
      have e : vA m (1232 + 24 * 2) = LayoutOf.outOf m1 + 48#64 := by rw [hLo.out, vA_add]
      rw [e]
      exact hown.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hLK1 : SameOutside d1.dmem st1.data.dmem (LoX m d1.dmem) := (hLK.trans hf1).mono fun q hq =>
    hq.elim id fun h => by
      have := inLim_two h
      exact .inl ⟨by omega_only [this, g0, g2, g3, hK], by omega⟩
  have so := fun t (ht : t < 3) => slice_ok hpre hX.cb.k0 hLo.kp (hvo t ht) hLK1
  have hkm1' : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hmRs1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre hkm1').1
  have hGM0 := hG.toM
  have hGM1 := hGM0.keep hpre hf1 (fun q hq => gmok_of hpre hX.cb.k0 hkm hGM0 (by
      have := inLim_two hq
      exact .inr (.inr ⟨by omega_only [this, g0, g2, g3, hK], by omega_only [this], by omega_only [this],
        by omega_only [this]⟩))) hk1 (fun q _ => congrFun hlv1 q)
  have hV1 := hV.keep hpre hf1 (fun q hq => by
      have := inLim_two hq
      exact ⟨by omega_only [this], by omega_only [this], fun h0 hin => fresh_Z hpre hX.cb (hV.blk h0).fresh hin
        ⟨by omega_only [this, g0, g2, g3, hK], by omega_only [this]⟩⟩) hk1 (fun q _ => congrFun hlv1 q)
  have mb : MB m c st1.data st1.data.dmem :=
    ⟨fun h0 => (hGM1.vg.blk h0).map, hGM1.blk.map, fun h0 => (hV1.blk h0).map⟩
  have h151 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 c :=
    (reg_all hm1 kp0 (q := .r15) (by simp)).trans h15
  refine tm_call htm hpre hX.cb (lim := [(0, 8, 16), (0, 1184, 1232)]) (by decide) hf1 hk1 hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 2256)) ha
    (fun t ht => by rw [(hsl t ht).2]; exact (so t ht).1)
    (fun t ht => by rw [(hsl t ht).1, (hsl t ht).2]; exact (so t ht).2.1)
    (fun t ht => by rw [(hsl t ht).1, (hsl t ht).2]; exact (so t ht).2.2.1)
    (fun t ht h0 => by rw [(hsl t ht).1, (hsl t ht).2] at *; exact (so t ht).2.2.2.1 h0)
    (fun t ht h0 => by rw [(hsl t ht).1, (hsl t ht).2] at *; exact (so t ht).2.2.2.2 h0) hpc1
    fun st2 hpc2 hB2 hcs hfr hk2 hlv2 hlay hlo hap => .done _ ⟨hpc2, hB2, pt, c, m1, d1, st1.data,
      hGM1.keep hpre hfr (fun q hq => gmok_of hpre hX.cb.k0 hkm1' hGM1 (by
          rcases hq with h | h | h | h
          · exact .inr (.inr ⟨h.1, by omega, by omega, by omega⟩)
          · exact .inr (.inr ⟨by omega_only [h, g0, g2, g3, hK], by omega, by omega, by omega⟩)
          · exact .inr (.inl h)
          · exact .inl h)) hk2 hlv2,
      hV1.keep hpre hfr (fun q hq => cvok_tm hpre hX.cb hmRs1 hV1 hq) hk2 hlv2,
      (hcs .r15 rfl).trans h151, hLo, hQ, (hLK1.trans hfr).mono fun q hq => by
        rcases hq with h | h
        · exact h
        · by_cases hx : LoX m d1.dmem q
          · exact hx
          · exfalso
            rcases h with h | h | h | h
            · exact hx (.inl ⟨h.1, by omega⟩)
            · exact hx (.inr (.inl ⟨by omega, by omega⟩))
            · exact hx (.inr (.inr (.inl h)))
            · rw [hLK1 q hx] at h
              exact hx (.inr (.inr (.inr h))),
      ⟨(reg_of hm1 di0).trans (eval_ptr rfl 2256), ha, fun t ht => (hbp t ht).1, fun t ht => (hbp t ht).2, hLK1⟩,
      hX.cb.kp.trans hk1,
      (hcs .rbx rfl).trans ((reg_of hm1 bx0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans
        ((kw 1240 (by decide) (by decide)).trans (by unfold PushKit.ptrAt; rw [vA_add])))),
      (hcs .r12 rfl).trans ((reg_of hm1 r120).trans ((load_eq (r := 0) rfl hmR (by decide)).trans
        (kw 1248 (by decide) (by decide)))),
      fun t ht => ⟨hlay t ht, hlo t ht⟩, hap, mb.keep hpre hfr fun q hq => by
        rcases hq with h | h | h | h
        · exact ⟨fun hc => by omega, fun hc => by omega⟩
        · exact ⟨fun hc => by omega, fun hc => by omega⟩
        · have := nin_fr hpre hmRs1 (.inl h)
          exact ⟨fun hc => by omega, fun hc => by omega⟩
        · have := nin_fr hpre hmRs1 (.inr h)
          exact ⟨fun hc => by omega, fun hc => by omega⟩⟩

end

end X86.Pilot.NewCall0CSteps44

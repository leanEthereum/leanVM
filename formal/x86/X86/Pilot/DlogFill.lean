module

public import X86.Pilot.DlogMalloc

/-!
# `GPow::dlog`: the box filled

`fillStep`: from `At39`, `w39`: the map's header and the giant step copied into the block, the block stored at
`self + 88`, the box's head (`At46`); a null block traps, which `NonNull` excludes.
-/

namespace X86.Pilot.Dlog

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GetOrInsert X86.Pilot.GPowX X86.Cfg X86.Code.F.Dlog_53c7eb9e
  X86.Pilot.DlogWalks X86.Pilot.RustAllocKit X86.Pilot.MallocKit

@[expose] public section

/-- A zero test of `s` (`TEST s, s` then `JE`). -/
theorem z_cond [Labels] (E : Env) (s : Sym) {b : Bool}
    (h : (SBool.cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)).eval E = b) : (b = true ↔ s.eval E = 0) := by
  subst h
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq]
  rfl

/-- A map that is as another was, and that one a state, is that state. -/
theorem MapIs.of_st' {d d' : DataMem} {h h' : BitVec 64} {s : St} (h1 : MapIs d' h' (stOf d h))
    (h2 : MapIs d h s) : MapIs d' h' s := by
  obtain ⟨e1, e2, e3⟩ := h1
  obtain ⟨f1, f2, f3⟩ := h2
  refine ⟨e1.trans f1, e2.trans f2, fun j hj => ?_⟩
  have hj' : j < mN d h := by rw [f1]; exact hj
  exact (e3 j hj').trans (f3 j hj)

section
variable [AllocModel] [XHostV]

/-- **The box filled**: from `At39` to `At46`. -/
theorem fillStep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hH : At39 k m st) : Eventually (stepX) (At46 k m) st := by
  have g := hpre.geo
  have gf := g.f
  have gh := g.h
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  have hk0 := hH.mem.gl.kp
  obtain ⟨fM0, fN⟩ := hpre.frame (d := m.dmem) fun _ h => h
  have fM : Mapped st.data.dmem (F m) 104 := fM0.of_kept hk0
  have sM : Mapped st.data.dmem (selfOf m) 96 := hpre.sMap.of_kept hk0
  have sN := hpre.sNw
  have bW := hH.bW
  have bM := hH.bM
  have hBF : Apart (reg st.data .rax) 40 (F m) 104 := apart_none fM0 fN (by decide) (by decide) hH.bN
  have hBS : Apart (reg st.data .rax) 40 (selfOf m) 96 := apart_none hpre.sMap hpre.sNw (by decide) (by decide) hH.bN
  have hFS : Apart (F m) 104 (selfOf m) 96 := by
    have := hpre.sW
    unfold Apart at this ⊢
    omega
  have fN' := fN
  have sN' := sN
  have bW' := bW
  have hBF' := hBF
  have hBS' := hBS
  have hFS' := hFS
  try unfold NoWrap at fN'
  try unfold NoWrap at sN'
  try unfold NoWrap at bW'
  unfold Apart at hBF' hBS' hFS'
  let E := Env.ofMachine st.data [(F m, 104), (reg st.data .rax, 40), (selfOf m, 96)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hr13 : st.data.regs.get64 .r13 = selfOf m := hH.r13
  have hm : Match E S39 st.data := by match_auto using [S39] [hH.rsp, hr13]
  ok_split w39_ok with d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11
  walk_leaves hp w39 hwf hH.pc hm []
  · exfalso
    exact hH.nz ((z_cond _ _ hc.1).mp rfl)
  · have hk3 := hm'.kept hwf
    have bG := hH.bG
    have sG := hpre.sG
    have bn := base_nw (self := inferInstance)
    have bG' := bG
    have sG' := sG
    try unfold NoWrap at bn
    unfold Apart at bG' sG'
    have s8 : NoWrap (selfOf m + BitVec.ofNat 64 88) 8 := hpre.sNw.shift (by omega) (by omega)
    have e88 : (selfOf m + BitVec.ofNat 64 88).toNat = (selfOf m).toNat + 88 := toNat_add_ofNat _ _ (by omega)
    have hfr : SameOutside st.data.dmem st'.data.dmem
        (fun q => InRange (reg st.data .rax) 40 q ∨ InRange (selfOf m + BitVec.ofNat 64 88) 8 q) :=
      (hm'.sameOutside_within hwf d10).mono fun q ⟨p, hp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          left
          rw [inRange_iff bW]
          dsimp only at h1 h2
          omega
        · simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          right
          rw [inRange_iff s8, e88]
          dsimp only at h1 h2
          omega
    have hlive : live st'.data.dmem = live st.data.dmem := AllocModel.live_congr fun i hi => hfr _ fun hx => by
      rcases hx with hx | hx
      · rw [inRange_iff bW, toNat_add_ofNat base i (by omega)] at hx
        omega
      · rw [inRange_iff s8, e88, toNat_add_ofNat base i (by omega)] at hx
        omega
    have hw1 : ∀ o, o + 8 ≤ 40 → word st'.data.dmem (reg st.data .rax + BitVec.ofNat 64 o) =
        (loadSym w39.S1.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 40) (by rw [d11]; rfl) rfl ho
    have hl0 : ∀ o, o + 8 ≤ 104 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) := fun o ho =>
      load_eq (r := 0) rfl fM ho
    have eH : ∀ o, H m + BitVec.ofNat 64 o = F m + BitVec.ofNat 64 (16 + o) := fun o => by
      unfold H; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have w0 : word st'.data.dmem (reg st.data .rax) = word st.data.dmem (H m) := by
      have h := hw1 0 (by decide)
      rw [BitVec.add_zero, d4] at h
      rw [h, show (Sym.load 0 16 8).eval E = E.load 0 16 8 from rfl, hl0 16 (by decide)]
      rfl
    have w8 : word st'.data.dmem (reg st.data .rax + BitVec.ofNat 64 8) =
        word st.data.dmem (H m + BitVec.ofNat 64 8) := by
      rw [hw1 8 (by decide), d5, show (Sym.load 0 24 8).eval E = E.load 0 24 8 from rfl, hl0 24 (by decide), eH]
    have w16 : word st'.data.dmem (reg st.data .rax + BitVec.ofNat 64 16) =
        word st.data.dmem (H m + BitVec.ofNat 64 16) := by
      rw [hw1 16 (by decide), d6, show (Sym.load 0 32 8).eval E = E.load 0 32 8 from rfl, hl0 32 (by decide), eH]
    have w24 : word st'.data.dmem (reg st.data .rax + BitVec.ofNat 64 24) =
        word st.data.dmem (H m + BitVec.ofNat 64 24) := by
      rw [hw1 24 (by decide), d7, show (Sym.load 0 40 8).eval E = E.load 0 40 8 from rfl, hl0 40 (by decide), eH]
    have wg : word st'.data.dmem (reg st.data .rax + BitVec.ofNat 64 32) = giantM := by
      rw [hw1 32 (by decide), d8]
      exact hH.rbp
    have hbx3 : boxOf st'.data.dmem (selfOf m) = reg st.data .rax := by
      unfold boxOf
      rw [hm'.word hwf (r := 2) (sz := 96) (by rw [d11]; rfl) rfl (by decide), d9]
      rfl
    have hn : mN st.data.dmem (H m) ≠ 0 := by
      have h1 := hH.mem.is.1
      have h2 := babyM_ok.1
      unfold babyM at h2
      omega
    obtain ⟨t1, t2, t3, -, -, -, -⟩ := hH.mem.ok.tbl hn
    have hT : ∀ i < 24 * mN st.data.dmem (H m), st'.data.dmem.get? (mP st.data.dmem (H m) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (mP st.data.dmem (H m) + BitVec.ofNat 64 i) := fun i hi => hfr _ fun hx => by
      rcases hx with hx | hx
      · exact not_inRange_of_apart (hH.bT hn).symm t2 bW hi hx
      · obtain ⟨e, hlt⟩ := inRange_at hx
        have hs := hpre.sMap
          (88 + ((mP st.data.dmem (H m) + BitVec.ofNat 64 i) - (selfOf m + BitVec.ofNat 64 88)).toNat) (by omega)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← e, hH.mem.tN hn i hi] at hs
        exact absurd hs (by simp)
    obtain ⟨hok, his, hP, hN⟩ := MapOk.copy hH.mem.ok w0 w8 w16 w24 hT (fun _ => by rw [hlive])
      (fun i hi => (hH.bM.of_kept hk3) i (by omega)) (bW.mono (by decide)) (bG.mono (by decide) (Nat.le_refl _))
      fun _ => (hH.bT hn).symm.mono (Nat.le_refl _) (by decide)
    have hok3 : BabyOk st'.data.dmem (reg st.data .rax) :=
      ⟨hH.bM.of_kept hk3, bW, bG, hok, MapIs.of_st' his hH.mem.is, by rw [hP, hN]; exact (hH.bT hn).symm, wg⟩
    have tN := hH.mem.tN hn
    refine .done _ ⟨hpc', by rauto [], by rw [hbx3]; rauto [], ?_, ?_, by cf_walk hH.cf hm' hwf d10, ?_⟩
    · exact (reg_all hm' d3 (by simp)).trans hH.r14
    · exact (reg_all hm' d3 (by simp)).trans hH.r15
    rw [hbx3]
    refine ⟨⟨(hH.mem.gl.so.trans hfr).mono fun q hq => ?_, hk0.trans hk3, fun q hq => by
      rw [hlive]; exact hH.mem.gl.lv q hq⟩, hbx3, hH.nz, hok3,
      ⟨apart_none hpre.wMap hpre.wNw (by omega) (by decide) hH.bN,
        by rw [hP, hN]; exact apart_none hpre.wMap hpre.wNw (by omega) (by omega) tN⟩,
      ⟨apart_none hpre.rMap hpre.rNw (by decide) (by decide) hH.bN,
        by rw [hP, hN]; exact apart_none hpre.rMap hpre.rNw (by decide) (by omega) tN⟩,
      fun h => absurd hH.mem.box0 h, fun _ => ⟨hH.bN, by rw [hP, hN]; exact tN⟩⟩
    rcases hq with hq | hq | hq
    · exact hq
    · obtain ⟨e, hlt⟩ := inRange_at hq
      rw [e]
      exact .inr (.inr (.inr (.inr (hH.bN _ hlt))))
    · exact .inr (.inl hq)

end

end

end X86.Pilot.Dlog

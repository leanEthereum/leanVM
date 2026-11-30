module

public import X86.Pilot.NewCall0CSteps39
public import X86.Pilot.NewCall0CRv
public import X86.Pilot.NewCall0CLyK
import all X86.Pilot.NewCall0CW1869
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the point's copy's header and `reserve` (1897, 1901)

`s1897`: a null block traps (never: `__rust_alloc` succeeded); else the header (capacity `len`, the block, length 0)
at frame 1232 and `reserve(len)`, which does not grow, to 1911. `s1901`: an empty point's header (capacity 0,
dangling, length 0) and `reserve(0)`, to 1911. `x1911_of`: the state back from that `reserve`.
-/

namespace X86.Pilot.NewCall0CSteps40

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1869 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps6 X86.Pilot.NewCall0CSteps39

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **Back from the copy's `reserve`** (1911): `GS` and `NV` through the header's walk (frame 8..16, 1232..1256) and
`reserve`'s window. -/
theorem x1911_of (hpre : Pre m) {k : Nat} {pt : List E} {st st1 st2 : MachineState} (hB : CB m i d0 st)
    (hG : GS m i d0 pt st) (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 pt.length)
    (hf1 : SameOutside st.data.dmem st1.data.dmem fun q =>
      ∃ p ∈ [((0 : Nat), (8 : Nat), (16 : Nat)), ((0 : Nat), (1232 : Nat), (1256 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2)
    (hk1 : Kept st.data.dmem st1.data.dmem) (hlv1 : live st1.data.dmem = live st.data.dmem)
    (hbx1 : st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx)
    (hbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h131 : st1.data.regs.get64 .r13 = R m + BitVec.ofNat 64 1232)
    (hN1 : NV m d0 pt 0 st1.data.dmem) (hl1 : lenAt st1.data.dmem (vA m 1232) = 0)
    (hpc2 : st2.pc = Host.addrOf (k + 1911)) (hB2 : CB m i d0 st2)
    (hcs : ∀ r, calleeSaved r = true → reg st2.data r = reg st1.data r)
    (hlv2 : live st2.data.dmem = live st1.data.dmem) (hk2 : Kept st1.data.dmem st2.data.dmem)
    (hfr : SameOutside st1.data.dmem st2.data.dmem (fun q =>
      (R m).toNat + 8 - (stack + 216) ≤ q.toNat ∧ q.toNat < (R m).toNat + 8)) : X1911 k m i d0 st2 := by
  obtain ⟨g0, -, g2, g3, g4, -, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm : Kept m.dmem st.data.dmem := hB.k0.trans hB.kp
  have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hG1 : GS m i d0 pt st1 := hG.keep hpre hf1 (fun q hq => gsok_of hpre hB.k0 hkm hG (by
      have := inLim_two hq
      exact .inr (.inr ⟨by omega_only [this, g0, g2, g3, hK], by omega_only [this], by omega_only [this],
        by omega_only [this]⟩))) hk1 (fun q _ => congrFun hlv1 q) hbx1
  have hG2 : GS m i d0 pt st2 := hG1.keep hpre hfr (fun q hq => gsok_of hpre hB.k0 hkm1 hG1
      (.inr (.inr ⟨by omega_only [hq, g0, g2, g3, hK], by omega_only [hq], by omega_only [hq], by omega_only [hq]⟩)))
    hk2 (fun q _ => congrFun hlv2 q) (hcs .rbx rfl)
  have hN2 : NV m d0 pt 0 st2.data.dmem := hN1.keep hpre hfr (fun q hq => ⟨by omega_only [hq], by omega_only [hq],
      fun h0 hin => fresh_Z hpre hB (hN1.blk h0).fresh hin ⟨by omega_only [hq, g0, g2, g3, hK], by omega_only [hq]⟩⟩)
    hk2 (fun q _ => congrFun hlv2 q)
  have kw : ∀ o, 16 ≤ o → o + 8 ≤ 3392 → word st2.data.dmem (vA m o) = word st1.data.dmem (vA m o) :=
    fun o h1 h2 => fw_keep hpre hfr h2 fun q hq => by omega
  obtain ⟨-, -, hl2⟩ := hdr_eq (m := m) (d := st1.data.dmem) (d' := st2.data.dmem) (o := 1232) (o' := 1232)
    (kw 1232 (by decide) (by decide)) (kw 1240 (by decide) (by decide)) (kw 1248 (by decide) (by decide))
  exact ⟨hpc2, hB2, (hcs .r13 rfl).trans h131, pt, hG2, (hcs .rbp rfl).trans (hbp1.trans hbp), hN2,
    hl2.trans hl1⟩

/-- **From 1897**: the copy's header with the fresh block, `reserve(len)`. -/
theorem s1897 {k : Nat} (hp : Placed code k)
    (hrv : Spec (Labels.label X86.Code.F.Reserve_2.sym) (Reserve.PreNN 8 16) (Reserve.Post 8 16)) : S1897 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨pt, hG, hbp, hpos, hFB, hnz, hapP, hapR⟩ := hX.gs
  have hlt : pt.length < 2 ^ 59 := by
    have h1 := hG.vg.le
    have h2 := hG.vg.cap
    omega
  have hnz' : (st.data.regs.get64 .rax).toNat ≠ 0 := fun e => hnz (BitVec.eq_of_toNat_eq e)
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1911)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1897c st.data := by
    have h0' : Match E (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1232).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1897c_ok with kp0 cx0 r130 sp0 mem0 rg0 kp1 cx1 si1 di1 r131 sp1 ra1 x1248 x1240 x1232 rg1 ww1
  walk_open hp w1897c hwf hX.pc hm [andW] [hnz'] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hw => by
    have := inLim_two hw
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hr0 : w1897c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
  have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
      (loadSym w1897c.S1.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
  have hc1' : capAt st1.data.dmem (vA m 1232) = pt.length := by
    unfold capAt
    rw [show vA m 1232 = R m + BitVec.ofNat 64 1232 from rfl, ww 1232 (by decide), lsym x1232]
    show (st.data.regs.get64 .rbp).toNat = _
    rw [hbp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)]
  have hp1 : ptrAt st1.data.dmem (vA m 1232) = st.data.regs.get64 .rax := by
    unfold PushKit.ptrAt
    rw [vA_add]
    exact (ww 1240 (by decide)).trans (lsym x1240)
  have hl1 : lenAt st1.data.dmem (vA m 1232) = 0 := by
    unfold lenAt
    rw [vA_add]
    show (word st1.data.dmem (R m + BitVec.ofNat 64 1248)).toNat = 0
    rw [ww 1248 (by decide), lsym x1248]
    rfl
  have hkw : ∀ o, (16 ≤ o ∧ o + 8 ≤ 1232 ∨ 1256 ≤ o ∧ o + 8 ≤ 3392) →
      word st1.data.dmem (vA m o) = word st.data.dmem (vA m o) := fun o ho => fw_keep hpre hf1 (by omega)
    fun q hq => by
      have := inLim_two hq
      omega
  obtain ⟨hc360, hp360, -⟩ := hdr_eq (m := m) (d := st.data.dmem) (d' := st1.data.dmem) (o := 360) (o' := 360)
    (hkw 360 (by decide)) (hkw 368 (by decide)) (hkw 376 (by decide))
  have hFB1 : FB d0 st1.data.dmem (st.data.regs.get64 .rax) (pt.length * 16) := hFB.keep hk1 (congrFun hlv1 _)
  have hN1 : NV m d0 pt 0 st1.data.dmem := by
    refine ⟨by omega, by rw [hc1']; omega, fun _ => by rw [hc1', hp1]; exact hFB1, fun _ => by rw [hp1]; exact hnz,
      fun _ h1 => ?_, fun _ => ?_, rfl⟩
    · rw [hc360] at h1 ⊢
      rw [hc1', hp1, hp360]
      exact hapP h1
    · rw [hc1', hp1, hkw 344 (by decide)]
      exact hapR
  refine rv_call hrv hpre hX.cb (lim := [(0, 8, 16), (0, 1232, 1256)]) (by decide) hf1 hk1 hm1.df
    ((reg_of hm1 sp1).trans (eval_ptr rfl 8)) ((reg_of hm1 di1).trans (eval_ptr rfl 1232)) (a := pt.length)
    ((reg_of hm1 si1).trans hbp) (by omega) (by rw [hc1']; omega) hl1 (by omega) (fun h0 => ?_) hpc1
    fun st2 hpc2 hB2 hcs hlv2 hk2 hfr => .done _ (x1911_of hpre hX.cb hG hbp hf1 hk1 hlv1
      (reg_all hm1 kp1 (q := .rbx) (by simp)) (reg_all hm1 kp1 (q := .rbp) (by simp))
      ((reg_of hm1 r131).trans (eval_ptr rfl 1232)) hN1 hl1 hpc2 hB2 hcs hlv2 hk2 hfr)
  exact ⟨hN1.blk h0, hN1.nz h0⟩

/-- **From 1901**: the empty point's header, `reserve(0)`. -/
theorem s1901 {k : Nat} (hp : Placed code k)
    (hrv : Spec (Labels.label X86.Code.F.Reserve_2.sym) (Reserve.PreNN 8 16) (Reserve.Post 8 16)) : S1901 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨pt, hG, hbp, hz⟩ := hX.gs
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1911)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1901c st.data := by
    have h0' : Match E (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1232).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1901c_ok with kp0 ax0 cx0 si0 di0 r130 sp0 ra0 y1248 y1240 y1232 rg0 ww0
  walk_open hp w1901c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hw => by
    have := inLim_two hw
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hr0 : w1901c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
  have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
      (loadSym w1901c.S0.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
  have hc1' : capAt st1.data.dmem (vA m 1232) = 0 := by
    unfold capAt
    rw [show vA m 1232 = R m + BitVec.ofNat 64 1232 from rfl, ww 1232 (by decide), lsym y1232]
    rfl
  have hl1 : lenAt st1.data.dmem (vA m 1232) = 0 := by
    unfold lenAt
    rw [vA_add]
    show (word st1.data.dmem (R m + BitVec.ofNat 64 1248)).toNat = 0
    rw [ww 1248 (by decide), lsym y1248]
    rfl
  have hN1 : NV m d0 pt 0 st1.data.dmem :=
    ⟨by omega, by rw [hc1']; decide, fun h => absurd hc1' h, fun h => absurd hc1' h, fun h => absurd hc1' h,
      fun h => absurd hc1' h, rfl⟩
  exact rv_call hrv hpre hX.cb (lim := [(0, 8, 16), (0, 1232, 1256)]) (by decide) hf1 hk1 hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232)) (a := pt.length)
    ((reg_of hm1 si0).trans hbp) (by omega) (by rw [hc1']; decide) hl1 (by omega)
    (fun h => absurd hc1' h) hpc1
    fun st2 hpc2 hB2 hcs hlv2 hk2 hfr => .done _ (x1911_of hpre hX.cb hG hbp hf1 hk1 hlv1
      (reg_all hm1 kp0 (q := .rbx) (by simp)) (reg_all hm1 kp0 (q := .rbp) (by simp))
      ((reg_of hm1 r130).trans (eval_ptr rfl 1232)) hN1 hl1 hpc2 hB2 hcs hlv2 hk2 hfr)

end

end X86.Pilot.NewCall0CSteps40

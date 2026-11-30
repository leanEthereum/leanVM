module

public import X86.Pilot.NewCall0CSteps40
import all X86.Pilot.NewCall0CW1869
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: the copy's loop set up (1911)

`s1911`: the copy's pointer and length (zero) to frame 96 and 88; an empty point to 1932, else the copy's loop at 0
(RAX the copy's block, RCX 8, RDX 0, RBP `-len`).
-/

namespace X86.Pilot.NewCall0CSteps41

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1869 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps6 X86.Pilot.NewCall0CSteps39

@[expose] public section

variable [AllocModel] [XHost]

/-- **From 1911**: an empty point to 1932, else the copy's loop at 0. -/
theorem s1911 {k : Nat} (hp : Placed code k) : S1911 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, -⟩ := mapR hpre hX.cb.cf.kept
  obtain ⟨pt, hG, hbp, hN, hl⟩ := hX.gs
  have hlt : pt.length < 2 ^ 59 := by
    have h1 := hG.vg.le
    have h2 := hG.vg.cap
    omega
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1932)).toBitVec
  have hwf : E.WF := env0 hpre hX.cb.cf.kept _
  have hm : Match E S1911c st.data := by
    have h0' : Match E (init [3392] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1232).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have ld : ∀ o, o + 8 ≤ 3392 → (Sym.load 0 o 8).eval E = word st.data.dmem (vA m o) := fun o ho =>
    load_eq (r := 0) rfl hmR ho
  have h1248 : word st.data.dmem (vA m 1248) = BitVec.ofNat 64 0 := by
    apply BitVec.eq_of_toNat_eq
    have := hl
    unfold lenAt at this
    rw [vA_add] at this
    exact this
  ok_split w1911c_ok with kp0 ax0 r130 sp0 m88 m96 rg0 ww0 kp1 ax1 cx1 dx1 bp1 r131 sp1 n88 n96 rg1 ww1
  -- the frame's words 88..104 written, `GS` and `NV` kept
  have post : ∀ {S : SState} (st1 : MachineState), Match E S st1.data → writesWithin S [(0, 88, 104)] = true →
      st1.data.regs.get64 .rbx = st.data.regs.get64 .rbx → GS m i d0 pt st1 ∧ NV m d0 pt 0 st1.data.dmem ∧
        ptrAt st1.data.dmem (vA m 1232) = word st.data.dmem (vA m 1240) := fun st1 hm1 ww1 hbx1 => by
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    have hlv1 : live st1.data.dmem = live st.data.dmem := fw_lv hpre (lim := [(0, 88, 104)]) (by decide) hf1
    have hin : ∀ q : BitVec 64, (∃ p ∈ [((0 : Nat), (88 : Nat), (104 : Nat))],
        (R m).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (R m).toNat + p.2.2) →
        (R m).toNat + 88 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104 := fun q hq => inLim (by decide) hq
    refine ⟨hG.keep hpre hf1 (fun q hq => gsok_of hpre hX.cb.k0 hkm hG (by
        have := hin q hq
        exact .inr (.inr ⟨by omega_only [this, g0, g2, g3, hK], by omega_only [this], by omega_only [this],
          by omega_only [this]⟩))) hk1 (fun q _ => congrFun hlv1 q) hbx1,
      hN.keep hpre hf1 (fun q hq => by
        have := hin q hq
        exact ⟨by omega_only [this], by omega_only [this], fun h0 hi => fresh_Z hpre hX.cb (hN.blk h0).fresh hi
          ⟨by omega_only [this, g0, g2, g3, hK], by omega_only [this]⟩⟩) hk1 (fun q _ => congrFun hlv1 q), ?_⟩
    unfold PushKit.ptrAt
    rw [vA_add]
    exact fw_keep hpre hf1 (by decide) fun q hq => by have := hin q hq; omega
  walk_open hp w1911c hwf hX.pc hm [hbp, andW] [hlt] as st1 hm1 hc1 hpc1
  · -- an empty point: to 1932
    have hz : pt.length = 0 := by leaf_only hc1 [hbp, andW] [hlt]
    obtain ⟨hG1, hN1, hp1⟩ := post st1 hm1 ww0 (reg_all hm1 kp0 (q := .rbx) (by simp))
    have hr0 : w1911c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
    have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w1911c.S0.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
    refine .done _ (.inl ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww0 rfl (by decide)
      ((reg_of hm1 sp0).trans (eval_ptr rfl 16)), (reg_of hm1 r130).trans (eval_ptr rfl 1232), pt, hG1,
      by rw [hz]; exact hN1, ?_, (ww 96 (by decide)).trans ((lsym m96).trans ((ld 1240 (by decide)).trans
        hp1.symm))⟩)
    rw [hz]
    exact (ww 88 (by decide)).trans ((lsym m88).trans ((ld 1248 (by decide)).trans h1248))
  · -- the copy's loop at 0
    have hnz : pt.length ≠ 0 := by leaf_only hc1 [hbp, andW] [hlt]
    obtain ⟨hG1, hN1, hp1⟩ := post st1 hm1 ww1 (reg_all hm1 kp1 (q := .rbx) (by simp))
    have hr0 : w1911c.S1.regions[0]? = some 3392 := by rw [rg1]; rfl
    have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
        (loadSym w1911c.S1.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
    refine .done _ (.inr ⟨hpc1, cb_walk hpre hX.cb hm1 hwf ww1 rfl (by decide)
      ((reg_of hm1 sp1).trans (eval_ptr rfl 16)), by decide, (reg_of hm1 r131).trans (eval_ptr rfl 1232), pt, hG1,
      hN1, by omega, (ww 88 (by decide)).trans ((lsym n88).trans ((ld 1248 (by decide)).trans h1248)),
      (ww 96 (by decide)).trans ((lsym n96).trans ((ld 1240 (by decide)).trans hp1.symm)),
      (reg_of hm1 ax1).trans ?_, (reg_of hm1 cx1).trans rfl,
      (reg_of hm1 dx1).trans (show BitVec.ofNat 64 0 = -BitVec.ofNat 64 0 by decide), (reg_of hm1 bp1).trans ?_⟩)
    · show BinOp.apply .add .W64 (E.load 0 1240 8) (BinOp.apply .shl .W64 (E.load 0 1248 8) (BitVec.ofNat 64 4)) = _
      rw [load_eq (r := 0) rfl hmR (by decide), load_eq (r := 0) (off := 1248) rfl hmR (by decide),
        show R m + BitVec.ofNat 64 1248 = vA m 1248 from rfl, h1248, shl_ofNat _ (by decide), hp1]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.zero_mul]
      exact BitVec.add_zero _
    · show UnOp.apply .neg .W64 (st.data.regs.get64 .rbp) = _
      rw [hbp]
      simp only [UnOp.apply, low_W64, ext_W64]

end

end X86.Pilot.NewCall0CSteps41

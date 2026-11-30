module

public import X86.Pilot.NewCall0CSteps42
public import X86.Pilot.NewCall0CLo
public import X86.Pilot.NewCall0CW1932
import all X86.Pilot.NewCall0CW1932
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `New_call`: `layout_of` (1932)

`s1932`: the copy's capacity to R15, `log_bytecode` (the child's `kbc`) to R13, the announced rows to frame 480,
`layout_of(&frame 1232, kbc, log_memory, &frame 480)` (`lo_call`), to 1946 with `GS`, the copy as `CV` (its header
overwritten by the layout), the machine at the call (`LoIn`) and `layout_of`'s postcondition.
-/

namespace X86.Pilot.NewCall0CSteps43

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0CCuts X86.Pilot.NewCall0CComp X86.Pilot.NewCall0CKit
  X86.Pilot.NewCall0CW1932 X86.Pilot.NewCall0CModel X86.Pilot.NewCall0XKit X86.Pilot.PushKit
  X86.Pilot.NewCall0CSteps6 X86.Pilot.NewCall0CSteps39

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHost] in
/-- A byte `layout_of` may change misses the copy (`CVok`). -/
theorem cvok_lo (hpre : Pre m) {st : MachineState} (hB : CB m i d0 st) {pt : List E} {c : Nat} {d : DataMem}
    (hmR : Mapped d (R m) 3392) (hcv : CV m d0 pt c d) {q : BitVec 64} (hq : LoY m d q) : CVok m c d q := by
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

/-- **From 1932**: the copy's capacity to R15, the rows to frame 480, `layout_of`, to 1946. -/
theorem s1932 {k : Nat} (hp : Placed code k)
    (hlo : Spec (Labels.label X86.Code.F.Layout_layout_of.sym) (fun m => LayoutOf.Pre m ∧ LayoutOf.TPre m)
      LayoutOf.Post) : S1932 k := by
  intro m hpre hc i d0 _ st h0 hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hmR, hnR⟩ := mapR hpre hX.cb.cf.kept
  have hmR0 : Mapped d0 (R m) 3392 := (mapR hpre hX.cb.k0).1
  obtain ⟨pt, hG, hN, h88, h96⟩ := hX.gs
  have hkm : Kept m.dmem st.data.dmem := hX.cb.k0.trans hX.cb.kp
  have hkE := hc.kE
  have hkM : Mapped st.data.dmem (cw m 40) 8 := hkE.M.of_kept hkm
  have hkK := hkE.K (by decide)
  have hFB := hG.blk
  have hpR : Apart (word st.data.dmem (vA m 344)) 48 (R m) 3392 :=
    apart_fresh (by decide) (by decide) hFB.nw hFB.fresh hmR0
  have hpK : Apart (word st.data.dmem (vA m 344)) 48 (cw m 40) 8 :=
    apart_fresh (by decide) (by decide) hFB.nw hFB.fresh (hkE.M.of_kept hX.cb.k0)
  unfold Apart at hpR hpK hkK
  let E := Env.ofMachine st.data [(R m, 3392), (cw m 40, 8), (word st.data.dmem (vA m 344), 48)] (fun _ => 0)
    (Host.addrOf (k + 1946)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hmR, hnR⟩, ⟨hkM, hkE.N⟩, ⟨hFB.map, hFB.nw⟩] [hpR, hpK, hkK, g0, g2, g3, hK]
  have hm : Match E S1932c st.data := by
    have h0' : Match E (init [3392, 8, 48] [(.r13, .ptr 0 1232), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hX.r13.trans (eval_ptr rfl 1232).symm,
        hX.cb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine ((h0'.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias (r := 1) (o := 0) ?_).withAlias
      (r := 2) (o := 0) ?_
    · show E.load 0 1080 8 = _
      rw [load_eq (r := 0) rfl hmR (by decide), Env.base_eq (b := cw m 40) (n := 8) rfl,
        show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hX.cb.cst.c1080
    · show st.data.regs.get64 .rbx = _
      rw [Env.base_eq (b := word st.data.dmem (vA m 344)) (n := 48) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
        BitVec.add_zero]
      exact hG.rbx
  ok_split w1932c_ok with kp0 ax0 cx0 dx0 si0 di0 r130 r150 sp0 ra0 x480 x488 x496 x504 x512 x520 rg0 ww0
  walk_open hp w1932c hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_congr fun j hj => hf1 _ fun hw => by
    have := inLim_two hw
    exact r_not_reg hpre (q := base + BitVec.ofNat 64 j) (by omega) (by omega) j hj rfl
  have hr0 : w1932c.S0.regions[0]? = some 3392 := by rw [rg0]; rfl
  have ww : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) =
      (loadSym w1932c.S0.mem 0 o 8).eval E := fun o ho => Sym.Match.word hm1 hwf hr0 rfl ho
  have l2 : ∀ o, o + 8 ≤ 48 → E.load 2 o 8 =
      word st.data.dmem (word st.data.dmem (vA m 344) + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 2) rfl hFB.map ho
  have hrw : ∀ t < 6, word st1.data.dmem (R m + BitVec.ofNat 64 (480 + 8 * t)) = RVKc.c0 (cIn m i).z (t + 1) := by
    intro t ht
    match t, ht with
    | 0, _ => rw [ww _ (by decide), lsym x480]; exact (l2 0 (by decide)).trans (hG.rw 0 (by decide))
    | 1, _ => rw [ww _ (by decide), lsym x488]; exact (l2 8 (by decide)).trans (hG.rw 1 (by decide))
    | 2, _ => rw [ww _ (by decide), lsym x496]; exact (l2 16 (by decide)).trans (hG.rw 2 (by decide))
    | 3, _ => rw [ww _ (by decide), lsym x504]; exact (l2 24 (by decide)).trans (hG.rw 3 (by decide))
    | 4, _ => rw [ww _ (by decide), lsym x512]; exact (l2 32 (by decide)).trans (hG.rw 4 (by decide))
    | 5, _ => rw [ww _ (by decide), lsym x520]; exact (l2 40 (by decide)).trans (hG.rw 5 (by decide))
  have hkm1 : Kept m.dmem st1.data.dmem := hkm.trans hk1
  have hG1 : GS m i d0 pt st1 := hG.keep hpre hf1 (fun q hq => gsok_of hpre hX.cb.k0 hkm hG (by
      have := inLim_two hq
      exact .inr (.inr ⟨by omega_only [this, g0, g2, g3, hK], by omega_only [this], by omega_only [this],
        by omega_only [this]⟩))) hk1 (fun q _ => congrFun hlv1 q) (reg_all hm1 kp0 (q := .rbx) (by simp))
  have hV0 := hN.toCV h88 h96
  have hV1 := hV0.keep hpre hf1 (fun q hq => by
      have := inLim_two hq
      exact ⟨by omega_only [this], by omega_only [this], fun h0 hin => fresh_Z hpre hX.cb (hV0.blk h0).fresh hin
        ⟨by omega_only [this, g0, g2, g3, hK], by omega_only [this]⟩⟩) hk1 (fun q _ => congrFun hlv1 q)
  have hfr1 : NewCall0XKit4.Fr m d0 st1.data.dmem := (hX.cb.fr.trans hf1).mono fun q hq =>
    hq.elim id fun h => by
      have := inLim_two h
      exact .inl (r_in_Z hpre (by omega) (by omega))
  have hkb : word st.data.dmem (cw m 40 + BitVec.ofNat 64 0) = kbcOf m := by
    rw [rc_word hpre hX.cb.fr h0.2 h0.1 hkE (o := 0) (by decide), BitVec.add_zero]
    rfl
  have hLo : LoIn m i d0 st1.data :=
    { out := (reg_of hm1 di0).trans (eval_ptr rfl 1232)
      lb := (reg_of hm1 si0).trans ((load_eq (r := 1) rfl hkM (by decide)).trans hkb)
      lm := (reg_of hm1 dx0).trans ((load_eq (r := 0) rfl hmR (by decide)).trans hG.w64)
      rows := (reg_of hm1 cx0).trans (eval_ptr rfl 480)
      rw := fun t ht => by
        unfold LayoutOf.rowW LayoutOf.rowsP
        rw [show reg st1.data .rcx = R m + BitVec.ofNat 64 480 from (reg_of hm1 cx0).trans (eval_ptr rfl 480),
          BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hrw t ht
      img := img_st hc hfr1 h0.2 h0.1
      kp := hX.cb.kp.trans hk1 }
  have hmR1 : Mapped st1.data.dmem (R m) 3392 := (mapR hpre hkm1).1
  have h15 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 (capAt st.data.dmem (vA m 1232)) := by
    rw [(reg_of hm1 r150).trans (load_eq (r := 0) rfl hmR (by decide))]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    show _ = (word st.data.dmem (vA m 1232)).toNat % 2 ^ 64
    rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
    rfl
  exact lo_call hlo hpre hc h0 hX.cb (lim := [(0, 8, 16), (0, 480, 528)]) (by decide) hf1 hk1 hm1.df
    ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans (eval_ptr rfl 1232))
    ((reg_of hm1 cx0).trans (eval_ptr rfl 480)) hpc1
    fun st2 hpc2 hB2 hcs hfr hk2 hlv2 hQ => .done _ ⟨hpc2, hB2, pt, _, st1.data, st2.data,
      hG1.keep hpre hfr (fun q hq => gsok_of hpre hX.cb.k0 hkm1 hG1 (by
          rcases hq with h | h | h | h
          · exact .inr (.inr ⟨h.1, by omega, by omega, by omega⟩)
          · exact .inr (.inr ⟨by omega_only [h, g0, g2, g3, hK], by omega, by omega, by omega⟩)
          · exact .inr (.inl h)
          · exact .inl h)) hk2 hlv2 (hcs .rbx rfl),
      hV1.keep hpre hfr (fun q hq => cvok_lo hpre hX.cb hmR1 hV1 hq) hk2 hlv2,
      (hcs .r15 rfl).trans h15, hLo, hQ, fun _ _ => rfl⟩

end

end X86.Pilot.NewCall0CSteps43

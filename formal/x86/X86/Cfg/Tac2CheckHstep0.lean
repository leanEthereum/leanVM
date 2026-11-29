module

public import X86.Pilot.NC28Steps9
public import X86.Cfg.Tac2

/-! `NC28Steps8.envC` and `NC28Steps9.hstep0` again, by `X86.Cfg.Tac2` (a validation): the chunk's six-region
environment by `env_with`, the six refuted length checks by `walk_open`. -/

namespace X86.Cfg.Tac2CheckHstep0

open X86.Sym X86.Pilot X86.Code.F.New_call_28 X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit
open X86.Pilot.NC28Steps2 X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6
open X86.Pilot.NC28Steps7 X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9

@[expose] public section

variable [Host]

/-- `NC28Steps8.envC` again, by `env_with`. -/
theorem envC {m : MachineData} (hpre : Pre m) {t q : Nat} (htN : t < nT m) (hq : q < cnt m t) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (vars : Nat → BitVec 64) (ret : BitVec 64) :
    (Env.ofMachine d (RC m t q) vars ret).WF := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨tf, tg, t0, t1, f1, f2, f3, w1, w2, w3, -⟩ := geoR hpre htN hq
  have aF := hpre.fcK
  have aW := hpre.wK
  have aFW := hpre.fw
  have nF := hpre.fcNw
  have nW := hpre.wNw
  rw [Apart] at aF aW aFW
  rw [NoWrap] at nF nW
  env_with [mapG hpre hk, mapSA hpre hk, part_ok hpre.fcMap hpre.fcNw hk (by omega) (by omega),
    part_ok hpre.fcMap hpre.fcNw hk (by omega) (by omega), part_ok hpre.wMap hpre.wNw hk (by omega) (by omega),
    part_ok hpre.wMap hpre.wNw hk (by omega) (by omega)]
    [g1, g2, g3, g4, g5, tf, tg, t0, t1, f1, f2, f3, w1, w2, w3, aF, aW, aFW]
    using [RC]

/-- **A chunk's head**, through the first `x_at`. -/
theorem hstep0 {k : Nat} (hp : Placed code k) (hxat : Spec (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {b t q : Nat} (st : MachineState) (hC : C119 k m b t q st) :
    Eventually (step1 Host.exe) (X194 k m b t q 0) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hC.ww
  have hR := hW.rw
  have hB := hR.iv.it.bk
  have hk := hB.fx.cf.kept
  have htN := tN hpre hB.lt hR.iv.it.lt
  obtain ⟨c1, c2⟩ := chunkB hpre hC.lt
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  let E := Env.ofMachine st.data (RC m t q) (fun _ => 0) (Host.addrOf (k + 194)).toBitVec
  have hwf : E.WF := envC hpre htN hC.lt hk _ _
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have h14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 (cAt m t q) := hC.r14
  have hofs : ∀ (o : Nat) (A : BitVec 64), o + 8 ≤ 3712 → fw m st.data.dmem o = A →
      (ofs o).eval E = A + BitVec.ofNat 64 (16 * cAt m t q) + BitVec.ofInt 64 0 := fun o A ho hA => by
    show BinOp.apply .add .W64 ((Sym.load 0 o 8).eval E) (BinOp.apply .shl .W64 ((Sym.reg .r14).eval E)
      (BitVec.ofNat 64 4)) = _
    rw [hld o ho, hA, h14, shlN _ 4 rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    simp
  have hm : Match E SC st.data := by
    have h0 : Match E (init [3712, 56, 128, 128, 128, 128] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ ⟨hC.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine ((((h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias
      ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · rw [Env.base_eq (b := lgA m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128) rfl]
      exact hofs 264 _ (by decide) hR.w264
    · rw [Env.base_eq (b := lfA m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128) rfl]
      exact hofs 272 _ (by decide) hR.w272
    · rw [Env.base_eq (b := w0A m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128) rfl]
      exact hofs 248 _ (by decide) hW.w248
    · rw [Env.base_eq (b := w1A m t + BitVec.ofNat 64 (16 * cAt m t q)) (n := 128) rfl]
      exact hofs 240 _ (by decide) hW.w240
  have hsl : strd m < 2 ^ 64 := (word m.dmem (lnP m + BitVec.ofNat 64 32)).isLt
  have hls : ls m < 2 ^ 64 := (word m.dmem (lsP m)).isLt
  have l280 : E.load 0 280 8 = BitVec.ofNat 64 (strd m) := (hld 280 (by decide)).trans hR.w280
  have l256 : E.load 0 256 8 = BitVec.ofNat 64 (ls m) := (hld 256 (by decide)).trans hR.w256
  have hw := wC_ok
  split at hw
  rotate_left
  · exact absurd hw Bool.false_ne_true
  rename_i l0 l1 l2 l3 l4 l5 l6 heq
  ok_split hw with s0 s1 s2 s3 s4 s5 q0 q1 q2 q3 q4 q5 s6 hc hdi hsi hdx h15 h12 h13 hkp hblk s144 s152 hww hrg
  walk_open hp heq hwf hC.pc hm stops [s0, s1, s2, s3, s4, s5, s6]
    [q0, q1, q2, q3, q4, q5, cL1, cL2, hC.r14, hC.rbx, l280, l256] [hsl, hls, c1, c2] as st1 hm1 hc1 hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hW1 := ww_keep hpre hf1 (by decide) (by reg_fast [RC, hB.fx.rbp] []) hm1.df (hm1.kept hwf) hW (by decide)
    (by decide)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym l6.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  obtain ⟨cf, cg, cw0, cw1, cp⟩ := chOf hpre hW hC.lt hm1 hrg hblk
  have hcq : cnt m t - q < 2 ^ 64 := by have := cntLt (m := m) t; omega
  have l272 : E.load 0 272 8 = lfA m t := (hld 272 (by decide)).trans hR.w272
  have hCh : Ch m t q st1.data.dmem := ⟨by rw [hw1 144 (by decide), s144]; val_fast [hC.r14, addN] [],
    by rw [hw1 152 (by decide), s152]
       show BinOp.apply .sub .W64 ((Sym.reg .rsi).eval E) (BitVec.ofNat 64 1) = _
       rw [show (Sym.reg .rsi).eval E = _ from hC.rsi, subB hcq (by have := hC.lt; omega)], cf, cg, cw0, cw1⟩
  refine xcall (j := 0) hxat hpre hpc1 hW1 hC.lt (by reg_fast [RC] []) (by reg_fast [l272] [])
    (by reg_fast [hC.rbx] []) (by reg_fast [hC.r14] []) fun st2 hpc2 hsp2 hax hdx2 hW2 hcs2 hf2 => .done _ ?_
  refine ⟨hpc2, hC.lt, by decide, hsp2, hax, hdx2, by reg_fast [hC.rbx] [], by reg_fast [] [], by reg_fast [] [],
    by reg_fast [hC.r14] [], by reg_fast [l272] [], hW2, ac_keep hpre (ac_keep hpre hC.ac hf1 (by decide)) hf2
    (by decide), ch_keep hpre hCh hf2 (by decide) (by decide), pc_keep hpre cp hf2 (by decide),
    fun j' hj' => absurd hj' (Nat.not_lt_zero _)⟩

end

end X86.Cfg.Tac2CheckHstep0

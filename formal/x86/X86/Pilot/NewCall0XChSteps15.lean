module

public import X86.Pilot.NewCall0XChSteps14
public import X86.Pilot.NewCall0XChSteps11
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, an input's public parameter

`t425`: the payload (chain `c`'s value and index) to 2240, `spec_extend` of the public parameter.
-/

namespace X86.Pilot.NewCall0XChSteps15

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6 X86.Pilot.NewCall0XChSe X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XW1367 X86.Pilot.NewCall0XChLen X86.Pilot.NewCall0XChSteps11

@[expose] public section

variable [AllocModel] [XHost]

omit [AllocModel] [XHost] in
theorem bytes_lo8 {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) : bytesOf d a 8 = lo8 (word d a) := by
  unfold bytesOf lo8
  exact List.map_congr_left fun j hj => by rw [get?_of_word h (List.mem_range.mp hj)]; rfl

theorem t425 {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend.sym) SpecExtend.Pre SpecExtend.PostLv) : T425 k := by
  intro m hpre hx i d0 ⟨f, k'⟩ st h0 hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.yr.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  have hrb := hX.yr.rb
  have hF := hrb.blk.1
  have hnw := hF.nw
  unfold NoWrap at hnw
  have hlt := hX.lt
  have hle := hrb.le
  have hcl : k' < (word st.data.dmem (SP m + BitVec.ofNat 64 40)).toNat := Nat.lt_of_lt_of_le hlt hle
  have ha : (pR m st.data.dmem + BitVec.ofNat 64 (8 * k')).toNat = (pR m st.data.dmem).toNat + 8 * k' :=
    toNat_add_ofNat _ _ (by
      show (word st.data.dmem (SP m + BitVec.ofNat 64 32)).toNat + 8 * k' < 2 ^ 64
      omega_only [hnw, hcl])
  have hc58 := rc_lt hlt
  let E := Env.ofMachine st.data [(R m, 3392), (pR m st.data.dmem + BitVec.ofNat 64 (8 * k'), 8)] (fun _ => 0)
    (Host.addrOf (k + 442)).toBitVec
  have hwf : E.WF := env1 hpre hB hF ha (by omega_only [hcl]) (by decide) _ _
  have hel : E.load 1 0 8 = BitVec.ofNat 64 (rc m i f k') := by
    rw [load_eq (r := 1) rfl (sub_ok hF ha (by omega_only [hcl])).1 (by decide), BitVec.add_zero]
    exact hrb.els k' hlt
  have hsh : (BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 4)).toNat = 16 * rc m i f k' := by
    rw [hel, shlN _ (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hm : Match E I425 st.data := by
    have h0 : Match E (init [3392, 8] [(.r15, .ptr 1 0), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.r15.trans ((BitVec.add_zero _).symm.trans (eval_ptr rfl 0).symm),
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 4)
      (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withBound ?_
    show (BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 4)).toNat < 913
    rw [hsh]
    omega_only [hc58]
  ok_split w425_ok with kp1 ax1 cx1 dx1 si1 di1 bp1 r151 sp1 ra1 m2256 m2264 m2272 m2280 ww1 rg1
  walk_open0 hp w425 hwf hX.pc hm as st1 hm1 hc1 hpc1
  · walk_conds at hc1
    exfalso
    rw [hel] at hc1
    have := ult_lit (a := rc m i f k') (b := 58) hc58 (by decide)
    simp only [CmpOp.apply, low_W64] at this
    rw [this] at hc1
    exact absurd hc1 (by decide)
  · walk_conds at hc1
    have hf1 := frR hm1 hwf ww1 (r := 0) rfl (by decide)
    have hk1 := hm1.kept hwf
    obtain ⟨hmR1, hnR1⟩ := mapR hpre (hB.cf.kept.trans hk1)
    obtain ⟨hmR0, hnR0⟩ := mapR hpre hB.cf.kept
    have hM : ∀ {d : DataMem}, Mapped d (R m) 3392 → NoWrap (R m) 3392 → ∀ o n, 0 < n → o + n ≤ 3392 →
        Mapped d (R m + BitVec.ofNat 64 o) n := fun h1 h2 o n hn h =>
      (part_ok h1 h2 (Kept.refl _) (b := R m + BitVec.ofNat 64 o) (n := n)
        (by rw [r_off hpre (by omega)]; omega) (by rw [r_off hpre (by omega)]; omega)).1
    have hw8 : ∀ o, word st1.data.dmem (R m + BitVec.ofNat 64 o + BitVec.ofNat 64 8) =
        word st1.data.dmem (R m + BitVec.ofNat 64 (o + 8)) := fun o => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hl0 : word st1.data.dmem (R m + BitVec.ofNat 64 2256) =
        word st.data.dmem (R m + BitVec.ofNat 64 (1232 + 16 * rc m i f k')) := by
      rw [hm1.word hwf (r := 0) (o := 2256) (sz := 3392) (by rw [rg1]; rfl) rfl (by decide), m2256]
      show E.load 0 (1232 + (BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 4)).toNat) 8 = _
      rw [hsh, load_eq (r := 0) rfl hmR (by omega_only [hc58])]
    have hl8 : word st1.data.dmem (R m + BitVec.ofNat 64 2264) =
        word st.data.dmem (R m + BitVec.ofNat 64 (1232 + 16 * rc m i f k' + 8)) := by
      rw [hm1.word hwf (r := 0) (o := 2264) (sz := 3392) (by rw [rg1]; rfl) rfl (by decide), m2264]
      show E.load 0 (1240 + (BinOp.apply .shl .W64 (E.load 1 0 8) (BitVec.ofNat 64 4)).toNat) 8 = _
      rw [hsh, load_eq (r := 0) rfl hmR (by omega_only [hc58]), show 1240 + 16 * rc m i f k' =
        1232 + 16 * rc m i f k' + 8 by omega]
    have hl16 : word st1.data.dmem (R m + BitVec.ofNat 64 2272) = BitVec.ofNat 64 (rc m i f k') := by
      rw [hm1.word hwf (r := 0) (o := 2272) (sz := 3392) (by rw [rg1]; rfl) rfl (by decide), m2272]
      exact hel
    have hl24 : word st1.data.dmem (R m + BitVec.ofNat 64 2280) = 0 := by
      rw [hm1.word hwf (r := 0) (o := 2280) (sz := 3392) (by rw [rg1]; rfl) rfl (by decide), m2280]
      rfl
    have hA : bytesOf st1.data.dmem (R m + BitVec.ofNat 64 2256) 16 = chAt m i (rc m i f k') f := by
      have he : bytesOf st.data.dmem (SP m + BitVec.ofNat 64 1216 + BitVec.ofNat 64 (16 * rc m i f k')) 16 =
          chAt m i (rc m i f k') f := hX.ends (rc m i f k') hc58
      rw [sp_add, show 16 + 1216 + 16 * rc m i f k' = 1232 + 16 * rc m i f k' by omega] at he
      rw [← he]
      refine bytes16 (hM hmR1 hnR1 _ _ (by decide) (by decide)) (hM hmR0 hnR0 _ _ (by decide) (by omega)) hl0 ?_
      rw [hw8, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hl8
    have hB' : bytesOf st1.data.dmem (R m + BitVec.ofNat 64 2272) 16 = u128B (rc m i f k') := by
      have e := ByteVecKit.bytesOf_append st1.data.dmem (R m + BitVec.ofNat 64 2272) 8 8
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at e
      show bytesOf st1.data.dmem (R m + BitVec.ofNat 64 2272) (8 + 8) = _
      rw [e, bytes_lo8 (hM hmR1 hnR1 2272 8 (by decide) (by decide)),
        bytes_lo8 (hM hmR1 hnR1 (2272 + 8) 8 (by decide) (by decide))]
      show lo8 (word st1.data.dmem (R m + BitVec.ofNat 64 2272)) ++
        lo8 (word st1.data.dmem (R m + BitVec.ofNat 64 2280)) = _
      rw [hl16, hl24]
      rfl
    have hpay : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = payB m i f (rc m i f k') := by
      rw [sp_r]
      show bytesOf st1.data.dmem (R m + BitVec.ofNat 64 2256) (16 + 16) = _
      rw [ByteVecKit.bytesOf_append, BitVec.add_assoc, ← BitVec.ofNat_add]
      show bytesOf st1.data.dmem (R m + BitVec.ofNat 64 2256) 16 ++
        bytesOf st1.data.dmem (R m + BitVec.ofNat 64 2272) 16 = _
      rw [hA, hB']
      rfl
    obtain ⟨tM, tN, tZ, tG, -⟩ := hx.tM i hB.rng.1 hB.rng.2
    have tN' := tN
    unfold NoWrap at tN'
    have tZ' := tZ
    unfold Apart at tZ'
    have tG' := tG
    unfold Apart at tG'
    have hxo : (xT m i + BitVec.ofNat 64 16).toNat = (xT m i).toNat + 16 := toNat_add_ofNat _ _ (by omega_only [tN'])
    have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
    have hwn : (R m + BitVec.ofNat 64 8 - BitVec.ofNat 64 (stack + 248)).toNat = (R m).toNat + 8 - (stack + 248) := by
      rw [toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
    have hv96 : (SP m + BitVec.ofNat 64 96).toNat = (R m).toNat + 112 := by rw [sp_r]; exact r_off hpre (by decide)
    have hsp := part_ok tM tN hB.k0 (b := xT m i + BitVec.ofNat 64 16) (n := 16) (by rw [hxo]; omega_only [])
      (by rw [hxo]; omega_only [])
    have hpp : bytesOf st1.data.dmem (xT m i + BitVec.ofNat 64 16) 16 = ppB m.dmem (xT m i) := by
      unfold bytesOf ppB
      refine List.map_congr_left fun j hj => congrArg (fun o => Option.getD o 0) ?_
      have hj' := List.mem_range.mp hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine (hf1 _ fun ⟨p, hp, h1, h2⟩ => ?_).trans (tup_st hpre hx hB.rng hB.fr h0 (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rw [toNat_add_ofNat _ _ (by omega_only [tN', hj'])] at h1 h2
      rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega_only [h1, h2, tZ', g0, g2, g3, hK, hj']
    have hlen : (datB m i f k').length + 16 < 2 ^ 62 := by
      rw [datB_length m i f k' (by omega)]
      have := nR_le m i f
      omega
    have hrsi : reg st1.data .rsi = xT m i + BitVec.ofNat 64 16 :=
      (reg_of hm1 si1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans (by
        rw [show (88 : Nat) = 16 + 72 from rfl, ← sp_r]
        exact hX.yr.yb.ws (72, _) (by simp [tbF, tbT])))
    have hrdx : reg st1.data .rdx = xT m i + BitVec.ofNat 64 16 + BitVec.ofNat 64 16 :=
      (reg_of hm1 dx1).trans ((load_eq (r := 0) rfl hmR (by decide)).trans (by
        rw [show (152 : Nat) = 16 + 136 from rfl, ← sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hX.yr.yb.ws (136, _) (by simp [tbF, tbT])))
    refine se_call hse hpre hX.yr.yb hX.yr.rb hX.dv (lim := [(0, 8, 16), (0, 2256, 2288)]) (by decide) (by decide)
      (by decide) (by decide) (by decide) hf1 hk1 hm1.df ((reg_of hm1 sp1).trans (eval_ptr rfl 8))
      ((reg_of hm1 di1).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) hrsi hrdx (by decide) hlen hsp.1 hsp.2
      (by unfold Apart; rw [hxo, hwn]; omega_only [tZ', g0, g2, g3, hK])
      (by unfold Apart; rw [hxo, hv96]; omega_only [tZ', g0, g2, g3, hK]) (by unfold Apart; rw [hxo]; omega_only [tG'])
      hpc1 fun st2 hpc2 hY2 hrb2 hpR hD2 hcs hfc => ?_
    have hf := hf1.trans hfc
    have hkw : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl <;> rfl)).trans (reg_all hm1 kp1 hq)
    rw [hpp] at hD2
    refine .done _ ⟨hpc2, ⟨hY2, (kf_word hpre hf (kf_se (by decide) (by decide))).trans hX.yr.f48,
      by rw [hkw .r13 (by simp), hpR]; exact hX.yr.r13, hX.yr.ne, hrb2⟩, by rw [hkw .r14 (by simp)]; exact hX.r14,
      kf_ds hpre hf (kf_se (o := 1216) (n := 16 * 58) (by decide) (by decide)) hX.ends, hX.lt,
      (hkw .rbx (by simp)).trans hX.rbx, (hcs .r15 rfl).trans ((reg_of hm1 r151).trans ?_),
      (hkw .r12 (by simp)).trans hX.r12,
      (hcs .rbp rfl).trans ((reg_of hm1 bp1).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)),
      (kf_bytes hpre hfc (kf_or (kf_walk (by decide)) (kf_out (fun _ h => h) (by decide)))).trans hpay, hD2⟩
    refine (eval_ptr rfl 8).trans ?_
    rw [hpR, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

end

end X86.Pilot.NewCall0XChSteps15

module

public import X86.Pilot.NewCall0XChSteps13
public import X86.Pilot.NewCall0XChSe
public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XChLen
import all X86.Pilot.NewCall0XChW

/-!
# `__aggregate_with`'s witness task (`New_call`): `chain_ends`' loop, the inputs' address and payload

`t442`: the address's 16 bytes at frame 144, `spec_extend` of them. `t453`: `spec_extend` of the payload at 2240.
-/

namespace X86.Pilot.NewCall0XChSteps14

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XChModel X86.Pilot.NewCall0XChCuts
  X86.Pilot.NewCall0XChComp X86.Pilot.NewCall0XChKit X86.Pilot.NewCall0XChW X86.Pilot.NewCall0XChAl
  X86.Pilot.NewCall0XChKit3 X86.Pilot.NewCall0XChKit4 X86.Pilot.PushKit X86.Pilot.STHPush
  X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XChKit6 X86.Pilot.NewCall0XChSe X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XW1367 X86.Pilot.NewCall0XChLen

@[expose] public section

theorem a160 : wrN w442.S0 0 160 4 (.un .trunc .W32 (.load 0 40 8)) = true := by decide +kernel
theorem a164 : wrN w442.S0 0 164 2 (.lit 0) = true := by decide +kernel
theorem a166 : wrN w442.S0 0 166 1 (.lit 0) = true := by decide +kernel
theorem a167 : wrN w442.S0 0 167 1 (.un .trunc .W8 (.reg .rbx)) = true := by decide +kernel
theorem a168 : wrN w442.S0 0 168 8 (.lit 0) = true := by decide +kernel

/-- The address's bytes from their writes. -/
theorem addr_bytes {d : DataMem} {a lo : BitVec 64} {t : UInt8}
    (h0 : ∀ j < 4, d.get? (a + BitVec.ofNat 64 j) = some (byteOf lo j))
    (h1 : ∀ j, 4 ≤ j → j < 7 → d.get? (a + BitVec.ofNat 64 j) = some 0)
    (h7 : d.get? (a + BitVec.ofNat 64 7) = some t)
    (h8 : ∀ j, 8 ≤ j → j < 16 → d.get? (a + BitVec.ofNat 64 j) = some 0) :
    bytesOf d a 16 = addrT t (WotsMessageDigest.layerHi (BitVec.ofNat 64 0)) lo := by
  have l0 : ∀ j < 3, byteOf (WotsMessageDigest.layerHi (BitVec.ofNat 64 0)) j = 0 := by decide
  simp only [bytesOf, addrT, List.range, List.range.loop, List.map]
  rw [h0 0 (by decide), h0 1 (by decide), h0 2 (by decide), h0 3 (by decide), h1 4 (by decide) (by decide),
    h1 5 (by decide) (by decide), h1 6 (by decide) (by decide), h7, h8 8 (by decide) (by decide),
    h8 9 (by decide) (by decide), h8 10 (by decide) (by decide), h8 11 (by decide) (by decide),
    h8 12 (by decide) (by decide), h8 13 (by decide) (by decide), h8 14 (by decide) (by decide),
    h8 15 (by decide) (by decide), l0 0 (by decide), l0 1 (by decide), l0 2 (by decide)]
  rfl

theorem tw8 {f : Nat} (hf : f < 3) : byteOf (UnOp.apply .trunc .W8 (BitVec.ofNat 64 (1 + 32 * f))) 0 =
    UInt8.ofNat (1 + 32 * f) := by
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 by omega) with rfl | rfl | rfl <;> decide

theorem b0 (j : Nat) : byteOf (BitVec.ofNat 64 0) j = 0 := by
  unfold byteOf
  simp

variable [AllocModel] [XHost]

/-- **Appending the payload** (453 to 457). -/
theorem t453 {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend.sym) SpecExtend.Pre SpecExtend.PostLv) : T453 k := by
  intro m hpre _ i d0 ⟨f, k'⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yr.yb.xh.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 457)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E I442 st.data := by
    have h0 : Match E (init [3392] [(.rbp, .ptr 0 112), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans ((sp_r m 96).trans (eval_ptr rfl 112).symm),
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w453_ok with kp0 di0 si0 dx0 bp0 sp0 ra0 ww0 rg0
  walk_open0 hp w453 hwf hX.pc hm as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  obtain ⟨sM, sN, sW, sV, sG⟩ := src_frame hpre hB (o := 2240) (n := 32) (by decide) (by decide) (by decide)
  have hlt := hX.lt
  have hnr := nR_le m i f
  have hlen : (datB m i f k' ++ ppB m.dmem (xT m i) ++ addrT (UInt8.ofNat (1 + 32 * f))
      (WotsMessageDigest.layerHi (BitVec.ofNat 64 0)) (BitVec.ofNat 64 (eN m i))).length + 32 < 2 ^ 62 := by
    simp only [List.length_append, datB_length m i f k' (by omega), ppB, ByteVecKit.bytesOf_length, addrT,
      List.length_cons, List.length_nil]
    omega
  have hdx : R m + BitVec.ofNat 64 2288 = SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 32 := by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  refine se_call hse hpre hX.yr.yb hX.yr.rb hX.dv (lim := [(0, 8, 16)]) (by decide) (by decide) (by decide)
    (by decide) (by decide) hf1 hk1 hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    ((reg_of hm1 di0).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm))
    ((reg_of hm1 si0).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm))
    ((reg_of hm1 dx0).trans ((eval_ptr rfl 2288).trans hdx)) (by decide) hlen sM sN sW sV sG hpc1
    fun st2 hpc2 hY2 hrb2 hpR hD2 hcs hfc => ?_
  have hf := hf1.trans hfc
  have hkw : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => (hcs q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
      (reg_all hm1 kp0 hq)
  have hpay : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 2240) 32 = payB m i f (rc m i f k') :=
    (kf_bytes hpre hf1 (kf_walk (by decide))).trans hX.pay
  rw [hpay] at hD2
  refine .done _ ⟨hpc2, ⟨hY2, (kf_word hpre hf (kf_se (by decide) (by decide))).trans hX.yr.f48,
    by rw [hkw .r13 (by simp), hpR]; exact hX.yr.r13, hX.yr.ne, hrb2⟩, by rw [hkw .r14 (by simp)]; exact hX.r14,
    kf_ds hpre hf (kf_se (o := 1216) (n := 16 * 58) (by decide) (by decide)) hX.ends, hX.lt,
    (hkw .rbx (by simp)).trans hX.rbx, by rw [hkw .r15 (by simp), hpR]; exact hX.r15,
    (hkw .r12 (by simp)).trans hX.r12, ?_⟩
  rw [datB_succ m i f k' hX.lt]
  simpa only [inpB, payB, List.append_assoc] using hD2

/-- **Appending the address** (442 to 453). -/
theorem t442 {k : Nat} (hp : Placed code k)
    (hse : Spec (Labels.label X86.Code.F.Spec_extend.sym) SpecExtend.Pre SpecExtend.PostLv) : T442 k := by
  intro m hpre _ i d0 ⟨f, k'⟩ st _ hX
  dsimp only at hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.yr.yb.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 453)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E I442 st.data := by
    have h0 : Match E (init [3392] [(.rbp, .ptr 0 112), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hX.rbp.trans ((sp_r m 96).trans (eval_ptr rfl 112).symm),
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hidx : E.load 0 40 8 = BitVec.ofNat 64 (eN m i) := by
    rw [load_eq (r := 0) rfl hmR (by decide), show (40 : Nat) = 16 + 24 from rfl, ← sp_r]
    exact hX.yr.yb.ws (24, BitVec.ofNat 64 (idxN m.dmem (xT m i))) (by simp [tbF, tbT])
  ok_split w442_ok with kp0 ax0 di0 si0 dx0 bp0 sp0 ra0 m160 m164 m166 m167 m168 ww0 rg0
  walk_open0 hp w442 hwf hX.pc hm as st1 hm1 hc1 hpc1
  have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 := hm1.kept hwf
  obtain ⟨sM, sN, sW, sV, sG⟩ := src_frame hpre hB (o := 144) (n := 16) (by decide) (by decide) (by decide)
  have hlt := hX.lt
  have hnr := nR_le m i f
  have hlen : (datB m i f k' ++ ppB m.dmem (xT m i)).length + 16 < 2 ^ 62 := by
    simp only [List.length_append, datB_length m i f k' (by omega), ppB, ByteVecKit.bytesOf_length]
    omega
  have hdx : R m + BitVec.ofNat 64 176 = SP m + BitVec.ofNat 64 144 + BitVec.ofNat 64 16 := by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha : ∀ j, SP m + BitVec.ofNat 64 144 + BitVec.ofNat 64 j = R m + BitVec.ofNat 64 (160 + j) := fun j => by
    rw [sp_add, show 16 + 144 + j = 160 + j by omega]
  have haddr : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 144) 16 = addrT (UInt8.ofNat (1 + 32 * f))
      (WotsMessageDigest.layerHi (BitVec.ofNat 64 0)) (BitVec.ofNat 64 (eN m i)) := by
    refine addr_bytes (fun j hj => ?_) (fun j h1 h2 => ?_) ?_ (fun j h1 h2 => ?_)
    · rw [ha, wr_get hm1 rfl a160 (by decide) hj]
      show some (byteOf (UnOp.apply .trunc .W32 (E.load 0 40 8)) j) = _
      rw [byteOf_trunc32 _ hj, hidx]
    · rw [ha]
      rcases (show j = 4 ∨ j = 5 ∨ j = 6 by omega) with rfl | rfl | rfl
      · exact (wr_get hm1 rfl a164 (by decide) (j := 0) (by decide)).trans (congrArg some (b0 0))
      · exact (wr_get hm1 rfl a164 (by decide) (j := 1) (by decide)).trans (congrArg some (b0 1))
      · exact (wr_get hm1 rfl a166 (by decide) (j := 0) (by decide)).trans (congrArg some (b0 0))
    · rw [ha]
      refine (wr_get hm1 rfl a167 (by decide) (j := 0) (by decide)).trans (congrArg some ?_)
      show byteOf (UnOp.apply .trunc .W8 (st.data.regs.get64 .rbx)) 0 = _
      rw [hX.rbx]
      exact tw8 hX.yr.yb.lt
    · rw [ha, show 160 + j = 168 + (j - 8) by omega]
      exact (wr_get hm1 rfl a168 (by decide) (j := j - 8) (by omega)).trans (congrArg some (b0 _))
  refine se_call hse hpre hX.yr.yb hX.yr.rb hX.dv (lim := [(0, 8, 16), (0, 160, 176)]) (by decide) (by decide)
    (by decide) (by decide) (by decide) hf1 hk1 hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8))
    ((reg_of hm1 di0).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm))
    ((reg_of hm1 si0).trans ((eval_ptr rfl 160).trans (sp_r m 144).symm))
    ((reg_of hm1 dx0).trans ((eval_ptr rfl 176).trans hdx)) (by decide) hlen sM sN sW sV sG hpc1
    fun st2 hpc2 hY2 hrb2 hpR hD2 hcs hfc => ?_
  have hf := hf1.trans hfc
  have hkw : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => (hcs q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
      (reg_all hm1 kp0 hq)
  rw [haddr] at hD2
  exact .done _ ⟨hpc2, ⟨hY2, (kf_word hpre hf (kf_se (by decide) (by decide))).trans hX.yr.f48,
    by rw [hkw .r13 (by simp), hpR]; exact hX.yr.r13, hX.yr.ne, hrb2⟩, by rw [hkw .r14 (by simp)]; exact hX.r14,
    kf_ds hpre hf (kf_se (o := 1216) (n := 16 * 58) (by decide) (by decide)) hX.ends, hX.lt,
    (hkw .rbx (by simp)).trans hX.rbx, by rw [hkw .r15 (by simp), hpR]; exact hX.r15,
    (hkw .r12 (by simp)).trans hX.r12,
    (hcs .rbp rfl).trans ((reg_of hm1 bp0).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)),
    (kf_bytes hpre hf (kf_se (o := 2240) (n := 32) (by decide) (by decide))).trans hX.pay, hD2⟩

end

end X86.Pilot.NewCall0XChSteps14

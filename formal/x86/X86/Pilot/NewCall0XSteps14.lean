module

public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XKit14
public import X86.Pilot.NewCall0XKit15
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XW1393

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's path loop's end

`s1393`: below level 16 the next level (1367); at level 16 the root copied to frame 987, the bottom digits' copies (784,
RBX, 1008, 960), `message_digest(pp, 1, index >> 16, randomizer, root)` into frame 576 (`dgT`).
-/

namespace X86.Pilot.NewCall0XSteps14

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XKit14 X86.Pilot.NewCall0XKit15 X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XW1393
  X86.Pilot.NewCall0XCopy2

@[expose] public section

variable [AllocModel] [XHost]

/-- **The next level, or the top digest** (1393 to 1367 or 1438). -/
theorem s1393 {k : Nat} (hp : Placed code k)
    (hmd : Spec (Labels.label X86.Code.F.Wots_message_digest.sym) WotsMessageDigest.Pre WotsMessageDigest.Post) :
    S1393 k := by
  intro m hpre hx i d0 lv st h0 hX
  obtain ⟨g0, -, g2, g3, -, g5, -⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hB := hX.xh.xb
  obtain ⟨-, hnR⟩ := mapR hpre hB.cf.kept
  have hnR' := hnR
  unfold NoWrap at hnR'
  have hlo := hX.lo
  have hhi := hX.hi
  have he32 : idxN m.dmem (xT m i) < 2 ^ 32 := Nat.mod_lt _ (by decide)
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1438)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl (mapR hpre hB.cf.kept).1 (by omega), sp_r]
  have hm : Match E S1393 st.data := by
    have h0' : Match E (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm,
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1393x_ok0 with kp0 bx0 r140 di0 sp0 r130 mem0 rg0
  ok_split w1393x_ok1 with kp bx cx dx si di sp r8 r9 r13 ra a16 cpm cp1 cp2 cp3 ww rg
  have hrbx : E.regs .rbx = BitVec.ofNat 64 lv := hX.rbx
  walk_open hp w1393x hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- The next level.
    have hl1 : lv + 1 ≤ 16 := by
      refine Classical.byContradiction fun hc => ?_
      have e : lv = 16 := by omega
      subst e
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      rw [hrbx] at hc1
      exact absurd hc1 (by decide)
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
    have hsp : rspOf st1.data = SP m := (reg_of hm1 sp0).trans (eval_ptr rfl 16)
    refine .done _ (.inl ⟨hpc1, ⟨xb_dmem hB he hm1.df hsp, by rw [he]; exact hX.xh.h⟩, by rw [he]; exact hX.ws,
      by omega_only [], hl1, hX.ok, by rw [he]; exact hX.cw, by rw [he, Nat.add_sub_cancel]; exact hX.cur, ?_,
      (reg_of hm1 di0).trans ((eval_ptr rfl 394).trans (sp_r m 378).symm), ?_,
      (reg_all hm1 kp0 (q := .r15) (by simp)).trans hX.r15, (reg_all hm1 kp0 (q := .rbp) (by simp)).trans hX.rbp,
      (reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12,
      (reg_of hm1 r130).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm)⟩)
    · refine (reg_of hm1 bx0).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hX.rbx]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_add]
    · refine (reg_of hm1 r140).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r14) = _
      rw [hX.r14]
      simp only [BinOp.apply, low_W64, ext_W64, sibA, lsO, Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
  · -- The top digest.
    have e : lv = 16 := by
      refine Classical.byContradiction fun hc => ?_
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      rw [hrbx] at hc1
      simp only [CmpOp.apply, low_W64, Bool.not_eq_eq_eq_not, Bool.not_false, beq_iff_eq, BinOp.apply,
        ext_W64] at hc1
      have := congrArg BitVec.toNat hc1
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      simp only [Width.bits] at this
      omega_only [this, hhi, hc]
    subst e
    have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans (hB.kp.trans hk1)
    obtain ⟨hmR1, -⟩ := mapR hpre hkm1
    have hso : (SP m + BitVec.ofNat 64 987).toNat = (R m).toNat + 1003 := by rw [sp_r]; exact r_off hpre (by decide)
    have hml : word st1.data.dmem (R m + BitVec.ofNat 64 16) = BitVec.ofNat 64 16 := by
      rw [hm1.word hwf (r := 0) (o := 16) (sz := 3392) (by rw [rg]; rfl) rfl (by decide), a16]
      rfl
    have hrcx : reg st1.data .rcx = BitVec.ofNat 64 (idxN m.dmem (xT m i) >>> 16) := by
      refine (reg_of hm1 cx).trans ?_
      show BinOp.apply .shr .W32 (st.data.regs.get64 .r15) (BitVec.ofNat 64 16) = _
      rw [hX.r15]
      exact shr32_16 he32
    have hr8 : reg st1.data .r8 = xT m i + BitVec.ofNat 64 2448 := by
      refine (reg_of hm1 r8).trans ?_
      have h16w : E.load 0 32 8 = xT m i := (hld 16 (by decide)).trans (hX.ws (16, xT m i) (by simp [tbF, tbT]))
      show BinOp.apply .add .W64 (BitVec.ofNat 64 2448) (E.load 0 32 8) = _
      rw [h16w]
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
    have hmsg : bytesOf st1.data.dmem (SP m + BitVec.ofNat 64 987) 16 = rootB m.dmem (xT m i) := by
      rw [sp_r]
      refine (bytes_copyY hm1 rfl cpm (by decide)).trans ?_
      exact (congrArg (fun a => bytesOf st.data.dmem a 16) (sp_r m 378).symm).trans hX.cur
    refine md_call hmd hpre hx h0 hB hX.xh.h hf1 (by decide) (by decide) hk1 hm1.df
      ((reg_of hm1 sp).trans (eval_ptr rfl 8)) (oo := 576) (ord := 2448) (n := 16) (by decide) (.inl (by decide))
      (by decide) ((reg_of hm1 di).trans ((eval_ptr rfl 592).trans (sp_r m 576).symm))
      ((reg_of hm1 si).trans hX.rbp) hr8 (reg_of hm1 r9 |>.trans ((eval_ptr rfl 1003).trans (sp_r m 987).symm))
      hml (by decide)
      (part_ok hmR1 hnR (Kept.refl _) (by rw [hso]; omega_only []) (by rw [hso]; omega_only [])).1
      (by rw [hso]; omega_only [hnR']) (.inl (by rw [hso]; omega_only [])) hpc1
      fun st2 hpc2 hB2 H2 hcs hkf hb2 => ?_
    have hK2 : ∀ o, 16 ≤ o → o < 3392 → (o < 592 ∨ 608 ≤ o) → (o < 8 ∨ 24 ≤ o) → (o < 800 ∨ 807 ≤ o) →
        (o < 976 ∨ 1040 ≤ o) → (o < 1232 ∨ 1275 ≤ o) →
        st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 h4 h5 h6 h7 => by
        have hq : (R m + BitVec.ofNat 64 o).toNat = (R m).toNat + o := r_off hpre h2
        refine (hkf o h1 h2 (by omega)).trans (hf1 _ ?_)
        rintro ⟨p, hp', q1, q2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rw [hq] at q1 q2
        rcases hp' with rfl | rfl | rfl | rfl <;> dsimp only at q1 q2 <;> omega
    have hk12 : ∀ o, 16 ≤ o → o < 3392 → (o < 592 ∨ 608 ≤ o) →
        st2.data.dmem.get? (R m + BitVec.ofNat 64 o) = st1.data.dmem.get? (R m + BitVec.ofNat 64 o) :=
      fun o h1 h2 h3 => hkf o h1 h2 (by omega)
    have hseg : ∀ {dO sO s n : Nat}, copyY w1393x.S1.mem 0 dO 0 sO n = true → 16 ≤ dO → dO + n ≤ 592 ∨ 608 ≤ dO →
        dO + n ≤ 3392 → sO = 16 + 320 + s → s + n ≤ 58 →
        CwSeg st2.data.dmem (R m + BitVec.ofNat 64 dO) (dgB m.dmem (xT m i)) s n :=
      fun {dO sO s n} hc h1 h2 h3 hs hn => by
        refine cw_keep (cw_copyY hm1 rfl hc h3 ?_) fun j hj => ?_
        · rw [hs]
          exact cw_sp hX.cw hn
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hk12 _ (by omega) (by omega) (by omega)
    have hrbx2 : st2.data.regs.get64 .rbx = E.load 0 343 8 := (hcs .rbx rfl).trans (reg_of hm1 bx)
    refine .done _ (.inr ⟨hpc2, ⟨hB2, H2⟩, ws_keep hX.ws fun p hp j hj => ?_, hX.ok, ?_, fun j hj => ?_,
      by rw [sp_r]; exact hseg cp1 (by decide) (.inr (by decide)) (by decide) rfl (by decide), fun j hj => ?_,
      by rw [sp_r]; exact hseg cp2 (by decide) (.inr (by decide)) (by decide) rfl (by decide),
      by rw [sp_r]; exact hseg cp3 (by decide) (.inr (by decide)) (by decide) rfl (by decide),
      (hcs .r12 rfl).trans ((reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12),
      (hcs .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm))⟩)
    · have := tbF_off p hp
      exact hK2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hb2, show reg st1.data .rdx = BitVec.ofNat 64 1 from reg_of hm1 dx, hrcx, hmsg]
      rfl
    · rw [← hX.cw j hj, sp_add]
      exact hK2 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hrbx2, byteOf_load hj (by decide), Env.base_eq (b := R m) (n := 3392) rfl]
      have := cw_sp hX.cw (s := 7) (n := 8) (by decide) j hj
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
      exact (congrArg (fun o => (o).getD 0) this).trans rfl

end

end X86.Pilot.NewCall0XSteps14

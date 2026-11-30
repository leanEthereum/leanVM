module

public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XKit3
import all X86.Pilot.NewCall0W6
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): after a chain value's push

`s1530`: the next value; after the last, the top layer (layer 0 done, its index at frame 24), or the result's store
(`Ok((Vec::new(), hints))`, the hints' header words as the slot's last three).
-/

namespace X86.Pilot.NewCall0XSteps4

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit3 X86.Pilot.NewCall0XSteps1
  X86.Pilot.NewCall0W6

@[expose] public section

theorem bit0_iff {l : Nat} (hl : l < 2) {b : Bool}
    (h : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 l) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b) :
    (l = 0 ↔ b = true) := by
  rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> subst h <;> decide

variable [AllocModel] [XHost]

/-- **After a chain value's push** (1530 to 1524, 1482 or the store). -/
theorem s1530 {k : Nat} (hp : Placed code k) : S1530 k := by
  intro m hpre _ i d0 ⟨l, c⟩ st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.xh.xb.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) 0
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept 0
  have hm : Match E S1530 st.data := by
    have h0 : Match E (init [3392] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hl2 : l < 2 := hX.xl.lt
  have hc58 : c < 58 := hX.lt
  have h40 : E.load 0 40 1 = BitVec.ofNat 64 l := by
    rw [load1, Env.base_eq (b := R m) (n := 3392) rfl]
    show BitVec.ofNat 64 ((st.data.dmem.get? (R m + BitVec.ofNat 64 40)).getD 0).toNat = _
    rw [← sp_r m 24, hX.xl.fl]
    simp only [Option.getD_some]
    show BitVec.ofNat 64 (l % 2 ^ 8) = _
    rw [Nat.mod_eq_of_lt (by omega)]
  have hr15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (16 * c) := hX.r15
  have hr15' : E.regs .r15 = BitVec.ofNat 64 (16 * c) := hr15
  ok_split w1530_ok with a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 b7 b8 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13
  walk_open hp w1530 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- The next value.
    have hne : c + 1 < 58 := by leaf_only hc1 [hr15'] [hc58]
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    have hsp : rspOf st1.data = SP m := (reg_of hm1 a3).trans (eval_ptr rfl 16)
    refine .done _ (.inl ⟨hpc1, ⟨xb_dmem hX.xh.xb he hm1.df hsp, by rw [he]; exact hX.xh.h⟩,
      by rw [he]; exact hX.xl, hne, (reg_all hm1 a1 (q := .r14) (by simp)).trans hX.r14, ?_,
      (reg_of hm1 a2).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm),
      (reg_all hm1 a1 (q := .r12) (by simp)).trans hX.r12, (reg_all hm1 a1 (q := .r13) (by simp)).trans hX.r13,
      (reg_all hm1 a1 (q := .rbp) (by simp)).trans hX.rbp⟩)
    rw [reg_of hm1 a4]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r15) = _
    rw [hr15, addN]
    congr 1
    omega
  · -- The next layer.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, h40] at hc1
    have hl0 : l = 0 := (bit0_iff hl2 hc1.1).mpr rfl
    have h57 : c = 57 := by leaf_only hc1.2 [hr15'] [hc58]
    subst hl0 h57
    have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf b7
    have hsp : rspOf st1.data = SP m := (reg_of hm1 b5).trans (eval_ptr rfl 16)
    have hxl := hX.xl
    rw [← he] at hxl
    refine .done _ (.inr (.inl ⟨hpc1, ⟨xb_dmem hX.xh.xb he hm1.df hsp, by rw [he, hsL_one]; exact hX.xh.h⟩,
      by decide, hxl.ok0, hxl.ok1, hxl.ly, hxl.c1, reg_of hm1 b2, ?_,
      (reg_all hm1 b1 (q := .r12) (by simp)).trans hX.r12, (reg_all hm1 b1 (q := .r13) (by simp)).trans hX.r13,
      (reg_all hm1 b1 (q := .rbp) (by simp)).trans hX.rbp⟩))
    rw [reg_of hm1 b4]
    exact byte0_merge _ 1 (by decide)
  · -- The result.
    simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true, h40] at hc1
    have hl1 : l = 1 := by
      have := (bit0_iff hl2 hc1.1)
      simp only [Bool.false_eq_true, iff_false] at this
      omega
    have h57 : c = 57 := by leaf_only hc1.2 [hr15'] [hc58]
    subst hl1 h57
    have hf2 := frR hm1 hwf c12 (r := 0) rfl (by decide)
    have hsp : rspOf st1.data = SP m := (reg_of hm1 c5).trans (eval_ptr rfl 16)
    have hB := xb_walk hpre hX.xh.xb hm1 hwf c12 rfl (by decide) hsp
    have hH := hat_walk hpre hX.xh.xb hX.xh.h hf2 (by decide) (live_walk hpre hf2 (by decide))
    rw [hs_end] at hH
    have kw : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (SP m + BitVec.ofNat 64 176 + BitVec.ofNat 64 o) =
        E.load 0 (192 + o) 8 := fun o ho => by
      rw [load_eq (r := 0) rfl hmR (by omega), BitVec.add_assoc, ← BitVec.ofNat_add, sp_r,
        show 16 + (176 + o) = 192 + o by omega]
      obtain ⟨g0, -, -, -, -, -, g6⟩ := geo hpre
      exact keepW hf2 (by rw [r_off hpre (by omega)]; omega) fun q ⟨p, hp, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rw [r_off hpre (by omega)]
        rcases hp with rfl | rfl <;> dsimp only at h1 h2 <;> omega
    have w0 : word st1.data.dmem (SP m + BitVec.ofNat 64 176) = st1.data.regs.get64 .r14 := by
      rw [reg_of hm1 c8]
      have h := kw 0 (by decide)
      rw [BitVec.add_zero] at h
      exact h
    have w8 : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 176) = st1.data.regs.get64 .rax :=
      (kw 8 (by decide)).trans (reg_of hm1 c2).symm
    have w16 : word st1.data.dmem (SP m + BitVec.ofNat 64 176 + BitVec.ofNat 64 16) = st1.data.regs.get64 .rcx :=
      (kw 16 (by decide)).trans (reg_of hm1 c4).symm
    have hW := hintsW_of hH.1
    rw [w0, w8, w16] at hW
    have hlx := lx_some (d := m.dmem) (T := xT m i) hX.xl.ok0 hX.xl.ok1
    refine .done _ (.inr (.inr ⟨hpc1,
      (reg_all hm1 c1 (q := .r12) (by simp)).trans (hX.r12.trans (sp_r m 1216)),
      (reg_all hm1 c1 (q := .r13) (by simp)).trans (hX.r13.trans (sp_r m 1231)),
      (reg_all hm1 c1 (q := .rbp) (by simp)).trans hX.rbp, hsp, hB.cf, hB.cst, hB.c1176, hB.fr, hB.kp, hB.lv, ?_,
      fun x hx => ?_⟩))
    · simp only [RVx, hlx]
      refine ⟨?_, hW⟩
      show [st1.data.regs.get64 .r15, st1.data.regs.get64 .r8, st1.data.regs.get64 .r9] = _
      rw [reg_of hm1 c9, reg_of hm1 c6, reg_of hm1 c7]
      rfl
    · simp only [BLx, hlx] at hx
      have hx' : x ∈ hBlksW st1.data.dmem (word st1.data.dmem (SP m + BitVec.ofNat 64 176))
          (ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 176)) (layerHs m.dmem (xT m i) 1 (dgT m.dmem (xT m i))
            (layerHs m.dmem (xT m i) 0 (dgB m.dmem (xT m i)) (hs0 m.dmem (xT m i)))).length
          fun j => ((layerHs m.dmem (xT m i) 1 (dgT m.dmem (xT m i))
            (layerHs m.dmem (xT m i) 0 (dgB m.dmem (xT m i)) (hs0 m.dmem (xT m i)))).getD j ([], [])).2.length := by
        rw [w0, w8]
        exact hx
      obtain ⟨hm', hne⟩ := blkW_sub hx'
      exact hH.2.2 x hm' hne

end

end X86.Pilot.NewCall0XSteps4

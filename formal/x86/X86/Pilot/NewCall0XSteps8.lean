module

public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XKit2
public import X86.Pilot.NewCall0XKit4
public import X86.Pilot.NewCall0XW1482

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's layers' head

`s1482`: at layer `l` (the walks `w1482a`, `w1482b` with RAX fixed), the layer's signature pointer is the tuple's
(`Lays`, nonzero: the array's end at 1628 is not reached), its codeword's digits are copied to 2240 and `l` stored at
24: the path's head at node 0 (`post1482`).
-/

namespace X86.Pilot.NewCall0XSteps8

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XSteps1
  X86.Pilot.NewCall0XW1482

@[expose] public section

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **Layer `l`'s entry read, its digits copied**: the path's head at node 0. -/
theorem post1482 {k l : Nat} (hpre : Pre m) {st st1 : MachineState} (hX : X1482 k m i d0 l st) {S : SState}
    {ret : BitVec 64} (hwf : (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret).WF)
    (hm1 : Match (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret) S st1.data)
    (kp : NewCall0WBase.keeps S [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] = true)
    (r13 : S.reg .r13 = some (.ptr 0 1247)) (bx : S.reg .rbx = some (.ptr 0 192))
    (sp : S.reg .rsp = some (.ptr 0 16)) (r14 : S.reg .r14 = some (.load 0 (1248 + 72 * l) 8))
    (r15 : S.reg .r15 = some (.lit 0)) (ww : writesWithin S [(0, 40, 48), (0, 2256, 2314)] = true)
    (cp : NewCall0XCopy.copyX S.mem 0 2256 0 (1256 + 72 * l) 58 = true)
    (fw : findWrite 0 40 S.mem = some (.reg .rcx, 0)) (hpc : st1.pc = Host.addrOf (k + 1496)) :
    X1496 k m i d0 l 0 st1 := by
  obtain ⟨hmR, -⟩ := mapR hpre hX.xh.xb.cf.kept
  have hl := hX.lt
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
  have hlv1 := live_walk hpre hf1 (by decide)
  have hk : ∀ o, 48 ≤ o → o < 2256 → st1.data.dmem.get? (R m + BitVec.ofNat 64 o) =
      st.data.dmem.get? (R m + BitVec.ofNat 64 o) := fun o h1 h2 => hf1 _ fun ⟨p, hp, q1, q2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rw [r_off hpre (by omega)] at q1 q2
    rcases hp with rfl | rfl <;> dsimp only at q1 q2 <;> omega
  have hw : ∀ o, 32 ≤ o → o + 24 ≤ 2256 →
      word st1.data.dmem (SP m + BitVec.ofNat 64 o) = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => word_congr fun j hj => by rw [sp_add]; exact hk _ (by omega) (by omega)
  have hc : ∀ {o s n : Nat} {x : BitVec 128}, 32 ≤ o → o + 16 + n ≤ 2256 →
      CwSeg st.data.dmem (SP m + BitVec.ofNat 64 o) x s n → CwSeg st1.data.dmem (SP m + BitVec.ofNat 64 o) x s n :=
    fun h1 h2 hc j hj => by rw [← hc j hj, sp_add]; exact hk _ (by omega) (by omega)
  have ly := hX.ly
  have hld : ∀ o, o + 8 ≤ 3376 →
      (Sym.load 0 (16 + o) 8).eval (Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) ret) =
        word st.data.dmem (SP m + BitVec.ofNat 64 o) := fun o ho => by
    show Env.load _ 0 (16 + o) 8 = _
    rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  -- The layer's source digits and signature.
  have hsrc : CwAt st.data.dmem (SP m + BitVec.ofNat 64 (1240 + 72 * l)) (xL m.dmem (xT m i) l) ∧
      word st.data.dmem (SP m + BitVec.ofNat 64 (1232 + 72 * l)) = sibA (xT m i) l 0 := by
    rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
    · exact ⟨by simpa [xL] using ly.c0, by rw [ly.p0]; simp only [sibA, lsO]⟩
    · exact ⟨by simpa [xL] using hX.c1, by rw [ly.p1]; simp only [sibA, lsO]⟩
  have hcw : CwAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) (xL m.dmem (xT m i) l) := by
    have c := hsrc.1
    unfold CwAt at c ⊢
    rw [sp_r] at c ⊢
    rw [show 16 + (1240 + 72 * l) = 1256 + 72 * l by omega] at c
    exact cw_copy hm1 (sz := 3392) rfl cp (by decide) c
  have hfl : st1.data.dmem.get? (SP m + BitVec.ofNat 64 24) = some (UInt8.ofNat l) := by
    have hb := hm1.bytesAt_write (b := R m) (sz := 3392) rfl (o := 40) (n := 1) (by decide) fun j hj => by
      obtain rfl : j = 0 := by omega
      exact fw
    have := hb 0 (by rw [List.length_map, List.length_range]; decide)
    rw [BitVec.add_zero] at this
    rw [sp_r, this]
    simp only [List.range_one, List.map_cons, List.map_nil, List.getElem_cons_zero, Option.some.injEq]
    show byteOf (st.data.regs.get64 .rcx) 0 = _
    rw [byteOf_mod]
    apply UInt8.toNat.inj
    simp only [UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    have := hX.rcx
    omega
  refine ⟨hpc, ⟨xb_walk hpre hX.xh.xb hm1 hwf ww rfl (by decide) hsp1,
    hat_walk hpre hX.xh.xb hX.xh.h hf1 (by decide) hlv1⟩, ⟨hl, hX.ok0, hX.ok1,
    ⟨(hw _ (by decide) (by decide)).trans ly.p0, (hw _ (by decide) (by decide)).trans ly.p1,
      hc (by decide) (by decide) ly.c0⟩, hc (by decide) (by decide) hX.c1, hcw, hfl⟩, by decide, ?_,
    reg_of hm1 r15, (reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm),
    (reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12,
    (reg_of hm1 r13).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm),
    (reg_all hm1 kp (q := .rbp) (by simp)).trans hX.rbp⟩
  rw [reg_of hm1 r14, show 1248 + 72 * l = 16 + (1232 + 72 * l) by omega, hld _ (by omega)]
  exact hsrc.2

/-- **The layers' head** (1482 to 1496). -/
theorem s1482 {k : Nat} (hp : Placed code k) : S1482 k := by
  intro m hpre hx i d0 l st _ hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  obtain ⟨hmR, -⟩ := mapR hpre hX.xh.xb.cf.kept
  have hl := hX.lt
  obtain ⟨-, tN, -⟩ := hx.tM i hX.xh.xb.rng.1 hX.xh.xb.rng.2
  unfold NoWrap at tN
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1628)).toBitVec
  have hwf : E.WF := env0 hpre hX.xh.xb.cf.kept _
  have hld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  have hnz : ∀ o, (xT m i + BitVec.ofNat 64 o).toNat = (xT m i).toNat + o → 0 < o →
      xT m i + BitVec.ofNat 64 o ≠ 0 := fun o h h0 e => by
    rw [e] at h
    simp at h
    omega
  rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl
  · have hm : Match E S1482a st.data := by
      have h0' : Match E (init [3392] [(.rax, .lit 0), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨by show st.data.regs.get64 .rax = _; rw [hX.rax]; rfl,
          (hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm, hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm,
          trivial⟩ trivial trivial trivial
      exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
    ok_split w1482a_ok with kp r13 bx sp r14 r15 a40 ww rg cp fw
    walk_open hp w1482a hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      rw [show (1248 : Nat) = 16 + 1232 from rfl, hld 1232 (by decide), hX.ly.p0] at hc1
      exact hnz 64 (toNat_add_ofNat _ _ (by omega)) (by decide) (by simpa [CmpOp.apply, BinOp.apply] using hc1)
    · exact .done _ (.inl (post1482 hpre hX hwf hm1 kp r13 bx sp r14 r15 ww cp fw hpc1))
  · have hm : Match E S1482b st.data := by
      have h0' : Match E (init [3392] [(.rax, .lit 1), (.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
        match_ofMachine ⟨rfl, trivial⟩ ⟨by show st.data.regs.get64 .rax = _; rw [hX.rax]; rfl,
          (hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm, hX.xh.xb.rsp.trans (eval_ptr rfl 16).symm,
          trivial⟩ trivial trivial trivial
      exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
    ok_split w1482b_ok with kp r13 bx sp r14 r15 a40 ww rg cp fw
    walk_open hp w1482b hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      rw [show (1320 : Nat) = 16 + 1304 from rfl, hld 1304 (by decide), hX.ly.p1] at hc1
      exact hnz 1264 (toNat_add_ofNat _ _ (by omega)) (by decide) (by simpa [CmpOp.apply, BinOp.apply] using hc1)
    · exact .done _ (.inl (post1482 hpre hX hwf hm1 kp r13 bx sp r14 r15 ww cp fw hpc1))

end

end X86.Pilot.NewCall0XSteps8

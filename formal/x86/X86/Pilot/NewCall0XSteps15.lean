module

public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XKit17
public import X86.Pilot.NewCall0XKit18
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XW1442

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's top codeword's test

`s1442`: the top digest not a codeword: the hints' streams dropped (1180, `InvalidSignature`); a codeword: the layers'
array (the layer signatures' addresses, both codewords' digits) and layer 0's head (1482).
-/

namespace X86.Pilot.NewCall0XSteps15

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XKit15 X86.Pilot.NewCall0XKit17 X86.Pilot.NewCall0XKit18 X86.Pilot.NewCall0XSteps1
  X86.Pilot.NewCall0XW1442

@[expose] public section

variable [AllocModel] [XHost]

/-- **Not a codeword: the hints' drop; else the layers' array** (1442 to 1180 or 1482). -/
theorem s1442 {k : Nat} (hp : Placed code k)
    (hdv : Spec (Labels.label X86.Code.F.Drop_5.sym) Drop5.Pre Drop5.Post) : S1442 k := by
  intro m hpre hx i d0 _ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xh.xb
  obtain ⟨hmR, -⟩ := mapR hpre hB.cf.kept
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1180)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hld : ∀ o, o + 8 ≤ 3376 → E.load 0 (16 + o) 8 = word st.data.dmem (SP m + BitVec.ofNat 64 o) :=
    fun o ho => by rw [load_eq (r := 0) rfl hmR (by omega), sp_r]
  have hm : Match E S1442 st.data := by
    have h0' : Match E (init [3392] [(.r13, .ptr 0 1247), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm,
        hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have hl0 : E.load 0 2256 1 = BitVec.ofNat 64
      ((if WotsCodeword.isCodeword (dgT m.dmem (xT m i)) then (1 : UInt8) else 0).toNat) := by
    rw [load1, Env.base_eq (b := R m) (n := 3392) rfl]
    show BitVec.ofNat 64 ((st.data.dmem.get? (R m + BitVec.ofNat 64 2256)).getD 0).toNat = _
    rw [← sp_r m 2240, hX.tag]
    rfl
  ok_split w1442x_ok0 with kp0 bx0 si0 di0 sp0 bp0 r130 ra0 ww0 rg0
  ok_split w1442x_ok1 with kp ax cx sp bp r13 l1248 l1320 c1 c2 c3 c4 c5 ww rg
  by_cases hc : WotsCodeword.isCodeword (dgT m.dmem (xT m i)) = true
  · simp only [hc, ↓reduceIte] at hl0
    walk_open hp w1442x hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      rw [hl0] at hc1
      exact absurd hc1 (by decide)
    · -- The layers' array.
      have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
      have hsp1 : rspOf st1.data = SP m := (reg_of hm1 sp).trans (eval_ptr rfl 16)
      have hlv1 := live_walk hpre hf1 (by decide)
      have hwd : ∀ {o so : Nat} {v : BitVec 64}, loadSym w1442x.S1.mem 0 (16 + o) 8 = .load 0 (16 + so) 8 →
          o + 8 ≤ 3376 → so + 8 ≤ 3376 → (so, v) ∈ tbF m i →
          word st1.data.dmem (SP m + BitVec.ofNat 64 o) = v := fun {o so v} hl ho hso hv => by
        refine (congrArg (word st1.data.dmem) (sp_r m o)).trans ?_
        refine (hm1.word hwf (r := 0) (o := 16 + o) (sz := 3392) (by rw [rg]; rfl) rfl (by omega)).trans ?_
        rw [hl]
        exact (hld so hso).trans (hX.ws (so, v) hv)
      have hb : CwAt st1.data.dmem (SP m + BitVec.ofNat 64 1240) (dgB m.dmem (xT m i)) := by
        have t784 := hX.t784
        have t1008 := hX.t1008
        have t960 := hX.t960
        rw [sp_r] at t784 t1008 t960
        have s1 : CwSeg st1.data.dmem (R m + BitVec.ofNat 64 1256) (dgB m.dmem (xT m i)) 0 7 :=
          cw_copyY hm1 (sz := 3392) rfl c1 (by decide) t784
        have s2 : CwSeg st1.data.dmem (R m + BitVec.ofNat 64 1256 + BitVec.ofNat 64 7) (dgB m.dmem (xT m i)) 7 8 :=
            fun j hj => by
          rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            show 1256 + (7 + j) = 1263 + j by omega,
            wr_get hm1 (sz := 3392) rfl c2 (by decide) hj, ← hX.rbx j hj]
          rfl
        have s3 : CwSeg st1.data.dmem (R m + BitVec.ofNat 64 1256 + BitVec.ofNat 64 15) (dgB m.dmem (xT m i)) 15
            16 := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact cw_copyY hm1 (sz := 3392) rfl c3 (by decide) t1008
        have s4 : CwSeg st1.data.dmem (R m + BitVec.ofNat 64 1256 + BitVec.ofNat 64 31) (dgB m.dmem (xT m i)) 31
            27 := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact cw_copyY hm1 (sz := 3392) rfl c4 (by decide) t960
        rw [sp_r]
        exact cw_join (cw_join (cw_join s1 s2) s3) s4
      have ht : CwAt st1.data.dmem (SP m + BitVec.ofNat 64 1312) (dgT m.dmem (xT m i)) := by
        have c := hX.cw1 hc
        unfold CwAt at c ⊢
        rw [sp_r] at c ⊢
        exact cw_copyY hm1 (sz := 3392) rfl c5 (by decide) c
      refine .done _ (.inr ⟨hpc1, ⟨xb_walk hpre hB hm1 hwf ww rfl (by decide) hsp1,
        hat_walk hpre hB hX.xh.h hf1 (by decide) hlv1⟩, by decide, hX.ok, hc,
        ⟨hwd (so := 88) l1248 (by decide) (by decide) (by simp [tbF]),
          hwd (so := 64) l1320 (by decide) (by decide) (by simp [tbF]), hb⟩, ht,
        reg_of hm1 ax, by rw [reg_of hm1 cx]; rfl, (reg_all hm1 kp (q := .r12) (by simp)).trans hX.r12,
        (reg_of hm1 r13).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm), reg_of hm1 bp⟩)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hl0
    walk_open hp w1442x hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · -- The hints' streams dropped.
      have hbad : lxHs m.dmem (xT m i) = none := by
        simp only [lxHs, hX.ok, Bool.true_and, hc, Bool.false_eq_true, ↓reduceIte]
      have hf1 := frR hm1 hwf ww0 (r := 0) rfl (by decide)
      have hptr : E.load 0 200 8 = ptrAt st.data.dmem (SP m + BitVec.ofNat 64 176) := by
        rw [hld 184 (by decide), ptrAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hlen : (E.load 0 208 8).toNat = lenAt st.data.dmem (SP m + BitVec.ofNat 64 176) := by
        rw [hld 192 (by decide), lenAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine NewCall0XKit17.drop_call hdv hpre hB hX.xh.h (by rw [hs0_len]; decide) hf1 (by decide) (by decide)
        (hm1.kept hwf) hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) ((reg_of hm1 di0).trans hptr)
        ((congrArg BitVec.toNat (reg_of hm1 si0)).trans hlen) hpc1
        fun st2 hpc2 hB2 hcs _ hp2 hc2 hFB => .done _ (.inl ⟨hpc2, hB2, hbad,
          (hcs .rbx rfl).trans ((reg_of hm1 bx0).trans (hptr.trans hp2.symm)), fun _ => by rw [hp2, hc2]; exact hFB,
          (hcs .r12 rfl).trans ((reg_all hm1 kp0 (q := .r12) (by simp)).trans hX.r12),
          (hcs .r13 rfl).trans ((reg_of hm1 r130).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm)),
          (hcs .rbp rfl).trans (reg_of hm1 bp0)⟩)
    · exfalso
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      rw [hl0] at hc1
      exact absurd hc1 (by decide)

end

end X86.Pilot.NewCall0XSteps15

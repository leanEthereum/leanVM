module

public import X86.Pilot.NewCall0XKit11
public import X86.Pilot.NewCall0XKit17
public import X86.Pilot.NewCall0XKit18
public import X86.Pilot.NewCall0XKit19
public import X86.Pilot.NewCall0XSteps1
public import X86.Pilot.NewCall0XW217

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's bottom codeword's test

`s217`: the bottom digest not a codeword: the hints' streams dropped (1180, `InvalidSignature`); a codeword: its tag
and digits copied, the tuple's fields stored, the chain values copied from the tuple (`memcpy`, 241).
-/

namespace X86.Pilot.NewCall0XSteps16

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call X86.Pilot.PushKit X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XComp
  X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit11
  X86.Pilot.NewCall0XKit15 X86.Pilot.NewCall0XKit17 X86.Pilot.NewCall0XKit18 X86.Pilot.NewCall0XKit19
  X86.Pilot.NewCall0XSteps1 X86.Pilot.NewCall0XW217 X86.Pilot.NewCall0XCopy2

@[expose] public section

variable [AllocModel] [XHost]

/-- **Not a codeword: the hints' drop; else the chain values' copy** (217 to 1180 or 241). -/
theorem s217 {k : Nat} (hp : Placed code k)
    (hdv : Spec (Labels.label X86.Code.F.Drop_5.sym) Drop5.Pre Drop5.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : S217 k := by
  intro m hpre hx i d0 _ st h0 hX
  obtain ⟨-, -, -, -, -, g5, -⟩ := geo hpre
  have hB := hX.xh.xb
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 241)).toBitVec
  have hwf : E.WF := env0 hpre hB.cf.kept _
  have hm : Match E S217x st.data := by
    have h0' : Match E (init [3392] [(.r12, .ptr 0 1232), (.rbx, .ptr 0 192), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.rbx.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm, hB.rsp.trans (eval_ptr rfl 16).symm, trivial⟩
        trivial trivial trivial
    exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  have htag := hX.tag
  rw [sp_r] at htag
  have hl0 : E.load 0 1232 1 = BitVec.ofNat 64
      ((if WotsCodeword.isCodeword (dgB m.dmem (xT m i)) then (1 : UInt8) else 0).toNat) := by
    rw [load1, Env.base_eq (b := R m) (n := 3392) rfl]
    show BitVec.ofNat 64 ((st.data.dmem.get? (R m + BitVec.ofNat 64 (16 + 1216))).getD 0).toNat = _
    rw [htag]
    rfl
  ok_split w217x_ok0 with r120 sp0 mem0 rg0
  ok_split w217x_ok1 with bx dx si di sp r12 ra l80 l104 l88 l152 c1 c2 ct ww rg
  by_cases hc : WotsCodeword.isCodeword (dgB m.dmem (xT m i)) = true
  · simp only [hc, ↓reduceIte] at hl0 htag
    walk_open hp w217x hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · exfalso
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      rw [tag_cond, hl0] at hc1
      exact absurd hc1 (by decide)
    · -- The chain values' copy.
      have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
      have hW1 : WordsAt st1.data.dmem (SP m) (tbF m i) := by
        have hT := ws_walk hpre hX.ws hf1 rfl
        have hw : ∀ {o : Nat} {s : Sym} {v : BitVec 64}, loadSym w217x.S1.mem 0 (16 + o) 8 = s → o + 8 ≤ 3376 →
            s.eval E = v → word st1.data.dmem (SP m + BitVec.ofNat 64 o) = v := fun {o s v} hl ho hv => by
          refine (congrArg (word st1.data.dmem) (sp_r m o)).trans ?_
          refine (hm1.word hwf (r := 0) (o := 16 + o) (sz := 3392) (by rw [rg]; rfl) rfl (by omega)).trans ?_
          rw [hl]
          exact hv
        have ha : ∀ c, BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 c) =
            xT m i + BitVec.ofNat 64 c := fun c => by
          rw [hX.r14]
          simp only [BinOp.apply, low_W64, ext_W64]
        intro p hp
        simp only [tbF, List.cons_append, List.mem_cons] at hp
        rcases hp with rfl | rfl | rfl | rfl | hp
        · exact hw (o := 64) l80 (by decide) (ha 1264)
        · exact hw (o := 72) l88 (by decide) hX.r15
        · exact hw (o := 88) l104 (by decide) (ha 64)
        · exact hw (o := 136) l152 (by decide) hX.r13
        · exact hT p hp
      have hcw := hX.cw hc
      unfold CwAt at hcw
      rw [sp_r] at hcw
      have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
      have hrsi : reg st1.data .rsi = xT m i + BitVec.ofNat 64 320 := by
        refine (reg_of hm1 si).trans ?_
        show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BitVec.ofNat 64 320) = _
        rw [hX.r14]
        simp only [BinOp.apply, low_W64, ext_W64]
      have ht1 : st1.data.dmem.get? (R m + BitVec.ofNat 64 96) = some 1 := by
        refine (NewCall0XCopy2.Match.copyY hm1 ct (bd := R m) (szd := 3392) rfl (by decide) rfl (i := 0)
          (by decide)).trans ?_
        show some ((st.data.dmem.get? (R m + BitVec.ofNat 64 (16 + 1216))).getD 0) = some 1
        rw [htag]
        rfl
      refine tmc_call hmc hpre hx h0 hB hX.xh.h hf1 (by decide) (by decide) (hm1.kept hwf) hm1.df hsp1
        (od := 1216) (os := 320) (n := 928) (by decide) (by decide) (by decide)
        ((reg_of hm1 di).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)) hrsi
        ((congrArg BitVec.toNat (reg_of hm1 dx)).trans rfl) hpc1 fun st2 hpc2 hB2 H2 hcs hkf hb2 => .done _ (.inr ?_)
      have hcwk : ∀ {o : Nat}, 16 ≤ o → o + 58 ≤ 1232 → copyY w217x.S1.mem 0 o 0 1233 58 = true →
          CwAt st2.data.dmem (R m + BitVec.ofNat 64 o) (dgB m.dmem (xT m i)) := fun {o} h1 h2 hcp =>
        cw_keep (cw_copyY hm1 (sz := 3392) rfl hcp (by omega) hcw) fun j hj => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hkf _ (by omega) (by omega) (.inl (by omega))
      refine ⟨hpc2, ⟨hB2, H2⟩, ws_keep hW1 fun p hp j hj => ?_, hc, ?_, ?_, ?_, fun c hc' => ?_,
        (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
        (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 192).trans (sp_r m 176).symm))⟩
      · have := tbF_off p hp
        exact hkf _ (by omega) (by omega) (.inl (by omega))
      · exact (congrArg st2.data.dmem.get? (sp_r m 80)).trans
          ((hkf 96 (by decide) (by decide) (.inl (by decide))).trans ht1)
      · rw [sp_r]
        exact hcwk (by decide) (by decide) c1
      · rw [sp_r]
        exact hcwk (by decide) (by decide) c2
      · refine (ds_of_bytes (n := 58) hb2 hc').trans ?_
        simp only [cvA, lsO, Nat.mul_zero, Nat.add_zero]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hl0
    walk_open hp w217x hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
    · -- To 1169, then the hints' streams dropped.
      have hbad : lxHs m.dmem (xT m i) = none := by
        simp only [lxHs, hc, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
      have he : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf mem0
      have hB1 : XB m i d0 st1 := xb_dmem hB he hm1.df ((reg_of hm1 sp0).trans (eval_ptr rfl 16))
      have H1 : HAt d0 st1.data.dmem (SP m + BitVec.ofNat 64 176) (hs0 m.dmem (xT m i)) := by
        rw [he]; exact hX.xh.h
      have hr12 : st1.data.regs.get64 .r12 = SP m + BitVec.ofNat 64 1216 :=
        (reg_of hm1 r120).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)
      let E' := Env.ofMachine st1.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1180)).toBitVec
      have hwf' : E'.WF := env0 hpre hB1.cf.kept _
      have hm' : Match E' S1169 st1.data := by
        have h0' : Match E' (init [3392] [(.r12, .ptr 0 1232), (.rsp, .ptr 0 16)]) st1.data :=
          match_ofMachine ⟨rfl, trivial⟩ ⟨(hr12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
            hB1.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
        exact h0'.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
      obtain ⟨hmR1, -⟩ := mapR hpre hB1.cf.kept
      have hld' : ∀ o, o + 8 ≤ 3376 → E'.load 0 (16 + o) 8 = word st1.data.dmem (SP m + BitVec.ofNat 64 o) :=
        fun o ho => by rw [load_eq (r := 0) rfl hmR1 (by omega), sp_r]
      ok_split w1169_ok with bx0 si0 di0 bp0 sp1 r121 r130 ra0 ww0 rg1
      walk_open hp w1169 hwf' hpc1 hm' [] [] as st2 hm2 hc2 hpc2
      have hf2 := frR hm2 hwf' ww0 (r := 0) rfl (by decide)
      have hptr : E'.load 0 200 8 = ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 176) := by
        rw [hld' 184 (by decide), ptrAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hlen : (E'.load 0 208 8).toNat = lenAt st1.data.dmem (SP m + BitVec.ofNat 64 176) := by
        rw [hld' 192 (by decide), lenAt, BitVec.add_assoc, ← BitVec.ofNat_add]
      refine NewCall0XKit17.drop_call hdv hpre hB1 H1 (by rw [hs0_len]; decide) hf2 (by decide) (by decide)
        (hm2.kept hwf') hm2.df ((reg_of hm2 sp1).trans (eval_ptr rfl 8)) ((reg_of hm2 di0).trans hptr)
        ((congrArg BitVec.toNat (reg_of hm2 si0)).trans hlen) hpc2
        fun st3 hpc3 hB3 hcs _ hp3 hc3 hFB => .done _ (.inl ⟨hpc3, hB3, hbad,
          (hcs .rbx rfl).trans ((reg_of hm2 bx0).trans (hptr.trans hp3.symm)), fun _ => by rw [hp3, hc3]; exact hFB,
          (hcs .r12 rfl).trans ((reg_of hm2 r121).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)),
          (hcs .r13 rfl).trans ((reg_of hm2 r130).trans ((eval_ptr rfl 1247).trans (sp_r m 1231).symm)),
          (hcs .rbp rfl).trans (reg_of hm2 bp0)⟩)
    · exfalso
      simp only [CondsOk, AllOf, SBool.eval, Sym.eval, and_true] at hc1
      rw [tag_cond, hl0] at hc1
      exact absurd hc1 (by decide)

end

end X86.Pilot.NewCall0XSteps16

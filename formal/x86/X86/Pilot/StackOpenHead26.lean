module

public import X86.Pilot.StackOpenHeadKit2
public import X86.Pilot.Reg0Inv

/-!
# `stack_open::open`'s head: the claims' `Vec` allocated (`H26`)

Walk `w26`: `derive_config`'s `Err` (the capacity word `-1`) refuted by the levels' block not wrapping; the config
copied to the body's slots (`CfgF`); `__rust_alloc(8 n + 8, 8)` by its contract, nonnull, to `At47` (`RegInv` by
`regInv_adds`).
-/

namespace X86.Pilot.StackOpenHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksA X86.Code.F.Stack_open_open

@[expose] public section

/-- `__rust_alloc`'s label. -/
def raL : Label := "_RNvCseLJZi906U4A_7___rustc12___rust_alloc"

section
variable [XHost] [AllocModel]

/-- **The claims' `Vec` allocated.** -/
theorem h26 {C : Callees} {K k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : H26 C K k := by
  intro m hpre st a
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPart hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := a.kp
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 47)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hr12 : st.data.regs.get64 .r12 = G m + BitVec.ofNat 64 1296 := a.r12.trans (aG hpre 1264)
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := a.bd.rsp.trans (bG hpre)
  have hm : Match E S26 st.data := by match_with using [S26] [hr12, hrsp] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  walk_keep hp w26 hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    cnd hc1
    rw [ld 1296 (by decide), ← aG hpre 1264] at hc1
    have hn := a.cfg.rBlk.nw
    unfold NoWrap at hn
    rw [hc1] at hn
    omega
  ok_split w26_ok with k0 a0 sp0 r0 l0 ww0 rg0 kp1 ax1 si1 di1 sp1 r121 l24 l1008 l1000 l320 l312 l976 l992 l912
    l984 ww1 rg1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hkm1 : Kept m.dmem st1.data.dmem := hk.trans hk1
  have hw1 : ∀ o, o + 8 ≤ 5456 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w26.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg1]; rfl) rfl ho
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 992) :=
    hm1.sameOutside_range hwf ww1 (r := 0) (sz := 5456) (lo := 24) (hi := 1016) rfl (gN.mono (by decide)) (by decide)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hcl : clN m + 1 ≤ 512 := by
    have := hpre.ck.max
    simp only [claimsOf, List.length_append, List.length_map, List.length_range, List.length_singleton] at this
    omega
  have h14 : st.data.regs.get64 .r14 = BitVec.ofNat 64 (clN m) :=
    a.r14.trans (BitVec.eq_of_toNat_eq (by simp only [clN, BitVec.toNat_ofNat]; omega))
  have hdi1 : st1.data.regs.get64 .rdi = BitVec.ofNat 64 ((clN m + 1) * 8) := by
    rw [reg_of hm1 di1]
    simp only [Sym.eval]
    rw [show E.regs .r14 = BitVec.ofNat 64 (clN m) from h14, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      mulN, addN]
    congr 1
    omega
  have hn1 : RustAlloc.sizeOf st1.data = (clN m + 1) * 8 := by
    unfold RustAlloc.sizeOf
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [hdi1, BitVec.toNat_ofNat]
    show _ % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hW1 : (RustAlloc.W st1.data).toNat = (rspOf m).toNat - 5456 - stack := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]; omega
  obtain ⟨wM, wN, wG⟩ := stackPart hpre (b := RustAlloc.W st1.data) (n := stack + 40) (by omega) (by omega)
  have hP : RustAlloc.Pre st1.data := by
    refine ⟨?_, by omega, wM.of_kept hkm1, wN, wG, hm1.df.trans (a.bd.cf.df.trans hpre.stk.df)⟩
    unfold RustAlloc.alignOf
    have hsi : (st1.data.regs.get64 .rsi).toNat = 8 := by rw [reg_of hm1 si1]; rfl
    show (st1.data.regs.get64 .rsi).toNat = 2 ^ (st1.data.regs.get64 .rsi).toNat.log2
    rw [hsi]
    rfl
  have hcf1 : CallFrame m (B m) (svWs m) st1.data :=
    cf_ofG hpre (CallFrame.walk (cf_toG hpre (a.bd.cfm a.kp)) hm1 hwf ww1
    (r := 0) (sz := 5456) rfl (by simp [wordsAvoid, shiftWs, svWs]) fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> exact absurd rfl hne)
  -- the bytes of region 0 from offset 24 are none of `__rust_alloc`'s
  let X : BitVec 64 → Prop := fun q =>
    st1.data.dmem.get? q = none ∨ InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q
  have hGX : ∀ o, 24 ≤ o → o < 5456 → ¬X (G m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    have eo : (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := by
      rw [toNat_add_ofNat _ _ (by omega), hG]
    rintro (h | h | h)
    · have := hkm1 _ (gM o h2); rw [h] at this; exact absurd this (by decide)
    · exact not_inRange_of_apart gA gN base_nw h2 h
    · rw [inRange_iff (by rw [hW1]; omega), hW1, eo] at h
      omega
  refine CallFrame.step hcf1 hpc1 hra hP (X := X) (fun d' hq => ⟨?_, hq.1.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · obtain ⟨⟨-, hok, -⟩, hnz⟩ := hq
    obtain ⟨hF, -, -, hfr⟩ := hok hnz
    exact hfr.mono fun q h => by
      rcases h with h | h | h
      · exact .inl (fresh_none hF h)
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  · intro p hp j hj
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bG hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hGX _ (by omega) (by omega)
  obtain ⟨⟨-, hok, hsv⟩, hnz⟩ := hq
  obtain ⟨hF, -, hadd, hfr2⟩ := hok hnz
  rw [hn1] at hF hadd hfr2
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  obtain ⟨-, g24N, g24A⟩ := stackPart hpre (b := G m + BitVec.ofNat 64 24) (n := 992)
    (by rw [toNat_add_ofNat _ _ (by omega), hG]; omega) (by rw [toNat_add_ofNat _ _ (by omega), hG]; omega)
  have toX : ∀ q, (InRange (reg st2.data .rax) ((clN m + 1) * 8) q ∨ InRange base size q ∨
      InRange (RustAlloc.W st1.data) (stack + 32) q) → X q := fun q h => by
    rcases h with h | h | h
    · exact .inl (fresh_none hF h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hf12 : SameOutside st.data.dmem st2.data.dmem (Cls K m st.data.dmem) := (hf1.trans hfr2).mono fun q h => by
    rcases h with h | h | h | h
    · exact .inl (stack_in hpre (b := G m + BitVec.ofNat 64 24) (n := 992)
        (by rw [toNat_add_ofNat _ _ (by omega), hG]; omega) (by rw [toNat_add_ofNat _ _ (by omega), hG]; omega) h)
    · exact .inr (.inr (WdcKit.none_of_kept hk1 (fresh_none hF h)))
    · exact .inr (.inl h)
    · exact .inl (stack_in hpre (b := RustAlloc.W st1.data) (n := stack + 32) (by omega) (by omega) h)
  have hl2 : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    have hne : q ≠ reg st2.data .rax := by
      rintro rfl
      have h0' := hF.2.1 0 (by omega)
      rw [show reg st2.data .rax + BitVec.ofNat 64 0 = reg st2.data .rax from BitVec.add_zero _] at h0'
      have := hk1 _ hq
      rw [h0'] at this
      exact absurd this (by decide)
    rw [hadd.2 q hne]
    exact live_eq hf1 (fun i hi h => not_inRange_of_apart g24A.symm base_nw g24N hi h) q
  have hps2 : ∀ q, PsBytes m.dmem (psP m) q → st2.data.dmem.get? q = m.dmem.get? q :=
    fun q hq => (hf12 q (ps_cls hpre a.psb hq)).trans (a.psb q hq)
  have kp2 : ∀ o, 24 ≤ o → o + 8 ≤ 5456 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hfr2.word fun i hi h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact hGX (o + i) (by omega) (by omega) (toX _ h)
  have mv : ∀ o o', loadSym w26.S1.mem 0 o 8 = .load 0 o' 8 → 24 ≤ o → o + 8 ≤ 5456 → o' + 8 ≤ 5456 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o') :=
    fun o o' hl h1 h2 h3 => by
      rw [kp2 o h1 h2, hw1 o h2, hl]
      exact ld o' h3
  have hcfg : CfgF m st2.data.dmem := by
    refine CfgAt.move a.cfg (hf12.mono fun q h => cls_wb hpre h) hk12 hl2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals rw [aG hpre, aG hpre]
    · exact mv _ _ l984 (by decide) (by decide) (by decide)
    · exact mv _ _ l912 (by decide) (by decide) (by decide)
    · exact mv _ _ l992 (by decide) (by decide) (by decide)
    · exact mv _ _ l976 (by decide) (by decide) (by decide)
    · exact mv _ _ l312 (by decide) (by decide) (by decide)
    · exact mv _ _ l320 (by decide) (by decide) (by decide)
    · exact mv _ _ l1000 (by decide) (by decide) (by decide)
    · exact mv _ _ l1008 (by decide) (by decide) (by decide)
  have hcm : CfgMiss m st2.data.dmem (reg st2.data .rax) ((clN m + 1) * 8) := fun q hq => by
    have hn : st1.data.dmem.get? q = none := fresh_none hF hq
    have nb : ∀ {p : BitVec 64} {c : Nat}, WdcModel.Blk m st.data.dmem p c → ¬InRange p (c * 8) q :=
      fun {p} {_} hb hr => by
      have h1 := hb.map (q - p).toNat hr
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at h1
      have h2 := hk1 _ h1
      rw [hn] at h2
      exact absurd h2 (by decide)
    have e1 : word st2.data.dmem (at' (B m) 880) = word st.data.dmem (at' (B m) 1272) := by
      rw [aG hpre, aG hpre]; exact mv _ _ l912 (by decide) (by decide) (by decide)
    have e2 : word st2.data.dmem (at' (B m) 952) = word st.data.dmem (at' (B m) 1264) := by
      rw [aG hpre, aG hpre]; exact mv _ _ l984 (by decide) (by decide) (by decide)
    have e3 : word st2.data.dmem (at' (B m) 280) = word st.data.dmem (at' (B m) 1296) := by
      rw [aG hpre, aG hpre]; exact mv _ _ l312 (by decide) (by decide) (by decide)
    have e4 : word st2.data.dmem (at' (B m) 944) = word st.data.dmem (at' (B m) 1288) := by
      rw [aG hpre, aG hpre]; exact mv _ _ l976 (by decide) (by decide) (by decide)
    rw [e1, e2, e3, e4]
    exact ⟨nb a.cfg.rBlk, nb a.cfg.fBlk⟩
  have hws1 : WordsAt st1.data.dmem (G m) (shiftWs 32 (headWs m)) :=
    WordsAt.walk (ws_toG hpre a.ws) hm1 hwf ww1 (r := 0) (sz := 5456) rfl
      (by simp [wordsAvoid, shiftWs, headWs]) fun q hq hne => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> exact absurd rfl hne
  have hws2 : WordsAt st2.data.dmem (B m) (headWs m) := ws_ofG hpre (hws1.keep hfr2 fun p hp i hi h => by
    obtain ⟨o1, o2⟩ : 120 ≤ p.1 ∧ p.1 ≤ 1112 := by
      simp only [shiftWs, headWs, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    exact hGX (p.1 + i) (by omega) (by omega) (toX _ h))
  have hc := a.cont
  rw [psOf_congr a.psb] at hc
  refine ⟨hpc2, ⟨by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl, hcf2.toE,
    (a.bd.fr.trans hf12).mono fun q h => h.elim id (cls_wr hk),
    fun q hq h1 h2 => (hl2 q (a.bd.ko q (fun h => h.elim h1 h2) hq)).trans (a.bd.lv q hq h1 h2),
    psOk_keep (m := { m with dmem := st.data.dmem }) a.bd.psOk
      (fun q hq => hf12 q (ps_cls hpre a.psb (.inl hq))) hk12 hl2,
    Reg0Alloc.regInv_adds (Reg0Alloc.regInv_same a.bd.ri (live_eq hf1 fun i hi h =>
      not_inRange_of_apart g24A.symm base_nw g24N hi h) hk1) hk2 (by omega) hF hadd,
    OodK.stepW hpre a.bd.ood hf12 fun q h => by
      rcases h with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))⟩, hcfg,
    ⟨hnz, hadd.1, hF.2.2.1, hF.1, hF.2.2.2, fun i hi => WdcKit.none_of_kept hkm1 (hF.2.1 i hi)⟩,
    hcm,
    (hcs2 _ rfl).trans ((reg_of hm1 r121).trans ((eval_ptr rfl 1296).trans (aG hpre 1264).symm)),
    (hcs2 _ rfl).trans ((reg_all hm1 kp1 (q := .r14) (by simp)).trans a.r14),
    (hcs2 _ rfl).trans ((reg_all hm1 kp1 (q := .r15) (by simp)).trans a.r15),
    (hcs2 _ rfl).trans ((reg_all hm1 kp1 (q := .rbx) (by simp)).trans a.rbx), hws2,
    by rw [psOf_congr hps2]; exact hc, hps2, hk.trans hk12⟩
end

end

end X86.Pilot.StackOpenHead

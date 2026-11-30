module

public import X86.Pilot.StackOpenBasis283
public import X86.Pilot.StackOpenHead26

/-!
# `stack_open::open`'s basis: the assertions and the claims' blocks (`b288`, cut 288 to 309)

Walk `w288b`: `lane_vars = log_n - 6` to frame 624, the powers' pointer to 136; the three panics refuted
(`len - p` does not borrow and is `n + 1`, `lane_vars > 5` as `log_n ≥ 16`), the empty branch by `n + 1 ≠ 0`; then
`__rust_alloc(40 (n + 1), 8)` by its contract (nonnull), the block fresh. The rest by `Fix281.moveC`, the powers by
`OwnV.keepC`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The assertions and the claims' blocks' allocation.** -/
theorem b288 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : B288 C K k := by
  intro m hpre phi lam st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 309)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hrbx : st.data.regs.get64 .rbx = G m + BitVec.ofNat 64 1160 := a.rbx.trans (aG hpre 1128)
  have hm : Match E S288b st.data := by match_with using [S288b] [hrsp, hrbx] [hG, hal, h0, h8, hGa]
  have ld : ∀ o, o + 8 ≤ 5456 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (gM.of_kept hk) ho
  have hcl := nt_le hpre
  have hlog := hpre.sh
  -- the frame's values as loads
  have hlen : lenAt st.data.dmem (at' (B m) 1128) = clN m + 1 + nPts m := by
    have := congrArg List.length a.lams
    simp only [vecE, esAt_len, lamsOf, powersE, List.length_map, List.length_range, ringOf_len,
      claimsOf_len] at this
    omega
  have L1176 : E.load 0 1176 8 = BitVec.ofNat 64 (clN m + 1 + nPts m) := by
    rw [ld 1176 (by decide), ← hlen]
    unfold lenAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, atAdd, aG hpre]
  have L144 : E.load 0 144 8 = BitVec.ofNat 64 (nPts m) := by
    rw [ld 144 (by decide), show G m + BitVec.ofNat 64 144 = at' (B m) 112 from (aG hpre 112).symm]
    exact fx.fw (112, _) (by unfold frameWs loopWs; exact List.mem_append_right _ (.tail _ (.tail _ (.head _))))
  have L128 : E.load 0 128 8 = BitVec.ofNat 64 (clN m) := by
    rw [ld 128 (by decide), show G m + BitVec.ofNat 64 128 = at' (B m) 96 from (aG hpre 96).symm]
    exact fx.fw (96, _) (by unfold frameWs loopWs; exact List.mem_append_right _ (.tail _ (.head _)))
  have L120 : E.load 0 120 8 = BitVec.ofNat 64 (logN m) := by
    rw [ld 120 (by decide), show G m + BitVec.ofNat 64 120 = at' (B m) 88 from (aG hpre 88).symm,
      fx.fw (88, _) (by unfold frameWs headWs; exact List.mem_append_left _ (.head _))]
    unfold logN
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have T1 : (BitVec.ofNat 64 (clN m + 1 + nPts m)).toNat = clN m + 1 + nPts m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have T2 : (BitVec.ofNat 64 (nPts m)).toNat = nPts m := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have T3 : (BinOp.apply .add .W64 (BitVec.ofNat 64 (clN m)) 1#64).toNat = clN m + 1 := by
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, addN, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have T4 : (BinOp.apply .sub .W64 (BitVec.ofNat 64 (clN m + 1 + nPts m)) (BitVec.ofNat 64 (nPts m))).toNat =
      clN m + 1 := by
    rw [subN (a := clN m + 1 + nPts m) (b := nPts m) (by omega), show clN m + 1 + nPts m - nPts m = clN m + 1 by omega,
      BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have T5 : (BinOp.apply .add .W64 (18446744073709551610#64) (BitVec.ofNat 64 (logN m))).toNat = logN m - 6 := by
    rw [show (18446744073709551610#64 : BitVec 64) = BitVec.ofNat 64 18446744073709551610 from rfl, addN,
      BitVec.toNat_ofNat, show 18446744073709551610 + logN m = (logN m - 6) + 18446744073709551616 by omega]
    simp only [Nat.reducePow, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)
  walk_keep hp w288b hwf a.pc hm as st1 hm1 hc1 hpc1
  all_goals cnd hc1
  all_goals simp only [L1176, L144, L128, L120, T1, T2, T3, T4, T5, Bool.or_eq_true, Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hc1
  · exfalso; omega
  · exact absurd (by simp) hc1.1
  · exfalso
    obtain ⟨h1, -, -⟩ := hc1
    rcases h1 with h1 | h1 <;> omega
  · exfalso; omega
  -- the allocation
  ok_split w288b_ok with di si sp r12 r14 ra m656 m168 ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hk01 : Kept (mE m).dmem st1.data.dmem := hk.trans hk1
  have hf1 := soG hm1 hwf ww rfl rfl
  have hcf1 := cf_keepG hpre fx.bd.cf hf1 (by decide) hm1.df hk1
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by
    show st1.data.regs.get64 .rsp = _
    rw [reg_of hm1 sp]
    exact eval_ptr rfl 24
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hw1 : ∀ o, o + 8 ≤ 5456 →
      word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym w288b.S4.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 5456) (by rw [rg]; rfl) rfl ho
  have hn1 : RustAlloc.sizeOf st1.data = 40 * (clN m + 1) := by
    unfold RustAlloc.sizeOf
    show (st1.data.regs.get64 .rdi).toNat = _
    rw [reg_of hm1 di]
    simp only [Sym.eval]
    rw [L128, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, addN, mulN, mulN, addN, BitVec.toNat_ofNat,
      show (clN m + 1) * 8 + (clN m + 1) * 8 * 4 = 40 * (clN m + 1) by omega]
    exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  have hW1 : (RustAlloc.W st1.data).toNat = (rspOf m).toNat - 5456 - stack := by
    unfold RustAlloc.W; rw [toNat_below (by omega), hs1]; omega
  obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := RustAlloc.W st1.data) (n := stack + 40) (by omega) (by omega)
  have hP : RustAlloc.Pre st1.data := by
    refine ⟨?_, by omega, wM.of_kept hk01, wN, wG, hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩
    unfold RustAlloc.alignOf
    have hsi : (st1.data.regs.get64 .rsi).toNat = 8 := by rw [reg_of hm1 si]; rfl
    show (st1.data.regs.get64 .rsi).toNat = 2 ^ (st1.data.regs.get64 .rsi).toNat.log2
    rw [hsi]
    rfl
  let X : BitVec 64 → Prop := fun q =>
    st1.data.dmem.get? q = none ∨ InRange base size q ∨ InRange (RustAlloc.W st1.data) (stack + 32) q
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  have hGX : ∀ o, 24 ≤ o → o < 5456 → ¬X (G m + BitVec.ofNat 64 o) := fun o h1 h2 => by
    have eo := eG o h2
    rintro (h | h | h)
    · have := gM.of_kept hk01 o h2; rw [h] at this; exact absurd this (by decide)
    · exact not_inRange_of_apart gA gN base_nw h2 h
    · rw [inRange_iff (wN.mono (by omega)), hW1, eo] at h; omega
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
  have hf2 : SameOutside st1.data.dmem st2.data.dmem X := hfr2.mono fun q h => by
    rcases h with h | h | h
    · exact .inl (fresh_none hF h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have hin1 := stk_ofG hpre (lim := [(0, 24, 32), (0, 168, 176), (0, 656, 664)]) (by decide)
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre (hf1.mono hin1)
  have hf12 : SameOutside st.data.dmem st2.data.dmem (WrC K m st.data.dmem) := (hf1.trans hf2).mono fun q h => by
    rcases h with h | h | h | h
    · exact .inl (hin1 q h)
    · exact .inr (.inr (WdcKit.none_of_kept hk1 h))
    · exact .inr (.inl h)
    · rw [inRange_iff (wN.mono (by omega)), hW1] at h; exact .inl ⟨by omega, by omega⟩
  have hl : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    have hne : q ≠ reg st2.data .rax := by
      rintro rfl
      have h0' := hF.2.1 0 (by omega)
      rw [BitVec.add_zero] at h0'
      have := hk1 _ hq
      rw [h0'] at this
      exact absurd this (by decide)
    rw [hadd.keep q hne]
    exact hl1 q
  have hri : Alloc.RegInv st2.data.dmem :=
    Reg0Alloc.regInv_adds (Reg0Alloc.regInv_same fx.bd.ri hl1 hk1) hk2 (by omega) hF hadd
  -- the words kept
  have hfT := hf1.trans hf2
  have kG : ∀ o, 32 ≤ o → o + 8 ≤ 5456 → (o + 8 ≤ 168 ∨ 176 ≤ o) → (o + 8 ≤ 656 ∨ 664 ≤ o) →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 h4 => hfT.word fun j hj h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      rcases h with ⟨p, hp, hp1, hp2⟩ | h
      · rw [eG _ (by omega)] at hp1 hp2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
      · exact hGX _ (by omega) (by omega) h
  have k2 : ∀ o, 24 ≤ o → o + 8 ≤ 5456 →
      word st2.data.dmem (G m + BitVec.ofNat 64 o) = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 => hf2.word fun j hj h => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
      exact hGX (o + j) (by omega) (by omega) h
  have hkb : ∀ o ∈ kbO, (o + 8 ≤ 136 ∨ 144 ≤ o) ∧ (o + 8 ≤ 624 ∨ 632 ≤ o) := by decide
  have kw : ∀ o, KeepB o → word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho => by
    have h1 := keepB_le ho
    have h2 : (o + 8 ≤ 136 ∨ 144 ≤ o) ∧ (o + 8 ≤ 624 ∨ 632 ≤ o) := by
      rcases ho with ho | ho
      · exact hkb o ho
      · omega
    rw [aG hpre]
    exact kG _ (by omega) (by omega) (by omega) (by omega)
  have hsp : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  obtain ⟨fx2, hps⟩ := Fix281.moveC hpre fx hf12 hk12 hsp hcf2 hl hri kw
  -- the powers
  have hO : (at' (B m) 1128).toNat = (rspOf m).toNat - 5416 + 1128 := by
    simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]
  obtain ⟨oM, oN, oG⟩ := stackPartE hpre (b := at' (B m) 1128) (n := 24) (by omega) (by omega)
  have h24 : ∀ q, InRange (at' (B m) 1128) 24 q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hfT q fun h => by
      have hq' := hq
      rw [inRange_iff oN, hO] at hq'
      rcases h with ⟨p, hp, hp1, hp2⟩ | h | h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp only at hp1 hp2 <;> omega
      · have := oM.of_kept hk01 (q - at' (B m) 1128).toNat hq
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel, h] at this
        exact absurd this (by decide)
      · exact notIn_of_apart oG oN base_nw hq h
      · rw [inRange_iff (wN.mono (by omega)), hW1] at h; omega
  obtain ⟨own2, hel⟩ := OwnV.keepC hpre a.lamO (by decide) hf12 hk12 hl h24
  have a624 : at' (B m) 624 = G m + BitVec.ofNat 64 656 := aG hpre 624
  have a136 : at' (B m) 136 = G m + BitVec.ofNat 64 168 := aG hpre 136
  have hptr : ptrAt st2.data.dmem (at' (B m) 1128) = word st.data.dmem (G m + BitVec.ofNat 64 1168) :=
    (word_in (a := at' (B m) 1128) (o := 8) (by decide) h24).trans
      (by show word _ (at' (B m) 1128 + BitVec.ofNat 64 8) = _; rw [atAdd, aG hpre])
  refine ⟨hpc2, fx2, ⟨(vecE_keep a.lamO.vec h24 hel).trans a.lams, own2, ?_, ?_, ?_⟩, ?_, hadd.new,
    fun q hq => WdcKit.none_of_kept hk01 (fresh_none hF hq), hnz, hF.2.2.1, hF.1, hF.2.2.2,
    ⟨st, fx, a.lams, a.lamO, hf12.mono fun q h => by
      rcases h with h | h | h
      · exact .inl (inStk_stack hpre h)
      · exact .inr (.inl h)
      · exact .inr (.inr h), hk12, hl, fun o h1 h2 h3 => by
        rw [aG hpre]; exact kG _ (by omega) (by omega) (by omega) (by omega), h24, hps,
      fun q hq => WdcKit.none_of_kept hk1 (fresh_none hF hq)⟩,
    by rw [hps]; exact a.cont⟩
  · rw [a624, k2 _ (by decide) (by decide), hw1 _ (by decide), m656]
    simp only [Sym.eval]
    rw [L120]
    apply BitVec.eq_of_toNat_eq
    rw [T5, BitVec.toNat_ofNat]
    unfold lvOf
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · rw [a136, k2 _ (by decide) (by decide), hw1 _ (by decide), m168, hptr]
    exact ld 1168 (by decide)
  · exact (hcs2 .r14 rfl).trans (reg_of hm1 r14)
  · refine (hcs2 .r12 rfl).trans ?_
    rw [reg_of hm1 r12]
    simp only [Sym.eval]
    rw [L128]
    exact addN _ _

end

end

end X86.Pilot.StackOpenBasis

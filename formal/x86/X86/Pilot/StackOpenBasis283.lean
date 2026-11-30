module

public import X86.Pilot.StackOpenBasisKit
public import X86.Pilot.StackOpenWalksB
public import X86.Pilot.AllocZeroed

/-!
# `stack_open::open`'s basis: `lambda`'s powers (`b283`, cut 283 to 288)

Walk `w283b` (RBX and RDI frame 1128, RSI RAX, RCX the frame's `n + 1 + p` at 64), then `field::powers` by its
contract: the block fresh (`Fresh`, `Adds`), slot `t` holding `powF gS lambda t` (`lamsOf`), owned (no byte of the
erased entry); the rest by `Fix281.moveC`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open X86.Pilot.StackOpenHead

@[expose] public section

/-- `field::powers`' label. -/
def powL : Label := X86.Code.F.Field_powers.sym

section
variable [XHost] [AllocModel]

/-- The terms' count is at most 512. -/
theorem nt_le {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) : clN m + 1 + nPts m ≤ 512 := by
  have := hpre.ck.max
  rw [ringOf_len, claimsOf_len] at this
  omega

/-- **`lambda`'s powers.** -/
theorem b283 {C : Callees} {K k : Nat} (hp : Placed code k) (hK : 368 ≤ K)
    (hft : FieldMul.tableAddr.toNat % 16 = 0)
    (hfp : Spec (Labels.label powL) FieldPowers.Pre FieldPowers.Post) : B283 C K k := by
  intro m hpre phi lam st a
  have fx := a.fx
  obtain ⟨hB, hG, hS1, hS2, h0, h8⟩ := geo hpre
  obtain ⟨gM, gN, gA⟩ := stackPartE hpre (b := G m) (n := 5456) (by omega) (by omega)
  have hk := fx.bd.cf.kept
  have hal := hpre.al
  have hGa : (G m).toNat % 16 = 0 := by omega
  let E := Env.ofMachine st.data [(G m, 5456)] (fun _ => 0) (Host.addrOf (k + 288)).toBitVec
  have hwf : E.WF := by env_with [⟨gM.of_kept hk, gN⟩] [hG, h0, h8]
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := fx.bd.rsp.trans (bG hpre)
  have hm : Match E S283b st.data := by match_with using [S283b] [hrsp] [hG, hal, h0, h8, hGa]
  walk_keep hp w283b hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w283b_ok with kp bx cx si di sp ra ww rg
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hk01 : Kept (mE m).dmem st1.data.dmem := hk.trans hk1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 5456) (lo := 24) (hi := 32) rfl (gN.mono (by decide)) (by decide)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := by reg_fast [] []
  have hs1 : (rspOf st1.data).toNat = (rspOf m).toNat - 5424 := by
    rw [hsp1, toNat_add_ofNat _ _ (by omega), hG]; omega
  have hcf1 : CallFrame (mE m) (B m) (svWs m) st1.data := cf_ofG hpre (CallFrame.walk (cf_toG hpre fx.bd.cf) hm1 hwf
    ww (r := 0) (sz := 5456) rfl (by simp [wordsAvoid, shiftWs, svWs]) fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq
      exact absurd rfl hne)
  have eG : ∀ o, o < 5456 → (G m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 5448 + o := fun o ho => by
    rw [toNat_add_ofNat _ _ (by omega), hG]
  obtain ⟨-, zN, -⟩ := stackPartE hpre (b := G m + BitVec.ofNat 64 24) (n := 8) (by rw [eG 24 (by decide)]; omega)
    (by rw [eG 24 (by decide)]; omega)
  have hin24 : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InStk K m q := fun q h => by
    rw [inRange_iff zN, eG 24 (by decide)] at h
    exact ⟨by omega, by omega⟩
  -- `powers`' arguments
  have hO : (at' (B m) 1128).toNat = (rspOf m).toNat - 5416 + 1128 := by
    simp only [at']; rw [toNat_add_ofNat _ _ (by omega), hB]
  obtain ⟨oM, oN, oG⟩ := stackPartE hpre (b := at' (B m) 1128) (n := 24) (by omega) (by omega)
  have hout : FieldPowers.outOf st1.data = at' (B m) 1128 := by
    show st1.data.regs.get64 .rdi = _
    rw [reg_of hm1 di]
    exact (eval_ptr rfl 1160).trans (aG hpre 1128).symm
  have hcl := nt_le hpre
  have hw64 : word st.data.dmem (at' (B m) 64) = BitVec.ofNat 64 (clN m + 1 + nPts m) :=
    fx.fw (64, _) (by unfold frameWs loopWs nPts; exact List.mem_append_right _ (List.Mem.head _))
  have hcx : FieldPowers.nOf st1.data = clN m + 1 + nPts m := by
    show (st1.data.regs.get64 .rcx).toNat = _
    rw [reg_of hm1 cx]
    show (E.load 0 96 8).toNat = _
    rw [load_eq rfl (gM.of_kept hk) (by decide),
      show G m + BitVec.ofNat 64 96 = at' (B m) 64 from (aG hpre 64).symm, hw64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hN0 : FieldPowers.nOf st1.data ≠ 0 := by rw [hcx]; omega
  have hx : FieldPowers.xOf st1.data = lam := by
    show pair (st1.data.regs.get64 .rdx) (st1.data.regs.get64 .rsi) = _
    rw [reg_all hm1 kp (q := .rdx) (by simp), reg_of hm1 si]
    exact a.val
  -- the table
  have hro : RO K m FieldMul.tableAddr 16 := hpre.ro .ft trivial
  obtain ⟨-, rN, rS, rG, -⟩ := hro
  have hSn := stack_nw' hpre
  have ftT := ft_at hpre fx.bd
  have rS' := rS
  unfold Apart at rS'
  rw [hS1, hS2] at rS'
  have hgx : FieldPowers.gOf st1.data = gS := by
    unfold FieldPowers.gOf
    rw [(hf1.mono hin24).word128 fun i hi h => notIn_of_apart rS rN hSn (inRange_add rN hi) (inStk_stack hpre h)]
    exact ftT.2
  -- `powers`' window
  have hW : (MallocKit.W 96 st1.data).toNat = (rspOf m).toNat - 5424 - (stack + 96) := by
    unfold MallocKit.W; rw [toNat_below (by omega), hs1]
  obtain ⟨wM, wN, wG⟩ := stackPartE hpre (b := MallocKit.W 96 st1.data) (n := stack + 96 + 8) (by omega) (by omega)
  have hP : FieldPowers.Pre st1.data := by
    refine ⟨⟨by omega, wM.of_kept hk01, wN, wG, hm1.df.trans (fx.bd.cf.df.trans hpre.stk.df)⟩, by rw [hcx]; omega,
      by rw [hout]; exact oM.of_kept hk01, by rw [hout]; exact oN, ?_, by rw [hout]; exact oG,
      ftT.1.of_kept hk1, rN, hft, ?_, ?_, rG⟩
    · rw [hout]; unfold Apart; rw [hO, hW]; omega
    · unfold Apart; rw [hW]; omega
    · rw [hout]; unfold Apart; rw [hO]; omega
  -- `powers`' frame
  let X : BitVec 64 → Prop := fun q => InRange (at' (B m) 1128) 24 q ∨ st1.data.dmem.get? q = none ∨
    InRange base size q ∨ InRange (MallocKit.W 96 st1.data) (stack + 96) q
  have toX : ∀ d', FieldPowers.Post st1.data d' → SameOutside st1.data.dmem d'.dmem X := fun d' hq => by
    obtain ⟨-, -, -, hnz, hfr, -⟩ := hq
    refine hfr.mono fun q h => ?_
    rcases h with h | h | h | h
    · rw [hout] at h; exact .inl h
    · exact .inr (.inl (fresh_none (hnz hN0).2.2.1 h))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  -- an address of region 0 is in none of `powers`' writes but `out`
  have hGX : ∀ o, 32 ≤ o → o < 5456 → (o + 1 ≤ 1160 ∨ 1184 ≤ o) → ¬X (G m + BitVec.ofNat 64 o) :=
    fun o h1 h2 h3 => by
    have eo := eG o h2
    rintro (h | h | h | h)
    · rw [inRange_iff oN, hO, eo] at h; omega
    · have := gM.of_kept hk01 o h2; rw [h] at this; exact absurd this (by decide)
    · exact not_inRange_of_apart gA gN base_nw h2 h
    · rw [inRange_iff (wN.mono (by omega)), hW, eo] at h; omega
  refine CallFrame.step hcf1 hpc1 hfp hP (X := X) (fun d' hq => ⟨toX d' hq, hq.2.2.2.2.2⟩) ?_
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · intro p hp j hj
    simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨o1, o2⟩ : 5368 ≤ p.1 ∧ p.1 ≤ 5416 := by
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, bG hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hGX _ (by omega) (by omega) (by omega)
  have hf2 := toX _ hq
  obtain ⟨hw0, hw16, -, hnz, -, hsv⟩ := hq
  obtain ⟨bnz, -, hF, hvals, hadd⟩ := hnz hN0
  have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
  have hk12 : Kept st.data.dmem st2.data.dmem := hk1.trans hk2
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_stk hpre (hf1.mono hin24)
  have hf12 : SameOutside st.data.dmem st2.data.dmem (WrC K m st.data.dmem) := (hf1.trans hf2).mono fun q h => by
    rcases h with h | h | h | h | h
    · exact .inl (hin24 q h)
    · rw [inRange_iff oN, hO] at h; exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inr (WdcKit.none_of_kept hk1 h))
    · exact .inr (.inl h)
    · rw [inRange_iff (wN.mono (by omega)), hW] at h; exact .inl ⟨by omega, by omega⟩
  have hl : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    have hne : q ≠ FieldPowers.blk st1.data st2.data := by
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
  have kw : ∀ o, KeepB o → word st2.data.dmem (at' (B m) o) = word st.data.dmem (at' (B m) o) := fun o ho => by
    have ho' := keepB_le ho
    refine (hf1.trans hf2).word fun j hj h => ?_
    rw [show at' (B m) o + BitVec.ofNat 64 j = G m + BitVec.ofNat 64 (32 + (o + j)) by rw [atAdd, aG hpre]] at h
    rcases h with h | h
    · rw [inRange_iff zN, eG 24 (by decide), eG _ (by omega)] at h; omega
    · exact hGX _ (by omega) (by omega) (by omega) h
  have hsp : rspOf st2.data = B m := by rw [hsp2, hsp1, BitVec.add_assoc, bG hpre]; rfl
  obtain ⟨fx2, hps⟩ := Fix281.moveC hpre fx hf12 hk12 hsp hcf2 hl hri kw
  -- the powers
  have hlen : lenAt st2.data.dmem (at' (B m) 1128) = clN m + 1 + nPts m := by
    unfold lenAt; rw [← hout, hw16]; exact hcx
  have hcap : capAt st2.data.dmem (at' (B m) 1128) = clN m + 1 + nPts m := by
    unfold capAt; rw [← hout, hw0]; exact hcx
  have hptr : ptrAt st2.data.dmem (at' (B m) 1128) = FieldPowers.blk st1.data st2.data := by
    unfold ptrAt FieldPowers.blk; rw [hout]
  rw [hcx] at hF hadd hvals
  refine ⟨hpc2, fx2, ?_, ?_,
    ⟨⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩, fun _ q hq => ?_⟩,
    by rw [hps]; exact a.cont⟩
  · exact (hcs2 _ rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 1160).trans (aG hpre 1128).symm))
  · unfold vecE esAt lamsOf powersE
    rw [hlen, ringOf_len, claimsOf_len, Nat.add_comm (nPts m), hptr]
    refine List.map_congr_left fun t ht => ?_
    have ht := List.mem_range.mp ht
    have hv := hvals t ht
    rw [hgx, hx] at hv
    rw [← hv]
    unfold eAt
    rw [word128, BitVec.add_assoc, ← BitVec.ofNat_add]
  · rw [hptr, hcap, Nat.mul_comm]
    refine ⟨bnz, hadd.new, hF.2.2.1, hF.1, hF.2.2.2, ?_⟩
    exact AllocZeroed.fresh_apart hF (by omega) (oM.of_kept hk01) (by decide) oN
  · rw [hptr, hcap, Nat.mul_comm] at hq
    exact WdcKit.none_of_kept hk01 (fresh_none hF hq)

end

end

end X86.Pilot.StackOpenBasis

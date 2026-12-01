module

public import X86.Pilot.NC13BodyF
import all X86.Pilot.NC13Walks
public meta import X86.Code.F.New_call_48a0ed0b
public meta import X86.Sym

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): a fold turn through `mul_unreduced`

The turn's rows lie inside the tree's rows (`rows_bound`); `wR` copies the lower values and forms `lo + hi`, then
`mul_unreduced` multiplies `r`'s splat by it (`s195`).
-/

namespace X86.Pilot.NC13BodyF

open X86.Sym X86.Cfg X86.Code.F.New_call_48a0ed0b X86.Pilot.NC13Walks X86.Pilot.NC13Model X86.Pilot.NC13Inv
  X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b
  X86.Pilot.NC13BodyInv X86.Pilot.NC13BodyKit X86.Pilot.NC13BodyN
open X86.Pilot.GkrMsgModel (addA add8 mul8 mulU8 accOff)

@[expose] public section

/-- A lower value's offset in the turn's four rows (`loA`'s). -/
def lof (e : Nat) : Nat := if e < 4 then 16 * e else 128 + 16 * (e - 4)

theorem lof_lt {e : Nat} (he : e < 8) : lof e + 16 ≤ 192 := by unfold lof; split <;> omega

/-- `wR`'s copies: the lower values at `loc`, `lo + hi` at 384. -/
theorem wR_lo : ((List.range 8).all fun e => (List.range 2).all fun h =>
    loadSym wR.S0.mem 0 (loc e + 8 * h) 8 == .load 1 (lof e + 8 * h) 8 &&
    loadSym wR.S0.mem 0 (384 + 16 * e + 8 * h) 8 ==
      .bin .xor .W64 (.load 1 (lof e + 8 * h) 8) (.load 1 (lof e + 64 + 8 * h) 8)) = true := by
  decide +kernel

theorem wR_1 : (keeps wR.S0 [.rbp, .r12, .r14, .r15] && wR.S0.reg .rbx == some (.ptr 0 800) &&
    wR.S0.reg .rdx == some (.ptr 0 384) && wR.S0.reg .rsi == some (.ptr 0 928) &&
    wR.S0.reg .rdi == some (.ptr 0 1056) && wR.S0.reg .rsp == some (.ptr 0 24) &&
    wR.S0.reg .r13 == some (.ptr 0 1056) && writesWithin wR.S0 [(0, 24, 32), (0, 256, 512)] &&
    wR.S0.regions == [2368, 256]) = true := by
  decide +kernel

/-- The turn's rows' offset in the tree's rows, as a number. -/
abbrev rX (m : MachineData) (task j : Nat) : BitVec 64 := (span m * gK m task j) <<< 6

/-- **The fold's rows lie in the tree's**: past the rows' offset, 2048 bytes. -/
theorem rows_bound {m : MachineData} (hsp : span m = 32) {t task j : Nat}
    (hM : (rowsN m t).toNat % 128 = 0) (hN : NoWrap (rowsP m t) (16 * (rowsN m t).toNat))
    (hnp : pad m t task j = false) : (rX m task j).toNat + 2048 ≤ 16 * (rowsN m t).toNat := by
  unfold pad at hnp
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hnp
  have h1 := hnp.1
  have hs : (span m).toNat = 32 := by rw [hsp]; rfl
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  rw [BitVec.not_le, BitVec.lt_def, BitVec.toNat_mul, BitVec.toNat_mul, hs, h4] at h1
  unfold NoWrap at hN
  have hx : (rX m task j).toNat = (32 * (gK m task j).toNat % 2 ^ 64) * 64 % 2 ^ 64 := by
    unfold rX
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, hs, Nat.shiftLeft_eq]
  rw [hx]
  have := (rowsP m t).isLt
  omega

section
variable [XHostV]

/-- **A fold turn through `mul_unreduced`**: the lower values copied, `r (lo + hi)` unreduced at 1056. -/
theorem s195 {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post) :
    S195 k := by
  intro m hpre b task t j i st h
  have hP := hpre.toPre
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hP
  have hfi := h.fi
  have htc := hfi.gi.tc
  have hgw := hfi.gi.gw
  have ht := hgw.t3
  have hi8 := h.i8
  have hk : Kept m.dmem st.data.dmem := htc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG0 hP hk
  -- The turn's rows.
  have hRB := rows_bound hP.sp (hP.rowsM t ht) (hP.rNw t ht) hfi.np
  have hRN := hP.rNw t ht
  unfold NoWrap at hRN
  have hrP := (rowsP m t).isLt
  let rb := rowsP m t + rX m task j + BitVec.ofNat 64 (256 * i)
  have erb : rb.toNat = (rowsP m t).toNat + (rX m task j).toNat + 256 * i := by
    simp only [rb, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨hmR, hnR⟩ := part_ok (hP.rMap t ht) (hP.rNw t ht) hk (b := rb) (n := 256) (by omega) (by omega)
  have hRZ : ∀ p, InRange (Z m) 8200 p → ¬ InRange rb 256 p := fun p hz hr => by
    refine ((hpre.zRd p hz).1 t ht).1 ?_
    rw [inRange_iff (by omega)] at hr ⊢
    omega
  have aGR : Apart (G m) 2368 rb 256 := apart_pt hnG hnR (by decide) (by decide) fun p hr hg => by
    rw [inRange_iff (by omega)] at hg
    exact hRZ p (by rw [inRange_iff (by omega)]; omega) hr
  -- A word of the turn's rows, kept since the entry.
  have hrow : ∀ o, o + 8 ≤ 256 → word st.data.dmem (rb + BitVec.ofNat 64 o) = word m.dmem (rb + BitVec.ofNat 64 o) :=
    fun o ho => by
      have e : rb + BitVec.ofNat 64 o = rowsP m t + BitVec.ofNat 64 ((rX m task j).toNat + 256 * i + o) := by
        simp only [rb]
        rw [toN (rX m task j), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
      rw [e]
      exact rdW htc.frame (fun p hp => ((wr_rd hpre (frT_wr hp)).1 t ht).1) (hP.rNw t ht) (by omega)
  have hloA : ∀ e, ∀ o, at8 m (loA m t task j i e) o = word m.dmem (rb + BitVec.ofNat 64 (lof e + o)) :=
    fun e o => by
      unfold at8 loA lof
      simp only [rb]
      rw [BitVec.add_assoc (rowsP m t + rX m task j), BitVec.add_assoc (rowsP m t + rX m task j), ← BitVec.ofNat_add,
        ← BitVec.ofNat_add, Nat.add_assoc]
  -- The walk.
  let E := Env.ofMachine st.data [(G m, 2368), (rb, 256)] (fun _ => 0) (Host.addrOf (k + 217)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmR, hnR⟩, trivial⟩ (by simp [E, aGR])
  have hm : Match E SR st.data := by
    have h0 : Match E (init [2368, 256] [(.rsp, .ptr 0 32), (.r13, .ptr 0 1056), (.rbx, .ptr 0 800)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨htc.rsp.trans (eval_ptr rfl 32).symm,
        hfi.r13.trans (eval_ptr rfl 1056).symm, hfi.rbx.trans (eval_ptr rfl 800).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2368) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := rb) (n := 256) rfl]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r14) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
      (BitVec.ofNat 64 2)) = _
    rw [hfi.r14, h.r12, mulN, ofInt_natLit]
    simp only [BinOp.apply, low_W64, ext_W64, rb]
    rw [show 128 * i * 2 = 256 * i by omega, BitVec.add_assoc (rowsP m t + rX m task j),
      BitVec.add_assoc (rowsP m t + rX m task j), BitVec.add_comm (BitVec.ofNat 64 224)]
  ok_split wR_1 with kp bx dx si di sp r13 ww rg
  refine walk_then hp wR hwf (by walk_ret) h.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 : SameOutside st.data.dmem st1.data.dmem (LimX (G m).toNat [(0, 24, 32), (0, 256, 512)]) :=
    frR hm1 hwf ww (r := 0) rfl (by decide)
  have hcf1 : CallFrame m (SA m) (svWs m) st1.data := by
    refine htc.cf.keep hf1 (fun p hp j' hj h' => svWs_G hP p hp j' hj ?_) hm1.df (hm1.kept hwf)
    obtain ⟨q, hq, h1, h2⟩ := h'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> (dsimp only at h1 h2; exact ⟨by omega, by omega⟩)
  have hW1 : ∀ p, LimX (G m).toNat [(0, 24, 32), (0, 256, 512)] p →
      ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
        ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 512) := fun p hp => by
    rw [limX_cons, limX_cons] at hp
    rcases hp with hp | hp | hp
    · exact .inl hp
    · exact .inr hp
    · exact absurd hp limX_nil
  have hk1 : Kept m.dmem st1.data.dmem := hk.trans (hm1.kept hwf)
  have hfw1 : ∀ o, o + 8 ≤ 2368 → fwd m st1.data.dmem o = (loadSym wR.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2368) (by rw [rg]; rfl) rfl ho
  have hld : ∀ o, o + 8 ≤ 256 → (Sym.load 1 o 8).eval E = word m.dmem (rb + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq (r := 1) rfl hmR ho).trans (hrow o ho)
  -- The copies.
  have hlo : ∀ e < 8, ∀ hh < 2, fwd m st1.data.dmem (loc e + 8 * hh) = loV m t task j i e hh := fun e he hh hhh => by
    have hc := List.all_eq_true.mp (List.all_eq_true.mp wR_lo e (List.mem_range.mpr he)) hh (List.mem_range.mpr hhh)
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have := loc_range he
    have := lof_lt he
    rw [hfw1 _ (by omega), hc.1, hld _ (by omega)]
    unfold loV
    rw [hloA]
  have hlh : ∀ e < 8, ∀ hh < 2, fwd m st1.data.dmem (384 + 16 * e + 8 * hh) =
      add8 (loV m t task j i) (hiV m t task j i) e hh := fun e he hh hhh => by
    have hc := List.all_eq_true.mp (List.all_eq_true.mp wR_lo e (List.mem_range.mpr he)) hh (List.mem_range.mpr hhh)
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    have := lof_lt he
    rw [hfw1 _ (by omega), hc.2]
    show (Sym.load 1 _ 8).eval E ^^^ (Sym.load 1 _ 8).eval E = _
    rw [hld _ (by omega), hld _ (by omega)]
    unfold add8 loV hiV
    rw [hloA, hloA, show lof e + 64 + 8 * hh = lof e + (64 + 8 * hh) by omega]
  -- `mul_unreduced`'s precondition.
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ sp).trans (eval_ptr rfl 24)
  have eS : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 928 :=
    (hm1.regs .rsi _ si).trans (eval_ptr rfl 928)
  have eR : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 384 := (hm1.regs .rdx _ dx).trans (eval_ptr rfl 384)
  have eO : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 1056 :=
    (hm1.regs .rdi _ di).trans (eval_ptr rfl 1056)
  have hPre : MulUnreduced.Pre st1.data := by
    obtain ⟨sM, sN⟩ := mapG hP hk1 (o := 928) (n := 128) (by decide)
    obtain ⟨rM, rN⟩ := mapG hP hk1 (o := 384) (n := 128) (by decide)
    obtain ⟨oM, oN⟩ := mapG hP hk1 (o := 1056) (n := 256) (by decide)
    obtain ⟨kM, kN⟩ := mapG hP hk1 (o := 24) (n := 8) (by decide)
    have e1 := g_add hP (o := 928) (by decide)
    have e2 := g_add hP (o := 384) (by decide)
    have e3 := g_add hP (o := 1056) (by decide)
    have e4 := g_add hP (o := 24) (by decide)
    exact ⟨eS ▸ sM, eS ▸ sN, eR ▸ rM, eR ▸ rN, eO ▸ oM, eO ▸ oN, hsp1 ▸ kM, hsp1 ▸ kN,
      by rw [eS, e1]; omega, by rw [eR, e2]; omega, by rw [eO, e3]; omega,
      by rw [eS, eR]; unfold Apart; rw [e1, e2]; omega, by rw [eS, eO]; unfold Apart; rw [e1, e3]; omega,
      by rw [eS, hsp1]; unfold Apart; rw [e1, e4]; omega, by rw [eR, eO]; unfold Apart; rw [e2, e3]; omega,
      by rw [eR, hsp1]; unfold Apart; rw [e2, e4]; omega, by rw [eO, hsp1]; unfold Apart; rw [e3, e4]; omega⟩
  refine CallFrame.step hcf1 hpc1 hmul hPre (X := InRange (G m + BitVec.ofNat 64 1056) 256)
    (fun d' hq => ⟨eO ▸ hq.2.1, hq.2.2⟩) (svWs_off hP (by decide))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hwd, hf2, -⟩ := hq
  rw [eO] at hf2
  have e3 := g_add hP (o := 1056) (by decide)
  have hX : ∀ p, (LimX (G m).toNat [(0, 24, 32), (0, 256, 512)] p ∨ InRange (G m + BitVec.ofNat 64 1056) 256 p) →
      FIOk m p := fun p hp => by
    unfold FIOk Prot
    rcases hp with hp | hp
    · have := hW1 p hp; omega
    · rw [inRange_iff (by rw [e3]; omega), e3] at hp; omega
  have hf := hf1.trans hf2
  have hfw2 : ∀ o, o + 8 ≤ 2368 → (o + 8 ≤ 1056 ∨ 1312 ≤ o) →
      fwd m st2.data.dmem o = fwd m st1.data.dmem o := fun o ho h1 => fwd_keep hP hf2 ho fun p hq => by
    rw [inRange_iff (by rw [e3]; omega), e3] at hq; omega
  have hg := grp_of htc ht hgw.jlt
  refine ⟨hpc2, fi_keep hpre hfi hf hX (by rw [rsp_back hsp1 hsp2])
    ((hcs2 .rbp rfl).trans ((keep_reg hm1 kp .rbp (by simp)).trans htc.rbp)) hcf2
    ((hcs2 .rbx rfl).trans ((hm1.regs .rbx _ bx).trans (eval_ptr rfl 800)))
    ((hcs2 .r13 rfl).trans ((hm1.regs .r13 _ r13).trans (eval_ptr rfl 1056)))
    ((hcs2 .r14 rfl).trans (keep_reg hm1 kp .r14 (by simp)))
    ((hcs2 .r15 rfl).trans (keep_reg hm1 kp .r15 (by simp))), hi8,
    (hcs2 .r12 rfl).trans ((keep_reg hm1 kp .r12 (by simp)).trans h.r12),
    fun q hq => (out_keep hpre hg hf hX (by omega)).trans (h.out q hq),
    fun e he hh hh' => (hfw2 _ (by have := loc_range he; omega) (by have := loc_range he; omega)).trans
      (hlo e he hh hh'), fun e he c hc q hq => ?_⟩
  -- The products.
  have hA : ∀ hh < 2, MulUnreduced.aW st1.data e hh = rV m e hh := fun hh hhh => by
    unfold MulUnreduced.aW
    rw [eS, offG]
    refine (fwd_keep hP hf1 (o := 928 + (16 * e + 8 * hh)) (by omega) fun p hq => ?_).trans
      (by rw [← Nat.add_assoc]; exact hfi.splat e he hh hhh)
    have := hW1 p hq
    omega
  have hB : ∀ hh < 2, MulUnreduced.bW st1.data e hh = add8 (loV m t task j i) (hiV m t task j i) e hh :=
    fun hh hhh => by
      unfold MulUnreduced.bW
      rw [eR, offG, ← Nat.add_assoc]
      exact hlh e he hh hhh
  unfold fwd
  rw [← offG, ← eO]
  unfold accOff
  rw [hwd e he c hc q hq, hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
  rfl

end

end

end X86.Pilot.NC13BodyF

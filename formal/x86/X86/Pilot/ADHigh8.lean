module

public import X86.Pilot.ADHigh7
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s high rounds: the steps (514 to 522, 522 to 514 or 527) and `highRoundOk`

`round`'s contract is `RdZ` (`DRd`'s with the held-challenge word and the other registry entries kept).
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The rounds' loop test: the count less one against zero. -/
theorem c522 [Labels] (E : Env) {c : Nat} (hc : 1 ≤ c) (hc' : c < 2 ^ 64) (hbp : E.regs .rbp = BitVec.ofNat 64 c)
    {b : Bool} (h : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .rbp) (.lit 1)) (.lit 0))).eval E = b) :
    b = !decide (c = 1) := by
  have hs : BinOp.apply .sub .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (c - 1) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  simp only [SBool.eval, Sym.eval, hbp, hs, eqN, BitVec.toNat_ofNat] at h
  rw [← h]
  congr 1
  exact decide_eq_decide.mpr (by omega)

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After a high round's `round`** (522): RBP the count before the round. -/
structure A522 (k K : Nat) (m : MachineData) (n j : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 522)
  rd : RdA K m n (j + 1) st
  nonce : IsNonce (f1 (inOf m)) lamBits n
  lt : 10 + j < vars m
  rbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 (vars m - 10 - j)
  rbx : st.data.regs.get64 .rbx = fa m 488
  r14 : st.data.regs.get64 .r14 = fa m 232
  r15 : st.data.regs.get64 .r15 = fa m 56
  r12 : st.data.regs.get64 .r12 = fa m 128
  r13 : st.data.regs.get64 .r13 = fa m 80

/-- The walk to `round` writes the return slot only: `Heap` and the vectors kept. -/
theorem walk8 (hpre : Pre K Kc m) {d d' : DataMem} (hH : Heap K m d (hs5 m) [])
    (hf1 : SameOutside d d' (InLim m [(0, 0, 8)])) (hk1 : Kept d d') :
    Heap K m d' (hs5 m) [] ∧ ∀ v ∈ hs5 m, vecV d' v = vecV d v := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hlim : ∀ q, InLim m [(0, 0, 8)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
    (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold Apart at aSW
  have hhd : ∀ v ∈ hs5 m, ∀ i < 24, ¬InLim m [(0, 0, 8)] (v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    have := hlim _ hx
    simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [toNat_add_ofNat _ _ (by omega)] at this; omega
    all_goals rw [faI_nat hpre (by omega)] at this; omega
  exact ⟨heap_lo hpre hH hf1 (fun q h => ⟨by have := hlim q h; omega, by have := hlim q h; omega⟩) hhd hk1,
    fun v hv => vecV_keep hf1 (hhd v hv) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hH hv hi
      have := hlim _ hx; omega⟩

/-- **A high round** (514 to 522): the walk, `round`. -/
theorem step514 (hz : RdZ Kc) (hKc : 480 ≤ Kc) {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n j : Nat}
    {st : MachineState} (hC : C6 k K m n j st) : Eventually stepX (A522 k K m n j) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  have hR := r0_map hpre hC.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 522)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hC.bd.rsp.trans (r0_8 m).symm
  have hbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 496 := hC.rbx.trans (r0_fa m rfl).symm
  have h14 : st.data.regs.get64 .r14 = R0 m + BitVec.ofNat 64 240 := hC.r14.trans (r0_fa m rfl).symm
  have h15 : st.data.regs.get64 .r15 = R0 m + BitVec.ofNat 64 64 := hC.r15.trans (r0_fa m rfl).symm
  have h12 : st.data.regs.get64 .r12 = R0 m + BitVec.ofNat 64 136 := hC.r12.trans (r0_fa m rfl).symm
  have h13 : st.data.regs.get64 .r13 = R0 m + BitVec.ofNat 64 88 := hC.r13.trans (r0_fa m rfl).symm
  have hm : Match E S514 st.data := by match_with using [S514] [hrsp, hbx, h12, h13, h14, h15] []
  ok_split w514_ok with k0 bx0 cx0 dx0 si0 di0 bp0 sp0 r80 r120 r130 r140 r150 ra0 ww0 rg0
  walk_open hp w514 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp0).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 488 := (reg_of hm1 di0).trans ((eval_ptr rfl 496).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = fa m 232 := (reg_of hm1 si0).trans ((eval_ptr rfl 240).trans (r0_fa m rfl))
  have hdx1 : reg st1.data .rdx = fa m 56 := (reg_of hm1 dx0).trans ((eval_ptr rfl 64).trans (r0_fa m rfl))
  have hcx1 : reg st1.data .rcx = fa m 128 := (reg_of hm1 cx0).trans ((eval_ptr rfl 136).trans (r0_fa m rfl))
  have h81 : reg st1.data .r8 = fa m 80 := (reg_of hm1 r80).trans ((eval_ptr rfl 88).trans (r0_fa m rfl))
  have hE1 : Env0 K m st1.data := (env0_body hpre hC.bd).lo hpre hf1 (lim_lo hpre (by decide)) hk1 hm1.df
  have himg1 := img_lo hpre (img_body hpre hC.bd) hf1 (lim_lo hpre (by decide))
  obtain ⟨hH1, hv1⟩ := walk8 hpre hC.hp hf1 hk1
  have hfs1 : FsAt m st1.data.dmem (rhi gS (inOf m) n j).2.2.1 :=
    fs_low hpre hC.fs hf1 fun q ⟨p, hp, a, b⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at b; omega
  -- The tables' lengths.
  obtain ⟨l1, l2, l3, l4⟩ := rhi_len gS (inOf m) n j
  obtain ⟨l5, l6⟩ := rlo_len gS (inOf m) n
  have hlt := hC.lt
  have hv40 := hpre.v40
  have hpw : (inOf m).nW / blk / 2 ^ j = 2 ^ (vars m - 10 - j) := by
    rw [inOf_nW, hpre.pow2]; exact pow_blk (by omega)
  have hpos : 2 ≤ 2 ^ (vars m - 10 - j) := by
    have : 1 ≤ vars m - 10 - j := by omega
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (vars m - 10 - j) := Nat.pow_le_pow_right (by decide) this
  have hlu : lenAt st1.data.dmem (fa m 128) = 2 ^ (vars m - 10 - j) := by
    rw [← vecV_len, hv1 _ (by simp [hs5, hs3]), hC.rw, l3, hpw]
  have hlm : lenAt st1.data.dmem (fa m 80) = 2 ^ (vars m - 10 - j) := by
    rw [← vecV_len, hv1 _ (by simp [hs5, hs3]), hC.wt, l4, hpw]
  have hlms : lenAt st1.data.dmem (fa m 232) = 21 + 2 * j := by
    rw [← vecV_len, hv1 _ (by simp [hs5, hs3]), hC.ms]
    simp only [List.length_append, List.length_cons, l5, l1]
  have hlcs : lenAt st1.data.dmem (fa m 56) = 10 + j := by
    rw [← vecV_len, hv1 _ (by simp [hs5, hs3]), hC.cs]
    simp only [List.length_append, l6, l2]
  refine call_leaf hpc1 hz (rd_pre hpre hKc hE1 himg1 hH1 hsp1 hdi1 hsi1 hdx1 hcx1 h81 hfs1
    (rhi_fs gS (inOf m) n j).1 (rhi_fs gS (inOf m) n j).2 (by rw [hlu]; exact hpos) (by rw [hlu, hlm]; omega)
    ⟨by rw [hlms]; omega, by rw [hlcs]; omega⟩) fun st2 hpc2 hsp2 hq => .done _ ?_
  have eH : RoundAD.hdrs st1.data = hdH m := by
    simp only [RoundAD.hdrs, RoundAD.msOf, RoundAD.csOf, RoundAD.uOf, RoundAD.mOf, hsi1, hdx1, hcx1, h81, hdH]
  have hsv2 := hq.1.2.2.2.2.2.2.2.2
  refine ⟨hpc2, rd_after hpre hC hf1 hk1 hm1.df hsp1 hdi1 eH hcx1 h81 hsi1 hdx1 hsp2 hq, hC.nonce, hlt, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact (hsv2.1 .rbp rfl).trans ((reg_of hm1 bp0).trans hC.rax)
  · exact (hsv2.1 .rbx rfl).trans ((reg_of hm1 bx0).trans ((eval_ptr rfl 496).trans (r0_fa m rfl)))
  · exact (hsv2.1 .r14 rfl).trans ((reg_of hm1 r140).trans ((eval_ptr rfl 240).trans (r0_fa m rfl)))
  · exact (hsv2.1 .r15 rfl).trans ((reg_of hm1 r150).trans ((eval_ptr rfl 64).trans (r0_fa m rfl)))
  · exact (hsv2.1 .r12 rfl).trans ((reg_of hm1 r120).trans ((eval_ptr rfl 136).trans (r0_fa m rfl)))
  · exact (hsv2.1 .r13 rfl).trans ((reg_of hm1 r130).trans ((eval_ptr rfl 88).trans (r0_fa m rfl)))

end

end

end X86.Pilot.ADHigh

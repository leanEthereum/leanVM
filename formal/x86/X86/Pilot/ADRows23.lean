module

public import X86.Pilot.ADRows22
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: to the weights' loop (455 to 472) and `rowsOk`

The walk `v455` (the empty claims' and the no-high-round paths refuted by `0 < nc`): `C5 0`. `rowsOk`: the rows'
step composed from 333 to 472.
-/

namespace X86.Pilot.ADRows

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind X86.Pilot.ADLow
open X86.Pilot.ADHigh X86.Pilot.ADLR X86.Pilot.ADWt X86.Pilot.SampleVecModel
open X86.Pilot.ADRw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] [AllocModel] in
theorem wtsTo_zero (g : V) (I : In) (lw : List V) : wtsTo g I lw 0 = List.replicate (I.nW / blk) 0 := rfl

omit [XHost] [AllocModel] in
/-- `min(claims, low weights)` both `nc`, its test and `40` times it. -/
theorem e455 [Labels] (E : Env) {c : Nat} (hc : c < 2 ^ 40) (h1 : E.load 0 1016 8 = BitVec.ofNat 64 c)
    (h2 : E.load 0 128 8 = BitVec.ofNat 64 c) :
    mnS.eval E = BitVec.ofNat 64 c ∧ r13S.eval E = BitVec.ofNat 64 (40 * c) := by
  have e : mnS.eval E = BitVec.ofNat 64 c := by
    show (if (SBool.cmp .ult .W64 (.load 0 1016 8) (.load 0 128 8)).eval E then E.load 0 1016 8 else E.load 0 128 8) = _
    rw [h1, h2]; split <;> rfl
  refine ⟨e, ?_⟩
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (mnS.eval E) (BitVec.ofNat 64 3))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (mnS.eval E) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 4)) = _
  have hs : BinOp.apply .shl .W64 (BitVec.ofNat 64 c) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * c) := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    show c * 2 ^ 3 % 2 ^ 64 = 8 * c % 2 ^ 64
    rw [Nat.mul_comm]
  rw [e, hs, mulN, addN]
  congr 1; omega

/-- **To the weights' loop** (455 to 472). -/
theorem step455 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {st : MachineState}
    (hA : B455 k K m n st) : Eventually stepX (C5 k K m n 0) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 472)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T455 st.data := by match_with using [T455] [hrsp] []
  ok_split v455_ok with k0 ax0 cx0 bp0 sp0 l0 ww0 rg0 k1 ax1 bx1 cx1 bp1 sp1 r121 r131 r141 r151 l1 ww1 rg1 k2 ax2
    cx2 bp2 sp2 r122 r132 l16 l8 l24 ww2 rg2
  have hnc := hpre.ncPos
  have hnc2 := hpre.c2
  have hnp := hpre.n32
  have hncl : nc m < 2 ^ 40 := by omega
  have h1016 : E.load 0 1016 8 = BitVec.ofNat 64 (nc m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), ADEntry.r0_1016 hpre, hA.rc.bd.args.1]
    unfold nc; simp
  have hlw : lenAt st.data.dmem (fa m 104) = nc m := by rw [← vecV_len, hA.rc.lw, lw10_len hpre]
  have h128 : E.load 0 128 8 = BitVec.ofNat 64 (nc m) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 120) rfl]
    unfold lenAt at hlw
    rw [fa_off] at hlw
    exact BitVec.eq_of_toNat_eq (by rw [hlw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  obtain ⟨emn, e13⟩ := e455 E hncl h1016 h128
  have hz : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (mnS.eval E) (mnS.eval E)) (BitVec.ofNat 64 0) = false := by
    rw [emn]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, eqN, BitVec.toNat_ofNat]
    exact decide_eq_false (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  refine walk_then hp v455 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · exfalso; have h := hc1.2.1; change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (mnS.eval E) (mnS.eval E))
      (BitVec.ofNat 64 0) = true at h; rw [hz] at h; exact absurd h (by decide)
  · exfalso; have h := hc1.2.1; change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (mnS.eval E) (mnS.eval E))
      (BitVec.ofNat 64 0) = true at h; rw [hz] at h; exact absurd h (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 8, 32)]) := frR hm1 hwf ww2 (r := 0) rfl (by decide)
  have hlim : ∀ q, InLim m [(0, 8, 32)] q → (R0 m).toNat + 8 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 32 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp2).trans ((eval_ptr rfl 8).trans (r0_8 m))
  have hB1 : Body K m st1 := body_lo hpre hA.rc.bd hf1 (lim_lo hpre (by decide)) hk1 hm1.df hsp1
  have hhs : hs6 m ++ [fa m 80] = hs5 m := by simp [hs6, hs5]
  have hH := hA.hp
  rw [hhs] at hH
  have hhd : ∀ v ∈ hs5 m, ∀ i < 24, ¬InLim m [(0, 8, 32)] (v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    have hq := hlim _ hx
    simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sv_win hpre (q := sv m + BitVec.ofNat 64 i) ⟨by omega, by omega⟩ i hi rfl
    all_goals rw [faI_nat hpre (by omega)] at hq; omega
  have hvk : ∀ v ∈ hs5 m, vecV st1.data.dmem v = vecV st.data.dmem v := fun v hv =>
    vecV_keep hf1 (hhd v hv) fun i hi hx => by
      obtain ⟨-, -, hout⟩ := elem_ok hpre hH hv hi
      have := hlim _ hx
      omega
  have hH1 := heap_lo hpre hH hf1 (fun q h => by have := hlim q h; omega) hhd hk1
  have hrc : RC K m n st1 := RC.keep hpre hA.rc hB1 (fun v hv => hvk v (List.mem_append_left _ hv)) fun q hq =>
    hf1 q fun hx => by unfold InFr at hq; have := hlim q hx; omega
  have hwd : ∀ o, o + 8 ≤ 1000 → 24 ≤ o → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o a b =>
    hf1.word fun j hj hx => by have := hlim _ hx; rw [faI_nat hpre (by omega)] at this; omega
  have hpt : ∀ o, 24 ≤ o → o + 24 ≤ 1000 → ptrAt st1.data.dmem (fa m o) = ptrAt st.data.dmem (fa m o) ∧
      lenAt st1.data.dmem (fa m o) = lenAt st.data.dmem (fa m o) := fun o a b => by
    unfold ptrAt lenAt
    rw [fa_off, fa_off, hwd _ (by omega) (by omega), hwd _ (by omega) (by omega)]
    exact ⟨rfl, rfl⟩
  have hw1 : ∀ o, o + 8 ≤ 1032 → word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym v455.S2.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg2]; rfl) rfl ho
  have hld : ∀ o, o + 16 ≤ 1032 → E.load 0 (o + 8) 8 = word st.data.dmem (fa m o) := fun o ho => by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa m rfl]
  have hrl : lenAt st.data.dmem (fa m 128) = 16 * per m := by
    rw [← vecV_len, hA.rw, rows0_len]; unfold per; omega
  refine .done _ ⟨hpc1, hB1, hA.rc.nonce, hnc, ?_, ?_, ?_, ?_, hrc.fs, hH1, hrc.ms, hrc.cs,
    ⟨hrc.us, hrc.lw, (hvk _ (by simp [hs5])).trans hA.le⟩, (hvk _ (by simp [hs5])).trans hA.rw,
    ?_⟩
  · exact (reg_of hm1 bp2).trans rfl
  · refine (reg_of hm1 r122).trans ?_
    show BinOp.apply .add .W64 (E.load 0 120 8) (BitVec.ofNat 64 8) = _
    rw [hld 112 (by decide), (hpt 104 (by decide) (by decide)).1]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold ptrAt; rw [fa_off]
  · exact (reg_of hm1 r132).trans e13
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | hp
    · show word st1.data.dmem (fa m 0) = ptrAt st1.data.dmem (fa m 80)
      rw [← r0_add m 0, hw1 _ (by decide), l8, (hpt 80 (by decide) (by decide)).1]
      show E.load 0 (88 + 8) 8 = _
      rw [hld 88 (by decide)]; unfold ptrAt; rw [fa_off]
    · show word st1.data.dmem (fa m 8) = BitVec.ofNat 64 (lenAt st1.data.dmem (fa m 80))
      rw [← r0_add m 8, hw1 _ (by decide), l16, (hpt 80 (by decide) (by decide)).2]
      show E.load 0 (96 + 8) 8 = _
      rw [hld 96 (by decide)]; unfold lenAt; rw [fa_off]; simp
    · show word st1.data.dmem (fa m 16) = ptrAt st1.data.dmem (fa m 104)
      rw [← r0_add m 16, hw1 _ (by decide), l24, (hpt 104 (by decide) (by decide)).1]
      show E.load 0 (112 + 8) 8 = _
      rw [hld 112 (by decide)]; unfold ptrAt; rw [fa_off]
    · show word st1.data.dmem (fa m 24) = _
      rw [hwd 24 (by decide) (by decide), (hpt 128 (by decide) (by decide)).2, hrl]
      exact hA.ws (24, _) (List.mem_cons_self ..)
    · show word st1.data.dmem (fa m 32) = _
      rw [hwd 32 (by decide) (by decide), (hpt 208 (by decide) (by decide)).1]
      exact hA.ws (32, _) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · show word st1.data.dmem (fa m 160) = _
      exact hrc.wu (160, _) (List.mem_cons_self ..)
    · exact hrc.wu p (List.mem_cons_of_mem _ hp)
  · rw [(hvk _ (by simp [hs5])), hA.wt, wtsTo_zero, inOf_nW]
    unfold blk per; congr 1; omega

end

end

end X86.Pilot.ADRows

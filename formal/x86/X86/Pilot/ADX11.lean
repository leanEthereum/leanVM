module

public import X86.Pilot.ADX10
import all X86.Pilot.ADWalks
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: the messages pushed (527 to 542)

The rows' one element read (`rows_len`, `value_eq`), the hints' empty vector at 184, `Hints::push(bc_sumcheck_msgs,
messages)`.
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh
open X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADWalks X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

theorem rows_one {v : Nat} (h : 10 ≤ v) : 2 ^ v / 1024 / 2 ^ (v - 10) = 1 := by
  have e : 2 ^ v = 1024 * 2 ^ (v - 10) := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_div_cancel_left _ (by decide), Nat.div_self (Nat.two_pow_pos _)]

/-- The empty hints' vector `(0, _, 0)`. -/
theorem hints_nil0 [AllocModel] {d : DataMem} {v : BitVec 64} (h0 : word d v = 0)
    (h16 : word d (v + BitVec.ofNat 64 16) = 0) : HintsAt d v [] := by
  have hc : capAt d v = 0 := by unfold capAt; rw [h0]; rfl
  have hl : lenAt d v = 0 := by unfold lenAt; rw [h16]; rfl
  exact ⟨⟨by rw [hl, hc]; exact Nat.le_refl 0, by rw [hc]; decide, fun h => absurd hc h⟩, hl,
    fun i h => absurd h (Nat.not_lt_zero _)⟩

theorem hs5_hd {m : MachineData} :
    ∀ v ∈ hs5 m, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000 ∧ (o + 24 ≤ 184 ∨ 208 ≤ o) := by
  intro v hv
  simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ⟨232, rfl, by decide, by decide, by decide⟩
  · exact .inr ⟨56, rfl, by decide, by decide, by decide⟩
  · exact .inr ⟨104, rfl, by decide, by decide, by decide⟩
  · exact .inr ⟨128, rfl, by decide, by decide, by decide⟩
  · exact .inr ⟨208, rfl, by decide, by decide, by decide⟩
  · exact .inr ⟨80, rfl, by decide, by decide, by decide⟩

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

theorem rows_len (hpre : Pre K Kc m) {k n : Nat} {st : MachineState} (hA : C7 k K m n st) :
    lenAt st.data.dmem (fa m 128) = 1 := by
  rw [← ADGrind.vecV_len, hA.rw, (rhi_len gS (inOf m) n _).2.2.1, inOf_nW, hpre.pow2]
  exact rows_one (by have := hpre.v17; omega)

theorem value_eq (hpre : Pre K Kc m) {k n : Nat} {st : MachineState} (hA : C7 k K m n st) :
    (run gS (inOf m) n).value = word128 st.data.dmem (ptrAt st.data.dmem (fa m 128)) := by
  rw [run_eq]
  dsimp only
  rw [inOf_nW]
  change (rhi gS (inOf m) n (vars m - 10)).2.2.2.1.getD 0 0 = _
  rw [← hA.rw, vecV_get (by rw [rows_len hpre hA]; decide), BitVec.add_zero]

/-- **The messages pushed** (527 to 542). -/
theorem step527 {k : Nat} (hp : Placed code k) (hph : STHLv.PH Kc) (hpre : Pre K Kc m)
    {n : Nat} {st : MachineState} (hA : C7 k K m n st) :
    Eventually stepX (fun st' => ∃ B c, XP k K m n 542 (hPush [] (nmB m) (run gS (inOf m) n).msgs) [] B c st') st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  have hl1 := rows_len hpre hA
  obtain ⟨pM, pN, pE, pW, -⟩ := ADWt.el_part hpre hA.hp (v := fa m 128) (by simp [hs5, hs3]) (o := 0) (n := 16)
    (by decide) (by rw [hl1]; decide)
  rw [BitVec.add_zero] at pM pN pE
  have hr0' : (ptrAt st.data.dmem (fa m 128)).toNat + 16 ≤ (R0 m).toNat ∨
      (R0 m).toNat + 1032 ≤ (ptrAt st.data.dmem (fa m 128)).toNat := by omega
  let E := Env.ofMachine st.data [(R0 m, 1032), (ptrAt st.data.dmem (fa m 128), 16)] (fun _ => 0)
    (Host.addrOf (k + 542)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨pM, pN⟩] [hr0']
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have h144 : E.load 0 144 8 = ptrAt st.data.dmem (fa m 128) := by
    rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 136) rfl]; unfold ptrAt; rw [fa_off]
  have halias : (Sym.load 0 144 8).eval E = E.base 1 + BitVec.ofInt 64 0 :=
    h144.trans (ptr0 (env := E) (r := 1) rfl).symm
  have hm : Match E S527 st.data := by
    match_with using [S527] [hrsp] []
    all_goals exact halias
  have hcx : st.data.regs.get64 .rcx = BitVec.ofNat 64 1 := by rw [hA.rcx, hl1]
  ok_split w527_ok with cs0 k0 sp0 m0 rg0 k1 ax1 cx1 dx1 si1 di1 sp1 r121 r141 r151 ra1 w208 w200 w192 ww1 rg1
  walk_open hp w527 hwf hA.pc hm [hcx] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 8), (0, 192, 216)]) :=
    frR hm1 hwf ww1 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp1).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = fa m 184 := (reg_of hm1 di1).trans ((eval_ptr rfl 192).trans (r0_fa m rfl))
  have hcx1 : reg st1.data .rcx = fa m 232 := (reg_of hm1 cx1).trans ((eval_ptr rfl 240).trans (r0_fa m rfl))
  have hsi1 : reg st1.data .rsi = nmA := (reg_of hm1 si1).trans (trunc_eq (hpre.lab32 nmA (by simp)))
  have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 16 := reg_of hm1 dx1
  have hw1 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym w527.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg1]; rfl) rfl ho
  have hlimL : ∀ q, InLim m [(0, 0, 8), (0, 192, 216)] q → Lo K m q := lim_lo hpre (by decide)
  have hlimW : ∀ q, InLim m [(0, 0, 8), (0, 192, 216)] q →
      (W K m).toNat ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8 := fun q h => by
    have := hlimL q h; exact ⟨this.1, by have := this.2; omega⟩
  have hlive1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
    live_eq hf1 fun i hi hx => win_reg hpre (hlimW _ hx).1 (hlimW _ hx).2 i hi rfl
  have hE1 : Env0 K m st1.data := (env0_body hpre hA.bd).lo hpre hf1 hlimL hk1 hm1.df
  -- The hints' empty vector.
  have h184 : word st1.data.dmem (fa m 184) = 0 := by rw [← r0_add, hw1 _ (by decide), w192]; rfl
  have h200 : word st1.data.dmem (fa m 184 + BitVec.ofNat 64 16) = 0 := by
    rw [fa_off, ← r0_add, hw1 _ (by decide), w208]; rfl
  have hh1 : HintsAt st1.data.dmem (fa m 184) [] := hints_nil0 h184 h200
  -- The frame's words.
  have hwd : ∀ o, o + 8 ≤ 1000 → (o + 8 ≤ 184 ∨ 208 ≤ o) → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho1 ho2 => by
      rw [← r0_add]
      refine lim_word hf1 hR.2 (by omega) ?_
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      omega
  have hpt : ∀ o, o + 16 ≤ 1000 → (o + 16 ≤ 184 ∨ 208 ≤ o) →
      ptrAt st1.data.dmem (fa m o) = ptrAt st.data.dmem (fa m o) := fun o ho1 ho2 => by
    unfold ptrAt; rw [fa_off]; exact hwd (o + 8) (by omega) (by omega)
  have hws1 : WordsAt st1.data.dmem (G m)
      [(16, ptrAt st1.data.dmem (fa m 104)), (32, ptrAt st1.data.dmem (fa m 208)), (152, outOf m)] := by
    rw [hpt 104 (by decide) (by decide), hpt 208 (by decide) (by decide)]
    intro p hp
    rw [← hA.ws p hp]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact hwd 16 (by decide) (by decide)
    · exact hwd 32 (by decide) (by decide)
    · exact hwd 152 (by decide) (by decide)
  -- The vectors.
  have hH0 : Heap K m st1.data.dmem (hs5 m) [] := heap_lo hpre hA.hp hf1 hlimW (fun v hv i hi hx => by
    rcases hs5_hd v hv with rfl | ⟨o, rfl, a1, a2, a3⟩
    · exact sv_win hpre (hlimW _ hx) i hi rfl
    · obtain ⟨p, hp, x, y⟩ := hx
      have e := faI_nat hpre (o := o) (i := i) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at x y <;> omega) hk1
  have hv232 := hH0.vec (fa m 232) (by simp [hs5, hs3])
  have hv56 := hH0.vec (fa m 56) (by simp [hs5, hs3])
  have hHa := heap_mv (a := [sv m, fa m 232]) (v := fa m 56) (b := [fa m 104, fa m 128, fa m 208, fa m 80]) hH0
  have hHb := heap_mv (a := [sv m]) (v := fa m 232) (b := [fa m 104, fa m 128, fa m 208, fa m 80]) hHa
  have hHc := heap_z (L := [blkR st1.data.dmem (fa m 232) 16]) (L' := [blkR st1.data.dmem (fa m 56) 16]) hHb
    (z := blkR st1.data.dmem (fa m 184) 48) (by show blkAt _ _ 48 = 0; unfold blkAt capAt; rw [h184]; rfl)
  have hperm : List.Perm [sv m, fa m 104, fa m 128, fa m 208, fa m 80] (hsF m) := by
    have := (List.reverse_perm [sv m, fa m 104, fa m 128, fa m 208, fa m 80]).symm
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at this
    exact this
  have hH1 : Heap K m st1.data.dmem (hsF m)
      (blkR st1.data.dmem (fa m 232) 16 :: hBlksOf st1.data.dmem (fa m 184) [] ++ [blkR st1.data.dmem (fa m 56) 16]) :=
    heap_perm hHc hperm
  -- The messages' and the challenges' vectors.
  have hel : ∀ v ∈ hs5 m, ∀ i < 16 * lenAt st.data.dmem v,
      ¬InLim m [(0, 0, 8), (0, 192, 216)] (ptrAt st.data.dmem v + BitVec.ofNat 64 i) := fun v hv i hi hx => by
    have := (elem_ok hpre hA.hp hv hi).2.2
    have := hlimW _ hx
    omega
  have hhd : ∀ v ∈ hs5 m, ∀ i < 24, ¬InLim m [(0, 0, 8), (0, 192, 216)] (v + BitVec.ofNat 64 i) :=
    fun v hv i hi hx => by
    rcases hs5_hd v hv with rfl | ⟨o, rfl, a1, a2, a3⟩
    · exact sv_win hpre (hlimW _ hx) i hi rfl
    · obtain ⟨p, hp, x, y⟩ := hx
      have e := faI_nat hpre (o := o) (i := i) (by omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only at x y <;> omega
  have hms : vecV st1.data.dmem (fa m 232) = (run gS (inOf m) n).msgs :=
    (vecV_keep hf1 (hhd _ (by simp [hs5, hs3])) (hel _ (by simp [hs5, hs3]))).trans hA.ms
  have hcs : vecV st1.data.dmem (fa m 56) = (run gS (inOf m) n).chs :=
    (vecV_keep hf1 (hhd _ (by simp [hs5, hs3])) (hel _ (by simp [hs5, hs3]))).trans hA.cs
  have hname : HPush.nameOf st1.data = nmB m := by
    unfold HPush.nameOf HPush.nmOf HPush.nlOf nmB bytesAt
    rw [hsi1, hdx1]
    refine List.map_congr_left fun i hi => ?_
    rw [hE1.ro (nmA, 16) (by simp [roL]) i (List.mem_range.mp hi)]
  -- The registers.
  have hbp1 : st1.data.regs.get64 .rbp = sv m := (reg_all hm1 k1 (by simp)).trans hA.rbp
  have h141 : st1.data.regs.get64 .r14 = ptrAt st1.data.dmem (fa m 128) := by
    rw [hpt 128 (by decide) (by decide)]; exact (reg_of hm1 r141).trans h144
  have hval1 : st1.data.regs.get64 .r12 ++ st1.data.regs.get64 .r15 = (run gS (inOf m) n).value := by
    rw [reg_of hm1 r121, reg_of hm1 r151, value_eq hpre hA]
    change E.load 1 8 8 ++ E.load 1 0 8 = word128 st.data.dmem (ptrAt st.data.dmem (fa m 128))
    rw [load_eq (r := 1) rfl pM (by decide), load_eq (r := 1) rfl pM (by decide), BitVec.add_zero]
    rfl
  refine call_leaf hpc1 (hph []) (push_pre hpre hE1 hsp1 (o := 232) (by decide) (by decide) hH1 hh1 hv232
    (nm := nmA) (L := 16) (by simp [roL]) hdi1 hsi1 (by rw [hdx1]; rfl) hcx1 (by simp))
    fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hX, -⟩ := xp_push hpre (st := st) hA.bd hf1 (fun q h => .inl (hlimL q h)) hk1 hm1.df hlive1 hsp1 hA.nonce
    hH1 hh1 hv232 (fun h0 => ⟨(blk_map hv56 h0).1, (blk_map hv56 h0).2.1⟩) hv56 hcs rfl hdi1 hcx1 hbp1 h141 hval1
    hws1 hpc2 hsp2 hq
  rw [hname, hms] at hX
  exact ⟨_, _, hX⟩

end

end

end X86.Pilot.ADX

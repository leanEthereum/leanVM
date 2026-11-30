module

public import X86.Pilot.ADRows16
import all X86.Pilot.ADRw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: `dispatch` (403 to 421)

The walk `v403` and `dispatch(13 P, dot_rows' task, closure)` by its contract over `ADFam.fam`: `B421`.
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

/-- **After `dispatch`**: `B421` from the walk's facts and `dispatch`'s contract. -/
theorem after403 (hpre : Pre K Kc m) (hD : D + 200 ≤ Kc) {k n : Nat} {P : BitVec 64} {st st1 st2 : MachineState}
    (hA : B403 k K m n P st) (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m limD))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (h32 : word st1.data.dmem (fa m 32) = ptrAt st.data.dmem (fa m 208))
    (hbx : st1.data.regs.get64 .rbx = P) (hbp : st1.data.regs.get64 .rbp = BitVec.ofNat 64 (per m))
    (h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (16 * per m))
    (h13 : st1.data.regs.get64 .r13 = BitVec.ofNat 64 (208 * per m))
    (ha : ADFam.DAt (adr m st.data.dmem P) st1.data) (hpc2 : st2.pc = Host.addrOf (k + 421))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : DispatchKit.Post D (ADFam.fam (adr m st.data.dmem P) (ADFam.dvOf st1.data.dmem (adr m st.data.dmem P)))
      st1.data st2.data) : B421 k K m n P st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  obtain ⟨eR, tN, eT⟩ := rows_in hpre
  obtain ⟨hJ, hf2, hsv2⟩ := hq
  have hlim : ∀ q, InLim m limD q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 304 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [limD, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only at x y <;> omega
  have hX : ∀ q, ((ADFam.fam (adr m st.data.dmem P) (ADFam.dvOf st1.data.dmem (adr m st.data.dmem P))).out st1.data 0
      (DispatchKit.nOf st1.data) q ∨ DispatchKit.Win D (ADFam.fam (adr m st.data.dmem P)
        (ADFam.dvOf st1.data.dmem (adr m st.data.dmem P))) st1.data q) →
      InRange P (208 * per m) q ∨ ((W K m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := fun q h => by
    rcases disp_w hpre ha hsp1 hD h with h | h
    · refine .inl ?_
      have e : 16 * (adr m st.data.dmem P).nr = 208 * per m := by dsimp only [adr]; omega
      rw [e] at h
      exact h
    · exact .inr h
  obtain ⟨hB2, hH2, hvk, hfr, hPm⟩ := disp_mem hpre hA (hf1.trans hf2) hX (hk1.trans hsv2.2.1)
    (hsv2.2.2.trans hdf1) (by rw [hsp2, hsp1, ← r0_8])
  have hrc : RC K m n st2 := RC.keep hpre hA.rc hB2
    (fun v hv => hvk v (List.mem_append_left _ (List.mem_append_left _ hv))) fun q hq => by
      unfold InFr at hq
      exact hfr q (by omega) (by omega) fun hx => by
        obtain ⟨p, hp, x, y⟩ := hx
        simp only [limD, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> dsimp only at x y <;> omega
  -- The slice and the rows through the walk.
  have hll := le_len hA.le
  obtain ⟨-, lN, lE, lW, -⟩ := el_part hpre hA.hp (v := fa m 208)
    (List.mem_append_right _ (List.mem_singleton_self _)) (o := 0) (n := 16384) (by decide) (by omega)
  rw [BitVec.add_zero] at lN lE
  unfold NoWrap at lN
  have aTW := ro_win hpre (r := (tbP m, 8 * nW m)) (by simp [roL]) (by dsimp only; omega)
  dsimp only at aTW
  unfold Apart at aTW
  have hdv : ∀ i < 13 * per m, ADFam.dvOf st1.data.dmem (adr m st.data.dmem P) i =
      ADFam.dvOf st.data.dmem (adr m st.data.dmem P) i := fun i hi => dv_congr (fun j hj => hf1 _ fun hx => by
        have := hlim _ hx
        rw [toNat_add_ofNat _ _ (by dsimp only [adr]; omega)] at this
        dsimp only [adr] at this
        omega) (fun j hj => hf1 _ fun hx => by
        have := hlim _ hx
        rw [toNat_add_ofNat _ _ (by dsimp only [adr] at hj ⊢; omega)] at this
        dsimp only [adr] at this hj
        omega) hi
  -- The frame's words.
  have hpn := hA.pn
  unfold NoWrap at hpn
  have aPW := ex_fix hA.hp (x := (P, 208 * per m)) (List.mem_singleton_self _) (r := (W K m, stack + K + 8))
    (by simp [fixL]) (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  dsimp only at aPW
  unfold Apart at aPW
  have hwd : ∀ o, o + 8 ≤ 1000 → (o + 8 ≤ 32 ∨ 40 ≤ o) → (o + 8 ≤ 256 ∨ 296 ≤ o) →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o b c d => word_congr fun j hj => by
    have e := faI_nat hpre (o := o) (i := j) (by omega)
    exact hfr _ (by omega) (by omega) fun hx => by
      obtain ⟨p, hp, x, y⟩ := hx
      simp only [limD, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> dsimp only at x y <;> omega
  have h32' : word st2.data.dmem (fa m 32) = word st1.data.dmem (fa m 32) := hf2.word fun j hj hx => by
    have e := faI_nat hpre (o := 32) (i := j) (by omega)
    rcases hX _ hx with h | h
    · rw [inRange_iff hA.pn, e] at h; omega
    · rw [e] at h; omega
  have hp208 : ptrAt st2.data.dmem (fa m 208) = ptrAt st.data.dmem (fa m 208) := by
    unfold ptrAt; rw [fa_off]; exact hwd 216 (by decide) (by decide) (by decide)
  refine ⟨hpc2, hrc, hH2, hA.p0, hPm, hA.pn,
    (hvk (fa m 208) (List.mem_append_right _ (List.mem_singleton_self _))).trans hA.le,
    (hvk (fa m 128) (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))).trans hA.rw,
    fun i hi => ?_, (hsv2.1 .rbx rfl).trans hbx, (hsv2.1 .rbp rfl).trans hbp, (hsv2.1 .r12 rfl).trans h12,
    (hsv2.1 .r13 rfl).trans h13, ?_⟩
  · have := ADFam.joined_res ha hJ i (by dsimp only [adr]; exact hi)
    rw [show (adr m st.data.dmem P).P = P from rfl] at this
    rw [this, hdv i hi]
    exact dv_model hpre hA.rc.bd P hA.le hi
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show word st2.data.dmem (fa m 0) = _
      exact (hwd 0 (by decide) (by decide) (by decide)).trans (hA.ws _ (List.mem_cons_self ..))
    · show word st2.data.dmem (fa m 32) = _
      rw [h32', h32, hp208]

/-- **`dispatch`** (403 to 421). -/
theorem step403 {k : Nat} (hp : Placed code k) (hc : Calls Kc D) (hpre : Pre K Kc m) (hD : D + 200 ≤ Kc) {n : Nat}
    {P : BitVec 64} {st : MachineState} (hA : B403 k K m n P st) : Eventually stepX (B421 k K m n P) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  obtain ⟨eN, p8, p26, -⟩ := per_facts hpre
  have hkl := hpre.kLo
  have hR := r0_map hpre hA.rc.bd.ko
  let E := Env.ofMachine st.data [(R0 m, 1032)] (fun _ => 0) (Host.addrOf (k + 421)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hR, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.rc.bd.rsp.trans (r0_8 m).symm
  have hm : Match E T403 st.data := by match_with using [T403] [hrsp] []
  ok_split v403_ok with k0 ax0 cx0 dx0 si0 di0 sp0 r120 ra0 l296 l288 l280 l272 l264 l40 ww0 rg0
  walk_open hp v403 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m limD) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hsp1 : rspOf st1.data = R0 m := (reg_of hm1 sp0).trans (ptr0 rfl)
  have hw1 : ∀ o, o + 8 ≤ 1032 →
      word st1.data.dmem (R0 m + BitVec.ofNat 64 o) = (loadSym v403.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz' := 1032) (by rw [rg0]; rfl) rfl ho
  -- The closure.
  have w168 : word st.data.dmem (fa m 168) = tbP m := hA.rc.wu (168, tbP m) (by simp [wsU])
  have hcw : WordsAt st1.data.dmem (fa m 256) [(0, tbP m + BitVec.ofNat 64 (24576 * per m)),
      (8, BitVec.ofNat 64 (1024 * (13 * per m))), (16, fa m 80), (24, fa m 184), (32, P)] := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> rw [fa_off, ← r0_add, hw1 _ (by decide)]
    · rw [l264]
      show BinOp.apply .add .W64 (E.load 0 176 8) (BinOp.apply .mul .W64 (st.data.regs.get64 .r15)
        (BitVec.ofNat 64 8)) = _
      rw [load_eq (r := 0) rfl hR.1 (by decide), r0_fa m (o := 168) rfl, w168, hA.r15, mulN]
      simp only [BinOp.apply, low_W64, ext_W64]
      congr 2; omega
    · rw [l272]; exact hA.r12.trans (by congr 1; omega)
    · rw [l280]; exact (eval_ptr rfl 88).trans (r0_fa m rfl)
    · rw [l288]; exact (eval_ptr rfl 192).trans (r0_fa m rfl)
    · rw [l296]; exact hA.rbx
  have hrd : reg st1.data .rdx = fa m 256 := (reg_of hm1 dx0).trans ((eval_ptr rfl 264).trans (r0_fa m rfl))
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (13 * per m) := (reg_of hm1 di0).trans hA.r14
  have ha := dat_of hpre hA hf1 hk1 hcw hrd hrdi
  have hcall : DispatchKit.callOf st1.data = Labels.label X86.Code.F.New_call_20.sym := by
    unfold DispatchKit.callOf
    rw [show reg st1.data .rsi = _ from reg_of hm1 si0]
    have hz := hpre.lab32 (Labels.label X86.Code.F.New_call_20.sym).toBitVec (by simp)
    have e1 : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_20.sym)).eval E =
        (Labels.label X86.Code.F.New_call_20.sym).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_20.sym).toBitVec).toNat = _
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega
    rw [e1]
    rfl
  have ht : Spec (DispatchKit.callOf st1.data) DotRowsTask.Pre DotRowsTask.Post := by rw [hcall]; exact hc.task
  have hko1 : KeptOut m.dmem st1.data.dmem (InRange (sBlk m).1 (sBlk m).2) := hA.rc.bd.ko.trans hk1
  have hstk : StackOk st1.data (D + 200) := by
    refine ⟨by rw [hsp1]; omega, by rw [hsp1]; omega, ?_⟩
    have e : (rspOf st1.data - BitVec.ofNat 64 (D + 200)).toNat = (R0 m).toNat - (D + 200) := by
      rw [hsp1, toNat_below (by omega)]
    exact (win_part hpre (win_map hpre hko1) (by rw [e]; omega) (by rw [e]; omega)).1
  refine call_leaf hpc1 (hc.dsp (ADFam.fam (adr m st.data.dmem P) (ADFam.dvOf st1.data.dmem (adr m st.data.dmem P))))
    (ADFam.dpre ha ht hstk (by rw [hsp1]; exact hal) (hm1.df.trans (hA.rc.bd.df.trans hpre.df))
      (dap hpre hA hsp1 hD)) fun st2 hpc2 hsp2 hq => .done _ ?_
  have h32 : word st1.data.dmem (fa m 32) = ptrAt st.data.dmem (fa m 208) := by
    rw [← r0_add m 32, hw1 _ (by decide), l40]; exact hA.rdi
  have h12 : st1.data.regs.get64 .r12 = BitVec.ofNat 64 (16 * per m) := by
    refine (reg_of hm1 r120).trans ?_
    show BinOp.apply .shl .W64 (st.data.regs.get64 .rbp) (BitVec.ofNat 64 4) = _
    rw [hA.rbp, shl4 _ (by omega)]
  exact after403 hpre hD hA hf1 hk1 hm1.df hsp1 h32 ((reg_all hm1 k0 (by simp)).trans hA.rbx)
    ((reg_all hm1 k0 (by simp)).trans hA.rbp) h12 ((reg_all hm1 k0 (by simp)).trans hA.r13) ha hpc2 hsp2 hq

end

end

end X86.Pilot.ADRows

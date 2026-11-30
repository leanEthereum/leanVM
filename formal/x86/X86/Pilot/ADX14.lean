module

public import X86.Pilot.ADX13
import all X86.Pilot.ADXw
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: the result stored (558 to 569), `exitOk`

The hints' header, the challenges' header and the value copied to the result's slot; then the frees (`xf_done`).
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh X86.Pilot.STHPush
open X86.Pilot.ADEntry X86.Pilot.ADXw X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The result stored** (558 to 569). -/
theorem step558 {k : Nat} (hp : Placed code k) (hpre : Pre K Kc m) {n : Nat} {B : List (BitVec 64 × Nat)}
    {c : BitVec 64 × Nat} {st : MachineState} (hbx : st.data.regs.get64 .rbx = fa m 184)
    (hA : XP k K m n 558 (hOut (nmB m) (nsB m) (run gS (inOf m) n)) [] B c st) :
    Eventually stepX (XF k K m n 569 (hsF m) (B ++ [c])) st := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hR := r0_map hpre hA.bd.ko
  have hoM : Mapped st.data.dmem (outOf m) 64 := fix_map hpre hA.bd.ko (outOf m, 64) (by simp [fixL]) (by
    intro he
    have h0 : size ≠ 0 := by have := hpre.szPos; omega
    have ab : Apart (outOf m) 64 base size :=
      Sep.ap hpre.wSep (i := 0) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
    rw [Prod.mk.injEq] at he
    rw [← he.1, ← he.2] at ab
    unfold Apart at ab; omega)
  have hon := hpre.oNw
  unfold NoWrap at hon
  have aA : Apart (outOf m) 64 (rspOf m + 8#64) 16 := Sep.ap hpre.wSep (i := 0) (j := 2) (by decide)
    (by simp [wrL]) (by simp [wrL]) (by simp [wrL])
  unfold Apart at aA
  rw [h8] at aA
  have hO := (out_nat hpre (i := 0) (by decide)).2
  have hr0' : (outOf m).toNat + 64 ≤ (R0 m).toNat ∨ (R0 m).toNat + 1032 ≤ (outOf m).toNat := by omega
  let E := Env.ofMachine st.data [(R0 m, 1032), (outOf m, 64)] (fun _ => 0) (Host.addrOf (k + 569)).toBitVec
  have hwf : E.WF := by env_with [hR, ⟨hoM, by unfold NoWrap; omega⟩] [hr0']
  have hrsp : rspOf st.data = R0 m + BitVec.ofNat 64 8 := hA.bd.rsp.trans (r0_8 m).symm
  have hrbx : st.data.regs.get64 .rbx = R0 m + BitVec.ofNat 64 192 := hbx.trans (r0_fa m rfl).symm
  have hld : ∀ o, o + 8 ≤ 1000 → E.load 0 (o + 8) 8 = word st.data.dmem (fa m o) := fun o ho => by
    rw [load_eq (r := 0) rfl hR.1 (by omega), r0_fa m rfl]
  have h160 : E.load 0 160 8 = outOf m := (hld 152 (by decide)).trans (hA.ws (152, outOf m) (by simp))
  have halias : (Sym.load 0 160 8).eval E = E.base 1 + BitVec.ofInt 64 0 :=
    h160.trans (ptr0 (env := E) (r := 1) rfl).symm
  have hm : Match E X558 st.data := by
    match_with using [X558] [hrsp, hrbx] []
    all_goals exact halias
  ok_split x558_ok with k0 ax0 bx0 cx0 sp0 o56 o48 o8 o0 o16 o32 o24 o40 ww0 rg0
  walk_open hp x558 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 64) :=
    (fr2 hm1 hwf ww0).mono fun q hq => by
    obtain ⟨p, hp, h⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    rcases h with ⟨h0, a, b⟩ | ⟨h0, a, b⟩
    · simp at h0
    · simp only at a b
      rw [inRange_iff (by omega)]
      omega
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hf1 fun i hi hx => by
    have h0 : size ≠ 0 := by omega
    have ab : Apart (outOf m) 64 base size :=
      Sep.ap hpre.wSep (i := 0) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
    exact not_inRange_of_apart ab.symm AllocModel.base_nw hpre.oNw hi hx
  have hsp1 : rspOf st1.data = G m := (reg_of hm1 sp0).trans ((eval_ptr rfl 8).trans (r0_8 m))
  have hB1 : Body K m st1 := body_out (pc := st1.pc) hpre hA.bd hf1 (fun q h => .inr (.inr (.inr (.inr (.inr h)))))
    (R := fun _ => False) (fun q _ h => hk1 q h) (fun q h => h.elim) hm1.df hsp1 fun q _ _ => hlv1 q
  have hH : Heap K m st.data.dmem (hsF m) (B ++ [c]) := by simpa only [List.nil_append] using hA.hp
  -- Bytes outside the slot kept.
  have hfa : ∀ o, o + 8 ≤ 1000 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho =>
    hf1.word fun i hi hx => by
      have e := faI_nat hpre (o := o) (i := i) (by omega)
      rw [inRange_iff (by omega)] at hx
      omega
  have hpt : ∀ o, o + 16 ≤ 1000 → ptrAt st1.data.dmem (fa m o) = ptrAt st.data.dmem (fa m o) := fun o ho => by
    unfold ptrAt; rw [fa_off]; exact hfa (o + 8) (by omega)
  have hkb : ∀ o, o + 24 ≤ 1000 → KB st.data.dmem st1.data.dmem (fa m o) 24 := fun o ho i hi => hf1 _ fun hx => by
    have e := faI_nat hpre (o := o) (i := i) (by omega)
    rw [inRange_iff (by omega)] at hx
    omega
  have hbk : ∀ r ∈ B ++ [c], BK st.data.dmem st1.data.dmem r := fun r hr h0 => by
    have hrn := (hA.exn r (by simpa only [List.nil_append] using hr) h0).2
    have ap := ex_fix hH hr (r := (outOf m, 64)) (by simp [fixL]) h0 (by simp)
    exact ⟨fun i hi => hf1 _ fun hx => not_inRange_of_apart ap hrn hpre.oNw hi hx, hlv1 _⟩
  have hsepB : ADCallees.Sep (hBlksOf st.data.dmem (fa m 184) (hOut (nmB m) (nsB m) (run gS (inOf m) n))) := by
    rw [hA.hb]; exact ex_sep (L' := [c]) hH
  obtain ⟨hh1, hb1⟩ := hints_keep hA.hh hsepB (hkb 184 (by decide)) fun r hr =>
    hbk r (List.mem_append_left _ (by rw [← hA.hb]; exact hr))
  obtain ⟨hcv1, hcs1, hcb1⟩ := vec_bk hA.cv (hkb 56 (by decide))
    (by rw [hA.hc]; exact hbk c (List.mem_append_right _ (List.mem_singleton_self c)))
  -- The slot's words.
  have hw1 : ∀ o, o + 8 ≤ 64 →
      word st1.data.dmem (outOf m + BitVec.ofNat 64 o) = (loadSym x558.S0.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (sz' := 64) (by rw [rg0]; rfl) rfl ho
  have hcp : ∀ o o', o + 8 ≤ 64 → o' + 8 ≤ 1000 → loadSym x558.S0.mem 1 o 8 = .load 0 (o' + 8) 8 →
      word st1.data.dmem (outOf m + BitVec.ofNat 64 o) = word st1.data.dmem (fa m o') := fun o o' ho ho' h => by
    rw [hw1 o ho, h, hfa o' ho']
    exact hld o' ho'
  have hadd : ∀ a b : Nat, outOf m + BitVec.ofNat 64 a + BitVec.ofNat 64 b = outOf m + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have c0 : word st1.data.dmem (outOf m) = word st1.data.dmem (fa m 184) := by
    have := hcp 0 184 (by decide) (by decide) o0
    rwa [BitVec.add_zero] at this
  have p0 : ptrAt st1.data.dmem (outOf m) = ptrAt st1.data.dmem (fa m 184) := by
    unfold ptrAt; rw [fa_off]; exact hcp 8 192 (by decide) (by decide) o8
  have l0 : lenAt st1.data.dmem (outOf m) = lenAt st1.data.dmem (fa m 184) := by
    unfold lenAt; rw [fa_off, hcp 16 200 (by decide) (by decide) o16]
  have c24 : word st1.data.dmem (outOf m + 24#64) = word st1.data.dmem (fa m 56) :=
    hcp 24 56 (by decide) (by decide) o24
  have p24 : ptrAt st1.data.dmem (outOf m + 24#64) = ptrAt st1.data.dmem (fa m 56) := by
    unfold ptrAt; rw [fa_off, hadd]; exact hcp 32 64 (by decide) (by decide) o32
  have l24 : lenAt st1.data.dmem (outOf m + 24#64) = lenAt st1.data.dmem (fa m 56) := by
    unfold lenAt; rw [fa_off, hadd, hcp 40 72 (by decide) (by decide) o40]
  -- The hints and the challenges at the slot.
  have hB0 : blkR st1.data.dmem (fa m 184) 48 ∈ B ++ [c] := by
    rw [← hA.hb, ← hb1]; exact List.mem_append_left _ List.mem_cons_self
  have hhO : HintsAt st1.data.dmem (outOf m) (hOut (nmB m) (nsB m) (run gS (inOf m) n)) :=
    hints_mv hh1 c0 p0 l0 fun h0 => by
      have ap := ex_fix hH hB0 (r := (outOf m, 64)) (by simp [fixL])
        (by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide)) (by simp)
      rw [blk_of h0] at ap
      unfold Apart at ap ⊢
      dsimp only at ap
      omega
  have hcO := vec_mv hcv1 c24 p24 l24 fun h0 => by
    have ap := ex_fix hH (List.mem_append_right _ (List.mem_singleton_self c)) (r := (outOf m, 64))
      (by simp [fixL]) (by rw [← hA.hc, ← hcb1, blk_of h0]; exact Nat.mul_ne_zero h0 (by decide)) (by simp)
    rw [← hA.hc, ← hcb1, blk_of h0] at ap
    have e : (outOf m + 24#64).toNat = (outOf m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    unfold Apart at ap ⊢
    dsimp only at ap
    rw [e]
    omega
  have hval : word128 st1.data.dmem (outOf m + 48#64) = (run gS (inOf m) n).value := by
    unfold word128
    rw [hadd, hw1 56 (by decide), o56, hw1 48 (by decide), o48]
    exact hA.val
  refine .done _ ⟨hpc1, hB1, hA.nonce, (reg_all hm1 k0 (by simp)).trans hA.rbp, ?_, ?_, ?_, ?_, ?_,
    ⟨hhO, hcO.1, hcO.2.1.trans (hcs1.trans hA.cs), hval⟩, ?_⟩
  · rw [hpt 128 (by decide)]; exact (reg_all hm1 k0 (by simp)).trans hA.r14
  · rw [hpt 104 (by decide), hpt 208 (by decide)]
    intro p hp
    have hp' : p ∈ [(16, ptrAt st.data.dmem (fa m 104)), (32, ptrAt st.data.dmem (fa m 208)), (152, outOf m)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
      rcases hp with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    rw [← hA.ws p hp']
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hfa 16 (by decide)
    · exact hfa 32 (by decide)
  · exact heap_wr hH hf1 hlv1 (fun v hv i hi hx => by
      rcases hsF_hd v hv with rfl | ⟨o, rfl, a1, a2, -⟩
      · have ab : Apart (outOf m) 64 (sv m) 24 :=
          Sep.ap hpre.wSep (i := 0) (j := 3) (by decide) (by simp [wrL]) (by simp [wrL]) (by simp [wrL])
        exact not_inRange_of_apart ab.symm hpre.sNw hpre.oNw hi hx
      · have e := faI_nat hpre (o := o) (i := i) (by omega)
        rw [inRange_iff (by omega)] at hx
        omega) hk1
  · exact fun r hr h0 => (hA.exn r (by simpa only [List.nil_append] using hr) h0).2
  · exact fun v hv => (hsF_hd v hv).imp_right fun ⟨o, h1, h2, h3, _⟩ => ⟨o, h1, h2, h3⟩
  · rw [hBlksOf_congr c0 p0, hb1, hA.hb, hcO.2.2, hcb1, hA.hc]

/-- **The exit** (527 to the return), `Hints::push` with liveness given. -/
theorem exitOk {k : Nat} (hph : STHLv.PH Kc) : ExitOk k K Kc D := fun hp hc _ hpre _ _ h7 =>
  Eventually.bind (step527 hp hph hpre h7) fun _ ⟨_, _, h1⟩ =>
  Eventually.bind (step542 hp hc hpre h1) fun _ ⟨_, hP0, hrax, h2⟩ =>
  Eventually.bind (step544 hp hph hpre hP0 hrax h2) fun _ ⟨hbx, _, _, h3⟩ =>
  Eventually.bind (step558 hp hpre hbx h3) fun _ h4 => xf_done hp hc hpre h4

end

end

end X86.Pilot.ADX

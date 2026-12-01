module

public import X86.Pilot.ADLow6

/-!
# `aggregate_deferred_claims`'s low weights: after `axpy`'s call (`ax_post`)
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel

@[expose] public section

/-- The claim's bound check at 286 (`RBP` against frame word 16). -/
theorem c286a [Labels] (E : Env) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hbp : E.regs .rbp = BitVec.ofNat 64 a) (h24 : E.load 0 24 8 = BitVec.ofNat 64 b) {bb : Bool}
    (h : ((SBool.cmp .ult .W64 (.reg .rbp) (.load 0 24 8)).not.and
      (SBool.cmp .eq .W64 (.reg .rbp) (.load 0 24 8)).not).eval E = bb) :
    bb = (!decide (a < b) && !decide (a = b)) := by
  simp only [SBool.eval, Sym.eval, hbp, h24, ultN, eqN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb] at h
  exact h.symm

/-- The remaining sums' check at 288 (frame word 0 less 1024 against 1023). -/
theorem c286b [Labels] (E : Env) {c : Nat} (hc : c < 2 ^ 64) (h1 : 1024 ≤ c) (h8 : E.load 0 8 8 = BitVec.ofNat 64 c)
    {bb : Bool} (h : ((SBool.cmp .ult .W64 (.bin .add .W64 (.lit 18446744073709550592) (.load 0 8 8)) (.lit 1023)).or
      (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709550592) (.load 0 8 8)) (.lit 1023))).eval E = bb) :
    bb = (decide (c - 1024 < 1023) || decide (c - 1024 = 1023)) := by
  have e : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550592) (BitVec.ofNat 64 c) =
      BitVec.ofNat 64 (c - 1024) := by
    rw [addN]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega
  simp only [SBool.eval, Sym.eval, h8] at h
  rw [e, ultN, eqN, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
  exact h.symm

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
/-- Frame word 0 less a block. -/
theorem ax_w0 {c i : Nat} (hi : i < c) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550592) (BitVec.ofNat 64 (1024 * c + 1024 - 1024 * i)) =
      BitVec.ofNat 64 (1024 * c + 1024 - 1024 * (i + 1)) := by
  rw [addN]
  have hx : 18446744073709550592 + (1024 * c + 1024 - 1024 * i) =
      (1024 * c + 1024 - 1024 * (i + 1)) + 18446744073709551616 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.reducePow]
  rw [hx, Nat.add_mod_right]

/-- **After `axpy`'s call** (from the walk's facts and `axpy`'s postcondition). -/
theorem ax_post (hpre : Pre K Kc m) {k n i : Nat} {P : BitVec 64 × Nat} {st st1 st2 : MachineState}
    (hA : A286 k K m n i P st) (hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 0, 16)]))
    (hk1 : Kept st.data.dmem st1.data.dmem) (hdf1 : st1.data.df = st.data.df) (hsp1 : rspOf st1.data = R0 m)
    (hdi1 : reg st1.data .rdi = ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i))
    (hr81 : reg st1.data .r8 = ptrAt st.data.dmem (fa m 256)) (hsi1 : reg st1.data .rsi = BitVec.ofNat 64 1024)
    (hcx1 : reg st1.data .rcx = st.data.regs.get64 .r12) (hdx1 : reg st1.data .rdx = st.data.regs.get64 .rbx)
    (hbx1 : st1.data.regs.get64 .rbx = ptrAt st.data.dmem (fa m 256))
    (h131 : st1.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (hbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp)
    (h151 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15)
    (h141 : st1.data.regs.get64 .r14 = st.data.regs.get64 .r14)
    (hw8 : word st1.data.dmem (R0 m + BitVec.ofNat 64 8) = BitVec.ofNat 64 (1024 * nc m + 1024 - 1024 * (i + 1)))
    (himg1 : X86.Code.ImageLoaded st1.data) (hpc2 : st2.pc = Host.addrOf (k + 302))
    (hsp2 : rspOf st2.data = rspOf st1.data + 8#64) (hq : FieldAxpy.Post st1.data st2.data) :
    A302 k K m n i P st2 := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hi := hA.lt
  have hlim : ∀ q, InLim m [(0, 0, 16)] q → (R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 16 :=
    fun q ⟨p, hp, x, y⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at x y; omega
  have hlen := lw_len hpre hA.lw
  obtain ⟨hM, hN, hB, hWo, h0⟩ := lw_blk hpre hA.hp hA.sm hlen (by omega)
  have hN' := hN
  unfold NoWrap at hN'
  have eY : (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)).toNat =
      (ptrAt st.data.dmem (fa m 104)).toNat + 16384 * i := toNat_add_ofNat _ _ (by omega)
  have hyN : (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)).toNat + 16384 ≤ 2 ^ 64 := by
    rw [eY]; omega
  have hvE := hA.ev
  have hleE := hvE.le
  have hlE := hA.el
  have hcE : capAt st.data.dmem (fa m 256) ≠ 0 := by omega
  obtain ⟨-, -, -, hNE, -, -⟩ := hvE.own hcE
  have ebE : blkR st.data.dmem (fa m 256) 16 = (ptrAt st.data.dmem (fa m 256), capAt st.data.dmem (fa m 256) * 16) := by
    unfold blkR blkAt; rw [ite_eq_right hcE]
  have hNE' := hNE
  unfold NoWrap at hNE'
  have aEW := ex_fix hA.hp (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
    (r := (W K m, stack + K + 8)) (by simp [fixL])
  have aEA := ex_fix hA.hp (x := blkR st.data.dmem (fa m 256) 16) (List.mem_cons_self ..)
    (r := (rspOf m + 8#64, 16)) (by simp [fixL])
  rw [ebE] at aEW aEA
  have aEW' := aEW (by dsimp only; omega) (by show stack + K + 8 ≠ 0; omega)
  have aEA' := aEA (by dsimp only; omega) (by simp)
  dsimp only at aEW' aEA'
  unfold Apart at aEW' aEA'
  clear aEW aEA
  obtain ⟨hout, hso, hsv2⟩ := hq
  have hn1 : FieldAxpy.n st1.data = 1024 := by unfold FieldAxpy.n; rw [hsi1]; rfl
  have hF1 : (FieldAxpy.F st1.data).toNat = (R0 m).toNat - 64 := by
    unfold FieldAxpy.F; rw [hsp1, toNat_below (by omega)]
  have hY : ∀ q, (InLim m [(0, 0, 16)] q ∨ (InRange (FieldAxpy.y st1.data) (16 * FieldAxpy.n st1.data) q ∨
      InRange (FieldAxpy.F st1.data) 64 q)) → ((R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 16) ∨
      ((ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)).toNat ≤ q.toNat ∧
        q.toNat < (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i)).toNat + 16384) ∨
      ((R0 m).toNat - 64 ≤ q.toNat ∧ q.toNat < (R0 m).toNat) := fun q h => by
    rcases h with h | h | h
    · exact .inl (hlim q h)
    · rw [hn1, show FieldAxpy.y st1.data = _ from hdi1, inRange_iff hyN] at h; exact .inr (.inl h)
    · rw [inRange_iff (by omega), hF1] at h; exact .inr (.inr ⟨by omega, by omega⟩)
  have hfrm : ∀ j < 8, ¬(InRange (FieldAxpy.y st1.data) (16 * FieldAxpy.n st1.data) (R0 m + BitVec.ofNat 64 (8 + j)) ∨
      InRange (FieldAxpy.F st1.data) 64 (R0 m + BitVec.ofNat 64 (8 + j))) := fun j hj h => by
    have e : (R0 m + BitVec.ofNat 64 (8 + j)).toNat = (R0 m).toNat + (8 + j) := toNat_add_ofNat _ _ (by omega)
    rcases h with h' | h'
    · rw [hn1, show FieldAxpy.y st1.data = _ from hdi1, inRange_iff hyN, e, eY] at h'
      omega
    · rw [inRange_iff (by omega), hF1, e] at h'
      omega
  have hin : ∀ t < 1024, word128 st2.data.dmem (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) +
      BitVec.ofNat 64 (16 * t)) = word128 st.data.dmem (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) +
        BitVec.ofNat 64 (16 * t)) ^^^ mulF128 gS (FieldPowers.powF gS (gl (inOf m) n).2 i)
          ((eqT gS (((inOf m).pt i).take 10)).getD t 0) := fun t ht => by
    have hyA : FieldAxpy.yAt st1.data t = ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) +
        BitVec.ofNat 64 (16 * t) := by unfold FieldAxpy.yAt; rw [show FieldAxpy.y st1.data = _ from hdi1]
    have hxA : FieldAxpy.xAt st1.data t = ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 (16 * t) := by
      unfold FieldAxpy.xAt; rw [show FieldAxpy.x st1.data = _ from hr81]
    have hw1y : word128 st1.data.dmem (ptrAt st.data.dmem (fa m 104) + BitVec.ofNat 64 (16384 * i) +
        BitVec.ofNat 64 (16 * t)) = word128 st.data.dmem (ptrAt st.data.dmem (fa m 104) +
          BitVec.ofNat 64 (16384 * i) + BitVec.ofNat 64 (16 * t)) := word128_congr fun j hj => hf1 _ fun hx => by
      have := hlim _ hx
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        at this
      omega
    have hw1x : word128 st1.data.dmem (ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 (16 * t)) =
        (eqT gS (((inOf m).pt i).take 10)).getD t 0 := by
      rw [← hA.evv, vecV_get (by rw [hA.el]; exact ht)]
      refine word128_congr fun j hj => hf1 _ fun hx => ?_
      have := hlim _ hx
      have e1 : (ptrAt st.data.dmem (fa m 256) + BitVec.ofNat 64 (16 * t)).toNat =
          (ptrAt st.data.dmem (fa m 256)).toNat + 16 * t := toNat_add_ofNat _ _ (by omega)
      rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1] at this
      omega
    have hav : FieldAxpy.aV st1.data = FieldPowers.powF gS (gl (inOf m) n).2 i := by
      unfold FieldAxpy.aV; rw [hcx1, hdx1]; exact hA.pv
    have := hout t (by rw [hn1]; exact ht)
    rw [hyA] at this
    rw [this]
    unfold FieldAxpy.out
    rw [hyA, hxA, hw1y, hw1x, hav, show word128 st1.data.dmem FieldMul.tableAddr = gS from ADEqT.gOf_eq himg1]
  refine ax_after hpre hA (hf1.trans hso) hY (hk1.trans hsv2.2.1) (hsv2.2.2.trans hdf1)
    (by rw [hsp2, hsp1, ← r0_8]) hpc2 (by rw [hsv2.1 .r13 rfl]; exact h131) (by rw [hsv2.1 .rbp rfl]; exact hbp1)
    (by rw [hsv2.1 .r15 rfl]; exact h151) (by rw [hsv2.1 .r14 rfl]; exact h141)
    (by rw [hsv2.1 .rbx rfl]; exact hbx1) ?_ hin
  rw [BitVec.add_zero, ← r0_8, hso.word fun j hj => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hfrm j hj]
  exact hw8

end

end

end X86.Pilot.ADLow

module

public import X86.Pilot.EqSumsEqPre

/-!
# `multilinear::eq_sums`: through a call of `eq_table`

`eqCall`: at a call of `eq_table` (RSP at `B + 8`, the output slot at `B + o`, the point's coordinates `off..off + n'`)
with `Fm`, its contract gives the return with `Fm`, the slot's `Vec` (a block of `2^n'` entries holding `eqTab` of
those coordinates), every byte outside the slot, `Lw`, the registry and what was not data memory as at the call, the
registry at the call's data memory but for the block.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.EqTableSerial (El TblAt)

@[expose] public section

def eqL : Label := X86.Code.F.Multilinear_eq_table.sym

section
variable [XHost] [AllocModel]

/-- **A call of `eq_table`.** -/
theorem eqCall {D k i : Nat} {env : Env} (heq : Spec (Labels.label eqL) (EqTab.Pre D) (EqTab.Post D))
    {m : MachineData} (hpre : Pre D m) {st : MachineState} (hpc : Stop.Ok env k st (.call eqL i))
    (hfm : Fm D m st.data) (hsp : rspOf st.data = B m + n64 8) {o off n' : Nat} (ho1 : 104 ≤ o) (ho2 : o + 24 ≤ 152)
    (hdi : reg st.data .rdi = B m + n64 o) (hsi : reg st.data .rsi = pP m + n64 (16 * off))
    (hdx : reg st.data .rdx = n64 n') (hn : off + n' ≤ nOf m) (h48 : n' ≤ 48) {R : MachineState → Prop}
    (cont : ∀ st' (p : BitVec 64), st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + n64 16 →
      Fm D m st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      WordsAt st'.data.dmem (B m) [(o, n64 (2 ^ n')), (o + 8, p), (o + 16, n64 (2 ^ n'))] →
      Bk m st'.data.dmem p (16 * 2 ^ n') → Fresh st.data.dmem st'.data.dmem p (16 * 2 ^ n') →
      TblAt st'.data.dmem p (EqTab.eqTab (fun j => rV m (j + off)) n') (2 ^ n') →
      SameOutside st.data.dmem st'.data.dmem (fun q => InRange (B m + n64 o) 24 q ∨ Lw D m q ∨
        InRange base size q ∨ st.data.dmem.get? q = none) →
      (∀ q, q ≠ p → (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) →
      Kept st.data.dmem st'.data.dmem → Eventually stepX R st') : Eventually stepX R st := by
  have hs := hpre.stk
  have hk := hfm.cf.kept
  have hdf : st.data.df = false := hfm.cf.df.trans hs.df
  have hP := eqPre hpre hk hfm.fr hsp ho1 ho2 hdi hsi hdx hn h48 hdf
  obtain ⟨hz, hzW, h336, -⟩ := eq_nums hs h48
  obtain ⟨hsp0, hW, hB, hr8⟩ := geo hs
  have hnd : EqTableSerial.nOf st.data = n' := by
    unfold EqTableSerial.nOf
    rw [hdx, n64, BitVec.toNat_ofNat]
    have := hpre.n58
    omega
  have hB8 : (B m + n64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hK : (EqTab.K D st.data).toNat = (B m).toNat + 8 - EqTab.Z D n' := by
    unfold EqTab.K
    rw [hnd, hsp, toNat_below (by rw [hB8]; exact hz), hB8]
  have hO : EqTableSerial.outOf st.data = B m + n64 o := hdi
  have hOn : (B m + n64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have gw := hs.wG
  have w0 := hs.wNw
  have bg := base_nw (self := ‹AllocModel›)
  unfold Apart at gw
  unfold NoWrap at w0 bg
  have hBm := (frameM hs hk).1
  /- The callee's frame as numbers. -/
  have xN : ∀ q, (InRange (EqTableSerial.outOf st.data) 24 q ∨ EqTab.Fr D st.data q) →
      ((B m).toNat + o ≤ q.toNat ∧ q.toNat < (B m).toNat + o + 24) ∨ Lw D m q ∨ InRange base size q ∨
        st.data.dmem.get? q = none := fun q h => by
    rcases h with h | h | h | h
    · rw [hO, inRange_iff (by omega), hOn] at h
      exact .inl h
    · refine .inr (.inl ?_)
      unfold Lw
      rw [inRange_iff (by rw [hK, hnd]; omega_only [hz, hB, h336]), hK, hnd] at h
      rw [inRange_iff (by omega_only [w0])]
      omega_only [h, hzW, hz, hW, hsp0, hB, h336, fr_eq D]
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  refine CallFrame.step hfm.cf hpc heq hP (fun _ hq => ⟨hq.2.2.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2.2.2⟩)
    (X := fun q => InRange (EqTableSerial.outOf st.data) 24 q ∨ EqTab.Fr D st.data q) (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => ?_
  · have ho : 280 ≤ p.1 ∧ p.1 ≤ 328 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hq : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    rcases xN _ hx with c | c | c | c
    · rw [hq] at c; omega
    · unfold Lw at c
      rw [inRange_iff (by omega_only [w0]), hq] at c
      omega_only [c, hW, hB, hsp0, fr_eq D, ho]
    · rw [inRange_iff (by omega), hq] at c
      have := frameM hs (Kept.refl _)
      have hBG : Apart (B m) 336 base size := win_apart hs (hs.wG.symm) (by omega_only [hW, hB, hsp0, fr_eq D])
        (by omega_only [hB, hsp0, fr_eq D]) |>.symm
      unfold Apart at hBG
      omega_only [c, hBG, ho, hj]
    · have := hBm (p.1 + j) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, c] at this
      exact absurd this (by decide)
  · obtain ⟨hcap, hln, hnz, hal, hfr, hlv, hlvo, htbl, hso, hsv⟩ := hq2
    have hlen : EqTableSerial.lenOf st.data = 2 ^ n' := by rw [EqTableSerial.lenOf, hnd]
    have hsz : EqTableSerial.szOf st.data = 16 * 2 ^ n' := by rw [EqTableSerial.szOf, hlen]
    have e8 : B m + n64 o + BitVec.ofNat 64 8 = B m + BitVec.ofNat 64 (o + 8) := by
      rw [n64, BitVec.add_assoc, ← BitVec.ofNat_add]
    have e16 : B m + n64 o + BitVec.ofNat 64 16 = B m + BitVec.ofNat 64 (o + 16) := by
      rw [n64, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hblk : EqTableSerial.blk st.data st2.data = word st2.data.dmem (B m + BitVec.ofNat 64 (o + 8)) := by
      rw [EqTableSerial.blk, hO, e8]
    rw [hblk] at hnz hal hfr hlv hlvo htbl
    rw [hsz] at hfr hlv
    rw [hlen, hnd] at htbl
    rw [hO, hlen] at hcap
    rw [hO, e16, hlen] at hln
    have hk2 : Kept st.data.dmem st2.data.dmem := hsv.2.1
    have hso' := hso.mono xN
    have hX : SameOutside st.data.dmem st2.data.dmem (fun q => InRange (B m + n64 o) 24 q ∨ Lw D m q ∨
        InRange base size q ∨ st.data.dmem.get? q = none) := hso'.mono fun q h => by
      rcases h with h | h
      · exact .inl ((inRange_iff (by omega)).mpr (by rw [hOn]; exact h))
      · exact .inr h
    have hrv : ∀ j < n', EqTableSerial.rV st.data j = rV m (j + off) := fun j hj => by
      have hR : EqTableSerial.rP st.data = pP m + n64 (16 * off) := hsi
      have ea : pP m + n64 (16 * off) + BitVec.ofNat 64 (16 * j) = pP m + BitVec.ofNat 64 (16 * (j + off)) := by
        rw [n64, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      unfold EqTableSerial.rV rV
      rw [hR, ea, BitVec.add_assoc, ← BitVec.ofNat_add,
        fx_word hs hfm.fr hpre.pM hpre.pN hpre.pW hpre.pG (by omega),
        fx_word hs hfm.fr hpre.pM hpre.pN hpre.pW hpre.pG (by omega)]
    refine cont st2 _ hpc2 (rsp_back hsp hsp2) ⟨hcf2, (hfm.fr.trans hX).mono fun q h => ?_, fun q hq => ?_⟩
      (fun r hr => hcs2 r hr) (fun w hw => ?_)
      ⟨hnz, hal, ⟨hfr.1, fun j hj => none_of_kept hk (hfr.2.1 j hj), hfr.2.2.1, hfr.2.2.2⟩, hlv⟩ hfr
      (fun j hj => by
        rw [EqTab.eqTab_congr n' (r := fun j => rV m (j + off)) (r' := EqTableSerial.rV st.data)
          fun j hj => (hrv j hj).symm]
        exact htbl j hj) hX (fun q hq hs' => hlvo q hq hs') hk2
    · rcases h with h | h | h | h | h
      · exact h
      · refine .inl ?_
        rw [inRange_iff (by omega), hOn] at h
        rw [inRange_iff (by omega_only [w0])]
        omega_only [h, hW, hB, hsp0, ho1, ho2, fr_eq D]
      · exact .inl (lw_fx hs h)
      · exact .inr (.inl h)
      · exact .inr (.inr (none_of_kept hk h))
    · have hq' := hk q hq
      have hb : q ≠ word st2.data.dmem (B m + BitVec.ofNat 64 (o + 8)) := fun e => by
        have := hfr.2.1 0 (by have := Nat.two_pow_pos n'; omega)
        rw [BitVec.add_zero, ← e] at this
        rw [this] at hq'
        exact absurd hq' (by decide)
      rw [hlvo q hb hq']
      exact hfm.lvo q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · show word st2.data.dmem (B m + BitVec.ofNat 64 o) = _
        exact hcap
      · rfl
      · exact hln

end

end

end X86.Pilot.EqSums

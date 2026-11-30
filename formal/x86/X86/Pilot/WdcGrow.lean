module

public import X86.Pilot.WdcLoopKit

/-!
# `derive_config`: a full vector's `grow_one` (`log_inv_rates` at 48, `folds` at 16)
-/

namespace X86.Pilot.WdcGrow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GrowKit X86.Cfg X86.Pilot.WdcModel
open X86.Pilot.WdcKit X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2 X86.Pilot.WdcLoopKit

@[expose] public section

/-- `RawVec<usize>::grow_one`'s label. -/
def gL : Label :=
  "_RNvMs7_NtCsaWpKMZoDXGk_5alloc7raw_vecINtB5_6RawVecRNtNtCskJOmfFTGJj7_8verifier6merkle10MerklePathE8grow_oneBR_"

/-- The new capacity from a small one. -/
theorem ncap_le {c : Nat} (h : c ≤ 6) : PushKit.ncap 8 c ≤ 16 := by
  unfold PushKit.ncap
  simp only [show GrowAmortized.minNZ 8 = 4 from rfl]
  omega

theorem ncap_gt (c : Nat) : c < PushKit.ncap 8 c := by
  unfold PushKit.ncap
  omega

section
variable [AllocModel] [Host]

/-- The frame's bytes below the return address, data memory at `d`, out of a `grow_one`'s frame from the frame's base
(its header at `B + o`, `o` 16 or 48), of the moved block and of the bytes that were not data memory. -/
theorem growX {m d : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem) (hsp : rspOf d = B m + BitVec.ofNat 64 8)
    {o : Nat} (ho : o = 16 ∨ o = 48) {p : BitVec 64} {c : Nat} (hb : Blk m d.dmem p c) {j : Nat} (hj1 : 8 ≤ j)
    (hj2 : j < 208) (hjo : j < o ∨ o + 16 ≤ j) :
    ¬(InRange (B m + BitVec.ofNat 64 o) 16 (B m + BitVec.ofNat 64 j) ∨ InRange p (c * 8) (B m + BitVec.ofNat 64 j) ∨
      d.dmem.get? (B m + BitVec.ofNat 64 j) = none ∨ InRange base size (B m + BitVec.ofNat 64 j) ∨
      InRange (GrowOne.W d) (stack + 216) (B m + BitVec.ofNat 64 j)) := by
  obtain ⟨hB, hW, h0, h8, -⟩ := geo hpre
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  have hd : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hgw : (GrowOne.W d).toNat = (B m).toNat + 8 - (stack + 216) := by
    unfold GrowOne.W; rw [toNat_below (by omega), hd]
  have ej : (B m + BitVec.ofNat 64 j).toNat = (B m).toNat + j := toNat_add_ofNat _ _ (by omega)
  have eo : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rintro (h | h | h | h | h)
  · rw [inRange_iff (by omega), ej, eo] at h; omega
  · have hn := hb.nw
    unfold NoWrap at hn
    rw [inRange_iff hn, ej] at h
    rcases Nat.eq_zero_or_pos c with hc | hc
    · subst hc; omega
    · have ap := blk_out hb fm fn (by decide) hc
      unfold Apart at ap
      omega
  · have := hk _ (fm j (by omega))
    rw [h] at this
    exact absurd this (by decide)
  · exact not_inRange_of_apart fg fn base_nw (by omega) h
  · rw [inRange_iff (by omega), ej, hgw] at h; omega

/-- A `grow_one`'s frame from the frame's base, in `Wr`, over bytes data memory at `d` or not data memory. -/
theorem growWr {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) {o : Nat}
    (ho : o = 16 ∨ o = 48) {q : BitVec 64} (h : InRange (B m + BitVec.ofNat 64 o) 16 q ∨
      InRange (GrowOne.W d) (stack + 216) q) : Wr m q := by
  obtain ⟨hB, hW, h0, h8, -⟩ := geo hpre
  have hd : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hgw : (GrowOne.W d).toNat = (B m).toNat + 8 - (stack + 216) := by
    unfold GrowOne.W; rw [toNat_below (by omega), hd]
  have eo : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  rcases h with h | h
  · rw [inRange_iff (by omega), eo] at h
    exact b_win hpre ((inRange_iff (by omega)).mpr (by omega))
  · have n2 : NoWrap (W 408 m) (stack + 408) := hpre.stk.wNw.mono (by omega)
    rw [inRange_iff (by omega), hgw] at h
    exact .inr (.inr (.inl ((inRange_iff n2).mpr (by omega))))

/-- The header's and the window's bytes data memory at the entry. -/
theorem growMaps {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = B m + BitVec.ofNat 64 8) {o : Nat}
    (ho : o = 16 ∨ o = 48) :
    Mapped m.dmem (B m + BitVec.ofNat 64 o) 16 ∧ Mapped m.dmem (GrowOne.W d) (stack + 216) := by
  obtain ⟨hB, hW, h0, h8, -⟩ := geo hpre
  have hd : (rspOf d).toNat = (B m).toNat + 8 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hgw : (GrowOne.W d).toNat = (B m).toNat + 8 - (stack + 216) := by
    unfold GrowOne.W; rw [toNat_below (by omega), hd]
  have eo : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  exact ⟨(win_part hpre (by omega) (by omega)).1, (win_part hpre (by omega) (by omega)).1⟩

/-- The words a `grow_one` from the frame's base (header at `B + o`) keeps: the frame's outside the header. -/
theorem growKeep {m d d' : MachineData} (hpre : Pre m) (hk : Kept m.dmem d.dmem)
    (hsp : rspOf d = B m + BitVec.ofNat 64 8) {o : Nat} (ho : o = 16 ∨ o = 48) {p p2 : BitVec 64} {c n2 : Nat}
    (hb : Blk m d.dmem p c) (hM : Moved d.dmem d'.dmem p (c * 8) p2 n2 8)
    (hS : SameOutside d.dmem d'.dmem fun x => InRange (B m + BitVec.ofNat 64 o) 16 x ∨ InRange p (c * 8) x ∨
      InRange p2 n2 x ∨ InRange base size x ∨ InRange (GrowOne.W d) (stack + 216) x)
    {j : Nat} (hj1 : 8 ≤ j) (hj2 : j + 8 ≤ 208) (hjo : j + 8 ≤ o ∨ o + 16 ≤ j) :
    word d'.dmem (B m + BitVec.ofNat 64 j) = word d.dmem (B m + BitVec.ofNat 64 j) := by
  obtain ⟨fm, fn, fg⟩ := frame_ok hpre
  refine hS.word fun i hi hx => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  have hg := growX hpre hk hsp ho hb (j := j + i) (by omega) (by omega) (by omega)
  rcases hx with h | h | h | h | h
  · exact hg (.inl h)
  · exact hg (.inr (.inl h))
  · by_cases hin : InRange p (c * 8) (B m + BitVec.ofNat 64 (j + i))
    · exact hg (.inr (.inl hin))
    · exact hM.not_new (hk _ (fm _ (by omega))) hin h
  · exact hg (.inr (.inr (.inr (.inl h))))
  · exact hg (.inr (.inr (.inr (.inr h))))

omit [Host] in
/-- `grow_one`'s frame as a frame over the old state: the new block's bytes were not data memory or the old block's. -/
theorem growQ {d d' : MachineData} {v p p2 Wg : BitVec 64} {c n2 : Nat} (hM : Moved d.dmem d'.dmem p (c * 8) p2 n2 8)
    (hS : SameOutside d.dmem d'.dmem fun x => InRange v 16 x ∨ InRange p (c * 8) x ∨ InRange p2 n2 x ∨
      InRange base size x ∨ InRange Wg (stack + 216) x) :
    SameOutside d.dmem d'.dmem fun q => InRange v 16 q ∨ InRange p (c * 8) q ∨ d.dmem.get? q = none ∨
      InRange base size q ∨ InRange Wg (stack + 216) q := by
  refine hS.mono fun q hq => ?_
  rcases hq with hq | hq | hq | hq | hq
  · exact .inl hq
  · exact .inr (.inl hq)
  · by_cases hs : (d.dmem.get? q).isSome
    · by_cases ho : InRange p (c * 8) q
      · exact .inr (.inl ho)
      · exact absurd hq (hM.not_new hs ho)
    · exact .inr (.inr (.inl (Option.not_isSome_iff_eq_none.mp hs)))
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inr (.inr hq)))

/-- The loop's words miss a header at 16 or 48. -/
theorem ws_off' {m : MachineData} {o : Nat} (ho : o = 16 ∨ o = 48) :
    ∀ q ∈ ws m, 8 ≤ q.1 ∧ q.1 + 8 ≤ 208 ∧ (q.1 + 8 ≤ o ∨ o + 16 ≤ q.1) := by
  intro q hq
  have := ws_off (m := m) q hq
  omega

/-- **`log_inv_rates`' `grow_one`** (its header at 48), the vector full: a new block of `ncap 8 cL` words. -/
theorem growL {k i : Nat} {env : Env} {m : MachineData} (hpre : Pre m)
    (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) {st : MachineState}
    (hpc : Stop.Ok env k st (.call gL i)) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : st.data.regs.get64 .rdi = B m + BitVec.ofNat 64 48) {cF lF cL : Nat} {pF pL : BitVec 64}
    (hb : Body m cF pF lF cL pL cL st.data) (hc6 : cL ≤ 6) (hc1 : 1 ≤ cL) (hcF : 1 ≤ cF) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∃ pL', Body m cF pF lF (PushKit.ncap 8 cL) pL' cL st'.data) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  have hk := hb.cf.kept
  obtain ⟨h16, h24, h32, w48, h56, h64⟩ := hdr_at hb.hd
  have w56 : word st.data.dmem (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 8) = pL := by
    rw [← add_split (B m) (rfl : 56 = 48 + 8)]; exact h56
  have w64 : word st.data.dmem (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 16) = BitVec.ofNat 64 cL := by
    rw [← add_split (B m) (rfl : 64 = 48 + 16)]; exact h64
  have hPre := growPreW hpre hk hb.cf.df hsp (.inr rfl) hdi w48 w56 w64 hb.bL hc1 (by omega)
  have hself : GrowOne.selfOf st.data = B m + BitVec.ofNat 64 48 := hdi
  have hcap : GrowOne.capOf st.data = cL := by
    unfold GrowOne.capOf; rw [hself, w48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hptr : GrowOne.ptrOf st.data = pL := by unfold GrowOne.ptrOf; rw [hself]; exact w56
  have hosz : GrowOne.osz 8 st.data = cL * 8 := by unfold GrowOne.osz; rw [hcap, ite_f (by omega)]
  have hnc : GrowOne.newCap 8 st.data = PushKit.ncap 8 cL := by unfold GrowOne.newCap; rw [hcap]; rfl
  obtain ⟨hvm, hwm⟩ := growMaps hpre hsp (o := 48) (.inr rfl)
  refine CallFrame.free hb.cf hpc hgrow hPre (X := fun q => InRange (B m + BitVec.ofNat 64 48) 16 q ∨
      InRange pL (cL * 8) q ∨ st.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (GrowOne.W st.data) (stack + 216) q) (Rf := InRange pL (cL * 8)) (fun d' hq => ?_)
    (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · obtain ⟨-, hM, hS, hso⟩ := hq
    rw [hptr, hosz, hnc, hself] at hM
    rw [hself, hptr, hosz, hnc] at hS
    rw [hptr, hosz] at hso
    exact ⟨growQ hM hS, hso⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    obtain ⟨o1, o2, o3⟩ := ws_off' (m := m) (o := 48) (.inr rfl) q hq
    exact growX hpre hk hsp (.inr rfl) hb.bL (j := q.1 + j) (by omega) (by omega) (by omega) hx
  · obtain ⟨hcap2, hM, hS, hso⟩ := hq
    rw [hself, hnc] at hcap2
    rw [hptr, hosz, hnc, hself] at hM
    rw [hself, hptr, hosz, hnc] at hS
    rw [hptr, hosz] at hso
    have hn2 := ncap_gt cL
    obtain ⟨b2, bF2, ap2, kF, cp, fr2, hk2⟩ := growBlk hk hb.bL hb.bF (apart_symm hb.ap) (by omega) (by omega)
      (by omega) hM hso.2.1 hS hvm hwm (fun x h => growWr hpre hsp (.inr rfl) (.inl h))
      (fun x h => growWr hpre hsp (.inr rfl) (.inr h)) hb.fr
    have kw : ∀ j, 8 ≤ j → j + 8 ≤ 208 → (j + 8 ≤ 48 ∨ 64 ≤ j) →
        word st2.data.dmem (B m + BitVec.ofNat 64 j) = word st.data.dmem (B m + BitVec.ofNat 64 j) :=
      fun j h1 h2 h3 => growKeep hpre hk hsp (.inr rfl) hb.bL hM hS h1 h2 h3
    have hhd : WordsAt st2.data.dmem (B m) (hdr cF pF lF (PushKit.ncap 8 cL)
        (word st2.data.dmem (B m + BitVec.ofNat 64 48 + BitVec.ofNat 64 8)) cL) :=
      hdr_of ((kw 16 (by decide) (by decide) (by decide)).trans h16)
        ((kw 24 (by decide) (by decide) (by decide)).trans h24) ((kw 32 (by decide) (by decide) (by decide)).trans h32)
        hcap2 (by rw [← add_split (B m) (rfl : 56 = 48 + 8)]) ((kw 64 (by decide) (by decide) (by decide)).trans h64)
    exact cont st2 hpc2 (rsp_back hsp hsp2) hcs ⟨_, hb.sh, CallFrame.rebase hcfo rfl hk2, hhd, bF2, b2, apart_symm ap2,
      hb.hlF, by omega, hb.cF16, ncap_le hc6, vals_copy kF (by have := hb.hlF; omega) hb.vF,
      vals_copy cp (by omega) hb.vL, fr2⟩

/-- **`folds`' `grow_one`** (its header at 16), the vector full: a new block of `ncap 8 cF` words. -/
theorem growF {k i : Nat} {env : Env} {m : MachineData} (hpre : Pre m)
    (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) {st : MachineState}
    (hpc : Stop.Ok env k st (.call gL i)) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : st.data.regs.get64 .rdi = B m + BitVec.ofNat 64 16) {cF cL lL : Nat} {pF pL : BitVec 64}
    (hb : Body m cF pF cF cL pL lL st.data) (hc6 : cF ≤ 6) (hc1 : 1 ≤ cF) (hcL : 1 ≤ cL) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∃ pF', Body m (PushKit.ncap 8 cF) pF' cF cL pL lL st'.data) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hB, hW, h0, h8, hal⟩ := geo hpre
  have hk := hb.cf.kept
  obtain ⟨w16, h24, h32, h48, h56, h64⟩ := hdr_at hb.hd
  have w24 : word st.data.dmem (B m + BitVec.ofNat 64 16 + BitVec.ofNat 64 8) = pF := by
    rw [← add_split (B m) (rfl : 24 = 16 + 8)]; exact h24
  have w32 : word st.data.dmem (B m + BitVec.ofNat 64 16 + BitVec.ofNat 64 16) = BitVec.ofNat 64 cF := by
    rw [← add_split (B m) (rfl : 32 = 16 + 16)]; exact h32
  have hPre := growPreW hpre hk hb.cf.df hsp (.inl rfl) hdi w16 w24 w32 hb.bF hc1 (by omega)
  have hself : GrowOne.selfOf st.data = B m + BitVec.ofNat 64 16 := hdi
  have hcap : GrowOne.capOf st.data = cF := by
    unfold GrowOne.capOf; rw [hself, w16, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hptr : GrowOne.ptrOf st.data = pF := by unfold GrowOne.ptrOf; rw [hself]; exact w24
  have hosz : GrowOne.osz 8 st.data = cF * 8 := by unfold GrowOne.osz; rw [hcap, ite_f (by omega)]
  have hnc : GrowOne.newCap 8 st.data = PushKit.ncap 8 cF := by unfold GrowOne.newCap; rw [hcap]; rfl
  obtain ⟨hvm, hwm⟩ := growMaps hpre hsp (o := 16) (.inl rfl)
  refine CallFrame.free hb.cf hpc hgrow hPre (X := fun q => InRange (B m + BitVec.ofNat 64 16) 16 q ∨
      InRange pF (cF * 8) q ∨ st.data.dmem.get? q = none ∨ InRange base size q ∨
      InRange (GrowOne.W st.data) (stack + 216) q) (Rf := InRange pF (cF * 8)) (fun d' hq => ?_)
    (fun q hq j hj hx => ?_) fun st2 hpc2 hsp2 hq hcfo hcs => ?_
  · obtain ⟨-, hM, hS, hso⟩ := hq
    rw [hptr, hosz, hnc, hself] at hM
    rw [hself, hptr, hosz, hnc] at hS
    rw [hptr, hosz] at hso
    exact ⟨growQ hM hS, hso⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    obtain ⟨o1, o2, o3⟩ := ws_off' (m := m) (o := 16) (.inl rfl) q hq
    exact growX hpre hk hsp (.inl rfl) hb.bF (j := q.1 + j) (by omega) (by omega) (by omega) hx
  · obtain ⟨hcap2, hM, hS, hso⟩ := hq
    rw [hself, hnc] at hcap2
    rw [hptr, hosz, hnc, hself] at hM
    rw [hself, hptr, hosz, hnc] at hS
    rw [hptr, hosz] at hso
    have hn2 := ncap_gt cF
    obtain ⟨b2, bL2, ap2, kL, cp, fr2, hk2⟩ := growBlk hk hb.bF hb.bL hb.ap (by omega) (by omega)
      (by omega) hM hso.2.1 hS hvm hwm (fun x h => growWr hpre hsp (.inl rfl) (.inl h))
      (fun x h => growWr hpre hsp (.inl rfl) (.inr h)) hb.fr
    have kw : ∀ j, 8 ≤ j → j + 8 ≤ 208 → (j + 8 ≤ 16 ∨ 32 ≤ j) →
        word st2.data.dmem (B m + BitVec.ofNat 64 j) = word st.data.dmem (B m + BitVec.ofNat 64 j) :=
      fun j h1 h2 h3 => growKeep hpre hk hsp (.inl rfl) hb.bF hM hS h1 h2 h3
    have hhd : WordsAt st2.data.dmem (B m) (hdr (PushKit.ncap 8 cF)
        (word st2.data.dmem (B m + BitVec.ofNat 64 16 + BitVec.ofNat 64 8)) cF cL pL lL) :=
      hdr_of hcap2 (by rw [← add_split (B m) (rfl : 24 = 16 + 8)])
        ((kw 32 (by decide) (by decide) (by decide)).trans h32)
        ((kw 48 (by decide) (by decide) (by decide)).trans h48) ((kw 56 (by decide) (by decide) (by decide)).trans h56)
        ((kw 64 (by decide) (by decide) (by decide)).trans h64)
    exact cont st2 hpc2 (rsp_back hsp hsp2) hcs ⟨_, hb.sh, CallFrame.rebase hcfo rfl hk2, hhd, b2, bL2, ap2,
      by omega, hb.hlL, ncap_le hc6, hb.cL16, vals_copy cp (by omega) hb.vF,
      vals_copy kL (by have := hb.hlL; omega) hb.vL, fr2⟩

end

end

end X86.Pilot.WdcGrow

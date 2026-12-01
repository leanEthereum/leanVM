module

public import X86.Pilot.WdcLvAlloc

/-!
# `derive_config` with the registry kept: a full vector's `grow_one`
-/

namespace X86.Pilot.WdcLv

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GrowKit X86.Cfg X86.Pilot.WdcModel
open X86.Pilot.WdcKit X86.Pilot.WdcEntryKit X86.Pilot.WdcKit2 X86.Pilot.WdcLoopKit X86.Pilot.WdcGrow

@[expose] public section

section
variable [AllocModel]

/-- Through a moved block whose old and new first bytes were not data memory at the entry. -/
theorem lv_moved {m : MachineData} {d d' : DataMem} {p0 p : BitVec 64} {n0 n al : Nat}
    (hM : Moved d d' p0 n0 p n al) (h0 : m.dmem.get? p0 = none) (h1 : m.dmem.get? p = none) :
    ∀ q, (m.dmem.get? q).isSome → live d' q = live d q := fun q hq =>
  hM.2.2.2.2.2.2.2.2.2.2 q (fun _ e => by rw [e, h0] at hq; exact absurd hq (by decide))
    (fun e => by rw [e, h1] at hq; exact absurd hq (by decide))

end

section
variable [AllocModel] [XHostV]

/-- **`log_inv_rates`' `grow_one`** (its header at 48), the vector full: a new block of `ncap 8 cL` words, every
entry of the registry at a byte of the entry's data memory kept. -/
theorem growLLv {k i : Nat} {env : Env} {m : MachineData} (hpre : Pre m)
    (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) {st : MachineState}
    (hpc : Stop.Ok env k st (.call gL i)) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : st.data.regs.get64 .rdi = B m + BitVec.ofNat 64 48) {cF lF cL : Nat} {pF pL : BitVec 64}
    (hb : Body m cF pF lF cL pL cL st.data) (hc6 : cL ≤ 6) (hc1 : 1 ≤ cL) (hcF : 1 ≤ cF) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∃ pL', Body m cF pF lF (PushKit.ncap 8 cL) pL' cL st'.data) →
      (∀ q, (m.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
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
      vals_copy cp (by omega) hb.vL, fr2⟩ (lv_moved hM (blk0 hb.bL (by omega)) (blk0 b2 (by omega)))

/-- **`folds`' `grow_one`** (its header at 16), the vector full: a new block of `ncap 8 cF` words, every
entry of the registry at a byte of the entry's data memory kept. -/
theorem growFLv {k i : Nat} {env : Env} {m : MachineData} (hpre : Pre m)
    (hgrow : Spec (Labels.label gL) (GrowOne.PreNN 8 8) (GrowOne.Post 8 8)) {st : MachineState}
    (hpc : Stop.Ok env k st (.call gL i)) (hsp : rspOf st.data = B m + BitVec.ofNat 64 8)
    (hdi : st.data.regs.get64 .rdi = B m + BitVec.ofNat 64 16) {cF cL lL : Nat} {pF pL : BitVec 64}
    (hb : Body m cF pF cF cL pL lL st.data) (hc6 : cF ≤ 6) (hc1 : 1 ≤ cF) (hcL : 1 ≤ cL) {R : MachineState → Prop}
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = B m + BitVec.ofNat 64 16 →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∃ pF', Body m (PushKit.ncap 8 cF) pF' cF cL pL lL st'.data) →
      (∀ q, (m.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) → Eventually (stepX) R st') :
    Eventually (stepX) R st := by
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
      vals_copy kL (by have := hb.hlL; omega) hb.vL, fr2⟩ (lv_moved hM (blk0 hb.bF (by omega)) (blk0 b2 (by omega)))

end

end

end X86.Pilot.WdcLv

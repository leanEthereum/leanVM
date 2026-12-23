module

public import NativeRustcVmX64.Sumcheck.QueryOpenings.Frame
public meta import NativeRustcVmX64.Sumcheck.QueryOpenings.Exec

/-!
# `TState::query_openings`: a block's step, a call's (x86-64)

A block of the body runs in the frame's environment with at most one more region (`wfR`,
`wf1`); it keeps `QF` and changes the frame (below the return address) and that region only
(`stepR`, `stepM`). A call from offset `0` keeps `QF` where its changes are the function's to
make and miss the pushed registers (`QF.call`). A word of the frame is kept where the changes
miss it (`fw_keep`); a callee's stack lies below the frame (`callee_below`).
-/

namespace NativeRustcVmX64.Sumcheck.QueryOpenings

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TStateQueryOpenings
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeVm.Model NativeRustcVm.Transcript

public section

theorem slots_hi : ∀ p ∈ slots, 160 ≤ p.1 ∧ p.1 + 8 ≤ 208 := by native_decide

section
variable [Labels] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 d d' : MachineData}
  {o : Nat}

theorem fQ_nat (L : Lay m0 a) : (fQ m0).toNat = (rspOf m0).toNat - 208 :=
  fQ_toNat (by have := L.sp; omega)

/-- Offset `j` of the frame, as a number. -/
theorem fQ_off (L : Lay m0 a) {j : Nat} (hj : j < 216) :
    (off (fQ m0) j).toNat = (rspOf m0).toNat - 208 + j := by
  have := L.sp; have := L.sp8
  rw [toNat_off (by rw [fQ_nat L]; omega), fQ_nat L]

/-- The stack as numbers. -/
theorem stk_nat (L : Lay m0 a) :
    (stackBelow m0 queryOpeningsStack).toNat = (rspOf m0).toNat - 1184 :=
  stackBelow_toNat (by rw [stack_eq]; exact L.sp)

/-- A byte of the stack. -/
theorem inStk (L : Lay m0 a) {q : BitVec 64} :
    NativeRustcVm.InRange (stackBelow m0 queryOpeningsStack) queryOpeningsStack q ↔
      (rspOf m0).toNat - 1184 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
  have := L.sp; have := L.sp8
  rw [inR (by rw [stk_nat L, stack_eq]; omega), stk_nat L, stack_eq]
  omega

/-- **What the function may change**, as numbers. -/
theorem chg_iff (L : Lay m0 a) {q : BitVec 64} : Chg m0 q ↔
    ((outQ m0).toNat ≤ q.toNat ∧ q.toNat < (outQ m0).toNat + 48) ∨
    ((tQ m0).toNat ≤ q.toNat ∧ q.toNat < (tQ m0).toNat + 728) ∨
    ((mwQ m0).toNat ≤ q.toNat ∧ q.toNat < (mwQ m0).toNat + 19888) ∨
    ((rspOf m0).toNat - 1184 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) := by
  unfold Chg
  rw [show rowsBytes = 48 from rfl, show tstateBytes = 728 from rfl,
    show merkleBytes = 19888 from rfl, inR L.nwO, inR L.nwT, inR L.nwM, inStk L]

/-- The round constants' bytes: never changed. -/
theorem not_chg_rc (L : Lay m0 a) {q : BitVec 64} (hq : Chg m0 q) :
    ¬ NativeRustcVm.InRange rcAddr 192 q := by
  rw [inR L.nwRc]
  rw [chg_iff L] at hq
  have := L.sRc; have := L.tRc; have := L.oRc; have := L.mRc
  omega

/-- The frame's environment, without more regions, is well formed. -/
theorem wfR (hpre : QueryOpeningsPre a s Q m0) (hf : QF m0 o d) (ret : BitVec 64) :
    (envQ m0 d [] ret).WF :=
  frame_wf ⟨(ctx hpre).mapped_frame hf.frame.kept, (ctx hpre).noWrap_frame⟩ (by simp)
    (List.pairwise_singleton _ _)

/-- The frame's environment with one more region, mapped at the entry and apart from the
stack, is well formed. -/
theorem wf1 (hpre : QueryOpeningsPre a s Q m0) (hf : QF m0 o d) {x : BitVec 64} {n : Nat}
    (hmap : NativeRustcVm.Mapped m0.dmem x n) (hnw : x.toNat + n ≤ 2 ^ 64)
    (hap : x.toNat + n ≤ (rspOf m0).toNat - 1184 ∨ (rspOf m0).toNat + 8 ≤ x.toNat)
    (ret : BitVec 64) : (envQ m0 d [(x, n)] ret).WF := by
  have L := lay hpre
  refine frame_wf ⟨(ctx hpre).mapped_frame hf.frame.kept, (ctx hpre).noWrap_frame⟩
    (fun y hy ↦ ?_) (List.pairwise_pair.mpr ?_)
  · rw [List.mem_singleton] at hy
    subst hy
    exact ⟨Mapped.keeps hmap hf.frame.kept, hnw⟩
  · show (fQ m0).toNat + (208 + 8) ≤ x.toNat ∨ x.toNat + n ≤ (fQ m0).toNat
    rw [fQ_nat L]
    have := L.sp
    omega

/-- The frame's environment matches `regS` in a state with RSP at offset `8`. -/
theorem match_regS (hf : QF m0 8 d) (ret : BitVec 64) : Match (envQ m0 d [] ret) regS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hf.frame.rsp_eval, trivial⟩ trivial trivial trivial

/-- **A word of the frame kept** where the changes miss it. -/
theorem fw_keep (L : Lay m0 a) {d₁ d₂ : MachineData} {j : Nat} {w : UInt64} (hj : j + 8 ≤ 216)
    (h : FW m0 d₁ j w) {R : BitVec 64 → Prop} (hs : NativeRustcVm.SameOutside d₁.dmem d₂.dmem R)
    (hR : ∀ q, R q → ¬ ((rspOf m0).toNat - 208 + j ≤ q.toNat ∧
      q.toNat < (rspOf m0).toNat - 208 + j + 8)) : FW m0 d₂ j w := by
  have hx := fQ_off L (j := j) (by omega)
  have := L.sp8
  exact word_keep h hs (by rw [hx]; omega) fun q hq h' ↦ hR q hq (by rw [hx] at h'; exact h')

/-- **A callee's stack** below the frame, at a call from offset `0`. -/
theorem callee_below (L : Lay m0 a) (hf : QF m0 0 d) {Nc : Nat} (hle : 208 + Nc ≤ 1184)
    {q : BitVec 64} (hq : NativeRustcVm.InRange (stackBelow d Nc) Nc q) :
    (rspOf m0).toNat - 208 - Nc ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat - 208 := by
  have := L.sp; have := L.sp8
  have hsp : rspOf d = stackBelow m0 208 := by rw [hf.frame.sp, off_zero]
  have hs : (stackBelow d Nc).toNat = (rspOf m0).toNat - 208 - Nc := by
    rw [stackBelow_toNat (by rw [hsp, fQ_toNat (by omega)]; omega), hsp, fQ_toNat (by omega)]
  rw [inR (by rw [hs]; omega), hs] at hq
  omega

/-- The round constants' bytes under `QF`. -/
theorem QF.rc (L : Lay m0 a) (hf : QF m0 o d) :
    ∀ i < 192, d.dmem.get? (rcAddr + BitVec.ofNat 64 i) = m0.dmem.get? (rcAddr + BitVec.ofNat 64 i) :=
  rc_keep hf.same fun _ hq ↦ not_chg_rc L hq

/-- A state at a call from offset `0`. -/
theorem QF.at_ (L : Lay m0 a) (hf : QF m0 0 d) : At m0 208 d := At.of_frame hf.frame (hf.rc L)

/-- **A call** keeps `QF` where its own changes are the function's to make and miss the pushed
registers and the return address. -/
theorem QF.call (L : Lay m0 a) (hf : QF m0 0 d) {Nc : Nat} (hle : 208 + Nc ≤ 1184)
    (hsv : Saved d d') (hrsp : rspOf d' = rspOf d + 8#64) {R : BitVec 64 → Prop}
    (hR : ∀ q, R q → Chg m0 q ∧ ¬ ((rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8))
    (hso : NativeRustcVm.SameOutside d.dmem d'.dmem
      (fun q ↦ R q ∨ NativeRustcVm.InRange (stackBelow d Nc) Nc q)) : QF m0 8 d' := by
  have := L.sp; have := L.sp8
  have hall : ∀ q, (R q ∨ NativeRustcVm.InRange (stackBelow d Nc) Nc q) →
      Chg m0 q ∧ ¬ ((rspOf m0).toNat - 48 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8) := by
    intro q hq
    rcases hq with hq | hq
    · exact hR q hq
    · have := callee_below L hf hle hq
      refine ⟨(chg_iff L).mpr (Or.inr (Or.inr (Or.inr (by omega)))), by omega⟩
  refine ⟨Frame.call_slots hf.frame hsv hrsp hso (fun p hp i hi hq ↦ ?_) (fun j hj hq ↦ ?_),
    NativeRustcVm.SameOutside.mono (hf.same.trans hso) fun q hq ↦
      hq.elim id fun h ↦ (hall q h).1⟩
  · have h1 := (hall _ hq).2
    have hsl : 160 ≤ p.1 ∧ p.1 + 8 ≤ 208 := slots_hi p hp
    rw [fQ_off L (by omega)] at h1
    omega
  · have h1 := (hall _ hq).2
    rw [fQ_off L (by omega)] at h1
    omega

end

section
variable [Host] {a : NativeRustcVm.Region} {s : TState} {Q : Array UInt64} {m0 : MachineData}
  {k : Nat}

/-- **A block of registers and the frame**, from RSP at offset `8`: it keeps `QF` and changes the
frame below the return address only, nothing where it writes nothing. -/
theorem stepR (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {b : List Directive}
    {j : Nat} (hb : b.IsInfixAt code j) (hne : b ≠ []) {S' : SState} {x : Exit}
    (hx : exec b regS = some (S', x)) {o' : Nat} (hmid : MidOk 208 o' slots S' = true)
    {ret : BitVec 64} (hret : ∀ l, x = .call l → ret = (Host.addrOf (k + j + b.length)).toBitVec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hf : QF m0 8 st.data)
    {R : MachineState → Prop}
    (cont : ∀ st', QF m0 o' st'.data →
      NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange (fQ m0) 208) →
      (S'.mem = [] → st'.data.dmem = st.data.dmem) →
      Match (envQ m0 st.data [] ret) S' st'.data →
      PcOk (envQ m0 st.data [] ret) x (Host.addrOf (k + j + b.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hwf := wfR hpre hf ret
  refine exec_at (infix_of hb hne hp) hx hwf (fun l hl ↦ hret l hl)
    (by rw [hpc]) (match_regS hf ret) fun st' hm' hpc' ↦ ?_
  have hs : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange (fQ m0) 208) :=
    sameOutside_low hwf hm' (r := 0) rfl (hi := 208) (by omega) fun w hw ↦ by
      have hin := writesIn_of_mid hmid
      have hbr := belowRet_of_mid hmid
      unfold writesIn at hin
      rw [List.all_eq_true] at hin
      have h1 := hin w hw
      rcases hr : w.r with _ | r
      · exact ⟨rfl, belowRet_spec hbr w hw hr⟩
      · rw [hr] at h1
        rcases hsz : S'.regions[r + 1]? with _ | sz
        · rw [hsz] at h1; cases h1
        · obtain ⟨b', hb'⟩ := hm'.regions _ _ hsz
          simp at hb'
  have hq : QF m0 o' st'.data :=
    ⟨Frame.of_block hf.frame hwf hm' hmid slots_le,
      NativeRustcVm.SameOutside.mono (hf.same.trans hs) fun q hq ↦
        hq.elim id fun h ↦ (chg_iff (lay hpre)).mpr (Or.inr (Or.inr (Or.inr (by
          have L := lay hpre
          rw [inR (by rw [fQ_nat L]; have := L.sp; have := L.sp8; omega), fQ_nat L] at h
          have := L.sp
          omega))))⟩
  exact cont st' hq hs (fun h ↦ hm'.dmem_eq hwf h) hm' hpc'

/-- **A block with one more region**, from RSP at offset `8`: it keeps `QF` where its writes
outside the frame are in that region, the function's to change. -/
theorem stepM (hp : Placed code k) (hpre : QueryOpeningsPre a s Q m0) {b : List Directive}
    {j : Nat} (hb : b.IsInfixAt code j) (hne : b ≠ []) {S S' : SState} {x : Exit}
    (hx : exec b S = some (S', x)) {o' : Nat} (hmid : MidOk 208 o' slots S' = true)
    {y : BitVec 64} {n : Nat} {ret : BitVec 64}
    (hret : ∀ l, x = .call l → ret = (Host.addrOf (k + j + b.length)).toBitVec)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + j)) (hf : QF m0 8 st.data)
    (hwf : (envQ m0 st.data [(y, n)] ret).WF) (hm : Match (envQ m0 st.data [(y, n)] ret) S st.data)
    (hS : (∀ w ∈ S'.mem, w.r = 0) ∨ ∀ q, NativeRustcVm.InRange y n q → Chg m0 q)
    {R : MachineState → Prop}
    (cont : ∀ st', QF m0 o' st'.data →
      NativeRustcVm.SameOutside st.data.dmem st'.data.dmem
        (fun q ↦ NativeRustcVm.InRange (fQ m0) 208 q ∨ NativeRustcVm.InRange y n q) →
      ((∀ w ∈ S'.mem, w.r = 0) →
        NativeRustcVm.SameOutside st.data.dmem st'.data.dmem (NativeRustcVm.InRange (fQ m0) 208)) →
      Match (envQ m0 st.data [(y, n)] ret) S' st'.data →
      PcOk (envQ m0 st.data [(y, n)] ret) x (Host.addrOf (k + j + b.length)) st' →
      Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have L := lay hpre
  refine exec_at (infix_of hb hne hp) hx hwf (fun l hl ↦ hret l hl)
    (by rw [hpc]) hm fun st' hm' hpc' ↦ ?_
  have hin := writesIn_of_mid hmid
  have hbr := belowRet_of_mid hmid
  have hfnw : NativeRustcVm.NoWrap (stackBelow m0 208) (208 + 8) := (ctx hpre).noWrap_frame
  have hynw : NativeRustcVm.NoWrap y n := hwf.noWrap 1 y n rfl
  have hw : ∀ q, Written (envQ m0 st.data [(y, n)] ret) S' q →
      (NativeRustcVm.InRange (fQ m0) 208 q ∨ NativeRustcVm.InRange y n q) ∧
      (NativeRustcVm.InRange (fQ m0) 208 q ∨ Chg m0 q) := by
    intro q hq
    have h2 := written_frame2 hm' hin hbr hynw hfnw hq
    refine ⟨h2, ?_⟩
    rcases hS with hS | hS
    · obtain ⟨w, hw, b', sz, hb', h1, h3⟩ := hq
      rw [hS w hw] at hb'
      cases hb'
      have := belowRet_spec hbr w hw (hS w hw)
      have h208 : (stackBelow m0 208).toNat = (rspOf m0).toNat - 208 := fQ_nat L
      have := L.sp; have := L.sp8
      left
      rw [inR (by rw [fQ_nat L]; omega), fQ_nat L]
      omega
    · exact h2.imp id (hS q)
  have hs : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem
      (fun q ↦ NativeRustcVm.InRange (fQ m0) 208 q ∨ NativeRustcVm.InRange y n q) :=
    fun q hq ↦ hm'.get?_mem0 hwf fun h ↦ hq (hw q h).1
  have hs' : NativeRustcVm.SameOutside st.data.dmem st'.data.dmem
      (fun q ↦ NativeRustcVm.InRange (fQ m0) 208 q ∨ Chg m0 q) :=
    fun q hq ↦ hm'.get?_mem0 hwf fun h ↦ hq (hw q h).2
  have hq : QF m0 o' st'.data :=
    ⟨Frame.of_block hf.frame hwf hm' hmid slots_le,
      NativeRustcVm.SameOutside.mono (hf.same.trans hs') fun q hq ↦ by
        rcases hq with hq | hq | hq
        · exact hq
        · rw [chg_iff L]
          rw [inR (by rw [fQ_nat L]; have := L.sp; have := L.sp8; omega), fQ_nat L] at hq
          have := L.sp
          omega
        · exact hq⟩
  refine cont st' hq hs (fun h0 q hq ↦ hm'.get?_mem0 hwf fun hW ↦ hq ?_) hm' hpc'
  obtain ⟨w, hw, b', sz, hb', h1, h3⟩ := hW
  rw [h0 w hw] at hb'
  cases hb'
  have := belowRet_spec hbr w hw (h0 w hw)
  have := L.sp; have := L.sp8
  rw [inR (by rw [fQ_nat L]; omega), fQ_nat L]
  have h208 : (stackBelow m0 208).toNat = (rspOf m0).toNat - 208 := fQ_nat L
  omega

end

end

end NativeRustcVmX64.Sumcheck.QueryOpenings

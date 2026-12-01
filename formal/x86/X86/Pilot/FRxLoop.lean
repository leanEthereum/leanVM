module

public import X86.Pilot.FRxCall

/-!
# `fold_reduce` with an exact frame: `free`

After `free` (`At47x`): each registry entry kept or gone at an address that was not data memory (the buffer's), every
byte outside the stack and the registry as at the entry. `freeStepx` is a copy of `freeStep`; the buffer's bytes are
not data memory after `free`, as they were not at the entry.
-/

namespace X86.Pilot.FRx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit
open X86.Pilot.DispatchKit X86.Pilot.FoldReduceWalks X86.Pilot.FoldReduce
open X86.Pilot.TransposeProg (mapped_in fresh_none inN ofNatT)
open X86.Code.F.Stable_parallel_fold_reduce_e8bfc546

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- After `free` (47), with the exact registry and frame. -/
structure At47x (D k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 47)
  rsp : rspOf st.data = B0 m + BitVec.ofNat 64 8
  acc : Enc (resE m) (reg st.data .r15) (reg st.data .r12)
  cf : CallFrame m (B0 m) (wsA m) st.data
  lv : ∀ q, live st.data.dmem q = live m.dmem q ∨ (live st.data.dmem q = none ∧ m.dmem.get? q = none)
  f : SameOutside m.dmem st.data.dmem (fun q ↦ InRange (K D m) (Z D) q ∨ InRange base size q)
  cs : reg st.data .rbp = reg m .rbp ∧ reg st.data .r13 = reg m .r13

/-- **`free(buffer)`**, from a turn's last leaf (a copy of `freeStep`): the frame exact after it. -/
theorem freeStepx {D k j : Nat} (hfree : Spec (Labels.label "free") Alloc.FreePre Alloc.FreePost) {m : MachineData}
    (h : Pre D m) {p : BitVec 64} {st : MachineState} (hH : Head D k m p j st)
    (hx : SameOutside m.dmem st.data.dmem (Fx D m p)) {E : Env} {st1 : MachineState}
    (hww : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 8)) (hk1 : Kept st.data.dmem st1.data.dmem)
    (hpc1 : Stop.Ok E k st1 (.call "free" 47)) (hsp : rspOf st1.data = B0 m) (hdi : reg st1.data .rdi = p)
    (hacc : Enc (resE m) (reg st1.data .r15) (reg st1.data .r12)) (hcf1 : CallFrame m (B0 m) (wsA m) st1.data)
    (hcs : reg st1.data .rbp = reg m .rbp ∧ reg st1.data .r13 = reg m .r13) :
    Eventually stepX (At47x D k m) st1 := by
  have hN := nums h
  have zR := hN.zR
  have r8 := hN.r8
  have kN := hN.kN
  have bN := hN.bN
  have nb128 := hN.nb128
  unfold Z at zR kN
  obtain ⟨b0m, b0n, b0g, -⟩ := reg0 h
  have b0nw := b0n
  unfold NoWrap at b0nw
  have hw := h.wNw
  have hg := h.wG
  have bg := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hw bg
  unfold Apart at hg
  unfold Z at hw hg
  have hown := hH.own
  have pnw := hown.1
  have hb8 : ∀ q, InRange (B0 m) 8 q → InRange (K D m) (Z D) q := fun q hq ↦ by
    have := inN (b0n.mono (by decide)) hq
    refine (inRange_iff (x := K D m) (n := Z D) (by rw [kN]; unfold Z; lia)).mpr ?_
    rw [kN]
    unfold Z
    lia
  have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_eq hww fun i hi hx ↦
    not_inRange_of_apart (b0g.mono (m := 8) (by decide) (Nat.le_refl _)).symm base_nw (b0n.mono (by decide)) hi hx
  have eWin : (Alloc.win st1.data).toNat = (B0 m).toNat - stack := by
    unfold Alloc.win
    rw [toNat_below (by rw [hsp, bN]; lia), hsp]
  have wM : Mapped m.dmem (Alloc.win st1.data) (stack + 8) :=
    mapped_sub h.wMap h.wNw (by rw [eWin, kN, bN]; lia) (by rw [eWin, kN, bN]; unfold Z; lia)
  have wNw : NoWrap (Alloc.win st1.data) (stack + 8) := by unfold NoWrap; rw [eWin, bN]; lia
  have hn0 : 0 < 16 * nb m := by have := hN.nb1; omega
  have wAp : Apart p (16 * nb m) (Alloc.win st1.data) (stack + 8) :=
    apart_of_notIn hn0 (by omega) fun q hq hk ↦ RustAlloc.not_fresh hown (mapped_in wM hk) hq
  have hP : Alloc.FreePre st1.data := by
    refine ⟨⟨by rw [hsp, bN]; lia, wM.of_kept (hcf1.kept), wNw, ?_, hcf1.df.trans h.df⟩, .inr ⟨16 * nb m, ?_⟩⟩
    · unfold Apart
      rw [eWin, bN]
      lia
    · rw [hdi]
      exact ⟨(hl1 p).trans hH.lvp, hown.2.2.1.of_kept hk1, pnw, hown.2.2.2, wAp⟩
  have hlv : live st1.data.dmem (reg st1.data .rdi) = some (16 * nb m) := by rw [hdi, hl1]; exact hH.lvp
  have hnz : reg st1.data .rdi ≠ 0 := by rw [hdi]; exact hH.p0
  refine CallFrame.free hcf1 hpc1 hfree hP (X := fun q ↦ InRange (reg st1.data .rdi) (16 * nb m) q ∨
    InRange base size q ∨ InRange (Alloc.win st1.data) stack q) (Rf := InRange (reg st1.data .rdi) (16 * nb m))
    (fun d' hq ↦ ?_) (fun w hw j hj hx ↦ ?_) fun st2 hpc2 hsp2 hq hcfo hcs2 ↦ .done _ ?_
  · have h' := hq.2 (16 * nb m) hlv hnz
    exact ⟨h'.2.2.2.1, h'.2.2.2.2⟩
  · have ho := wsA_le w hw
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    have hb : (B0 m + BitVec.ofNat 64 (w.1 + j)).toNat = (B0 m).toNat + (w.1 + j) := toNat_add_ofNat _ _ (by omega)
    rcases hx with hx | hx | hx
    · rw [hdi] at hx
      exact RustAlloc.not_fresh hown (b0m _ (by omega)) hx
    · exact not_inRange_of_apart b0g b0n base_nw (by omega) hx
    · have := inN (by rw [eWin, bN]; lia) hx
      rw [hb, eWin] at this
      omega
  obtain ⟨hn2, hl2, hlq, hfr2, -⟩ := hq.2 (16 * nb m) hlv hnz
  have hinP : ∀ q, InRange (reg st1.data .rdi) (16 * nb m) q → m.dmem.get? q = none := fun q hq' ↦ by
    rw [hdi] at hq'
    exact fresh_none hown hq'
  have hkm2 : Kept m.dmem st2.data.dmem := fun q hq0 ↦
    hcfo.kept q (fun hr ↦ by rw [hinP q hr] at hq0; exact absurd hq0 (by decide)) hq0
  refine ⟨hpc2, by rw [hsp2, hsp], ?_, CallFrame.rebase hcfo rfl hkm2, fun q ↦ ?_, ?_,
    (hcs2 .rbp rfl).trans hcs.1, (hcs2 .r13 rfl).trans hcs.2⟩
  · rw [show reg st2.data .r15 = reg st1.data .r15 from hcs2 .r15 rfl,
      show reg st2.data .r12 = reg st1.data .r12 from hcs2 .r12 rfl]
    exact hacc
  · by_cases hq' : q = reg st1.data .rdi
    · rw [hq']
      refine .inr ⟨hl2, hinP _ ?_⟩
      show (reg st1.data .rdi - reg st1.data .rdi).toNat < 16 * nb m
      rw [BitVec.sub_self]
      exact hn0
    · rw [hlq q hq', hl1]
      refine .inl (hH.lv q ?_)
      rw [← hdi]
      exact hq'
  · intro q hq'
    by_cases hb : InRange (reg st1.data .rdi) (16 * nb m) q
    · have e := hn2 (q - reg st1.data .rdi).toNat hb
      rw [← ofNatT, BitVec.add_comm, BitVec.sub_add_cancel] at e
      rw [e, hinP q hb]
    · refine ((hx.trans hww).trans hfr2) q fun hc ↦ ?_
      rw [hdi] at hb
      rcases hc with ((hc | hc | hc) | hc) | hc | hc | hc
      · exact hq' (.inl hc)
      · exact hq' (.inr hc)
      · exact hb hc
      · exact hq' (.inl (hb8 q hc))
      · rw [hdi] at hc
        exact hb hc
      · exact hq' (.inr hc)
      · refine hq' (.inl ?_)
        have := inN (wNw.mono (by omega)) hc
        rw [eWin, bN] at this
        refine (inRange_iff (x := K D m) (n := Z D) (by rw [kN]; unfold Z; lia)).mpr ?_
        rw [kN]
        unfold Z
        lia

end

end

end X86.Pilot.FRx

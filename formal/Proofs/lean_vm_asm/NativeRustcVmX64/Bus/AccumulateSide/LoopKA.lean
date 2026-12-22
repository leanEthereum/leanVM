module

public import NativeRustcVmX64.Bus.AccumulateSide.Entry
import all NativeRustcVmX64.Bus.AccumulateSide.Exec

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

@[expose] public section

abbrev choiceV (V : Nat → UInt64) (x : EW) (i : Nat) : UInt64 :=
  if i = 26 then x.c0 else if i = 27 then x.c1 else if i = 28 then x.c2 else V i

abbrev fpsBeta (m0 : MachineData) (i : Nat) : EW := betaA m0 + (fpsA m0).getD i 0

abbrev EqSpec [Host] := Spec (Labels.label eqLabel) EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost
abbrev MulSpec [Host] := Spec (Labels.label mulLabel) EWMulPre EWMulPost

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

theorem known_init (hp : Placed code k) (h : Pre L rows bl Fm SL m0) {m : MachineData}
    (hst : St m0 noWrites (frontV SL m0 0 0) entrySpill 8 m) :
    Eventually (step1 Host.exe) (fun d ↦ d.pc = Host.addrOf (k + b2Offset) ∧
      St m0 noWrites (frontV SL m0 0 0) knownHead 8 d.data) ⟨m, Host.addrOf (k + b1Offset)⟩ := by
  let rs := [(rspOf m0 + 8#64, 80), (stackArg m0 6, 24)]
  let env := envRo m0 m rs 0
  let V := frontV SL m0 0 0
  let D := frontCore ++ [(Rg .r15, 7), (Rg .r11, 8), (Rg .rdi, 9)]
  have hwf : env.WFRo := wfRo h hst.fr.kept (by
    intro p hp'; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact h.argsIn.1
    · exact h.beta.1)
  have hb : env.load 1 48 8 = stackArg m0 6 := hst.arg h noWrites_outs (i := 6) (by native_decide)
  have hpF : env.load 1 16 8 = stackArg m0 2 := hst.arg h noWrites_outs (i := 2) (by native_decide)
  have hbetaAt : NativeRustcVm.EWAt m.dmem (stackArg m0 6) (betaA m0) :=
    hst.ew_at_input h noWrites_outs h.beta (NativeRustcVm.ewAt_of_mapped h.beta.1.1.1)
  have hbeta := loadEW (e := env) (r := 2) (j := 0) (x := betaA m0) (by
    change NativeRustcVm.EWAt m.dmem (off (stackArg m0 6) 0) _
    rw [off_zero]; exact hbetaAt)
  have hm : Match env betaS m := hst.mt ⟨rfl, rfl, rfl, trivial⟩ trivial trivial
    (allOf_append argAliases_ok ⟨by
      change env.load 1 48 8 = stackArg m0 6 + 0#64
      rw [hb, BitVec.add_zero], trivial⟩)
  have hr : exec b1 betaS = some (initKnown.out, .fall) := initKnown.run
  refine St.run h (rest := rs) (sz := [296, 80, 24]) (vs := fun _ ↦ 0) (ret := 0)
    (D0 := entrySpill) (D' := D) (o' := 8) rfl
    (infix_of b1_in_code (by simp [b1]) hp) hr nofun hst.fr hst.same
    (hst.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hm
    (by native_decide) (by native_decide) (by native_decide)
    (by native_decide) fun st _ hpc hh hfresh ↦ ?_
  have hmin : (Lw 8).eval env = BitVec.ofNat 64 (cA SL m0) :=
    hst.hd.load (r := 0) (o := 16) (i := 20) (by native_decide)
  have new : Holds [(fb m0, F + 8)] V (betaSpill ++ [(Lw 8, 19)] ++ knownCursor ++ knownSum) st.data := by
    refine holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_cons ?_
      (holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_nil _ _ _)))))))))
    · rw [hfresh (Lw 96) (bits 2 0) rfl (by rfl)]; exact congrArg U hbeta.1
    · rw [hfresh (Lw 88) (bits 2 8) rfl (by rfl)]; exact congrArg U hbeta.2.1
    · rw [hfresh (Lw 80) (bits 2 16) rfl (by rfl)]; exact congrArg U hbeta.2.2
    · rw [hfresh (Lw 8) (shl (Lw 8)) rfl (by rfl)]
      change U (BinOp.apply .shl .W64 ((Lw 8).eval env) 4#64) = _
      have hcap : cA SL m0 ≤ 3 := Nat.le_trans (Nat.min_le_right _ _) h.fw.1
      rw [hmin, shl4, bvNat (by omega : cA SL m0 < 2 ^ 64)]
      rfl
    · exact hfresh (Rg .r13) (.lit 0) rfl (by rfl)
    · rw [hfresh (Rg .r14) (plus (.lit 16) (bits 1 16)) rfl (by rfl)]
      change U (16#64 + env.load 1 16 8) = _
      rw [hpF, BitVec.add_comm]; rfl
    · exact hfresh (Rg .rax) (.lit 0) rfl (by rfl)
    · exact hfresh (Rg .rdx) (.lit 0) rfl (by rfl)
    · exact hfresh (Rg .rcx) (.lit 0) rfl (by rfl)
  refine .done _ ⟨?_, St.sub (D' := knownHead) (St.add hh (V' := V) (fun _ _ ↦ rfl) new) (by native_decide)⟩
  rw [hpc]
  rw [Nat.add_assoc, b1_next]

/-- The selected suffix is read with the ordinary `eq_eval_fn` contract, writing one local EW. -/
theorem call_selector (h : Pre L rows bl Fm SL m0) (hee : EqSpec)
    {V : Nat → UInt64} {D : List (Sym × Nat)} {st : MachineState} {next : Int64} {j : Nat}
    {p : LeanVM.Protocol.Verifier.Placement} (hs : St m0 noWrites V D 0 st.data)
    (hpc : st.pc = Labels.label eqLabel ∧ retOf st.data = next)
    (hj : 8 ≤ j) (hj' : j + 24 ≤ 240) (hD : D.all (fun d ↦ callOk j 24 d.1) = true)
    (hdi : reg st.data .rdi = off (fb m0) j)
    (hsi : (reg st.data .rsi).toNat = (stackArg m0 8).toNat - p.variableCount)
    (hdx : (reg st.data .rdx).toNat = p.index >>> p.variableCount)
    (hcx : reg st.data .rcx = if (stackArg m0 8).toNat < p.variableCount then 8#64
      else off (stackArg m0 7) (24 * p.variableCount))
    (hr8 : (reg st.data .r8).toNat = (stackArg m0 8).toNat - p.variableCount)
    {R : MachineState → Prop}
    (cont : ∀ d, St m0 noWrites V D 8 d → NativeRustcVm.EWAt d.dmem (off (fb m0) j)
      (eqAbove p (ptA m0)) → Eventually (step1 Host.exe) R ⟨d, next⟩) :
    Eventually (step1 Host.exe) R st := by
  have hF : F = 288 := rfl
  have hout : EWResultOk st.data eqEvalFnStack := by
    have hl := hs.slotArg h le_ee hj (by omega : j + 24 ≤ F)
    unfold EWResultOk
    rw [hdi]; exact ⟨⟨hl.1, hl.2.1⟩, hl.2.2⟩
  have hge : 8 ≤ (reg st.data .rdi).toNat := by rw [hdi]; exact slot_ge8 h hj (by omega)
  have ha : Apart (reg st.data .rdi) 24 (stackArg m0 7) (24 * (stackArg m0 8).toNat) := by
    rw [hdi]; exact h.slotSliceApart h.pt.1 (by omega)
  have hP := eqAbove_pre (hs.stackOk h le_ee) h.pn (hs.sliceOk h le_ee h.pt.1)
    (hs.sb8 h (by native_decide)) hout hge ha hsi hcx hr8
  refine St.call h hs le_ee hj' hD hee hpc hP (W := noWrites) (fun _ h ↦ h.elim)
    (fun d hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hR ↦ hR.elim
      (fun hr ↦ .inr (.inl (hdi ▸ hr))) Or.inl), hq.2.2⟩) fun d hs' hq ↦ ?_
  have hv := eqAbove_ret hsi hdx hcx hr8 hq
  rw [hdi, hs.pt h noWrites_outs] at hv
  exact cont d hs' hv

/-- The arguments reconstructed by the two framework loops use the same placement and suffix. -/
theorem selector_words {e : Env} {st : MachineData} {S : SState} (hm : Match e S st)
    {p : LeanVM.Protocol.Verifier.Placement} {z d : Sym} (hz : z.eval e = 0#64) (hd : d.eval e = 8#64)
    {j : Nat} (a : e.base 0 = fb m0) (hn : e.load 1 64 8 = stackArg m0 8)
    (hpt : e.regs .r11 = stackArg m0 7) (vp : e.load 2 0 8 = BitVec.ofNat 64 p.variableCount)
    (vi : e.load 2 8 8 = BitVec.ofNat 64 p.index) (pv : p.variableCount < 2 ^ 64) (pi : p.index < 2 ^ 64)
    (hdi : S.reg .rdi = some (.ptr 0 (j : Int))) (hsi : S.reg .rsi = some (satS z))
    (hdx : S.reg .rdx = some (shrS z)) (hcx : S.reg .rcx = some (sufS d))
    (hr8 : S.reg .r8 = some (satS z)) :
    reg st .rdi = off (fb m0) j ∧
    (reg st .rsi).toNat = (stackArg m0 8).toNat - p.variableCount ∧
    (reg st .rdx).toNat = p.index >>> p.variableCount ∧
    reg st .rcx = (if (stackArg m0 8).toNat < p.variableCount then 8#64
      else off (stackArg m0 7) (24 * p.variableCount)) ∧
    (reg st .r8).toNat = (stackArg m0 8).toNat - p.variableCount := by
  have sn : ((satS z).eval e).toNat = (stackArg m0 8).toNat - p.variableCount := by
    rw [eval_select_count hz]
    change (e.load 1 64 8).toNat - (e.load 2 0 8).toNat = _
    rw [hn, vp, bvNat pv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show reg st .rdi = _ from hm.regs .rdi _ hdi]
    change e.base 0 + BitVec.ofNat 64 j = _
    rw [a]
  · rw [show reg st .rsi = _ from hm.regs .rsi _ hsi]; exact sn
  · rw [show reg st .rdx = _ from hm.regs .rdx _ hdx, eval_select_shift hz]
    change (e.load 2 8 8).toNat >>> (e.load 2 0 8).toNat = _
    rw [vi, vp, bvNat pv, bvNat pi]
  · rw [show reg st .rcx = _ from hm.regs .rcx _ hcx, eval_select_suffix hd, hn, vp, bvNat pv, hpt]
  · rw [show reg st .r8 = _ from hm.regs .r8 _ hr8]; exact sn

end
end NativeRustcVmX64.Bus.AccumulateSide

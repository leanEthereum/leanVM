module

public import NativeRustcVmX64.Bus.AccumulateSide.Arith
import all NativeRustcVmX64.Bus.AccumulateSide.Exec

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

abbrev savedEntry := [(Lw 56, 0), (Lw 144, 1), (Lw 16, 2), (Lw 72, 3), (Lw 136, 4), (Lw 128, 5),
  (Rg .r11, 8), (Rg .rdi, 9)] ++ knownSum
abbrev freshEntry := [(Lw 64, 6), (Rg .r15, 7), (Lw 8, 20)]

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

/-- The prologue records the side's arguments and either skips or initializes the known loop. -/
theorem entry (hp : Placed code k) (h : Pre L rows bl Fm SL m0) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + b1Offset) ∧ 0 < cA SL m0 ∨
        st.pc = Host.addrOf (k + b5Offset) ∧ cA SL m0 = 0) ∧
      St m0 noWrites (frontV SL m0 0 0) entrySpill 8 st.data)
      ⟨m0, Labels.label entryLabel⟩ := by
  let rs := [(rspOf m0 + 8#64, 80), (stackArg m0 1, lit% busLayoutBytes)]
  let env := envRo m0 m0 rs 0
  let V := frontV SL m0 0 0
  have hwf : env.WFRo := wfRo h (fun _ hx ↦ hx) (by
    intro p hp'; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact h.argsIn.1
    · exact h.slIn.1)
  have hsl : env.load 1 8 8 = stackArg m0 1 :=
    load_ofMachine (vs := fun _ ↦ 0) (ret := 0) (r := 1) (o := 8) (n := 80) rfl (argWord0 h (i := 1) (by decide))
  have hfw : env.load 2 8 8 = BitVec.ofNat 64 SL.framework.size :=
    load_ofMachine (vs := fun _ ↦ 0) (ret := 0) (r := 2) (o := 8) (n := lit% busLayoutBytes) rfl h.fw.2
  have hfp : env.load 1 24 8 = stackArg m0 3 :=
    load_ofMachine (vs := fun _ ↦ 0) (ret := 0) (r := 1) (o := 24) (n := 80) rfl (argWord0 h (i := 3) (by decide))
  have hpt : env.load 1 56 8 = stackArg m0 7 :=
    load_ofMachine (vs := fun _ ↦ 0) (ret := 0) (r := 1) (o := 56) (n := 80) rfl (argWord0 h (i := 7) (by decide))
  have hb : (fwRaw.eval env).toNat = SL.framework.size := by
    change (env.load 2 8 8).toNat = _
    rw [hfw, bvNat (by have := h.fw.1; omega)]
  have hnot : fwOk.eval env = false := by
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, hb]
    have hf := h.fw.1
    rw [show (Sym.lit 5).eval env = 5#64 from rfl, show (5#64).toNat = 5 from rfl,
      decide_eq_true (by omega : SL.framework.size < 5)]
    rfl
  have hc : fwS.eval env = BitVec.ofNat 64 SL.framework.size := by
    simp only [Sym.eval, hnot, Bool.false_eq_true, ↓reduceIte]
    exact hfw
  have hbase : baseS.eval env = off (stackArg m0 1) 16 := by
    simp only [Sym.eval, hnot, Bool.false_eq_true, ↓reduceIte, BinOp.apply, low_W64, ext_W64, hsl]
  have hmin : (minS.eval env).toNat = cA SL m0 := by
    have ht : (fwS.eval env).toNat = SL.framework.size := by rw [hc, bvNat (by have := h.fw.1; omega)]
    change (if !decide ((env.load 1 24 8).toNat < (fwS.eval env).toNat) then
      fwS.eval env else env.load 1 24 8).toNat = _
    rw [ht, hfp]
    unfold cA nA
    by_cases hlt : (stackArg m0 3).toNat < SL.framework.size
    · simp [hlt, Nat.min_eq_left (Nat.le_of_lt hlt)]
    · simp [hlt, ht, Nat.min_eq_right (Nat.le_of_not_gt hlt)]
  have hmatch : Match env entryS m0 :=
    match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩
      ⟨match_rsp (d := m0) (vars := fun _ ↦ 0) (ret := 0) (F := F), trivial⟩ trivial trivial
      (allOf_append argAliases_ok ⟨by change env.load 1 8 8 = _; rw [hsl]; simp; rfl, trivial⟩)
  rw [hp.label NativeRustcVmX64.Vm.AccumulateSide.entry_at]
  have hr : exec b0 entryS = some (prologue.out, .cond (zeroQ minS) label_3) := prologue.run
  refine exec_then_ro (infix_of b0_in_code (by simp [b0]) hp) hr hwf nofun hmatch
    fun st hm hpc ↦ ?_
  have hpro : ProOk F 8 slots prologue.out = true := by decide +kernel
  have hw : prologue.out.mem.all (fun w ↦ w.r == 0) = true := by decide +kernel
  have hf : Frame m0 F slots 8 st.data := prologue_frame h hwf hm hpro hw
  have hH : Holds ((fb m0, F + 8) :: rs) V
      (frontArgs ++ [(bits 1 56, 8), (.lit 8, 9), (.lit 0, 13), (.lit 0, 14), (.lit 0, 15)]) m0 := by
    refine holds_cons rfl (holds_cons rfl (holds_cons rfl (holds_cons rfl
      (holds_cons rfl (holds_cons rfl (holds_cons ?_ (holds_cons rfl
      (holds_cons rfl (holds_cons rfl (holds_cons rfl (holds_nil _ _ _)))))))))))
    change U (env.load 1 56 8) = U (stackArg m0 7)
    rw [hpt]
  have hkeep := Holds.after (sz := [296, 80, lit% busLayoutBytes]) (D' := savedEntry) rfl hH (by decide) hm
    (by decide +kernel)
  have hget (s x : Sym) (hs : loc0 s = true)
      (hc' : content [296, 80, lit% busLayoutBytes] prologue.out s = some x) :
      tval [(fb m0, F + 8)] st.data s = U (x.eval env) := by
    have hv := content_eval (rs := (fb m0, F + 8) :: rs) (vs := fun _ ↦ 0) (ret := 0) rfl hm hc'
    match s, hs with
    | .reg _, _ | .lit _, _ | .load 0 _ 8, _ => exact hv
  have hnew : Holds [(fb m0, F + 8)] V freshEntry st.data := by
    refine holds_cons ?_ (holds_cons ?_ (holds_cons ?_ (holds_nil _ _ _)))
    · rw [hget (Lw 64) fwS rfl (by rfl), hc]; rfl
    · rw [hget (Rg .r15) baseS rfl (by rfl), hbase]; rfl
    · rw [hget (Lw 8) minS rfl (by rfl), bv_eq hmin]; rfl
  have hall := (Holds.reg0 (rs' := [(fb m0, F + 8)]) hkeep (by decide) rfl).append hnew
  refine .done _ ⟨?_, ⟨hf, fun q hq ↦ hm.get?_mem0_ro hwf
    (fun hW ↦ hq (.inr (written_stack h hw (belowRet_of_pro hpro) hW))),
    hall.mono (by decide)⟩⟩
  simp only [PcOk] at hpc
  rw [eval_zero, hmin] at hpc
  by_cases hn : cA SL m0 = 0
  · exact .inr ⟨by rw [hpc, hn]; exact hp.label label_3_at, hn⟩
  · refine .inl ⟨?_, Nat.pos_of_ne_zero hn⟩
    rw [hpc, decide_eq_false hn]
    change Host.addrOf (k + b0Offset + b0.length) = _
    rw [Nat.add_assoc, b0_next]

end
end NativeRustcVmX64.Bus.AccumulateSide

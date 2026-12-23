module

public import NativeRustcVmX64.Bus.AccumulateSide.TurnF

/-! Commit the padding contribution and advance to the next table or the final evaluation. -/
namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.AccumulateSide
open NativeVm.Model NativeRustcVm.Bus NativeRustcVm.Layout

public section

abbrev DTableCarry : List (Sym × Nat) := DTableCore ++ DTableOnes ++ [(Rg .r14,20)]
abbrev DTableCarryNext : List (Sym × Nat) := DTableCore ++
  [(Rg .r13,13),(Rg .rbp,14),(Rg .rbx,15),(Rg .r14,20)]
abbrev tableNext : Sym := .bin .add .W64 (.lit 16) (Lw 64)
abbrev tableMore : SBool := .not (.cmp .eq .W64 (Lw 56) tableNext)

variable [Host] {L : LayoutW} {rows : Array Nat} {bl : List NativeRustcVm.Data.Block}
  {Fm : Array (Array FormW)} {SL : BusLayoutW} {m0 : MachineData} {k : Nat}

private theorem carry_next (h : Pre L rows bl Fm SL m0) (j : Nat) {m : MachineData}
    (hs : Holds [(fb m0,F+8)] (TV h j) DTableCarry m) :
    Holds [(fb m0,F+8)] (TV h (j+1)) DTableCarryNext m := by
  intro p hp
  simp only [DTableCarryNext, DTableCore, List.mem_cons, List.nil_append, List.cons_append,
    List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hs _ (by native_decide) | exact hs (_,21) (by native_decide) |
    exact hs (_,22) (by native_decide) | exact hs (_,23) (by native_decide)

/-- **`b23` and `b24`**: update all three padding limbs, then branch on the exact byte count. -/
theorem turnG (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hs : St m0 (outs m0) (TV h j) DAddedProduct 8 m)
    (hx : NativeRustcVm.EWAt m.dmem (localAt m0 24)
      (tsel SL (ptA m0) j * pwA L rows bl m0 j * (evA L rows bl m0 j + 1)))
    (hG : FormsAt m.dmem (reg m0 .rsi) (stA L rows bl Fm SL m0 (j+1)).1) :
    Eventually (step1 Host.exe) (fun st ↦ TableAt h (j+1) st.data ∧
      ((st.pc = Host.addrOf (k+b13Offset) ∧ j+1 < bl.length) ∨
        (st.pc = Host.addrOf (k+b26Offset) ∧ j+1 = bl.length)))
      ⟨m, Host.addrOf (k+b23Offset)⟩ := by
  let rest := [(rspOf m0+8#64,80)]
  let e := envRo m0 m rest 0
  have hwf : e.WFRo := wfRo h hs.fr.kept fun p hp ↦ by
    have he := List.mem_singleton.mp hp; cases he; exact h.argsIn.1
  have hm : Match e aS m := hs.mt ⟨rfl,rfl,trivial⟩ trivial trivial argAliases_ok
  refine St.run h (rest := rest) (sz := [296,80]) (ret := 0) (vs := fun _ ↦ 0) (o' := 8) rfl
    (infix_of (F := code) (k := k) b23_in_code (by simp [b23]) hp) run_b23 nofun hs.fr hs.same
    (hs.hd.reg0 (by native_decide) rfl) (by native_decide) hwf hm (by native_decide) (by native_decide)
    (D' := DTableCarry) (by native_decide) (by native_decide) fun st hm' hpc hs' _ ↦ ?_
  let z := tsel SL (ptA m0) j * pwA L rows bl m0 j * (evA L rows bl m0 j + 1)
  have w0 : e.load 0 32 8 = z.c0.toBitVec := load_ofMachine (r := 0) (vs := fun _ ↦ 0) (ret := 0) rfl hx.limb0
  have w1 : e.load 0 40 8 = z.c1.toBitVec := load_ofMachine (r := 0) (vs := fun _ ↦ 0) (ret := 0) rfl
    (by simpa only [off_off] using hx.limb1)
  have w2 : e.load 0 48 8 = z.c2.toBitVec := load_ofMachine (r := 0) (vs := fun _ ↦ 0) (ret := 0) rfl
    (by simpa only [off_off] using hx.limb2)
  have eax : st.data.regs.get64 .rax = (TV h (j+1) 10).toBitVec := by
    rw [hm'.regs .rax _ rfl]
    change BinOp.apply .xor .W64 (e.load 0 104 8) (e.load 0 32 8) = _
    rw [table_xor64,table_load hs.hd (o := 96) (i := 10) (by native_decide),w0]
    change (stA L rows bl Fm SL m0 j).2.c0.toBitVec ^^^ z.c0.toBitVec = (stA L rows bl Fm SL m0 (j+1)).2.c0.toBitVec
    rw [stA_succ_snd, ew_add_words]; rfl
  have e9 : st.data.regs.get64 .r9 = (TV h (j+1) 11).toBitVec := by
    rw [hm'.regs .r9 _ rfl]
    change BinOp.apply .xor .W64 (e.load 0 96 8) (e.load 0 40 8) = _
    rw [table_xor64,table_load hs.hd (o := 88) (i := 11) (by native_decide), w1]
    change (stA L rows bl Fm SL m0 j).2.c1.toBitVec ^^^ z.c1.toBitVec = (stA L rows bl Fm SL m0 (j+1)).2.c1.toBitVec
    rw [stA_succ_snd, ew_add_words]; rfl
  have esi : st.data.regs.get64 .rsi = (TV h (j+1) 12).toBitVec := by
    rw [hm'.regs .rsi _ rfl]
    change BinOp.apply .xor .W64 (e.load 0 88 8) (e.load 0 48 8) = _
    rw [table_xor64,table_load hs.hd (o := 80) (i := 12) (by native_decide), w2]
    change (stA L rows bl Fm SL m0 j).2.c2.toBitVec ^^^ z.c2.toBitVec = (stA L rows bl Fm SL m0 (j+1)).2.c2.toBitVec
    rw [stA_succ_snd, ew_add_words]; rfl
  have enext : tableNext.eval e = BitVec.ofNat 64 (16*(j+1)) := by
    change BinOp.apply .add .W64 16#64 (e.load 0 72 8) = _
    rw [table_add64,table_load hs.hd (o := 64) (i := 9) (by native_decide)]
    change 16#64 + BitVec.ofNat 64 (16*j) = _
    rw [← BitVec.ofNat_add]; congr 1; omega
  have e15 : st.data.regs.get64 .r15 = (TV h (j+1) 9).toBitVec := (hm'.regs .r15 _ rfl).trans enext
  have edi : st.data.regs.get64 .rdi = (TV h (j+1) 16).toBitVec := hm'.regs .rdi _ rfl
  have e8 : st.data.regs.get64 .r8 = (TV h (j+1) 17).toBitVec := hm'.regs .r8 _ rfl
  have e10 : st.data.regs.get64 .r10 = (TV h (j+1) 18).toBitVec := hm'.regs .r10 _ rfl
  have e11 : st.data.regs.get64 .r11 = (TV h (j+1) 19).toBitVec :=
    (hm'.regs .r11 _ rfl).trans (St.arg h hs (fun _ q ↦ q) (i := 7) (by native_decide))
  have hcarry := table_holds_reg e8 (table_holds_reg e10 (table_holds_reg e11 (carry_next h j hs'.hd)))
  have hacc := table_holds_reg eax (table_holds_reg e9 (table_holds_reg esi hcarry))
  have hsc : St m0 (outs m0) (TV h (j+1)) DTableHead 8 st.data :=
    St.sub ⟨hs'.fr,hs'.same,table_holds_reg e15 (table_holds_reg edi hacc)⟩ (by native_decide)
  have hG' := FormsAt.of_same hG fun _ _ ↦ table_no_store hm' hwf rfl _
  have hcount : e.load 0 64 8 = BitVec.ofNat 64 (16*bl.length) :=
    table_load hs.hd (o := 56) (i := 0) (by native_decide)
  have hbl : bl.length ≤ 56 := by rw [← h.sl_size]; exact h.tb.1
  have hbr : tableMore.eval e = decide (j+1 ≠ bl.length) := by
    change (!CmpOp.apply .eq .W64 (e.load 0 64 8) (tableNext.eval e)) = _
    rw [hcount,enext]
    change (!(BitVec.ofNat 64 (16*bl.length) == BitVec.ofNat 64 (16*(j+1)))) = _
    by_cases he : j+1 = bl.length
    · simp [he]
    · have hne : BitVec.ofNat 64 (16*bl.length) ≠ BitVec.ofNat 64 (16*(j+1)) := by
        intro heq
        have hx := congrArg BitVec.toNat heq
        rw [table_u64 (by omega),table_u64 (by omega)] at hx
        omega
      simp [he,hne]
  change st.pc = (if tableMore.eval e then Labels.label label_12 else Host.addrOf (k+b24Offset)) at hpc
  rw [hbr] at hpc
  by_cases he : j+1 = bl.length
  · simp only [he,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte] at hpc
    obtain ⟨d, pc⟩ := st
    change pc = Host.addrOf (k+b24Offset) at hpc
    subst pc
    let e' := envRo m0 d [] 0
    have hwf' : e'.WFRo := wfRo h hsc.fr.kept (by simp)
    refine St.run h (rest := []) (sz := [296]) (ret := 0) (vs := fun _ ↦ 0) (o' := 8) rfl
      (infix_of (F := code) (k := k) (j := b24Offset) b24_in_code (by simp [b24]) hp) run_b24
      nofun hsc.fr hsc.same hsc.hd (by native_decide) hwf' hsc.mt_frame (by native_decide) (by native_decide)
      (D' := DTableHead) (by native_decide) (by native_decide) fun st' hh pc' hs'' _ ↦ ?_
    have hp' : st'.pc = Host.addrOf (k+b26Offset) := pc'.trans (hp.label label_9_at)
    exact .done _ ⟨⟨hs'', FormsAt.of_same hG' fun _ _ ↦ table_no_store hh hwf' rfl _⟩, .inr ⟨hp',he⟩⟩
  · have hp' : st.pc = Host.addrOf (k+b13Offset) := by
      have hlabel : label_12Offset = b13Offset := by native_decide
      simpa only [he,ne_eq,not_false_eq_true,decide_true,Bool.true_eq,↓reduceIte,hp.label label_12_at,hlabel] using hpc
    exact .done _ ⟨⟨hsc,hG'⟩,.inl ⟨hp',by omega⟩⟩

end
end NativeRustcVmX64.Bus.AccumulateSide

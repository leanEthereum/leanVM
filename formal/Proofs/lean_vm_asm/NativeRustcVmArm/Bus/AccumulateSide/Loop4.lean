module

public import NativeRustcVmArm.Bus.AccumulateSide.Loop3

/-! Read the owner's padding span and update its form with the cubic selector. -/

namespace NativeRustcVmArm.Bus.AccumulateSide

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.AccumulateSide
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Bus NativeRustcVm.Layout
open NativeRustcVm.Transcript (off)

public section

variable [Host] {m0 : MachineData} {L : LayoutW} {rows : Array Nat}
  {bl : List NativeRustcVm.Data.Block} {Fm : Array (Array FormW)} {SL : BusLayoutW} {k : Nat}

omit [Host] in
theorem tableEvalIte [Labels] {env : Env} {test : SBool} {a b : Sym} (he : test.eval env = true) :
    (Sym.ite test a b).eval env = a.eval env := by
  change (if test.eval env then a.eval env else b.eval env) = a.eval env
  rw [he, ite_eq_left (by rfl)]

omit [Host] in
theorem formScratchTerms [Labels] (h : Pre L rows bl Fm SL m0) {f : FormW}
    (hf : f.size ≤ formCap) : InOk m0 (off m0.regs.X2.toBitVec 8) (termBytes * f.size) N := by
  have hw : 8 + termBytes * f.size ≤ formBufBytes := by
    change 8 + 32 * f.size ≤ 7912
    change f.size ≤ 247 at hf
    omega
  exact InOk.sub ((h.outputOk (m0.regs.X2.toBitVec, formBufBytes) (by simp [written])).1)
    hw (by change 8 < formBufBytes; native_decide)

/-- Word `c` of the owner's `TABLES` entry. -/
private abbrev tableLookup (c : Nat) : Sym :=
  .loadx 1 (8 * c) (.un (.shift .LSL 5) .W64 (.reg .X21)) 8

omit [Host] in
private theorem tableLookup_eval [Labels] {env : Env} {o c : Nat} (ho : o < 6)
    (hx : env.regs .X21 = BitVec.ofNat 64 o) :
    (tableLookup c).eval env = (Sym.load 1 (32 * o + 8 * c) 8).eval env := by
  have hi : ((Sym.un (.shift .LSL 5) .W64 (.reg .X21)).eval env).toNat = 32 * o := by
    change (UnOp.apply (.shift .LSL 5) .W64 (env.regs .X21)).toNat = _
    rw [hx]
    interval_cases o <;> rfl
  change env.load 1 (8 * c + _) 8 = env.load 1 (32 * o + 8 * c) 8
  rw [hi, Nat.add_comm]

set_option maxHeartbeats 800000 in
/-- `b27`: add the current form into its slot, retaining scratch and the selector. -/
theorem tableAddForm (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    (has : ∀ f g, Spec (Labels.label NativeRustcVmArm.Vm.FormBufAddScaled.entryLabel)
      (FormBufAddScaledPre f g) (FormBufAddScaledPost f g))
    {j : Nat} (hj : j < bl.length) {m : MachineData}
    (hst : St m0 (TV SL m0 L rows bl Fm j) tableOwner m)
    (hg : FormBufAt m.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j))
    (hsel : NativeRustcVm.EWAt m.dmem (frameWord m0 248) (tsl SL m0 j))
    (hG : FormsAt m.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm j).1)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tablePadReady m' →
      FormBufAt m'.dmem m0.regs.X2.toBitVec (gf m0 (BA L rows bl) j) →
      NativeRustcVm.EWAt m'.dmem (frameWord m0 248) (tsl SL m0 j) →
      FormsAt m'.dmem m0.regs.X1.toBitVec (sta SL m0 (BA L rows bl) Fm (j + 1)).1 →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b28Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b27Offset)⟩ := by
  let a := NativeRustcVmArm.rodataAddr .tables
  let b := m0.regs.X2.toBitVec
  let rs := [(a, 192), (b, 8)]
  let env := Env.ofMachine m ((base m0 F, F + 0) :: rs)
  let o := (blk (BA L rows bl) j).owner
  let f := gf m0 (BA L rows bl) j
  have hr := h.rodata .tables
  have hbytes : NativeRustcVm.Data.Item.tables.bytes.length = 192 := by native_decide
  have hro : ROk m0 0 (a, 192) := by
    refine ⟨by change 0 < 192; native_decide, ⟨?_, ?_⟩, ?_, by omega⟩
    · rw [← hbytes]; exact hr.1.mapped
    · rw [← hbytes]; exact hr.2.1
    · rw [← hbytes]; exact hr.2.2
  have hs : InOk m0 b formBufBytes N ∧ RodataApart b formBufBytes :=
    h.outputOk (b, formBufBytes) (by simp [b, written])
  have hs8 : ROk m0 0 (b, 8) := by
    simpa only [NativeRustcVm.addr_add_zero] using ROk.sub (o := 0) (n' := 8) hs.1 (by native_decide) (by native_decide)
  have hab : Apart a 192 b 8 := by
    have e : Apart b formBufBytes a 192 := by rw [← hbytes]; exact hs.2 .tables
    exact NativeRustcVm.Apart.symm (NativeRustcVm.Apart.mono e (Nat.le_refl _)
      (Nat.add_le_add_left (show 8 ≤ formBufBytes by native_decide) _) (Nat.le_refl _) (Nat.le_refl _))
  have hwf : env.WF := wfB h hst.fr.kept (.inl rfl) (rs := rs) (fun e he ↦ by
    simp only [rs, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl
    · exact hro
    · exact hs8) (List.Pairwise.cons (fun _ he ↦ List.mem_singleton.mp he ▸ hab) (List.pairwise_singleton _ _))
  have hh := hst.lift (by native_decide) 0 rs
  have hol := blockOwner h hj
  have ho : o.toUInt64.toNat = o := UInt64.toNat_ofNat_of_lt' (by change o < 2 ^ 64; omega)
  have howner : (Sym.reg .X21).eval env = o.toUInt64.toBitVec := Holds.evc hh (i := 43) (by native_decide)
  have hm : Match env sT m := by
    refine match_ofMachine (sregions := [(368, true), (192, false), (8, false)])
      ⟨rfl, fun _ ↦ Bus.base_aligned h.stack (by native_decide) rfl, rfl, nofun, rfl, nofun, trivial⟩
      (sp_eval hst.fr.sp _ _) ⟨?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial
    · change (m.regs.getXReg .X24).toBitVec = b + 0#64
      rw [Holds.regv hst.hd (i := 2) (by native_decide), BitVec.add_zero]
      rfl
    · change ((Sym.reg .X21).eval env).toNat < 6
      rw [howner, UInt64.toNat_toBitVec, ho]
      exact hol
  have hlen : (Sym.load 2 0 8).eval env = f.size.toUInt64.toBitVec := by
    rw [load_rk (m := m) (b := b) (n := 8) rfl, NativeRustcVm.addr_add_zero,
      NativeRustcVm.wordOf_of_wordAt hg.len]
  have hcap : f.size ≤ 247 := hg.len_le
  have hlenNat : f.size.toUInt64.toNat = f.size :=
    UInt64.toNat_ofNat_of_lt' (by change f.size < 2 ^ 64; omega)
  have hcond : (SBool.cmp .ult .W64 (.load 2 0 8) (.lit 248)).eval env = true := by
    rw [cmp_ult_lit env hlen (by native_decide), hlenNat, decide_eq_true_eq]
    omega
  have htab (c : Nat) (hc : c < 4) : (tableLookup c).eval env = (tableWord o c).toBitVec := by
    rw [tableLookup_eval hol howner, load_rk (m := m) (b := a) (n := 192) rfl]
    exact congrArg UInt64.toBitVec (table_word h hst.fr hol hc)
  let E : List (Sym × Nat) := [(.reg .X23, 47), (.reg .X24, 46), (.reg .X29, 44), (.reg .X28, 45)]
  let D := tableAddKept.filter (fun p ↦ !(E.contains p))
  refine St.run (A := 0) (rs := rs) (sz := [368, 192, 8]) h.stack rfl
    (b27_in_code.trans hp.1 (by simp [b27])) run_b27 hst.fr hh hwf hm rfl (by native_decide)
    (D' := D) (E := E) (by native_decide) (by native_decide) ?_ ?_
  · intro st hs p hp
    simp only [E, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> dsimp only [Prod.fst, Prod.snd]
    · rw [tval_reg_of hs rfl, tableEvalIte hcond, Holds.evc hh (i := 47) (by native_decide), UInt64.ofBitVec_toBitVec]
    · rw [tval_reg_of hs rfl, tableEvalIte hcond, hlen, UInt64.ofBitVec_toBitVec]
      rfl
    · rw [tval_reg_of hs (s := tableLookup 2) rfl, htab _ (by native_decide), UInt64.ofBitVec_toBitVec]
      rfl
    · rw [tval_reg_of hs (s := tableLookup 3) rfl, htab _ (by native_decide), UInt64.ofBitVec_toBitVec]
      rfl
  · intro st hm' pc hs'
    have stc : St m0 (TV SL m0 L rows bl Fm j) tableAddKept st.data :=
      ⟨hs'.fr, Holds.sub hs'.hd (by native_decide)⟩
    have hp0 : st.data.regs.X0.toBitVec = off m0.regs.X1.toBitVec (slotOff m0 o) := by
      rw [show st.data.regs.X0 = st.data.regs.getXReg .X0 from rfl, hm'.regs .X0 _ rfl]
      change BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.reg .X21).eval env) 23736#64)
        ((Sym.load 0 72 8).eval env) = _
      rw [howner, Holds.evc hh (i := 22) (by native_decide)]
      change BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 o) 23736#64)
        ((m0.regs.X3 * 7912 + m0.regs.X1).toBitVec) = _
      rw [UInt64.toBitVec_add, UInt64.toBitVec_mul, show (7912 : UInt64).toBitVec = 7912#64 by native_decide]
      simpa only [BinOp.apply, low_W64, ext_W64, off, slotOff] using
        slot_addr (a := m0.regs.X1.toBitVec) (x2 := m0.regs.X3.toBitVec)
          (o := o) (s := m0.regs.X3.toNat) rfl
    have hp1 : st.data.regs.X1.toBitVec = off b 8 := by
      rw [show st.data.regs.X1 = st.data.regs.getXReg .X1 from rfl, hm'.regs .X1 _ rfl,
        tableEvalIte hcond, Holds.evc hh (i := 47) (by native_decide)]
      rfl
    have hp2 : st.data.regs.X2.toNat = f.size := by
      change (st.data.regs.getXReg .X2).toBitVec.toNat = _
      rw [hm'.regs .X2 _ rfl, tableEvalIte hcond, hlen, UInt64.toNat_toBitVec, hlenNat]
    have hp3 : st.data.regs.X3.toBitVec = frameWord m0 248 := hm'.regs .X3 _ rfl
    have hG' := forms_wrOk h (.inl rfl) hm' hwf (by native_decide) hG
    have hg' : FormBufAt st.data.dmem b f := by
      refine NativeRustcVm.Tables.FormBufAt.of_same hg (Same.of_sameOutside
        (frameworkWrites h.stack hm' hwf (by native_decide)) fun _ hi ↦
          not_inRange_of_apart hs.1.2 hs.1.1.2 (Bus.stack_noWrap h.stack) hi)
    have hsel' := EWAt.of_same hsel
      (same_block (F_le h) hm' hwf (o := 248) (n := 24) (by native_decide) (by native_decide)) le_rfl
    rw [show k + b27Offset + b27.length = k + b28Offset by rw [Nat.add_assoc, b27_next]] at pc
    have hd := slot_ok h hol
    have ht := formScratchTerms h hg.len_le
    have hmaps := frame_operand h stc.fr (o := 248) (n := 24) (by native_decide) (by native_decide) le_as
    have hforms : InOk m0 m0.regs.X1.toBitVec formsBytes N :=
      (h.outputOk (m0.regs.X1.toBitVec, formsBytes) (by simp [written])).1
    have hfa : Apart m0.regs.X1.toBitVec formsBytes b formBufBytes :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp h.outputApart).2).1
        (b, formBufBytes) (by simp [b])
    have hwithin : slotOff m0 o + formBufBytes ≤ formsBytes := slot_within h hol
    have hfo : (off m0.regs.X1.toBitVec (slotOff m0 o)).toNat = m0.regs.X1.toBitVec.toNat + slotOff m0 o := by
      have hn := hforms.1.2
      change m0.regs.X1.toBitVec.toNat + formsBytes ≤ 2 ^ 64 at hn
      have hbytes : 0 < formBufBytes := by native_decide
      exact NativeRustcVm.toNat_add_ofNat (by omega)
    have hbt : (off b 8).toNat = b.toNat + 8 := by
      have hn := hs.1.1.2
      change b.toNat + 7912 ≤ 2 ^ 64 at hn
      exact NativeRustcVm.toNat_add_ofNat (by omega)
    have hat : Apart (off m0.regs.X1.toBitVec (slotOff m0 o)) formBufBytes (off b 8) (termBytes * f.size) := by
      apply NativeRustcVm.Apart.mono hfa
      · rw [hfo]; omega
      · rw [hfo]; omega
      · rw [hbt]; omega
      · rw [hbt]; change b.toNat + 8 + 32 * f.size ≤ b.toNat + 7912; omega
    obtain ⟨hsz, hrow⟩ := sta_shape h j
    have hi : o < (sta SL m0 (BA L rows bl) Fm j).1.size := by omega
    have hj' : m0.regs.X3.toNat < (sta SL m0 (BA L rows bl) Fm j).1[o].size := by
      rw [hrow o hi]; exact h.side
    refine St.addScaledCall h hj stc (by native_decide) pc has hp0 (hp3 ▸ hsel') hg' hG' ?_ ?_
    · refine ⟨stc.fr.stackOk h.stack (by native_decide) le_as, hp2, ?_, hp1 ▸ hg'.terms,
        hp0 ▸ Bus.Fr.readable stc.fr hd.1, hp0 ▸ Bus.Fr.offStack stc.fr h.stack hd.2 le_as,
        ?_, ?_, ?_, hp3 ▸ hmaps.1, hp3 ▸ hmaps.2, ?_⟩
      · rw [hp0, slotOf_eq hi hj']; exact hG'.forms _ hi _ hj'
      · rw [hp1, hp2]; exact Bus.Fr.readable stc.fr ht.1
      · rw [hp1, hp2]; exact Bus.Fr.offStack stc.fr h.stack ht.2 le_as
      · rw [hp0, hp1, hp2]; exact hat
      · rw [hp0, hp3]
        exact frameOffInput h.stack hd.2 (by native_decide)
    · intro m' hf htag hg'' hG'' hc
      have hkeep := same_call stc.fr.sp (le_as.trans (N_le h)) (outs_frame h)
        (lo := 0) (n' := 0) (NativeRustcVm.SameOutside.mono hc fun _ hq ↦
          hq.elim (fun hq ↦ .inr (.inr (slot_out h hol hq))) .inl)
        (o := 248) (n := 24) (by native_decide) (by native_decide) (.inr (by native_decide))
      exact cont m' ⟨hf.fr, Holds.cons hf.hd htag⟩ hg''
        (EWAt.of_same hsel' hkeep le_rfl) hG''

/-- `b28` checks the slot update's success word. -/
theorem tableAddTag (hp : Placed code k) (h : Pre L rows bl Fm SL m0)
    {j : Nat} {m : MachineData} (hst : St m0 (TV SL m0 L rows bl Fm j) tablePadReady m)
    {R : MachineState → Prop}
    (cont : ∀ m', St m0 (TV SL m0 L rows bl Fm j) tableAddKept m' → m'.dmem = m.dmem →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b29Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b28Offset)⟩ := by
  let env := Env.ofMachine m [(base m0 F, F)]
  have hwf := wf0 h hst.fr.kept
  have hh := hst.lift (by native_decide) 0 []
  have hc : (SBool.cmp .eq .W32 (.reg .X0) (.lit 0)).eval env = false := by
    have hv : env.regs .X0 = 1#64 := Holds.evc hh (s := .reg .X0) (i := 49) (by native_decide)
    simp only [SBool.eval, Sym.eval, hv]
    native_decide
  refine St.run (A := 0) (rs := []) (sz := [368]) h.stack rfl
    (b28_in_code.trans hp.1 (by simp [b28])) run_b28 hst.fr hh hwf (matchF h hst.fr.sp)
    rfl (by native_decide) (D' := tableAddKept) (E := []) (by native_decide) (by native_decide)
    (fun _ _ ↦ holds_nil _ _ _) ?_
  intro st hs pc hf
  change st.pc = (if (SBool.cmp .eq .W32 (.reg .X0) (.lit 0)).eval env then _ else _) at pc
  rw [hc, ite_eq_right Bool.false_ne_true, Nat.add_assoc, b28_next] at pc
  have hm := hs.dmem_eq hwf rfl
  cases st with | mk data ptr =>
    dsimp at pc
    subst ptr
    exact cont data (by simpa only [List.append_nil] using hf) hm

end
end NativeRustcVmArm.Bus.AccumulateSide

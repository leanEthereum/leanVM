module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Tables.TableTerms.Ext

/-!
# `table_terms`: the end of table `i`

`b8` multiplies the forms' sum by the table's weight (`mul_step`). After the point is copied,
`b11` adds the product to the running sum and advances the table, weight, form and evaluation
addresses (`next_step`).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf ewOf BufEWAt EWAt)
open NativeRustcVmArm.Bus (after)
open NativeRustcVm.Tables.TableTerms

@[expose] public section

/-- The table's weight. -/
abbrev wt (m0 : MachineData) (i : Nat) : EW := (wts m0).getD i 0

/-- The accumulator after table `i`. -/
abbrev accN (heights : Array Nat) (forms : Array (Array FormW)) (m0 : MachineData) (i : Nat)
    (f : EW) (o : Array (Array EW × Array EW)) (xs : Array EW) : Acc :=
  (f + wt m0 i * smF forms m0 i xs, o.push (pti heights m0 i, xs))

end

public section

theorem mul_le : 272 + ewMulStack ≤ N := by rw [N_eq]; decide

variable {heights : Array Nat} {forms : Array (Array FormW)} {m0 : MachineData} {s : TState}

/-- The fold over the first `i + 1` rows. -/
theorem preRun_next (hh : heights.size = 6) (hf : forms.size = 6) {i : Nat} (hi : i < 6)
    {f : EW} {o : Array (Array EW × Array EW)} {si s' : TState} {xs : Array EW}
    (hrun : preRun heights forms (wts m0) (fpw m0) (ptw m0) i s = some ((f, o), si))
    (hr : (readScalars (tb i).width).run si = some (xs, s')) :
    preRun heights forms (wts m0) (fpw m0) (ptw m0) (i + 1) s = some (accN heights forms m0 i f o xs, s') := by
  rw [preRun_succ hh hf (wts_size m0) hi, hrun]
  show (tableTermsStep (fpw m0) (ptw m0) (f, o) _).run si = _
  rw [step_run, hr]
  rfl

variable [Host] {k : Nat} {a : NativeRustcVm.Region}

/-- **The weighted sum** (`b8`, `EW::mul`): the forms' sum times the table's weight, at the
frame's byte `128`. -/
theorem mul_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {R : MachineState → Prop} {i : Nat} (hi : i < 6) {f : EW} {o : Array (Array EW × Array EW)}
    {s' : TState} {xs : Array EW} {m : MachineData} (H : It a m0 i f o xs s' m)
    (hfd : EWAt m.dmem (base m0 272 + BitVec.ofNat 64 152) (smF forms m0 i xs))
    (cont : ∀ m', It a m0 i f o xs s' m' →
      EWAt m'.dmem (base m0 272 + BitVec.ofNat 64 128) (wt m0 i * smF forms m0 i xs) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b9Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b8Offset)⟩ := by
  have hS := Pre.stack h
  have hN := spN h
  refine Bus.Gkr.Fr.runBlock hS (by rw [N_eq]; omega) rfl H.fr (hb8 hp) run_b8 ok_b8.2.1 ok_b8.1
    (by decide) (by decide) fun st fr8 hd8 hm8 hpc ↦ ?_
  have ha : Match (E0 m0 m) (after b8 sF) st.data := by rw [Bus.after_eq run_b8]; exact hm8
  obtain ⟨-, -, kr, r0, r1, r2⟩ := ok_b8
  have it : It a m0 i f o xs s' st.data :=
    It.step h hi H fr8 (by rw [hd8]; exact fun _ h ↦ h)
      (NativeRustcVm.SameOutside.of_eq hd8 (fun _ ↦ False)) (fun _ h ↦ h.elim)
      (FW.of_dmem hd8 H.cw) fun r hr ↦ rk ha (keeps_get kr (lr_cs r hr))
  have e0 : st.data.regs.X0.toBitVec = base m0 272 + BitVec.ofNat 64 128 := by
    show rg st.data .X0 = _; rw [rv ha r0, eval_ptr0]; rfl
  have e1 : st.data.regs.X1.toBitVec = wp m0 + BitVec.ofNat 64 (24 * i) := by
    show rg st.data .X1 = _; rw [rv ha r1]; exact H.x20
  have e2 : st.data.regs.X2.toBitVec = base m0 272 + BitVec.ofNat 64 152 := by
    show rg st.data .X2 = _; rw [rv ha r2, eval_ptr0]; rfl
  have wr := w_rin h hi
  have wrd := Bus.Fr.readable fr8 wr.1
  have hpre : EWMulPre st.data := by
    rw [EWMulPre, e0, e1, e2]
    have ho := Bus.local_ok (o := 128) (n := 24) hS mul_le (by decide) fr8.kept fr8.sp
    exact ⟨fr8.stackOk hS rfl mul_le, ho.1, ho.2, wrd, Bus.Fr.offStack fr8 hS wr.2.1 mul_le,
      Bus.local_ok hS mul_le (by decide) fr8.kept fr8.sp⟩
  have wt_eq : wt m0 i = ewOf m0.dmem (wp m0 + BitVec.ofNat 64 (24 * i)) := by
    rw [wt, wts, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_eq_getElem (by simp [nTables, NativeVm.Math.Tables.tablesW_size]; omega),
      Option.getD_some, NativeRustcVm.getElem_ewsOf]
  have hwt : EWAt st.data.dmem st.data.regs.X1.toBitVec (wt m0 i) := by
    rw [e1, wt_eq, ← NativeRustcVm.ewOf_congr (readIn_same h fr8 wr)]
    exact NativeRustcVm.ewAt_of_mapped wrd.1
  have hsum : EWAt st.data.dmem st.data.regs.X2.toBitVec (smF forms m0 i xs) := by
    rw [e2, hd8]; exact hfd
  have hpc' : st.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧
      retOf st.data = Host.addrOf (k + b9Offset) :=
    ⟨hpc.1, hpc.2.trans (addr_eq (by rw [Nat.add_assoc, b8_next]))⟩
  refine Bus.Gkr.Fr.callLocal (X := fun q ↦ InRange (base m0 272 + BitVec.ofNat 64 128) 24 q)
    (o := 128) (n := 24) fr8 hN mul_le (fun _ h ↦ nomatch h) (by decide) (by decide)
    (outs_frame h) (fun q hq ↦ .inr hq) hmul hpc' hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hw ↦ by rwa [e0, or_comm] at hw),
      hq.2.2⟩) fun m2 fr2 q2 _ hs2 ↦ ?_
  have hn : ∀ j < 128, ¬InRange (base m0 272 + BitVec.ofNat 64 128) 24
      (base m0 272 + BitVec.ofNat 64 j) :=
    fun j hj ↦ Bus.Gkr.not_loc (by rw [N_eq] at hN; omega) (by omega) (by omega) (.inl hj)
  refine cont m2 (It.call h hi it fr2 mul_le hs2
    (fun _ hq ↦ .inl (Bus.inRange_local hN (by rw [N_eq]; omega) (by omega) hq))
    (fun p hp j hj ↦ hn _ (by have := cws_lt hp; omega)) q2.2.2) ?_
  simpa only [e0] using q2.1 _ _ hwt hsum

/-- **The next table** (`b11`): the weighted sum added to the running sum, the addresses
advanced; the loop head before table `i + 1`, or after the sixth table the exit. -/
theorem next_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hh : heights.size = 6) (hf : forms.size = 6)
    {i : Nat} (hi : i < 6) {f : EW} {o : Array (Array EW × Array EW)} {si s' : TState}
    {xs : Array EW} (hrun : preRun heights forms (wts m0) (fpw m0) (ptw m0) i s = some ((f, o), si))
    (hr : (readScalars (tb i).width).run si = some (xs, s'))
    {m : MachineData} (E : Ex a heights m0 i f o xs s' (wt m0 i * smF forms m0 i xs) m)
    (contL : i + 1 < 6 → ∀ m', Head a s heights forms m0 (i + 1) (accN heights forms m0 i f o xs)
      s' m' → Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m', Host.addrOf (k + b1Offset)⟩)
    (contE : i = 5 → ∀ m', Head a s heights forms m0 6 (accN heights forms m0 i f o xs) s' m' →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m', Host.addrOf (k + b12Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m, Host.addrOf (k + b11Offset)⟩ := by
  have hS := Pre.stack h
  refine Bus.Gkr.Fr.runBlock hS (by rw [N_eq]; omega) rfl E.fr (hb11 hp) run_b11 ok_b11.2.1
    ok_b11.1 (by decide) (by decide) fun st fr11 hd11 ha hpc ↦ ?_
  have ha' : Match (E0 m0 m) (after b11 sF) st.data := by rw [Bus.after_eq run_b11]; exact ha
  obtain ⟨-, -, r19, r20, r21, r22, r24, r26, r27, r29⟩ := ok_b11
  have hx26 : (rg m .X26).toNat = 8 + 32 * i := by
    rw [E.x26, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e26 : (Sym.bin .add .W64 (.reg .X26) (.lit 32)).eval (E0 m0 m) =
      BitVec.ofNat 64 (8 + 32 * (i + 1)) := by
    rw [eval_add_lit]
    show rg m .X26 + _ = _
    rw [E.x26, BitVec.ofNat_add_ofNat]
    congr 1
  have hc : SBool.eval (E0 m0 m)
      (.not (.cmp .eq .W64 (.bin .add .W64 (.reg .X26) (.lit 32)) (.lit 200))) =
      !(decide (i = 5)) := by
    show (!CmpOp.eq.apply .W64 ((Sym.bin .add .W64 (.reg .X26) (.lit 32)).eval (E0 m0 m))
      (BitVec.ofNat 64 200)) = _
    rw [e26, show BitVec.ofNat 64 (8 + 32 * (i + 1)) = (8 + 32 * (i + 1)).toUInt64.toBitVec from
      rfl, cmp_eq_lit _ _ (by norm_num), toNat_toUInt64 (by omega)]
    congr 1
    exact decide_eq_decide.mpr ⟨fun he ↦ by omega, fun he ↦ by omega⟩
  have hrun' := preRun_next hh hf hi hrun hr
  have hevs : ∀ j (hj : j < (o.push (pti heights m0 i, xs)).size),
      TableEvalAt st.data.dmem (evi m0 j) (o.push (pti heights m0 i, xs))[j] := by
    intro j hj
    rw [Array.size_push] at hj
    rw [hd11]
    by_cases hjo : j < o.size
    · rw [Array.getElem_push_lt hjo]
      exact E.evs j hjo
    · have hje : j = o.size := by omega
      subst hje
      rw [Array.getElem_push_eq, E.osz]
      exact E.ent
  have Hn : Head a s heights forms m0 (i + 1) (accN heights forms m0 i f o xs) s' st.data := by
    refine ⟨fr11, FW.of_dmem hd11 E.cw, (rv ha' r26).trans e26, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hrun', ?_, hd11 ▸ E.ts, hevs⟩
    · rw [rv ha' r20, eval_add_lit]
      show rg m .X20 + _ = _
      rw [E.x20, NativeRustcVm.addr_add_add, show 24 * i + 24 = 24 * (i + 1) by ring]
    · rw [rv ha' r21, eval_add_lit]
      show rg m .X21 + _ = _
      rw [E.x21, NativeRustcVm.addr_add_add, show lit% (3 * formBufBytes) * i + lit% (3 * formBufBytes) = lit% (3 * formBufBytes) * (i + 1) by ring]
    · rw [rv ha' r22]; exact E.x22
    · rw [rv ha' r27, eval_add_lit]
      show rg m .X27 + _ = _
      rw [E.x27, evi, evi, NativeRustcVm.addr_add_add,
        show tableEvalBytes * i + lit% tableEvalBytes = tableEvalBytes * (i + 1) by
          rw [show tableEvalBytes = lit% tableEvalBytes by decide]; ring]
    · have e := Bus.eval_eor (E0 m0 m) .X28 (.reg .X19) f.c0 (congrArg UInt64.toBitVec E.x19)
      rw [← rv ha' r19] at e
      change st.data.regs.X19 = m.regs.X28 ^^^ f.c0 at e
      rw [e, E.x28, UInt64.xor_comm]; rfl
    · have e := Bus.eval_eor (E0 m0 m) .X23 (.reg .X24) f.c1 (congrArg UInt64.toBitVec E.x24)
      rw [← rv ha' r24] at e
      change st.data.regs.X24 = m.regs.X23 ^^^ f.c1 at e
      rw [e, E.x23, UInt64.xor_comm]; rfl
    · have e := Bus.eval_eor (E0 m0 m) .X25 (.reg .X29) f.c2 (congrArg UInt64.toBitVec E.x29)
      rw [← rv ha' r29] at e
      change st.data.regs.X29 = m.regs.X25 ^^^ f.c2 at e
      rw [e, E.x25, UInt64.xor_comm]; rfl
    · show (o.push _).size = _
      rw [Array.size_push, E.osz]
  simp only [PcOk, hc] at hpc
  by_cases h5 : i = 5
  · have hd : decide (i = 5) = true := decide_eq_true h5
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc
    have e6 : i + 1 = 6 := by omega
    rw [e6] at Hn
    exact Bus.Gkr.at_pc (hpc.trans (addr_eq (by rw [Nat.add_assoc, b11_next]))) (contE h5 st.data Hn)
  · have hd : decide (i = 5) = false := decide_eq_false h5
    simp only [hd, Bool.not_false, ↓reduceIte] at hpc
    exact Bus.Gkr.at_pc (hpc.trans (lbl_1 hp)) (contL (by omega) st.data Hn)

end

end NativeRustcVmArm.Tables.TableTerms

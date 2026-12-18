module

public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import NativeRustcVmArm.Tables.TableTerms.Ext

/-!
# `table_terms`: the end of table `i`

`b10` multiplies the weight by the sum of the constraint and form dots. After
the point is copied, `b13` adds the product to the accumulator and advances
the table, evaluation, form and weight pointers, and the constraint cursor.
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (wordOf ewsOf ewOf BufEWAt EWAt)
open NativeRustcVmArm.Bus (after)

@[expose] public section

/-- Table `i`'s constraints' sum. -/
abbrev smC (m0 : MachineData) (i : Nat) (xs : Array EW) : EW :=
  dot ((cpw m0).extract (cursorAt i) (cursorAt i + (tb i).nConstraints))
    (constraintsW (tb i).opcode xs)

/-- Table `i`'s forms' sum. -/
abbrev smF (forms : Array (Array FormW)) (m0 : MachineData) (i : Nat) (xs : Array EW) : EW :=
  dot (fpw m0) ((forms.getD i #[]).map (·.evaluate xs))

/-- The accumulator after table `i`. -/
abbrev accN (heights : Array Nat) (forms : Array (Array FormW)) (m0 : MachineData) (i : Nat)
    (f : EW) (o : Array (Array EW × Array EW)) (xs : Array EW) : Acc :=
  (cursorAt i + (tb i).nConstraints, f + wt m0 i * (smC m0 i xs + smF forms m0 i xs),
    o.push (pti heights m0 i, xs))

end

public section

theorem mul_le : 384 + ewMulStack ≤ N := by rw [N_eq]; decide

variable {heights : Array Nat} {forms : Array (Array FormW)} {m0 : MachineData} {s : TState}

/-- The fold over the first `i + 1` rows. -/
theorem preRun_next (hh : heights.size = 6) (hf : forms.size = 6) {i : Nat} (hi : i < 6)
    {f : EW} {o : Array (Array EW × Array EW)} {si s' : TState} {xs : Array EW}
    (hrun : preRun heights forms m0 i s = some ((cursorAt i, f, o), si))
    (hr : (readScalars (tb i).width).run si = some (xs, s')) :
    preRun heights forms m0 (i + 1) s = some (accN heights forms m0 i f o xs, s') := by
  rw [preRun_succ hh hf hi, hrun]
  show (stp m0 (cursorAt i, f, o) _).run si = _
  rw [stp_run, hr]
  rfl

variable [Host] {k : Nat} {a : NativeRustcVm.Region}

/-- Multiply the sum of the two dot products by the table's weight. -/
theorem mul_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hmul : Spec (Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) {R : MachineState → Prop}
    {i : Nat} (hi : i < 6) {f : EW} {o : Array (Array EW × Array EW)} {s' : TState}
    {xs : Array EW} {m : MachineData} (H : It a m0 i o xs s' m)
    (hw : FW m0 m (lws m0 i ++ [(64, f.c1.toBitVec), (72, f.c0.toBitVec)]))
    (x19 : m.regs.X19.toNat = (tb i).nConstraints) (x21 : m.regs.X21 = f.c2)
    (x23 : m.regs.X23 = (smC m0 i xs).c0) (x24 : m.regs.X24 = (smC m0 i xs).c1)
    (x29 : m.regs.X29 = (smC m0 i xs).c2)
    (hfd : EWAt m.dmem (base m0 384 + BitVec.ofNat 64 264) (smF forms m0 i xs))
    (cont : ∀ m', It a m0 i o xs s' m' →
      FW m0 m' (lws m0 i ++ [(64, f.c1.toBitVec), (72, f.c0.toBitVec)]) →
      m'.regs.X19.toNat = (tb i).nConstraints → m'.regs.X21 = f.c2 →
      rg m' .X22 = wp m0 + BitVec.ofNat 64 (24 * i) →
      EWAt m'.dmem (base m0 384 + BitVec.ofNat 64 264) (wt m0 i * (smC m0 i xs + smF forms m0 i xs)) →
      Eventually (step1 Host.exe) R ⟨m', Host.addrOf (k + b11Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨m, Host.addrOf (k + b10Offset)⟩ := by
  have hS := Pre.stack h
  have hN := spN h
  have hwf := wf0 hS H.fr.kept
  have hm := match0 hS H.fr.sp (m := m)
  refine exec_then (hb10 hp) run_b10 hwf hm fun st hm' hpc ↦ ?_
  have ha : Match (E0 m0 m) (after b10 sF) st.data := by rw [Bus.after_eq run_b10]; exact hm'
  obtain ⟨sp10, w10, f10, kr, r0, r1, r2, r22, l240, l248, l256⟩ := ok_b10
  have fr10 := fr_block H.fr hN hm ha hwf (sp10.trans rfl) rfl (hout_none (by decide)) w10
  have k10 : ∀ r ∈ [XReg.X19, .X20, .X21, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
      st.data.regs.getXReg r = m.regs.getXReg r := fun r hr ↦ rk ha (keeps_get kr hr)
  have it : It a m0 i o xs s' st.data :=
    It.step h hi H fr10 (ha.kept hwf) (ha.sameOutside hwf)
      (fun q hq ↦ .inl (written_stack hN (wok_frame (by decide) w10) hq))
      (FW.block ha hwf (fun p hp ↦ mem_of_all (by simp [cws]) hp) f10 H.cw)
      fun r hr ↦ k10 r (by revert r hr; simp)
  have fw10 := FW.block ha hwf (fun p hp ↦ mem_of_all (by simp [lws]) hp) f10 hw
  have wp80 : fw m0 m 80 = wp m0 + BitVec.ofNat 64 (24 * i) := hw (80, _) (by simp [lws])
  have e0 : st.data.regs.X0.toBitVec = base m0 384 + BitVec.ofNat 64 264 := by
    show rg st.data .X0 = _; rw [rv ha r0, eval_ptr0]; rfl
  have e1 : st.data.regs.X1.toBitVec = wp m0 + BitVec.ofNat 64 (24 * i) := by
    show rg st.data .X1 = _; rw [rv ha r1, ld0, wp80]
  have e2 : st.data.regs.X2.toBitVec = base m0 384 + BitVec.ofNat 64 240 := by
    show rg st.data .X2 = _; rw [rv ha r2, eval_ptr0]; rfl
  have wr := w_rin h hi
  have wrd := Bus.Fr.readable fr10 wr.1
  have hpre : EWMulPre st.data := by
    rw [EWMulPre, e0, e1, e2]
    have ho := Bus.local_ok (o := 264) (n := 24) hS mul_le (by decide) fr10.kept fr10.sp
    exact ⟨fr10.stackOk hS rfl mul_le, ho.1, ho.2, wrd, Bus.Fr.offStack fr10 hS wr.2.1 mul_le,
      Bus.local_ok hS mul_le (by decide) fr10.kept fr10.sp⟩
  have wt_eq : wt m0 i = ewOf m0.dmem (wp m0 + BitVec.ofNat 64 (24 * i)) := by
    rw [wt, wts, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
      List.getElem?_eq_getElem (by simp [nTables, NativeVm.Math.Tables.tablesW_size]; omega),
      Option.getD_some, NativeRustcVm.getElem_ewsOf]
  have hwt : EWAt st.data.dmem st.data.regs.X1.toBitVec (wt m0 i) := by
    rw [e1, wt_eq, ← NativeRustcVm.ewOf_congr (readIn_same h fr10 wr)]
    exact NativeRustcVm.ewAt_of_mapped wrd.1
  have src := fw_ewWords hfd
  have hsum : EWAt st.data.dmem st.data.regs.X2.toBitVec (smC m0 i xs + smF forms m0 i xs) := by
    rw [e2, NativeRustcVm.ewAt_iff, NativeRustcVm.addr_add_add, NativeRustcVm.addr_add_add]
    refine ⟨?_, ?_, ?_⟩
    · have h' := wordAt_of_load ha hwf (r := 0) (o := 240) rfl (by decide) l240
      have v := src (264, (smF forms m0 i xs).c0.toBitVec) (by simp [ewWords])
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h'
      change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (((Sym.load 0 264 8).eval (E0 m0 m)) ^^^ rg m .X23)) at h'
      rw [ld0, v, show rg m .X23 = m.regs.X23.toBitVec from rfl, x23, BitVec.xor_comm] at h'
      exact h'
    · have h' := wordAt_of_load ha hwf (r := 0) (o := 248) rfl (by decide) l248
      have v := src (272, (smF forms m0 i xs).c1.toBitVec) (by simp [ewWords])
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h'
      change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (((Sym.load 0 272 8).eval (E0 m0 m)) ^^^ rg m .X24)) at h'
      rw [ld0, v, show rg m .X24 = m.regs.X24.toBitVec from rfl, x24, BitVec.xor_comm] at h'
      exact h'
    · have h' := wordAt_of_load ha hwf (r := 0) (o := 256) rfl (by decide) l256
      have v := src (280, (smF forms m0 i xs).c2.toBitVec) (by simp [ewWords])
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs] at h'
      change NativeRustcVm.WordAt _ _ (UInt64.ofBitVec (((Sym.load 0 280 8).eval (E0 m0 m)) ^^^ rg m .X29)) at h'
      rw [ld0, v, show rg m .X29 = m.regs.X29.toBitVec from rfl, x29, BitVec.xor_comm] at h'
      exact h'
  have hpc' : st.pc = Labels.label NativeRustcVmArm.Vm.EWMul.entryLabel ∧
      retOf st.data = Host.addrOf (k + b11Offset) :=
    ⟨hpc.1, hpc.2.trans (addr_eq (by rw [Nat.add_assoc, b10_next]))⟩
  refine Bus.Gkr.Fr.callLocal (X := fun q ↦ InRange (base m0 384 + BitVec.ofNat 64 264) 24 q)
    (o := 264) (n := 24) fr10 hN mul_le (fun _ h ↦ nomatch h) (by decide) (by decide) (outs_frame h)
    (fun q hq ↦ .inr hq) hmul hpc' hpre
    (fun _ hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 (fun _ hw ↦ by rwa [e0, or_comm] at hw),
      hq.2.2⟩) fun m2 fr2 q2 cs2 hs2 ↦ ?_
  have hn : ∀ j < 264, ¬InRange (base m0 384 + BitVec.ofNat 64 264) 24
      (base m0 384 + BitVec.ofNat 64 j) :=
    fun j hj ↦ Bus.Gkr.not_loc (by rw [N_eq] at hN; omega) (by omega) (by omega) (.inl hj)
  refine cont m2 (It.call h hi it fr2 mul_le hs2
    (fun _ hq ↦ .inl (Bus.inRange_local hN (by rw [N_eq]; omega) (by omega) hq))
    (fun p hp j hj ↦ hn _ (by have := cws_lt hp; omega)) q2.2.2)
    (FW.call fr10.sp (le_trans mul_le hN) hs2 (fun p hp ↦ by have := body_lt hp; omega)
      (fun p hp j hj ↦ hn _ (by have := body_lt hp; omega)) fw10) ?_ ?_ ?_ ?_
  · show (m2.regs.getXReg .X19).toNat = _
    rw [cs2 .X19 (by decide), k10 .X19 (by simp)]; exact x19
  · show m2.regs.getXReg .X21 = _
    rw [cs2 .X21 (by decide), k10 .X21 (by simp)]; exact x21
  · unfold rg; rw [cs2 .X22 (by decide), ← rg, rv ha r22, ld0, wp80]
  · simpa only [e0] using q2.1 _ _ hwt hsum

/-- Advance all loop pointers and add the weighted product to the accumulator. -/
theorem next_step (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hh : heights.size = 6) (hf : forms.size = 6)
    {i : Nat} (hi : i < 6) {f : EW} {o : Array (Array EW × Array EW)} {si s' : TState}
    {xs : Array EW} (hrun : preRun heights forms m0 i s = some ((cursorAt i, f, o), si))
    (hr : (readScalars (tb i).width).run si = some (xs, s')) (hosz : o.size = i)
    {m : MachineData} (H : It a m0 i o xs s' m) (hw : FW m0 m (Lt m0 i f))
    (x19 : m.regs.X19.toNat = (tb i).nConstraints) (x21 : m.regs.X21 = f.c2)
    (x22 : rg m .X22 = wp m0 + BitVec.ofNat 64 (24 * i))
    (x29 : m.regs.X29 = (wt m0 i * (smC m0 i xs + smF forms m0 i xs)).c0)
    (x23 : m.regs.X23 = (wt m0 i * (smC m0 i xs + smF forms m0 i xs)).c1)
    (x24 : m.regs.X24 = (wt m0 i * (smC m0 i xs + smF forms m0 i xs)).c2)
    (hpt : BufEWAt m.dmem (evi m0 i) 30 (pti heights m0 i).toList)
    (contL : i + 1 < 6 → ∀ m', Head a s heights forms m0 (i + 1) (accN heights forms m0 i f o xs)
      s' m' → Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m', Host.addrOf (k + b1Offset)⟩)
    (contE : i = 5 → ∀ m', Head a s heights forms m0 6 (accN heights forms m0 i f o xs) s' m' →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m', Host.addrOf (k + b14Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m, Host.addrOf (k + b13Offset)⟩ := by
  have hS := Pre.stack h
  have hN := spN h
  have hwf := wf0 hS H.fr.kept
  have hm := match0 hS H.fr.sp (m := m)
  refine exec_then (hb13 hp) run_b13 hwf hm fun st3 hm3 hpc3 ↦ ?_
  have ha : Match (E0 m0 m) (after b13 sF) st3.data := by rw [Bus.after_eq run_b13]; exact hm3
  obtain ⟨sp13, w13, f13, l80, k13, r19, r20, r21, r23, r24, r25, r27, r28⟩ := ok_b13
  have fr13 := fr_block H.fr hN hm ha hwf (sp13.trans rfl) rfl (hout_none (by decide)) w13
  have hwr : ∀ q, Written (E0 m0 m) (after b13 sF) q → InRange (stackBelow m0 N) N q :=
    fun q hq ↦ written_stack hN (wok_frame (by decide) w13) hq
  have hx28 : (rg m .X28).toNat = 240 - 40 * i := by
    rw [H.x28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hc : SBool.eval (E0 m0 m) (.not (.cmp .eq .W64 (.reg .X28) (.lit 40))) =
      !(decide (i = 5)) := by
    show (!CmpOp.eq.apply .W64 (rg m .X28) (BitVec.ofNat 64 40)) = _
    rw [cmp_eq_lit _ _ (by norm_num)]
    congr 1
    apply decide_eq_decide.mpr
    have he : (m.regs.getXReg .X28).toNat = 240 - 40 * i := hx28
    omega
  have hrun' := preRun_next hh hf hi hrun hr
  have now : TableEvalAt m.dmem (evi m0 i) (pti heights m0 i, xs) := ⟨hpt, H.vals⟩
  have now' : TableEvalAt st3.data.dmem (evi m0 i) (pti heights m0 i, xs) :=
    TableEvalAt.of_same now (Same.of_sameOutside (ha.sameOutside hwf) fun j hj hq ↦
      NativeRustcVm.Apart.not_inRange_add (evi_out h hi).2.2.2.2.1 (evi_noWrap h hi)
        (Bus.stack_noWrap hS) hj (hwr _ hq))
  have hevs : ∀ j (hj : j < (o.push (pti heights m0 i, xs)).size),
      TableEvalAt st3.data.dmem (evi m0 j) (o.push (pti heights m0 i, xs))[j] := by
    intro j hj
    rw [Array.size_push] at hj
    by_cases hjo : j < o.size
    · rw [Array.getElem_push_lt hjo]
      exact ev_keep h hi (by omega) (ha.sameOutside hwf) (fun q hq ↦ .inl (.inl (hwr q hq))) (H.evs j hjo)
    · have hje : j = o.size := by omega
      subst hje
      rw [Array.getElem_push_eq, hosz]
      exact now'
  have Hn : Head a s heights forms m0 (i + 1) (accN heights forms m0 i f o xs) s' st3.data := by
    refine ⟨fr13, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrun', (cursorAt_succ i).symm, ?_,
      ts_keep h hi (ha.kept hwf) (ha.sameOutside hwf) (fun q hq ↦ .inl (hwr q hq)) H.ts, hevs⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact FW.block ha hwf (fun p hp ↦ mem_of_all (by simp [cws]) hp) f13 H.cw p hp
      · simp only [lws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · rw [fw_write ha hwf (o := 80) (by decide), l80, eval_add_lit]
          show rg m .X22 + _ = _
          rw [x22, NativeRustcVm.addr_add_add, show 24 * i + 24 = 24 * (i + 1) by ring]
        · exact FW.block ha hwf (L := [(88, rg m0 .X6 + BitVec.ofNat 64 (8 * (i + 1)))])
            (fun p hp ↦ mem_of_all (by simp) hp) f13 (fun p hp ↦ hw p (by simp [Lt, hp])) _ (by simp)
    · rw [rv ha r19]; exact H.x26
    · unfold rg; rw [rk ha (keeps_get k13 (by simp))]; exact H.x26
    · rw [rv ha r20, eval_add_lit]
      show rg m .X20 + _ = _
      rw [H.x20, NativeRustcVm.addr_add_add, show 23736 * i + 23736 = 3 * formBufBytes * (i + 1) by
        rw [formBufBytes_eq]; ring]
    · rw [rv ha r27, eval_add_lit]
      show rg m .X27 + _ = _
      rw [H.x27, evi, evi, NativeRustcVm.addr_add_add,
        show tableEvalBytes * i + 4024 = tableEvalBytes * (i + 1) by
          rw [show tableEvalBytes = 4024 by decide]; ring]
    · rw [rv ha r28]
      apply BitVec.eq_of_toNat_eq
      show (BinOp.apply .sub .W64 (rg m .X28) (BitVec.ofNat 64 40)).toNat = _
      rw [sub_lit _ _ (by rw [hx28]; omega), hx28, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [rv ha r25]
      show BinOp.apply .add .W64 (rg m .X19) (rg m .X25) = _
      have e19 : rg m .X19 = BitVec.ofNat 64 (tb i).nConstraints := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := cursor_le hi; omega)]
        exact x19
      rw [e19, H.x25]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.ofNat_add_ofNat, cursorAt_succ, Nat.add_comm]
    · have e := Bus.eval_eor (E0 m0 m) .X29 (.load 0 72 8) f.c0
        ((ld0 _ 72).trans (hw (72, f.c0.toBitVec) (by simp [Lt])))
      rw [← rv ha r23] at e
      change st3.data.regs.X23 = m.regs.X29 ^^^ f.c0 at e
      rw [e, x29, UInt64.xor_comm]; rfl
    · have e := Bus.eval_eor (E0 m0 m) .X23 (.load 0 64 8) f.c1
        ((ld0 _ 64).trans (hw (64, f.c1.toBitVec) (by simp [Lt])))
      rw [← rv ha r24] at e
      change st3.data.regs.X24 = m.regs.X23 ^^^ f.c1 at e
      rw [e, x23, UInt64.xor_comm]; rfl
    · have e := Bus.eval_eor (E0 m0 m) .X24 (.reg .X21) f.c2 (congrArg UInt64.toBitVec x21)
      rw [← rv ha r21] at e
      change st3.data.regs.X21 = m.regs.X24 ^^^ f.c2 at e
      rw [e, x24, UInt64.xor_comm]; rfl
    · show (o.push _).size = _
      rw [Array.size_push, hosz]
  simp only [PcOk, hc] at hpc3
  by_cases h5 : i = 5
  · have hd : decide (i = 5) = true := decide_eq_true h5
    simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hpc3
    have e6 : i + 1 = 6 := by omega
    rw [e6] at Hn
    exact Bus.Gkr.at_pc (hpc3.trans (addr_eq (by rw [Nat.add_assoc, NativeRustcVmArm.Vm.TableTerms.b13_next]))) (contE h5 st3.data Hn)
  · have hd : decide (i = 5) = false := decide_eq_false h5
    simp only [hd, Bool.not_false, ↓reduceIte] at hpc3
    exact Bus.Gkr.at_pc (hpc3.trans (lbl_1 hp)) (contL (by omega) st3.data Hn)

end

end NativeRustcVmArm.Tables.TableTerms

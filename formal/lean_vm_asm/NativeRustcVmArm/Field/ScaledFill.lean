module

public import NativeRustcVmArm.Field.ScaledFill.Table
public import NativeRustcVmArm.Code.Vm.ScaledFill.Names

/-!
# `Scaled::fill` on AArch64

**`scaledFill_spec`**: rustc's `Scaled::fill(&mut self, r)`, placed anywhere in the program,
writes the model's `Scaled.fill r` (`ScaledFillPre`/`ScaledFillPost`). The entry (`b0`, `b2`,
`b3`, `enter`) saves the twelve registers it uses, stores `r`, the limb flag and the two limbs'
tables and counts in its frame and reaches the first table with the power `r` (`TInv 0 0`). Each
table (`table_step`) writes a window; after a limb's eleventh (`b5`, `b1`) the monomial is
multiplied by `y` and the flag tested: after limb `0` the next limb's head (`b2`, `b3`,
`switch`), after limb `1` the epilogue (`b6`, `finish`).
-/

namespace NativeRustcVmArm.Field.ScaledFill

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Vm.ScaledFill
  NativeRustcVmArm.Field NativeRustcVmArm.Arrays NativeRustcVmArm.Field.Lin
open NativeRustcVm (WordAt EWsAt EWAt)

public section

section
variable [Labels]

theorem flag_eval {E : Env} {t : Nat}
    (h : E.load 0 20 4 = BitVec.ofInt 64 (Int.ofBytes (flagBytes t))) (ht : t < 2) :
    (SBool.bit .W32 (.load 0 20 4) 0).eval E = (t == 1) := by
  simp only [SBool.eval, Sym.eval, h]
  interval_cases t <;> decide

/-- `(c0 + c1·y)·y`'s limb `1`, as `b1` computes it from the frame's words. -/
theorem monoY_eval {E : Env} {a : EW} (h24 : E.load 0 24 8 = a.c0.toBitVec)
    (h32 : E.load 0 32 8 = a.c1.toBitVec) : monoY.eval E = a.timesY.c1.toBitVec := by
  show BinOp.apply .eor .W64 (BinOp.apply .eor .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 27)
    (UnOp.apply (.shift .ASR 63) .W64 (E.load 0 32 8))) (UnOp.apply (.shift .LSL 1) .W64
      (E.load 0 32 8))) (E.load 0 24 8) = _
  rw [EWSquare.timesX_apply, eor_apply, h24, h32]
  show _ = (a.c0 ^^^ mulX a.c1).toBitVec
  rw [UInt64.toBitVec_xor, mulX_toBitVec, BitVec.xor_comm]

/-- Frame bytes outside `[Lo, L)` kept by a block writing region 0 there. -/
theorem frame_kept {m0 st m : MachineData} {S : SState}
    (hm : Match (Arrays.frameEnv m0 st 272) S m) (hwf : (Arrays.frameEnv m0 st 272).WF) {Lo L : Nat}
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ Lo ≤ w.off ∧ w.off + w.n ≤ L) {p : BitVec 64}
    (hp : ¬((fb m0).toNat + Lo ≤ p.toNat ∧ p.toNat < (fb m0).toNat + L)) :
    m.dmem.get? p = st.dmem.get? p :=
  hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, hlo, hhi⟩ ↦ by
    obtain ⟨hr, hlo', hoff⟩ := hw w hw'
    rw [hr] at hb
    change some (fb m0, 272) = some (b, sz) at hb
    cases hb
    exact hp ⟨by omega, by omega⟩

/-- **A block writing the frame below the slots** keeps the body. -/
theorem body_of_frame {m0 st m : MachineData} {S : SState} (hpre : ScaledFillPre m0)
    (hb : B m0 st) (hm : Match (Arrays.frameEnv m0 st 272) S m) (hwf : (Arrays.frameEnv m0 st 272).WF)
    (hsp : S.sp = .ptr 0 0) {Lo L : Nat} (hL : L ≤ 176)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ Lo ≤ w.off ∧ w.off + w.n ≤ L) : B m0 m := by
  obtain ⟨hD, hFb, hap, hfbv, hsp0⟩ := geo hpre
  refine ⟨?_, fun p hp i hi ↦ ?_, fun r hr hn ↦ absurd (slots_all r hr) hn, fun p hp ↦ ?_,
    fun p h ↦ hm.kept hwf p (hb.kept p h)⟩
  · rw [hm.sp, hsp]
    show fb m0 + BitVec.ofInt 64 0 = _
    simp [stackBelow]
  · simp only [List.length_map, List.length_range] at hi
    have := slots_ok p hp
    have hi8 : i < 8 := by simpa using hi
    have h0 := hb.frame p hp i (by simpa using hi)
    rw [addr_add] at h0 ⊢
    have e := fbo_toNat hpre (m0 := m0) (j := p.1 + i) (by omega)
    rw [frame_kept hm hwf hw (by
      have e' : (m0.regs.SP.toBitVec - 272#64 + BitVec.ofNat 64 (p.1 + i)).toNat =
        (fb m0).toNat + (p.1 + i) := e
      rw [e']; omega)]
    exact h0
  · rw [frame_kept hm hwf hw fun h ↦ hp (Or.inr ?_)]
    · exact hb.same p hp
    · rw [NativeRustcArm.Sym.inRange_iff (stack_noWrap hpre.1),
        show scaledFillStack = 272 from rfl, NativeRustcVmArm.stackBelow_toNat hsp0]
      show m0.regs.SP.toNat - 272 ≤ p.toNat ∧ p.toNat < m0.regs.SP.toNat - 272 + 272
      omega

/-- A word of the frame kept by a block writing `[Lo, L)`. -/
theorem word_kept {m0 st m : MachineData} {S : SState} (hpre : ScaledFillPre m0)
    (hm : Match (Arrays.frameEnv m0 st 272) S m) (hwf : (Arrays.frameEnv m0 st 272).WF) {Lo L : Nat}
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ Lo ≤ w.off ∧ w.off + w.n ≤ L) {o : Nat}
    (ho : (o + 8 ≤ Lo ∨ L ≤ o) ∧ o + 8 ≤ 272)
    {w : UInt64} (h : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) w :=
  wordAt_congr h fun i hi ↦ frame_kept hm hwf hw (by rw [addr_add, fbo_toNat hpre (by omega)]; omega)

/-- The tables, kept by a block writing the frame only. -/
theorem tabs_kept {m0 st m : MachineData} {S : SState} (hpre : ScaledFillPre m0)
    (hm : Match (Arrays.frameEnv m0 st 272) S m) (hwf : (Arrays.frameEnv m0 st 272).WF) {Lo L : Nat}
    (hL : L ≤ 272) (hw : ∀ w ∈ S.mem, w.r = 0 ∧ Lo ≤ w.off ∧ w.off + w.n ≤ L) {j : Nat}
    (hj : j < 22) {xs : List EW} (hx : xs.length = 64) (h : EWsAt st.dmem (tab m0 j) xs) :
    EWsAt m.dmem (tab m0 j) xs := by
  obtain ⟨hD, hFb, hap, -, -⟩ := geo hpre
  have ht := tab_toNat hpre hj
  refine ewsAt_congr h fun x hx' ↦ frame_kept hm hwf hw ?_
  rw [hx] at hx'
  rw [toNat_add_ofNat (tab m0 j) x (by omega), ht]
  omega

theorem ld {m0 st : MachineData} {o : Nat} {w : UInt64}
    (h : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    (Sym.load 0 o 8).eval (Arrays.frameEnv m0 st 272) = w.toBitVec := by
  show (Arrays.frameEnv m0 st 272).load 0 o 8 = _
  rw [load8_eq]
  exact congrArg UInt64.toBitVec (NativeRustcVm.wordOf_of_wordAt h)

end

/-- `ScaledAt` from the tables' sizes and entries. -/
theorem scaledAt_of {d : DataMem} {p : BitVec 64} {T : Array (Array EW)} (hs : T.size = 22)
    (hz : ∀ j < 22, (T.getD j #[]).size = 64)
    (ht : ∀ j < 22, EWsAt d (p + BitVec.ofNat 64 (1024 * j)) (T.getD j #[]).toList) :
    NativeRustcVm.Field.ScaledAt d p ⟨T⟩ := by
  refine ⟨hs, fun j hj ↦ ?_⟩
  have hj' : j < 22 := hs ▸ hj
  have e : T.getD j #[] = T[j] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  exact ⟨e ▸ hz j hj', e ▸ ht j hj'⟩

theorem ofInt_ofNat' (n : Nat) : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := by simp

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by rw [b0]; exact List.cons_ne_nil _ _)
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by rw [b1]; exact List.cons_ne_nil _ _)
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by rw [b2]; exact List.cons_ne_nil _ _)
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by rw [b3]; exact List.cons_ne_nil _ _)
theorem hb5 (hp : Placed code k) : b5.IsInfixAt Host.prog (k + b5Offset) :=
  b5_in_code.trans hp.1 (by rw [b5]; exact List.cons_ne_nil _ _)
theorem hb6 (hp : Placed code k) : b6.IsInfixAt Host.prog (k + b6Offset) :=
  b6_in_code.trans hp.1 (by rw [b6]; exact List.cons_ne_nil _ _)

/-- **The entry**: at the first table's head. -/
theorem enter (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b4Offset) ∧ TInv m0 0 0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  obtain ⟨hwf, hm⟩ := entry_match (S := scaledFillStack) (F := 272) hpre.1 le_rfl (by decide)
  obtain ⟨x0, x2, x3, -, -, -, -⟩ := exits
  refine exec_then (hb0 hp) x0 hwf hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  refine exec_at (hb2 hp) x2 hwf (hpc1.trans (hp.label label_2_at)) hm1 fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (hb3 hp) x3 hwf (by rw [hpc2, Nat.add_assoc, b2_next]) hm2
    fun st3 hm3 hpc3 ↦ .done _ ⟨by simp only [PcOk] at hpc3; rw [hpc3, Nat.add_assoc, b3_next], ?_⟩
  obtain ⟨hsl, hmem, hsp, hr11, hr13, hr8, hr9⟩ := entry_facts
  obtain ⟨w8, wfl, w24, w32, w40⟩ := entry_words
  obtain ⟨w144, w152, w160, w168⟩ := entry_words2
  have wd := fun {o : Nat} {v : Sym} (ho : o + 8 ≤ 272)
      (hw : ∀ i < 8, findWrite 0 (o + i) entryOut.mem = some (v, i)) ↦
    wordAt_write hm3 (r := 0) (b := fb m0) rfl ho hw
  have hx0 : (Sym.reg .X0).eval (Arrays.frameEnv m0 m0 272) = dst m0 := rfl
  have htab : (Sym.bin .add .W64 (.reg .X0) (.lit 11264)).eval (Arrays.frameEnv m0 m0 272) = tab m0 11 := by
    show BinOp.apply .add .W64 (dst m0) (BitVec.ofNat 64 11264) = _
    simp only [BinOp.apply, low_W64, ext_W64]
  have a8 := wd (by omega) w8
  have a24 := wd (by omega) w24
  have a32 := wd (by omega) w32
  have a40 := wd (by omega) w40
  have a144 := wd (by omega) w144
  have a152 := wd (by omega) w152
  have a160 := wd (by omega) w160
  have a168 := wd (by omega) w168
  rw [htab] at a40 a160
  rw [hx0] at a144
  have afl := hm3.bytesAt_write (r := 0) (b := fb m0) (n := 4) rfl (by omega) wfl
  have hall : ∀ r ∈ calleeRegs, inSlots ScaledFill.slots r = true := by decide
  refine ⟨Body.of_entry hpre.1 (by decide) hm3 hsp hsl
      (fun r hr hn ↦ absurd (hall r hr) (by rw [hn]; decide)) hmem,
    ⟨?_, afl, a24, a32, a40, a144, a152, a160, a168⟩, by decide, by decide, ?_, ?_, ?_, ?_,
    fun j hj ↦ absurd hj (by omega), fun j hj ↦ absurd hj (by omega)⟩
  · rwa [show (Sym.ptr 0 144).eval (Arrays.frameEnv m0 m0 272) = fb m0 + BitVec.ofNat 64 144 from
      congrArg (fb m0 + ·) (ofInt_ofNat' 144)] at a8
  · show (st3.data.regs.getXReg .X11).toBitVec = _
    rw [hm3.regs .X11 _ hr11]
    exact (add_ofNat_zero _).symm
  · show (st3.data.regs.getXReg .X13).toBitVec = _
    rw [hm3.regs .X13 _ hr13]; rfl
  · apply UInt64.toBitVec_inj.mp
    show (st3.data.regs.getXReg .X8).toBitVec = _
    rw [hm3.regs .X8 _ hr8]; rfl
  · apply UInt64.toBitVec_inj.mp
    show (st3.data.regs.getXReg .X9).toBitVec = _
    rw [hm3.regs .X9 _ hr9]; rfl

/-- At a limb's end, in the frame's environment with its word at 8. -/
theorem sw_match {m0 : MachineData} (hpre : ScaledFillPre m0) {t kk : Nat} {st : MachineData}
    (hI : TInv m0 t kk st) :
    (Arrays.frameEnv m0 st 272).WF ∧ Match (Arrays.frameEnv m0 st 272) swS st := by
  obtain ⟨hwf, -⟩ := hI.body.exit_match hpre.1 (by decide) (by decide)
  refine ⟨hwf, match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hpre.1 (by decide) (by decide), trivial⟩
    ?_ ⟨hI.r13, trivial⟩ trivial trivial ⟨?_, trivial⟩⟩
  · show st.regs.SP.toBitVec = fb m0 + BitVec.ofInt 64 0
    rw [hI.body.sp]; simp [stackBelow]
  · show (Sym.load 0 8 8).eval (Arrays.frameEnv m0 st 272) = fb m0 + BitVec.ofInt 64 144
    rw [ld hI.loc.w8, UInt64.toBitVec_ofBitVec]
    exact congrArg (fb m0 + ·) (ofInt_ofNat' 144).symm

/-- **A limb's end, the next limb's head**: past limb `0`'s last table, at limb `1`'s first. -/
theorem switch (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (hI : TInv m0 0 11 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b4Offset) ∧ TInv m0 1 0 st'.data)
      st := by
  obtain ⟨hwf, hm⟩ := sw_match hpre hI
  have hb0 : (Arrays.frameEnv m0 st.data 272).base 0 = fb m0 := rfl
  have hm0 : (Arrays.frameEnv m0 st.data 272).mem0 = st.data.dmem := rfl
  obtain ⟨-, -, -, x5, x1, x2, x3⟩ := exits
  refine exec_at (hb5 hp) x5 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  refine exec_at (hb1 hp) x1 hwf (hpc1.trans (hp.label label_1_at)) hm1 fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [flag_eval (t := 0) (Env.load_of_bytesAt rfl (by rw [hb0, hm0]; exact hI.loc.flag))
    (by decide)] at hpc2
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (hb2 hp) x2 hwf (by rw [hpc2, Nat.add_assoc, b1_next]) hm2
    fun st3 hm3 hpc3 ↦ ?_
  simp only [PcOk, SBool.eval, CmpOp.apply, low_W64] at hpc3
  have e168 : ((Sym.load 0 168 8).eval (Arrays.frameEnv m0 st.data 272) ==
      (Sym.lit 0).eval (Arrays.frameEnv m0 st.data 272)) = false := by
    rw [ld hI.loc.w168]
    show ((11 : UInt64).toBitVec == BitVec.ofNat 64 0) = false
    decide
  rw [e168] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (hb3 hp) x3 hwf (by rw [hpc3, Nat.add_assoc, b2_next]) hm3
    fun st4 hm4 hpc4 ↦ .done _ ⟨by simp only [PcOk] at hpc4; rw [hpc4, Nat.add_assoc, b3_next], ?_⟩
  obtain ⟨hsp, hwr, hr11, hr13, hr8, hr9, w24, w32, wfl, w40⟩ := switch_facts
  have l24 := ld hI.loc.w24
  have l32 := ld hI.loc.w32
  have l160 := ld hI.loc.w160
  rw [UInt64.toBitVec_ofBitVec] at l160
  have hy := monoY_eval l24 l32
  have a24 := wordAt_write hm4 (r := 0) (b := fb m0) rfl (by omega) w24
  rw [l32, UInt64.ofBitVec_toBitVec] at a24
  have a32 := wordAt_write hm4 (r := 0) (b := fb m0) rfl (by omega) w32
  rw [hy, UInt64.ofBitVec_toBitVec] at a32
  have afl := hm4.bytesAt_write (r := 0) (b := fb m0) (n := 4) rfl (by omega) wfl
  have a40 := wordAt_write hm4 (r := 0) (b := fb m0) rfl (by omega) w40
  have e40 : (Sym.bin .add .W64 (.load 0 160 8) (.un (.shift .LSL 10) .W64 (.load 0 168 8))).eval
      (Arrays.frameEnv m0 st.data 272) = tab m0 (11 * 1 + 11) := by
    show BinOp.apply .add .W64 ((Sym.load 0 160 8).eval _)
      (UnOp.apply (.shift .LSL 10) .W64 ((Sym.load 0 168 8).eval _)) = _
    rw [l160, ld hI.loc.w168, lsl_apply,
      show (11 : UInt64).toBitVec <<< 10 = BitVec.ofNat 64 11264 by decide]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [addr_add]
  rw [e40] at a40
  refine ⟨body_of_frame hpre hI.body hm4 hwf hsp (by omega) hwr,
    ⟨word_kept hpre hm4 hwf hwr ⟨Or.inl (by omega), by omega⟩ hI.loc.w8, afl, a24, a32, a40,
      word_kept hpre hm4 hwf hwr ⟨Or.inr (by omega), by omega⟩ hI.loc.w144,
      word_kept hpre hm4 hwf hwr ⟨Or.inr (by omega), by omega⟩ hI.loc.w152,
      word_kept hpre hm4 hwf hwr ⟨Or.inr (by omega), by omega⟩ hI.loc.w160,
      word_kept hpre hm4 hwf hwr ⟨Or.inr (by omega), by omega⟩ hI.loc.w168⟩, by decide, by decide, ?_, ?_, ?_, ?_,
    fun j hj ↦ by rw [done_one_zero]; exact hI.sizes j (by omega), fun j hj ↦ ?_⟩
  · show (st4.data.regs.getXReg .X11).toBitVec = _
    rw [hm4.regs .X11 _ hr11, l160]
  · show (st4.data.regs.getXReg .X13).toBitVec = _
    rw [hm4.regs .X13 _ hr13]; rfl
  · apply UInt64.toBitVec_inj.mp
    show (st4.data.regs.getXReg .X8).toBitVec = _
    rw [hm4.regs .X8 _ hr8, l32]
    rfl
  · apply UInt64.toBitVec_inj.mp
    show (st4.data.regs.getXReg .X9).toBitVec = _
    rw [hm4.regs .X9 _ hr9, hy]
    rfl
  · rw [done_one_zero]
    exact tabs_kept hpre hm4 hwf (by omega) hwr (by omega)
      (by rw [Array.length_toList]; exact hI.sizes j (by omega)) (hI.tabs j (by omega))

/-- **The last limb's end**: the epilogue returns with the model's tables. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b5Offset)) (hI : TInv m0 1 11 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ ScaledFillPost m0 st'.data) st := by
  obtain ⟨hwf, hm⟩ := sw_match hpre hI
  have hb0 : (Arrays.frameEnv m0 st.data 272).base 0 = fb m0 := rfl
  have hm0 : (Arrays.frameEnv m0 st.data 272).mem0 = st.data.dmem := rfl
  obtain ⟨-, -, -, x5, x1, -, -⟩ := exits
  refine exec_at (hb5 hp) x5 hwf hpc hm fun st1 hm1 hpc1 ↦ ?_
  simp only [PcOk] at hpc1
  refine exec_at (hb1 hp) x1 hwf (hpc1.trans (hp.label label_1_at)) hm1 fun st2 hm2 hpc2 ↦ ?_
  simp only [PcOk] at hpc2
  rw [flag_eval (t := 1) (Env.load_of_bytesAt rfl (by rw [hb0, hm0]; exact hI.loc.flag))
    (by decide)] at hpc2
  simp only [Nat.reduceBEq, ↓reduceIte] at hpc2
  obtain ⟨hsp, hwr, -, -⟩ := end_facts
  have hb2 : B m0 st2.data := body_of_frame hpre hI.body hm2 hwf hsp (by omega) hwr
  obtain ⟨hres, hmem, hx6⟩ := b6_facts
  obtain ⟨hwf2, hm2'⟩ := hb2.exit_match hpre.1 (by decide) (by decide)
  refine exec_at (hb6 hp) hx6 hwf2 (hpc2.trans (hp.label label_5_at)) hm2' fun st3 hm3 hpc3 ↦ ?_
  obtain ⟨hsv, h30, hdm⟩ := hb2.saved hm3 hwf2 (by simp [ScaledFill.slots]) hres hmem
  simp only [PcOk] at hpc3
  refine .done _ ⟨by rw [hpc3]; simp only [retOf, h30], ?_, fun p hp ↦ ?_, hsv⟩
  · have hfill : Scaled.fill (r0 m0) = ⟨done m0 1 11⟩ := by
      simp only [Scaled.fill, done, mono_one, Nat.one_ne_zero, ↓reduceIte, limb_eq]
    show NativeRustcVm.Field.ScaledAt st3.data.dmem (dst m0) (Scaled.fill (r0 m0))
    rw [hfill, hdm]
    refine scaledAt_of (size_done _ (by decide) 11) (fun j hj ↦ hI.sizes j hj) fun j hj ↦ ?_
    exact tabs_kept hpre hm2 hwf (by omega) hwr hj
      (by rw [Array.length_toList]; exact hI.sizes j hj) (hI.tabs j hj)
  · rw [hdm]
    exact hb2.same p (by rwa [NativeRustcVm.Field.scaledBytes_val] at hp)

/-- A limb's tables, from its first table's head to past its last. -/
theorem limb_loop (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {t : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (hI : TInv m0 t 0 st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = Host.addrOf (k + b5Offset) ∧ TInv m0 t 11 st'.data) st := by
  refine Sym.loop (fun n st ↦ ∃ kk, 11 - kk = n ∧ kk < 11 ∧ st.pc = Host.addrOf (k + b4Offset) ∧
    TInv m0 t kk st.data) (fun n st ⟨kk, hn, hk, hpc, hI⟩ ↦ ?_) ⟨0, rfl, by decide, hpc, hI⟩
  refine Eventually.mono (table_step hp hpre hk hpc hI) fun st' h ↦ ?_
  rcases h with ⟨hlt, hpc', hI'⟩ | ⟨-, hpc', hI'⟩
  · exact Or.inr ⟨11 - (kk + 1), by omega, kk + 1, rfl, hlt, hpc', hI'⟩
  · exact Or.inl ⟨hpc', hI'⟩

/-- **`Scaled::fill` writes the model's tables.** -/
theorem scaledFill_spec (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost := by
  intro m0 hpre
  rw [show Labels.label NativeRustcVmArm.Vm.ScaledFill.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label entry_at]
  refine Eventually.bind (enter hp hpre) fun s1 ⟨hpc1, hI1⟩ ↦ ?_
  refine Eventually.bind (limb_loop hp hpre hpc1 hI1) fun s2 ⟨hpc2, hI2⟩ ↦ ?_
  refine Eventually.bind (switch hp hpre hpc2 hI2) fun s3 ⟨hpc3, hI3⟩ ↦ ?_
  refine Eventually.bind (limb_loop hp hpre hpc3 hI3) fun s4 ⟨hpc4, hI4⟩ ↦ ?_
  exact finish hp hpre hpc4 hI4

end

end NativeRustcVmArm.Field.ScaledFill

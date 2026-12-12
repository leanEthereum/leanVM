module

public import NativeRustcVmX64.Field.ScaledFill.Table
public import NativeRustcVmX64.Code.Vm.ScaledFill.Names

/-!
# `Scaled::fill` on x86-64

**`scaledFill_spec`**: rustc's `Scaled::fill(&mut self, r)`, placed anywhere in the program,
writes the model's `Scaled.fill r` (`ScaledFillPre`/`ScaledFillPost`). The entry (`b0`, `b2`,
`b3`, `enter`) pushes the six callee-saved registers, stores `r`, the limb flag and the two
limbs' tables and counts in its frame and reaches the first table with the power `r`
(`TInv 0 0`). Each table (`table_step`) writes a window; after a limb's eleventh (`b7`, `b1`) the
monomial is multiplied by `y` and the flag tested: after limb `0` the next limb's head (`b2`,
`b3`, `switch`), after limb `1` the epilogue (`b8`, `finish`).
-/

namespace NativeRustcVmX64.Field.ScaledFill

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Vm.ScaledFill
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays NativeRustcVmX64.Field.Lin
open NativeRustcVm (WordAt EWsAt EWAt)

public section

section
variable [Labels]

theorem flagC_eval {E : Env} {t : Nat}
    (h : E.load 0 24 1 = BitVec.ofInt 64 (Int.ofBytes [UInt8.ofNat t])) (ht : t < 2) :
    flagC.eval E = (t == 1) := by
  simp only [flagC, SBool.eval, Sym.eval, h]
  interval_cases t <;> decide

omit [Labels] in
theorem byte_zero : (List.range 1).map (byteOf (BitVec.ofNat 64 0)) = [UInt8.ofNat 0] := by
  decide

omit [Labels] in
theorem byte_one {x : BitVec 64} (h : x.toNat % 256 = 1) :
    (List.range 1).map (byteOf x) = [UInt8.ofNat 1] := by
  show [byteOf x 0] = _
  congr 1
  apply UInt8.toNat_inj.mp
  simp only [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one, UInt8.toNat_ofNat']
  simp [h]

/-- `(c0 + c1·y)·y`'s limb `1`, as `b1` computes it from the frame's words. -/
theorem monoY_eval {E : Env} {a : EW} (h8 : E.load 0 8 8 = a.c0.toBitVec)
    (h16 : E.load 0 16 8 = a.c1.toBitVec) : monoY.eval E = a.timesY.c1.toBitVec := by
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .add .W64 (E.load 0 16 8)
    (E.load 0 16 8)) (E.load 0 8 8)) (BinOp.apply .and .W32 (BinOp.apply .sar .W64
      (E.load 0 16 8) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 27)) = _
  have hx := EWSquare.timesX_apply (E.load 0 16 8)
  rw [xor_apply] at hx
  rw [xor_apply, xor_apply, BitVec.xor_assoc, BitVec.xor_comm (E.load 0 8 8), ← BitVec.xor_assoc,
    hx, h8, h16]
  show _ = (a.c0 ^^^ mulX a.c1).toBitVec
  rw [UInt64.toBitVec_xor, mulX_toBitVec, BitVec.xor_comm]

/-- Frame bytes from `L` up kept by a block writing region 0 below `L`. -/
theorem frame_kept {m0 st m : MachineData} {S : SState}
    (hm : Match (frameEnv m0 st 176) S m) (hwf : (frameEnv m0 st 176).WF) {L : Nat}
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L) {p : BitVec 64}
    (hp : ¬((fb m0).toNat ≤ p.toNat ∧ p.toNat < (fb m0).toNat + L)) :
    m.dmem.get? p = st.dmem.get? p :=
  hm.get?_mem0 hwf fun ⟨w, hw', b, sz, hb, hlo, hhi⟩ ↦ by
    obtain ⟨hr, hoff⟩ := hw w hw'
    rw [hr] at hb
    change some (fb m0, 184) = some (b, sz) at hb
    cases hb
    exact hp ⟨by omega, by omega⟩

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

variable [Host] {k : Nat}

theorem hb0 (hp : Placed code k) : b0.IsInfixAt Host.prog (k + b0Offset) :=
  b0_in_code.trans hp.1 (by simp [b0])
theorem hb1 (hp : Placed code k) : b1.IsInfixAt Host.prog (k + b1Offset) :=
  b1_in_code.trans hp.1 (by simp [b1])
theorem hb2 (hp : Placed code k) : b2.IsInfixAt Host.prog (k + b2Offset) :=
  b2_in_code.trans hp.1 (by simp [b2])
theorem hb3 (hp : Placed code k) : b3.IsInfixAt Host.prog (k + b3Offset) :=
  b3_in_code.trans hp.1 (by simp [b3])
theorem hb8 (hp : Placed code k) : b8.IsInfixAt Host.prog (k + b8Offset) :=
  b8_in_code.trans hp.1 (by simp [b8])

/-- **The entry**: at the first table's head. -/
theorem enter (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b4Offset) ∧ TInv m0 0 0 st.data)
      ⟨m0, Host.addrOf (k + b0Offset)⟩ := by
  obtain ⟨hD, hFb, hap⟩ := geo hpre
  have hS : StackOk m0 176 := hpre.1
  have hwf := frame_wf (m := m0) (F := 176) (vars := fun _ ↦ 0) (ret := 0) hS fun _ h ↦ h
  have hm : Match (frameEnv m0 m0 176) (frameS 176) m0 := match_frame
  obtain ⟨x0, x2, x3, -, -, -, -⟩ := exits
  refine exec_then (hb0 hp) e0.run hwf (by rw [x0]; nofun) hm fun st1 hm1 hpc1 ↦ ?_
  rw [x0] at hpc1
  simp only [PcOk] at hpc1
  refine exec_at (hb2 hp) e2.run hwf (by rw [x2]; nofun) (hpc1.trans (hp.label label_1_at)) hm1
    fun st2 hm2 hpc2 ↦ ?_
  rw [x2] at hpc2
  simp only [PcOk, SBool.eval, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (hb3 hp) e3.run hwf (by rw [x3]; nofun) (by rw [hpc2, Nat.add_assoc, b2_next])
    hm2 fun st3 hm3 hpc3 ↦ .done _ ⟨?_, ?_⟩
  · rw [x3] at hpc3
    simp only [PcOk] at hpc3
    rw [hpc3, Nat.add_assoc, b3_next]
  obtain ⟨hsl, hmem, hsp, hr8, hr15, hsi, hdx⟩ := entry_facts
  obtain ⟨w8, w16, w24, w32, w96, w104, w112, w120⟩ := entry_words
  have wd := fun {o : Nat} {v : Sym} (ho : o + 8 ≤ 184)
      (hw : ∀ i < 8, findWrite 0 (o + i) entryOut.mem = some (v, i)) ↦
    wordAt_of_write hm3 (r := 0) (b := fb m0) rfl ho hw
  have a8 := wd (by omega) w8
  have a16 := wd (by omega) w16
  have a96 := wd (by omega) w96
  have a104 := wd (by omega) w104
  have a120 := wd (by omega) w120
  refine ⟨Body.of_entry hpre.1 le_rfl hm3 hsp hsl (by rw [freeRegs_slots]; intro r h; cases h)
      hmem, ⟨a8, a16, ?_, ?_, a96, a104, ?_, a120⟩, by decide, by decide, ?_, ?_, ?_, ?_, fun j hj ↦ absurd hj (by omega),
      fun j hj ↦ absurd hj (by omega)⟩
  · have a := hm3.bytesAt_write (r := 0) (n := 1) rfl (by omega) fun i hi ↦ w24 i (by omega)
    rwa [show (Sym.lit 0).eval (frameEnv m0 m0 176) = BitVec.ofNat 64 0 from rfl, byte_zero] at a
  · have a := wd (by omega) w32
    rwa [eval_add, eval_reg, eval_lit] at a
  · have a := wd (by omega) w112
    have e : (Sym.bin .add .W64 (.lit 11264) (.reg .rdi)).eval (frameEnv m0 m0 176) = tab m0 11 := by
      rw [eval_add, eval_reg, eval_lit, BitVec.add_comm]
      rfl
    rw [e] at a
    exact a
  · show st3.data.regs.get64 .r8 = _
    rw [hm3.regs .r8 _ hr8, eval_reg]
    exact (add_ofNat_zero _).symm
  · show st3.data.regs.get64 .r15 = _
    rw [hm3.regs .r15 _ hr15, eval_add, eval_reg, eval_lit]
    show _ = dst m0 + BitVec.ofNat 64 0 + _
    rw [add_ofNat_zero]
    rfl
  · show st3.data.regs.get64 .rsi = _
    rw [hm3.regs .rsi _ hsi, eval_reg]
    exact (UInt64.toBitVec_ofBitVec _).symm
  · show st3.data.regs.get64 .rdx = _
    rw [hm3.regs .rdx _ hdx, eval_reg]
    exact (UInt64.toBitVec_ofBitVec _).symm


/-- A word of the frame's table descriptors, kept by a block writing the frame below 40. -/
theorem desc_kept {m0 st m : MachineData} {S : SState} (hpre : ScaledFillPre m0)
    (hm : Match (frameEnv m0 st 176) S m) (hwf : (frameEnv m0 st 176).WF)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 40) {o : Nat} (ho : 40 ≤ o ∧ o + 8 ≤ 184)
    {w : UInt64} (h : WordAt st.dmem (fb m0 + BitVec.ofNat 64 o) w) :
    WordAt m.dmem (fb m0 + BitVec.ofNat 64 o) w :=
  wordAt_congr h fun i hi ↦ frame_kept hm hwf hw (by rw [addr_add, fbo_toNat hpre (by omega)]; omega)

/-- The tables, kept by a block writing the frame only. -/
theorem tabs_kept {m0 st m : MachineData} {S : SState} (hpre : ScaledFillPre m0)
    (hm : Match (frameEnv m0 st 176) S m) (hwf : (frameEnv m0 st 176).WF) {L : Nat} (hL : L ≤ 184)
    (hw : ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L) {j : Nat} (hj : j < 22) {xs : List EW}
    (hx : xs.length = 64) (h : EWsAt st.dmem (tab m0 j) xs) : EWsAt m.dmem (tab m0 j) xs := by
  obtain ⟨hD, hFb, hap⟩ := geo hpre
  have ht := tab_toNat hpre hj
  refine ewsAt_congr h fun x hx' ↦ frame_kept hm hwf hw ?_
  rw [hx] at hx'
  rw [toNat_add_ofNat (tab m0 j) x (by omega), ht]
  omega

/-- **A limb's end, the next limb's head**: past limb `0`'s last table, at limb `1`'s first. -/
theorem switch (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hI : TInv m0 0 11 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + b4Offset) ∧ TInv m0 1 0 st'.data)
      st := by
  have hwf : (frameEnv m0 st.data 176).WF := hI.body.wf (vars := fun _ ↦ 0) (ret := 0) hpre.1 le_rfl
  have hm : Match (frameEnv m0 st.data 176) (midS 176) st.data := hI.body.mid_match
  have hb0 : (frameEnv m0 st.data 176).base 0 = fb m0 := rfl
  have hm0 : (frameEnv m0 st.data 176).mem0 = st.data.dmem := rfl
  have ld : ∀ {o : Nat} {w : UInt64}, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 o) w →
      (Sym.load 0 o 8).eval (frameEnv m0 st.data 176) = w.toBitVec := fun h ↦ by
    rw [eval_load, load_word (r := 0) (by rw [hb0, hm0]; exact h)]
  obtain ⟨-, -, -, x7, x1, x2, x3⟩ := exits
  refine exec_at (hb7 hp) s7.run hwf (by rw [x7]; nofun) hpc hm fun st1 hm1 hpc1 ↦ ?_
  rw [x7] at hpc1
  simp only [PcOk] at hpc1
  refine exec_at (hb1 hp) s1.run hwf (by rw [x1]; nofun) (hpc1.trans (hp.label label_6_at)) hm1
    fun st2 hm2 hpc2 ↦ ?_
  rw [x1] at hpc2
  simp only [PcOk] at hpc2
  rw [flagC_eval (t := 0) (Env.load_of_bytesAt rfl (by rw [hb0, hm0]; exact hI.loc.flag))
    (by decide)] at hpc2
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at hpc2
  refine exec_at (hb2 hp) s2.run hwf (by rw [x2]; nofun) (by rw [hpc2, Nat.add_assoc, b1_next])
    hm2 fun st3 hm3 hpc3 ↦ ?_
  rw [x2] at hpc3
  simp only [PcOk] at hpc3
  rw [eval_test, ld hI.loc.w120,
    show ((11 : UInt64).toBitVec == BitVec.ofNat 64 0) = false by decide] at hpc3
  simp only [Bool.false_eq_true, ↓reduceIte] at hpc3
  refine exec_at (hb3 hp) s3.run hwf (by rw [x3]; nofun) (by rw [hpc3, Nat.add_assoc, b2_next])
    hm3 fun st4 hm4 hpc4 ↦ .done _ ⟨?_, ?_⟩
  · rw [x3] at hpc4
    simp only [PcOk] at hpc4
    rw [hpc4, Nat.add_assoc, b3_next]
  obtain ⟨hwr, hsp, hr8, hr15, hsi, hdx, w8, w16, w24, w32⟩ := switch_facts
  have l8 := ld hI.loc.w8
  have l16 := ld hI.loc.w16
  have l112 := ld hI.loc.w112
  rw [UInt64.toBitVec_ofBitVec] at l112
  have hy := monoY_eval l8 l16
  have a8 := wordAt_of_write hm4 (r := 0) (b := fb m0) rfl (by omega) w8
  rw [l16, UInt64.ofBitVec_toBitVec] at a8
  have a16 := wordAt_of_write hm4 (r := 0) (b := fb m0) rfl (by omega) w16
  rw [hy, UInt64.ofBitVec_toBitVec] at a16
  have a24 := hm4.bytesAt_write (r := 0) (n := 1) rfl (by omega) fun i hi ↦ w24 i (by omega)
  have e24 : (List.range 1).map (byteOf ((Sym.bin .merge .W8 monoY (.lit 1)).eval
      (frameEnv m0 st.data 176))) = [UInt8.ofNat 1] :=
    byte_one (merge_one_mod (monoY.eval (frameEnv m0 st.data 176)))
  rw [e24] at a24
  have a32 := wordAt_of_write hm4 (r := 0) (b := fb m0) rfl (by omega) w32
  have e32 : (Sym.bin .add .W64 (.load 0 112 8) (.bin .shl .W64 (.load 0 120 8) (.lit 10))).eval
      (frameEnv m0 st.data 176) = tab m0 (11 * 1 + 11) := by
    rw [eval_add, eval_shl_lit _ (by decide), l112, ld hI.loc.w120,
      show (11 : UInt64).toBitVec <<< 10 = BitVec.ofNat 64 11264 by decide, addr_add]
  rw [e32] at a32
  refine ⟨Body.of_frame hI.body hpre.1 le_rfl hwf hm hm4 (by rw [freeRegs_slots]; exact switch_keeps)
      hwr (by omega) fun p hp ↦ ⟨by have := slots_ok p hp; omega, (slots_ok p hp).2⟩,
    ⟨a8, a16, a24, a32, desc_kept hpre hm4 hwf hwr (by omega) hI.loc.w96,
      desc_kept hpre hm4 hwf hwr (by omega) hI.loc.w104,
      desc_kept hpre hm4 hwf hwr (by omega) hI.loc.w112,
      desc_kept hpre hm4 hwf hwr (by omega) hI.loc.w120⟩, by decide, by decide, ?_, ?_, ?_, ?_,
    fun j hj ↦ by rw [done_one_zero]; exact hI.sizes j (by omega), fun j hj ↦ ?_⟩
  · show st4.data.regs.get64 .r8 = _
    rw [hm4.regs .r8 _ hr8, l112]
  · show st4.data.regs.get64 .r15 = _
    rw [hm4.regs .r15 _ hr15, eval_add, l112, eval_lit]
  · show st4.data.regs.get64 .rsi = _
    rw [hm4.regs .rsi _ hsi, l16]
    rfl
  · show st4.data.regs.get64 .rdx = _
    rw [hm4.regs .rdx _ hdx, hy]
    rfl
  · rw [done_one_zero]
    exact tabs_kept hpre hm4 hwf (by omega) hwr (by omega)
      (by rw [Array.length_toList]; exact hI.sizes j (by omega)) (hI.tabs j (by omega))

/-- **The last limb's end**: the epilogue returns with the model's tables. -/
theorem finish (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b7Offset)) (hI : TInv m0 1 11 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ScaledFillPost m0 st'.data) st := by
  have hwf : (frameEnv m0 st.data 176).WF := hI.body.wf (vars := fun _ ↦ 0) (ret := 0) hpre.1 le_rfl
  have hm : Match (frameEnv m0 st.data 176) (midS 176) st.data := hI.body.mid_match
  have hb0 : (frameEnv m0 st.data 176).base 0 = fb m0 := rfl
  have hm0 : (frameEnv m0 st.data 176).mem0 = st.data.dmem := rfl
  obtain ⟨-, -, -, x7, x1, -, -⟩ := exits
  refine exec_at (hb7 hp) s7.run hwf (by rw [x7]; nofun) hpc hm fun st1 hm1 hpc1 ↦ ?_
  rw [x7] at hpc1
  simp only [PcOk] at hpc1
  refine exec_at (hb1 hp) s1.run hwf (by rw [x1]; nofun) (hpc1.trans (hp.label label_6_at)) hm1
    fun st2 hm2 hpc2 ↦ ?_
  rw [x1] at hpc2
  simp only [PcOk] at hpc2
  rw [flagC_eval (t := 1) (Env.load_of_bytesAt rfl (by rw [hb0, hm0]; exact hI.loc.flag))
    (by decide)] at hpc2
  simp only [Nat.reduceBEq, ↓reduceIte] at hpc2
  obtain ⟨hwr, hk2⟩ := end_facts
  have hbody : B m0 st2.data := Body.of_frame hI.body hpre.1 le_rfl hwf hm hm2
    (by rw [freeRegs_slots]; exact hk2) hwr (by omega)
    fun p hp ↦ ⟨by have := slots_ok p hp; omega, (slots_ok p hp).2⟩
  obtain ⟨hres, hmem, hx8⟩ := b8_facts
  refine exec_at (hb8 hp) s8.run (hbody.wf (vars := fun _ ↦ 0) (ret := 0) hpre.1 le_rfl)
    (by rw [hx8]; nofun) (hpc2.trans (hp.label label_7_at)) hbody.mid_match fun st3 hm3 hpc3 ↦ ?_
  rw [hx8] at hpc3
  obtain ⟨hpc', hrsp, hdm, hsv⟩ := hbody.done hpre.1 le_rfl hm3 hpc3 hres hmem
    (ret_not_in hpre.1 hpre.2.1.2 hpre.2.2)
  refine .done _ ⟨hpc', hrsp, ?_, fun p hp ↦ by rw [hdm]; exact hbody.same p hp, hsv⟩
  have hfill : Scaled.fill (r0 m0) = ⟨done m0 1 11⟩ := by
    simp only [Scaled.fill, done, mono_one, Nat.one_ne_zero, ↓reduceIte, limb_eq]
  show NativeRustcVm.Field.ScaledAt st3.data.dmem (dst m0) (Scaled.fill (r0 m0))
  rw [hfill, hdm]
  refine scaledAt_of (size_done _ (by decide) 11) (fun j hj ↦ hI.sizes j hj) fun j hj ↦ ?_
  exact tabs_kept hpre hm2 hwf (by omega) hwr hj
    (by rw [Array.length_toList]; exact hI.sizes j hj) (hI.tabs j hj)

/-- A limb's tables, from its first table's head to past its last. -/
theorem limb_loop (hp : Placed code k) {m0 : MachineData} (hpre : ScaledFillPre m0) {t : Nat}
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset)) (hI : TInv m0 t 0 st.data) :
    Eventually (step1 Host.exe)
      (fun st' ↦ st'.pc = Host.addrOf (k + b7Offset) ∧ TInv m0 t 11 st'.data) st := by
  refine Sym.loop (fun n st ↦ ∃ kk, 11 - kk = n ∧ kk < 11 ∧ st.pc = Host.addrOf (k + b4Offset) ∧
    TInv m0 t kk st.data) (fun n st ⟨kk, hn, hk, hpc, hI⟩ ↦ ?_) ⟨0, rfl, by decide, hpc, hI⟩
  refine Eventually.mono (table_step hp hpre hk hpc hI) fun st' h ↦ ?_
  rcases h with ⟨hlt, hpc', hI'⟩ | ⟨-, hpc', hI'⟩
  · exact Or.inr ⟨11 - (kk + 1), by omega, kk + 1, rfl, hlt, hpc', hI'⟩
  · exact Or.inl ⟨hpc', hI'⟩

/-- **`Scaled::fill` writes the model's tables.** -/
theorem scaledFill_spec (hp : Placed code k) :
    Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre ScaledFillPost := by
  intro m0 hpre
  rw [show Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label entry_at]
  refine Eventually.bind (enter hp hpre) fun s1 ⟨hpc1, hI1⟩ ↦ ?_
  refine Eventually.bind (limb_loop hp hpre hpc1 hI1) fun s2 ⟨hpc2, hI2⟩ ↦ ?_
  refine Eventually.bind (switch hp hpre hpc2 hI2) fun s3 ⟨hpc3, hI3⟩ ↦ ?_
  refine Eventually.bind (limb_loop hp hpre hpc3 hI3) fun s4 ⟨hpc4, hI4⟩ ↦ ?_
  exact finish hp hpre hpc4 hI4

end

end NativeRustcVmX64.Field.ScaledFill

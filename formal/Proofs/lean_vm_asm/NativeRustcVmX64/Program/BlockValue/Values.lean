module

public import NativeRustcVmX64.Program.BlockValue.Pos
public import Bridge.NativeRustcVmX64.Code.Vm.Kmul.Names
public meta import NativeRustcVmX64.Program.BlockValue.Basic

/-!
# `block_value`: a block's values (x86-64)

At the loop's head `b3`, value `i` of the block's `cnt`, the cursor `a`, the block's value so far
`B` (`I5`): `b3`, `b4` read the value and move the cursor past it, `b5` reads its count of
positions; their sum (`b6` and `posLoop`, or `b13` when there are none); `b14`–`b16` multiply it
by the value (three calls of `kmul`, `EW::scale`), `b17` adds the product to `B` and comes back to
`b3` while values are left (`valStep`), else `b18` goes to `b22` (`valLoop`): the model's
`valuesSum`.
-/

namespace NativeRustcVmX64.Program.BlockValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Ring NativeVm.Model
open NativeRustcVmX64.Vm.ProgramBlockValue
open NativeRustcVmX64.Transcript (after)
open NativeRustcVm (wordOf ewOf WordAt EWAt)

@[expose] public section

/-- The values at the loop's head. -/
def s5 (cnt i a : Nat) (B : EW) : St :=
  { a := .ofNat 64 a, cnt := .ofNat 64 cnt, i := .ofNat 64 i, b0 := B.c0.toBitVec,
    b1 := B.c1.toBitVec, b2 := B.c2.toBitVec }

/-- The values after a value's product: its limbs `p0`, `p1`, `p2`, the values done plus one. -/
def s14 (c : Cx) (a : Nat) (S : EW) (p0 p1 p2 : BitVec 64) : St :=
  { s13 c a 0 S with r6 := p0, r7 := p1, r30 := p2, a1 := .ofNat 64 (c.i + 1) }

/-- After `b4`: the value `v` read, the cursor past it. -/
def s4 (cnt i a : Nat) (B : EW) (v : UInt64) : St :=
  { s5 cnt i a B with v := v.toBitVec, a1 := .ofNat 64 (a + 1) }

/-- At the loop's head: value `i` of `cnt` next, from the cursor `a`. -/
def I5 (m0 : MachineData) (cnt i a : Nat) (B : EW) (m : MachineData) : Prop :=
  WordAt m.dmem (cA m0) a.toUInt64 ∧ a ≤ wN m0 ∧ i < cnt ∧ cnt < 2 ^ 64 ∧
    res m0 = (prog m0).valuesSum (lowOf m0) (cnt - i) a B

end

public section

variable {m0 : MachineData}

theorem ofNat_toNat (w : UInt64) : BitVec.ofNat 64 w.toNat = w.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, UInt64.toNat_toBitVec, Nat.mod_eq_of_lt w.toNat_lt]

/-- `b17`'s sum: the block's value plus the value times the sum (`EW.scale`). -/
theorem add_scale (B S : EW) (v : UInt64) :
    ewArg (B.c0.toBitVec ^^^ (kmul v S.c0).toBitVec) (B.c1.toBitVec ^^^ (kmul v S.c1).toBitVec)
      (B.c2.toBitVec ^^^ (kmul v S.c2).toBitVec) =
      B + EW.scale v S := rfl

variable [Host] {k : Nat}

private theorem prodPair (hp : Placed code k) (h : ProgramBlockValuePre m0)
    (hkmul : Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {c : Cx} {a : Nat} {S : EW} {st : MachineState}
    (hA : At m0 144 NB k b14Offset (rs0 m0) wr t11 (vv m0 (s13 c a 0 S)) (I11 m0 c a S) st) :
    Eventually (step1 Host.exe) (At m0 144 NB k b16Offset (rs0 m0) wr t16
      (vv m0 (s14 c a S (kmul c.v S.c0).toBitVec (kmul c.v S.c1).toBitVec 0))
      (I11 m0 c a S)) st := by
  obtain ⟨hdi14, hsi14, hdi15, hsi15, _, _, hdx15, hdx16, _, hax15, hax16, _⟩ := f_kmulArgs
  have hst : 144 + kmulStack ≤ NB := by native_decide
  refine (cstep hp hkmul hst (lay0 h) b14_in_code (by simp [b14]) b14_next f_b14
    (vals' := vv m0 (s14 c a S (kmul c.v S.c0).toBitVec 0 0))
    (I' := I11 m0 c a S) (fun _ _ _ _ _ _ h ↦ h) (fun _ _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
    (fun _ _ _ _ ↦ by wv; simp only [Sym.eval, envS_vars, vv, s13, s14, add_ofNat])
    (fun _ _ _ i hi mc m' hm hq ↦ ?_) (fun _ _ _ i hi ↦ by rw [hdx15] at hi; cases hi)
    rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
    (fun m mc m' _ hI ⟨_, hm⟩ hsp hq ↦ ⟨cell_callee h hsp hst hq.2.1
      (cell_keep hm rfl nc_b14 hI.1), hI.2⟩) hA).bind fun st1 h1 ↦ ?_
  · rw [hax15] at hi
    cases hi
    have e1 : reg mc .rdi = c.v.toBitVec := hm.regs .rdi _ hdi14
    have e2 : reg mc .rsi = S.c0.toBitVec := hm.regs .rsi _ hsi14
    rw [hq.1, e1, e2]
    rfl
  refine cstep hp hkmul hst (lay0 h) b15_in_code (by simp [b15]) b15_next f_b15
    (vals' := vv m0 (s14 c a S (kmul c.v S.c0).toBitVec (kmul c.v S.c1).toBitVec 0))
    (I' := I11 m0 c a S) (fun _ _ _ _ _ _ h ↦ h) (fun _ _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
    (fun _ _ _ _ ↦ by wv)
    (fun _ _ _ i hi mc m' hm hq ↦ ?_) (fun _ _ _ i hi ↦ by rw [hdx16] at hi; cases hi)
    rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
    (fun m mc m' _ hI ⟨_, hm⟩ hsp hq ↦ ⟨cell_callee h hsp hst hq.2.1
      (cell_keep hm rfl nc_b15 hI.1), hI.2⟩) h1
  · rw [hax16] at hi
    cases hi
    have e1 : reg mc .rdi = c.v.toBitVec := hm.regs .rdi _ hdi15
    have e2 : reg mc .rsi = S.c1.toBitVec := hm.regs .rsi _ hsi15
    rw [hq.1, e1, e2]
    rfl

/-- **A value's product** (`b14`–`b17`): back at `b3` with the next value, or to `b22`. -/
theorem prodStep (hp : Placed code k) (h : ProgramBlockValuePre m0)
    (hkmul : Spec (Labels.label NativeRustcVmX64.Vm.Kmul.entryLabel) KmulPre KmulPost)
    {c : Cx} (hic : c.i < c.cnt) (hc64 : c.cnt < 2 ^ 64) {a : Nat} {S : EW} {st : MachineState}
    (hA : At m0 144 NB k b14Offset (rs0 m0) wr t11 (vv m0 (s13 c a 0 S)) (I11 m0 c a S) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨
      (c.i + 1 < c.cnt ∧ At m0 144 NB k b3Offset (rs0 m0) wr t5
        (vv m0 (s5 c.cnt (c.i + 1) a (c.B + EW.scale c.v S)))
        (I5 m0 c.cnt (c.i + 1) a (c.B + EW.scale c.v S)) st')) st := by
  obtain ⟨_, _, _, _, hdi16, hsi16, _, _, hdx17, _, _, hax17⟩ := f_kmulArgs
  have hst : 144 + kmulStack ≤ NB := by native_decide
  refine (prodPair hp h hkmul hA).bind fun st2 h2 ↦ ?_
  refine (cstep hp hkmul hst (lay0 h) b16_in_code (by simp [b16]) b16_next f_b16
    (vals' := vv m0 (s14 c a S (kmul c.v S.c0).toBitVec (kmul c.v S.c1).toBitVec
      (kmul c.v S.c2).toBitVec))
    (I' := I11 m0 c a S) (fun _ _ _ _ _ _ h ↦ h) (fun _ _ hq ↦ ⟨hq.2.1, hq.2.2⟩)
    (fun _ _ _ _ ↦ by wv)
    (fun _ _ _ i hi mc m' hm hq ↦ ?_) (fun _ _ _ i hi ↦ by rw [hdx17] at hi; cases hi)
    rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
    (fun m mc m' _ hI ⟨_, hm⟩ hsp hq ↦ ⟨cell_callee h hsp hst hq.2.1
      (cell_keep hm rfl nc_b16 hI.1), hI.2⟩) h2).bind fun st3 h3 ↦ ?_
  · rw [hax17] at hi
    cases hi
    have e1 : reg mc .rdi = c.v.toBitVec := hm.regs .rdi _ hdi16
    have e2 : reg mc .rsi = S.c2.toBitVec := hm.regs .rsi _ hsi16
    rw [hq.1, e1, e2]
    rfl
  refine (jcond hp (lay0 h) b17_in_code (by simp [b17]) b17_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_5_at) f_b17
    (vals' := vv m0 (s5 c.cnt (c.i + 1) a (c.B + EW.scale c.v S)))
    (I' := fun m ↦ WordAt m.dmem (cA m0) a.toUInt64 ∧ a ≤ wN m0 ∧
      res m0 = (prog m0).valuesSum (lowOf m0) (c.cnt - (c.i + 1)) a (c.B + EW.scale c.v S))
    (b := decide ¬(c.i + 1 = c.cnt)) (fun _ _ _ ↦ ?_) (fun _ _ _ _ ↦ ?_) rfl rfl rfl
    (fun _ _ ↦ alB_ok) rfl (fun m m' _ hI hm ↦ ?_) h3).bind fun st4 h4 ↦ ?_
  · simp only [SBool.eval, Sym.eval, envS_vars, vv, s14, s13, eq_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc64, decide_not]
  · wv
  · obtain ⟨hc, ha, hr⟩ := hI
    refine ⟨cell_keep hm rfl nc_b17 hc, ha, ?_⟩
    rw [hr]
    unfold cont
    rw [show c.cnt - c.i - 1 = c.cnt - (c.i + 1) by omega]
  by_cases hlast : c.i + 1 = c.cnt
  · rw [ite_df (not_not.mpr hlast)] at h4
    refine ((jjump hp (lay0 h) b18_in_code (by simp [b18])
      (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_3_at) f_b18
      (vals' := vv m0 (s5 c.cnt (c.i + 1) a (c.B + EW.scale c.v S)))
      (I' := fun m ↦ res m0 = some (ewArg (s5 c.cnt (c.i + 1) a (c.B + EW.scale c.v S)).b0
        (s5 c.cnt (c.i + 1) a (c.B + EW.scale c.v S)).b1
        (s5 c.cnt (c.i + 1) a (c.B + EW.scale c.v S)).b2, a) ∧ WordAt m.dmem (cA m0) a.toUInt64)
      (fun _ _ _ _ ↦ by wv) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
      (fun m m' _ hI hm ↦ ⟨?_, cell_keep hm rfl nc_b18 hI.1⟩) h4).bind
      fun st5 h5 ↦ done21 hp h h5).mono fun _ g ↦ .inl g
    rw [hI.2.2, ← hlast, Nat.sub_self, valuesSum_zero]
    rfl
  · rw [ite_dt hlast] at h4
    exact .done _ (.inr ⟨by omega, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, by omega, hc64,
      h4.2.2.2.2⟩)


private theorem finishPositions (hp : Placed code k) (h : ProgramBlockValuePre m0) {c : Cx}
    {a : Nat} {lw : UInt64} (ha : a ≤ wN m0) {st : MachineState}
    (h6 : At m0 144 NB k (if decide (lw.toNat = 0) = true then b13Offset else b6Offset)
      (rs0 m0) wr t6' (vv m0 (s13 c a lw.toNat 0))
      (fun m ↦ WordAt m.dmem (cA m0) a.toUInt64 ∧
        res m0 = ((prog m0).positionsSum (lowOf m0) lw.toNat a 0).bind (cont m0 c)) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨ ∃ a' S,
      At m0 144 NB k b14Offset (rs0 m0) wr t11 (vv m0 (s13 c a' 0 S)) (I11 m0 c a' S) st') st := by
  have hlw64 := lw.toNat_lt
  by_cases hl0 : lw.toNat = 0
  · -- `b13`: no positions, the sum `0`
    rw [ite_dt hl0] at h6
    refine (jfall hp (lay0 h) b13_in_code (by simp [b13]) b13_next f_b13
      (vals' := vv m0 (s13 c a 0 0)) (I' := I11 m0 c a 0)
      (fun _ _ _ _ ↦ by wv) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
      (fun m m' _ hI hm ↦ ⟨cell_keep hm rfl nc_b13 hI.1, ha, ?_⟩) h6).mono
      fun _ g ↦ .inr ⟨a, 0, g⟩
    rw [hI.2, hl0, positionsSum_zero]
    rfl
  · -- `b6`: the sum `0`, then the positions
    rw [ite_df hl0] at h6
    refine (jfall hp (lay0 h) b6_in_code (by simp [b6]) b6_next f_b6
      (vals' := vv m0 (s13 c a lw.toNat 0))
      (I' := I13 m0 c a lw.toNat 0)
      (fun _ _ _ _ ↦ by wv) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
      (fun m m' _ hI hm ↦ ⟨cell_keep hm rfl nc_b6 hI.1, ha, hl0, hlw64, hI.2⟩) h6).bind
      fun st4 h7 ↦ (posLoop hp h _ _ _ h7).mono fun _ g ↦ ?_
    rcases g with g | ⟨a', S', g⟩
    · exact .inl g
    · exact .inr ⟨a', S', g⟩

/-- **A value's word and count** (`b3`, `b4`, `b5`, then `b6` and its positions, or `b13`): at
`b14` with the sum of its positions' weights. -/
theorem valStep (hp : Placed code k) (h : ProgramBlockValuePre m0) {cnt i a : Nat} {B : EW}
    {st : MachineState}
    (hA : At m0 144 NB k b3Offset (rs0 m0) wr t5 (vv m0 (s5 cnt i a B)) (I5 m0 cnt i a B) st) :
    Eventually (step1 Host.exe) (fun st' ↦ Goal m0 st' ∨ ∃ v a' S,
      At m0 144 NB k b14Offset (rs0 m0) wr t11 (vv m0 (s13 ⟨i, cnt, B, v⟩ a' 0 S))
        (I11 m0 ⟨i, cnt, B, v⟩ a' S) st') st := by
  have hwN := wN_le h
  obtain ⟨-, ha, hic, hc64, -⟩ := hA.2.2
  obtain ⟨kk, hkk⟩ : ∃ kk, cnt - i = kk + 1 := ⟨cnt - i - 1, by omega⟩
  -- `b3`: the value's word in range
  refine (jcond hp (lay0 h) b3_in_code (by simp [b3]) b3_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_6_at) f_b3
    (vals' := vv m0 (s5 cnt i a B)) (I' := I5 m0 cnt i a B) (b := decide ¬(a < wN m0))
    (fun _ _ _ ↦ ?_) (fun _ _ _ _ ↦ by wv) rfl rfl rfl (fun _ _ ↦ alB_ok) rfl
    (fun m m' _ hI hm ↦ ⟨cell_keep hm rfl nc_b3 hI.1, hI.2⟩) hA).bind fun st1 h1 ↦ ?_
  · simp only [SBool.eval, Sym.eval, envS_vars, vv, s5, ult_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  by_cases haw : a < wN m0
  swap
  · rw [ite_dt haw] at h1
    refine (toFail hp h sw_t5_t18 (fun m hI ↦ ?_) h1).mono fun _ g ↦ .inl g
    rw [hI.2.2.2.2, hkk, valuesSum_succ, getW]
    simp only [haw, ↓reduceIte]
    rfl
  rw [ite_df (not_not.mpr haw)] at h1
  -- `b4`: the value, the cursor past it, its count's word in range
  obtain ⟨v, hv⟩ : ∃ v, v = wordOf m0.dmem (wA m0 + BitVec.ofNat 64 (8 * a)) := ⟨_, rfl⟩
  have h2 := h1.relay (rs' := rsW m0 a) sw_t5_t4 rfl (fun _ _ ↦ alW_ok rfl) (fun _ ↦ outs_same)
  refine (jcond hp (layW h haw) b4_in_code (by simp [b4]) b4_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_6_at) f_b4
    (vals' := vv m0 (s4 cnt i a B v))
    (I' := fun m ↦ WordAt m.dmem (cA m0) (a + 1).toUInt64 ∧
      res m0 = (prog m0).valuesSum (lowOf m0) (kk + 1) a B)
    (b := decide ¬(a + 1 < wN m0)) (fun _ _ _ ↦ ?_) (fun m hB _ _ ↦ ?_) rfl rfl rfl
    (fun _ _ ↦ alB_ok) rfl (fun m m' _ hI hm ↦ ?_) h2).bind fun st2 h3 ↦ ?_
  · simp only [SBool.eval, Sym.eval, envS_vars, vv, s5, ult_eq, BitVec.toNat_ofNat, add_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    rfl
  · wv
    all_goals simp only [Sym.eval, envS_vars, vv, s4, s5, add_ofNat, loadW h haw hB]
    rw [hv]
  · have hc' := cell_write hm rfl f_cellW.2.1
    simp only [Sym.eval, envS_vars, vv, s5, add_ofNat] at hc'
    exact ⟨hc', hkk ▸ hI.2.2.2.2⟩
  by_cases haw1 : a + 1 < wN m0
  swap
  · rw [ite_dt haw1] at h3
    refine (toFail hp h sw_t4p_t18 (fun m hI ↦ ?_) h3).mono fun _ g ↦ .inl g
    rw [hI.2, valuesSum_succ, getW, getW]
    simp only [haw, haw1, ↓reduceIte]
    rfl
  rw [ite_df (not_not.mpr haw1)] at h3
  -- `b5`: the count of positions, the cursor past it
  obtain ⟨lw, hlw⟩ : ∃ lw, lw = wordOf m0.dmem (wA m0 + BitVec.ofNat 64 (8 * (a + 1))) :=
    ⟨_, rfl⟩
  have h4 := h3.relay (rs' := rsW m0 (a + 1)) sw_t4p_t5b rfl (fun _ _ ↦ alW8_ok rfl)
    (fun _ ↦ outs_same)
  have hres : res m0 = ((prog m0).positionsSum (lowOf m0) lw.toNat (a + 2) 0).bind
      (cont m0 ⟨i, cnt, B, v⟩) ↔ res m0 = (prog m0).valuesSum (lowOf m0) (kk + 1) a B := by
    rw [valuesSum_succ, getW, getW]
    simp only [haw, haw1, ↓reduceIte, Option.bind_some, ← hv, ← hlw]
    unfold cont
    simp only [show cnt - i - 1 = kk by omega]
  refine (jcond hp (layW h haw1) b5_in_code (by simp [b5]) b5_next
    (by exact hp.label NativeRustcVmX64.Vm.ProgramBlockValue.label_10_at) f_b5
    (vals' := vv m0 (s13 ⟨i, cnt, B, v⟩ (a + 2) lw.toNat 0))
    (I' := fun m ↦ WordAt m.dmem (cA m0) (a + 2).toUInt64 ∧
      res m0 = ((prog m0).positionsSum (lowOf m0) lw.toNat (a + 2) 0).bind (cont m0 ⟨i, cnt, B, v⟩))
    (b := decide (lw.toNat = 0)) (fun m hB _ ↦ ?_) (fun m hB _ _ ↦ ?_) rfl rfl rfl
    (fun _ _ ↦ alB_ok) rfl (fun m m' _ hI hm ↦ ?_) h4).bind fun st3 h5 ↦ ?_
  · simp only [SBool.eval, Sym.eval, eq_eq, and_self64, loadW h haw1 hB, BitVec.toNat_ofNat]
    rw [← hlw]
    rfl
  · wv
    all_goals simp only [Sym.eval, envS_vars, vv, s4, s5, s13, add_ofNat, loadW h haw1 hB]
    · rw [Nat.add_comm]
    · rw [hlw, ofNat_toNat]
  · have hc' := cell_write hm rfl f_cellW.2.2.1
    simp only [Sym.eval, envS_vars, vv, s4, s5, add_ofNat] at hc'
    rw [Nat.add_comm] at hc'
    exact ⟨hc', hres.mpr hI.2⟩
  have h6 := h5.relay (rs' := rs0 m0) sw_t6_t6p rfl (fun _ _ ↦ alB_ok) (fun _ ↦ outs_same)
  exact (finishPositions hp h (by omega) h6).mono fun _ hg ↦ hg.imp id (fun h ↦ ⟨v, h⟩)

end

end NativeRustcVmX64.Program.BlockValue

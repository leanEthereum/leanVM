module

public import X86.Pilot.ExecScalarsSetupO

/-!
# `cpu::execute::execute_scalars`: the check's leaf conditions as numbers

`beq_nat`: a 64-bit equality test as one of numbers. `c48`, `cLen`, `cEnd`, `cT`, `cByte`: the tests `wJ` and `wI`
branch on (the next entry is entry `i`, the lengths equal, the last `i`, the byte index at the length, the bytes
equal). `nameOk`: a name's bytes as at the entry. `nxt`: the registers after the next-`j` step (`RSI += 48`).
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

theorem beq_nat {a b : BitVec 64} {x y : Nat} (ha : a.toNat = x) (hb : b.toNat = y) : (a == b) = decide (x = y) := by
  subst ha hb
  by_cases h : a.toNat = b.toNat
  · rw [decide_eq_true h, beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h)]
  · rw [decide_eq_false h]
    exact beq_eq_false_iff_ne.mpr fun e => h (congrArg BitVec.toNat e)

theorem wordN1_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 2 ^ 8 := by
  have h := loadInt_of_get? d a 1 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 1 = [0] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

theorem low8_inj {a b : BitVec 64} (ha : a.toNat < 2 ^ 8) (hb : b.toNat < 2 ^ 8) (h : low .W8 a = low .W8 b) :
    a = b := by
  apply BitVec.eq_of_toNat_eq
  have h' := congrArg BitVec.toNat h
  simp only [low, BitVec.toNat_setWidth, Width.bits] at h'
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact h'

theorem entA_succ (m : MachineData) (j : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 48) (entA m j) = entA m (j + 1) := by
  show BitVec.ofNat 64 48 + (wit m + BitVec.ofNat 64 (48 * j)) = wit m + BitVec.ofNat 64 (48 * (j + 1))
  rw [show 48 * (j + 1) = 48 * j + 48 by omega, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 48),
    BitVec.add_assoc]

variable [AllocModel]

/-- **Name `i`'s bytes**: mapped, not wrapping, as at the entry. -/
theorem nameOk {m : MachineData} {st : MachineState} (he : EP m) (hP : Pro m st) {i : Nat} (hi : i < nStreams m)
    (hn : nameL m i ≠ 0) : Mapped st.data.dmem (nameP m i) (nameL m i) ∧ NoWrap (nameP m i) (nameL m i) ∧
      Agree m.dmem st.data.dmem (nameP m i) (nameL m i) := by
  obtain ⟨hm, hnw, hA⟩ := he.wit.name i hi
  exact ⟨hm.of_kept hP.cf.kept, hnw, fun j hj => hP.same _ (out_fr he.stk (hA hn) hnw hj)⟩

variable [XHostV]

omit [AllocModel] in
theorem evalNot {E : Env} (b : SBool) : (SBool.not b).eval E = !b.eval E := by simp only [SBool.eval]

omit [AllocModel] in
/-- The next entry is entry `i`. -/
theorem c48 {E : Env} {w : BitVec 64} {i j : Nat} (hrsi : E.regs .rsi = at' w (48 * j))
    (hrdx : E.regs .rdx = at' w (48 * i)) (hj : j < i) (hw : w.toNat + 48 * i < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 48) (.reg .rsi)) (.reg .rdx)).eval E = decide (j + 1 = i) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, hrsi, hrdx]
  have e1 : (at' w (48 * j)).toNat = w.toNat + 48 * j := toNat_add_ofNat _ _ (by omega)
  have e2 : (at' w (48 * i)).toNat = w.toNat + 48 * i := toNat_add_ofNat _ _ hw
  rw [beq_nat (x := w.toNat + 48 * j + 48) (y := w.toNat + 48 * i) ?_ e2]
  · exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 48) (by decide), Nat.mod_eq_of_lt (by omega)]
    omega

omit [AllocModel] in
/-- Two 64-bit registers or loads equal, as numbers. -/
theorem cEq {E : Env} {a b : Sym} {x y : Nat} (ha : (a.eval E).toNat = x) (hb : (b.eval E).toNat = y) :
    (SBool.cmp .eq .W64 a b).eval E = decide (x = y) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  exact beq_nat ha hb

omit [AllocModel] in
/-- The bytes equal (the walk's `merge` of the first into R9's low byte, compared with the second). -/
theorem cByte {E : Env} {x y : BitVec 64} (hx : E.load 0 0 1 = x) (hy : E.load 1 0 1 = y) (hxl : x.toNat < 2 ^ 8)
    (hyl : y.toNat < 2 ^ 8) (h : (SBool.cmp .eq .W8 (.bin .merge .W8 (.reg .r9) (.un .trunc .W8 (.load 0 0 1)))
      (.load 1 0 1)).eval E = true) : x = y := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, UnOp.apply, low_ext, Gf2.low8_replaceLow, hx, hy,
    beq_iff_eq] at h
  exact low8_inj hxl hyl h

omit [AllocModel] in
/-- **The next `j`'s registers** (`RSI += 48`, the rest kept). -/
theorem nxt {m : MachineData} {i j : Nat} {st st1 : MachineState} (hP : Pro m st) {R : List (BitVec 64 × Nat)}
    (hwf : (Env.ofMachine st.data R (fun _ => 0) 0).WF) {S : SState}
    (hm1 : Match (Env.ofMachine st.data R (fun _ => 0) 0) S st1.data)
    (hf : nxS S = true)
    (hrcx : reg st.data .rcx = BitVec.ofNat 64 (i + 1)) (hrax : reg st.data .rax = BitVec.ofNat 64 (nStreams m + 1))
    (hrdx : reg st.data .rdx = entA m i) (hrsi : reg st.data .rsi = entA m j)
    (hr13 : reg st.data .r13 = BitVec.ofNat 64 (nameL m i)) :
    Pro m st1 ∧ reg st1.data .rcx = BitVec.ofNat 64 (i + 1) ∧
      reg st1.data .rax = BitVec.ofNat 64 (nStreams m + 1) ∧ reg st1.data .rdx = entA m i ∧
      reg st1.data .rsi = entA m (j + 1) ∧ reg st1.data .r13 = BitVec.ofNat 64 (nameL m i) := by
  simp only [nxS, Bool.and_eq_true, beq_iff_eq, keepS, List.all_cons, List.all_nil, Bool.and_true] at hf
  obtain ⟨⟨g0, g1⟩, g2, g3, g4, g5⟩ := hf
  refine ⟨pro_post hP hwf hm1 g0, (reg_of hm1 g3).trans hrcx, (reg_of hm1 g2).trans hrax,
    (reg_of hm1 g4).trans hrdx, ?_, (reg_of hm1 g5).trans hr13⟩
  rw [reg, reg_of hm1 g1]
  show BinOp.apply .add .W64 (BitVec.ofNat 64 48) (st.data.regs.get64 .rsi) = _
  rw [show st.data.regs.get64 .rsi = entA m j from hrsi, entA_succ]

end

end X86.Pilot.ExecScalarsSetup

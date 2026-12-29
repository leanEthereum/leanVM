module

public import NativeRustcVmArm.Layout.Ladder.Exec
public import NativeRustcVmArm.Layout.Ladder.Table

/-!
# `ladder`'s result (`b19`)

At `b11` the registers hold the count, `μ - 16`, `r - 1` and the words of the levels past the third
(`R11`). From there one environment (`envB`: region 0 the result, region 1 the row `r - 1` of
`QUERY_TABLE`, region 2 the 16 bytes below SP) runs to the return. A path's final state stores the
result's words (`words`, `FinOk`), the query counts loaded from the table (`slot_val`), and keeps
SP and the callee-saved registers: the result is `Whir.ladder μ r` (`finish`).
-/

namespace NativeRustcVmArm.Layout.Ladder

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.Ladder
open LeanVM.Parameters NativeRustcVm.Layout
open NativeRustcVm (WordAt WordsAt addr_add_add addr_add_zero)
open NativeRustcVm.Transcript (off)

@[expose] public section

/-- **The registers at `b11`**, for the entry `m` (`μ` in X1, `r` in X2): memory and the frame as
at the entry, the count, `μ - 16`, `r - 1`, and the fold and rate of each level past the third. -/
structure R11 (m st : MachineData) : Prop where
  dmem : st.dmem = m.dmem
  saved : Saved m st
  x0 : st.regs.X0 = m.regs.X0
  x30 : st.regs.X30 = m.regs.X30
  x2 : st.regs.X2 = m.regs.X2
  x15 : st.regs.X15.toNat = nOf m.regs.X1.toNat
  x17 : st.regs.X17.toNat = m.regs.X1.toNat - 16
  x18 : st.regs.X18.toNat = m.regs.X2.toNat - 1
  l3 : 3 < nOf m.regs.X1.toNat → st.regs.X16.toNat = 4 ∧ st.regs.X8.toNat = m.regs.X2.toNat + 9
  l4 : 4 < nOf m.regs.X1.toNat → st.regs.X13.toNat = 4 ∧ st.regs.X9.toNat = m.regs.X2.toNat + 12
  l5 : 5 < nOf m.regs.X1.toNat → st.regs.X14.toNat = 4 ∧ st.regs.X10.toNat = m.regs.X2.toNat + 15
  l6 : 6 < nOf m.regs.X1.toNat → st.regs.X12.toNat = 4 ∧ st.regs.X11.toNat = m.regs.X2.toNat + 18

/-- The row `r - 1` of `QUERY_TABLE`. -/
def qtBase [Labels] (m : MachineData) : BitVec 64 :=
  rodataAddr .queryTable + BitVec.ofNat 64 (952 * (m.regs.X2.toNat - 1))

/-- The environment from `b11`. -/
def envB [Labels] (m st : MachineData) : Env :=
  Env.ofMachine st [(m.regs.X0.toBitVec, 184), (qtBase m, 952), (stackBelow m 16, 16)]

/-- Query count `i` of the entry, as a load of `b11` to `b21` gives it: zero past the count `n`. -/
def qSym (n i : Nat) : Sym :=
  if i < n then slotLoad [] 1 (8 * i) 56 8 (.reg .X17) 0 16 else .lit 0

/-- The result's words as `b19` stores them, from the registers at `b11`: the tag, each level's
fold, rate and query count, the count. -/
def words (n : Nat) : List Sym :=
  [.lit 1,
   .lit 6, .reg .X2, qSym n 0,
   .lit 4, .bin .add .W64 (.reg .X2) (.lit 3), qSym n 1,
   .lit 4, .bin .add .W64 (.reg .X2) (.lit 6), qSym n 2,
   .reg .X16, .reg .X8, qSym n 3,
   .reg .X13, .reg .X9, qSym n 4,
   .reg .X14, .reg .X10, qSym n 5,
   .reg .X12, .reg .X11, qSym n 6,
   .reg .X15]

/-- **A path's final state** for the count `n`: SP and the callee-saved registers kept, X30 kept,
the writes in the result or below SP, and the result's words stored. -/
def FinOk (n : Nat) (P : SState) : Prop :=
  keeps midS P = true ∧ P.reg .X30 = some (.reg .X30) ∧
    (∀ w ∈ P.mem, (w.r = 0 ∧ w.off + w.n ≤ 184) ∨ (w.r = 2 ∧ w.off + w.n ≤ 16)) ∧
    ∀ j < 23, ∀ t < 8, findWrite 0 (8 * j + t) P.mem = some ((words n).getD j (.lit 0), t)

instance (n : Nat) (P : SState) : Decidable (FinOk n P) := by
  unfold FinOk; infer_instance

end

public section

theorem toUInt64_toNat (x : UInt64) : x.toNat.toUInt64 = x := by
  apply UInt64.toNat.inj; simp

theorem wordAt_conv {d : Mem 64} {a : BitVec 64} {x : UInt64} {n : Nat} (h : WordAt d a x)
    (hx : x.toNat = n) : WordAt d a n.toUInt64 := by
  rw [← hx, toUInt64_toNat]; exact h

theorem ptr_zero_eval [Labels] (env : Env) (r : Nat) : (Sym.ptr r 0).eval env = env.base r := by
  simp [Sym.eval]

/-- Three words from `o + j`. -/
theorem words3 {d : Mem 64} {o : BitVec 64} {j : Nat} {a b c : UInt64}
    (ha : WordAt d (o + BitVec.ofNat 64 j) a) (hb : WordAt d (o + BitVec.ofNat 64 (j + 8)) b)
    (hc : WordAt d (o + BitVec.ofNat 64 (j + 8 + 8)) c) :
    WordsAt d (o + BitVec.ofNat 64 j) [a, b, c] := by
  rw [NativeRustcVm.wordsAt_cons_iff, NativeRustcVm.wordsAt_cons_iff,
    NativeRustcVm.wordsAt_singleton_iff, addr_add_add, addr_add_add]
  exact ⟨ha, hb, hc⟩

/-- A branch's target, its condition known. -/
theorem pc_cond [Labels] {env : Env} {c : SBool} {l : Label} {next : Int64} {st : MachineState}
    {b : Bool} (h : PcOk env (.cond c l) next st) (hc : c.eval env = b) :
    st.pc = if b then Labels.label l else next := by
  rw [← hc]; exact h

/-- `X15 - 1 = c`, for the count in X15. -/
theorem x15_eval [Labels] {env : Env} {n : Nat} (hx : (env.regs .X15).toNat = n) (hn : 1 ≤ n)
    (hn' : n < 2 ^ 63) (c : Nat) (hc : c < 2 ^ 63) :
    (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .X15) (.lit 1)) (.lit c)).eval env =
      decide (n = c + 1) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Sym.low_W64, Sym.ext_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_sub, hx, BitVec.toNat_ofNat, MemWidth.bits] at this
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, hx, BitVec.toNat_ofNat, MemWidth.bits]
    omega

theorem x15_not_eval [Labels] {env : Env} {n : Nat} (hx : (env.regs .X15).toNat = n) (hn : 1 ≤ n)
    (hn' : n < 2 ^ 63) (c : Nat) (hc : c < 2 ^ 63) :
    (SBool.not (.cmp .eq .W64 (.bin .sub .W64 (.reg .X15) (.lit 1)) (.lit c))).eval env =
      !decide (n = c + 1) := by
  rw [SBool.eval, x15_eval hx hn hn' c hc]

/-- `x + c` for small numbers. -/
theorem add_lit_toNat (x : BitVec 64) (c : Nat) (h : x.toNat + c < 2 ^ 64) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 c)).toNat = x.toNat + c := by
  simp only [BinOp.apply, Sym.low_W64, Sym.ext_W64]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- **Where a path wrote**: the result and the bytes below SP, when each write is in region `0`
or `2`. -/
theorem sameOutside_two [Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) (hwf : env.WF) {b0 b2 : BitVec 64} {n0 n2 : Nat}
    (h0 : env.regions[0]? = some (b0, n0)) (h2 : env.regions[2]? = some (b2, n2))
    (hS : ∀ w ∈ S.mem, (w.r = 0 ∧ w.off + w.n ≤ n0) ∨ (w.r = 2 ∧ w.off + w.n ≤ n2)) :
    SameOutside env.mem0 m.dmem (fun p ↦ InRange b0 n0 p ∨ InRange b2 n2 p) := by
  intro p hp
  refine hm.sameOutside hwf p fun hw0 ↦ hp ?_
  obtain ⟨w, hw, b, sz, hb, h1, h2'⟩ := hw0
  rcases hS w hw with ⟨hr, hle⟩ | ⟨hr, hle⟩
  · rw [hr, h0] at hb
    cases hb
    exact .inl ((inRange_iff (hwf.noWrap _ _ _ h0)).mpr ⟨by omega, by omega⟩)
  · rw [hr, h2] at hb
    cases hb
    exact .inr ((inRange_iff (hwf.noWrap _ _ _ h2)).mpr ⟨by omega, by omega⟩)

/-- Query count `i` of the entry, loaded from the table. -/
theorem slot_val [Labels] {m st : MachineData} (hR : RodataAt m 16)
    (hadm : Whir.Admissible m.regs.X1.toNat m.regs.X2.toNat) (h11 : R11 m st) {i : Nat}
    (hi : i < 7) :
    (UInt64.ofBitVec ((slotLoad [] 1 (8 * i) 56 8 (.reg .X17) 0 16).eval (envB m st))).toNat =
      qAt m.regs.X1.toNat m.regs.X2.toNat i := by
  have hb := admissible_iff.mp hadm
  have h17 : (Sym.reg .X17).eval (envB m st) = BitVec.ofNat 64 (m.regs.X1.toNat - 16) := by
    apply BitVec.eq_of_toNat_eq
    show st.regs.X17.toNat = _
    rw [h11.x17, BitVec.toNat_ofNat]; omega
  have := eval_slotLoad h17 (by omega) 16 0 (by omega) (by omega)
    (ws := []) (r := 1) (o := 8 * i) (s := 56) (n := 8)
  have hw := table_word (hR.bytesAt .queryTable) hadm hi
  rw [← h11.dmem] at hw
  have hl : (envB m st).load 1 (8 * i + 56 * (m.regs.X1.toNat - 16)) 8 =
      (qAt m.regs.X1.toNat m.regs.X2.toNat i).toUInt64.toBitVec :=
    load_word hw
  rw [show (loadSym [] 1 (8 * i + 56 * (m.regs.X1.toNat - 16)) 8).eval (envB m st) =
    (envB m st).load 1 (8 * i + 56 * (m.regs.X1.toNat - 16)) 8 from rfl, hl] at this
  show (BitVec.toNat _) = _
  rw [this]
  have := qAt_le m.regs.X1.toNat m.regs.X2.toNat i
  show (BitVec.ofNat 64 (qAt m.regs.X1.toNat m.regs.X2.toNat i)).toNat = _
  rw [BitVec.toNat_ofNat]
  omega

/-- **The result**, from a path's final state: the return, `Whir.ladder μ r` stored, memory
changed only in the result and below SP, the frame kept. -/
theorem finish [Labels] {m : MachineData} (hpre : LadderPre m)
    (hadm : Whir.Admissible m.regs.X1.toNat m.regs.X2.toNat) {st : MachineData} (h11 : R11 m st)
    (hwf : (envB m st).WF) (hm11 : Match (envB m st) midS st) {P : SState} {st' : MachineState}
    (hm : Match (envB m st) P st'.data) (hpc : st'.pc = retOf st'.data)
    (hok : FinOk (nOf m.regs.X1.toNat) P) :
    st'.pc = retOf m ∧ LadderPost m st'.data := by
  obtain ⟨-, hR, -, -, -⟩ := hpre
  obtain ⟨hkeep, h30, hW, hws⟩ := hok
  set o := m.regs.X0.toBitVec with ho
  set μ := m.regs.X1.toNat with hμ
  set r := m.regs.X2.toNat with hr
  have hx30 : (envB m st).regs .X30 = m.regs.X30.toBitVec := congrArg UInt64.toBitVec h11.x30
  have V : ∀ j (hj : j < 23) {v : Sym} (hv : (words (nOf μ)).getD j (.lit 0) = v) {n : Nat}
      (hn : (UInt64.ofBitVec (v.eval (envB m st))).toNat = n),
      WordAt st'.data.dmem (o + BitVec.ofNat 64 (8 * j)) n.toUInt64 := fun j hj v hv n hn ↦ by
    subst hv
    exact wordAt_conv (Layout.Match.wordAt_write hm (r := 0) (o := 8 * j) rfl (by omega) (hws j hj)) hn
  have hn := nOf_le μ
  have hb := admissible_iff.mp hadm
  have hx2 : st.regs.X2.toNat = r := congrArg UInt64.toNat h11.x2
  have addv : ∀ c, c ≤ 18 →
      (UInt64.ofBitVec ((Sym.bin .add .W64 (.reg .X2) (.lit c)).eval (envB m st))).toNat = r + c :=
    fun c hc ↦ by
      show (BinOp.apply .add .W64 st.regs.X2.toBitVec (BitVec.ofNat 64 c)).toNat = _
      rw [add_lit_toNat _ _ (by show st.regs.X2.toNat + c < 2 ^ 64; omega)]
      exact congrArg (· + c) hx2
  have qv : ∀ i, i < nOf μ → i < 7 → (words (nOf μ)).getD (3 + 3 * i) (.lit 0) = qSym (nOf μ) i →
      WordAt st'.data.dmem (o + BitVec.ofNat 64 (8 * (3 + 3 * i))) (qAt μ r i).toUInt64 :=
    fun i hi hi7 he ↦ V (3 + 3 * i) (by omega)
      (he.trans (by unfold qSym; simp only [hi, ↓reduceIte])) (slot_val hR hadm h11 hi7)
  refine ⟨hpc.trans (retOf_of_x30 hm h30 hx30), ?_, ?_,
    h11.saved.trans (Match.saved hm11 hm hwf rfl hkeep)⟩
  · rw [ladder_eq hadm]
    refine ⟨?_, by rw [length_ladderW]; exact hn.2, ?_, ?_⟩
    · have w0 := V 0 (by decide) (v := .lit 1) rfl (n := 1) rfl
      rw [Nat.mul_zero, addr_add_zero] at w0
      exact w0
    · rw [length_ladderW]; exact V 22 (by decide) (v := .reg .X15) rfl h11.x15
    · intro i hi
      rw [length_ladderW] at hi
      simp only [ladderW, List.getElem_map, List.getElem_range]
      refine ⟨show foldAt i < 2 ^ 64 by unfold foldAt; split <;> omega,
        show r + 3 * i < 2 ^ 64 by omega,
        show qAt μ r i < 2 ^ 64 from lt_of_le_of_lt (qAt_le _ _ _) (by decide), ?_⟩
      rw [show off (off o 8) (NativeRustcVm.Whir.levelBytes * i) =
        o + BitVec.ofNat 64 (8 + 24 * i) from addr_add_add _ _ _]
      have hi7 : i < 7 := by omega
      interval_cases i
      · exact words3 (V 1 (by decide) (v := .lit 6) rfl rfl)
          (V 2 (by decide) (v := .reg .X2) rfl hx2) (qv 0 hi (by decide) rfl)
      · exact words3 (V 4 (by decide) (v := .lit 4) rfl rfl)
          (V 5 (by decide) (v := .bin .add .W64 (.reg .X2) (.lit 3)) rfl (addv 3 (by decide)))
          (qv 1 hi (by decide) rfl)
      · exact words3 (V 7 (by decide) (v := .lit 4) rfl rfl)
          (V 8 (by decide) (v := .bin .add .W64 (.reg .X2) (.lit 6)) rfl (addv 6 (by decide)))
          (qv 2 hi (by decide) rfl)
      · obtain ⟨hf, hrt⟩ := h11.l3 hi
        exact words3 (V 10 (by decide) (v := .reg .X16) rfl hf)
          (V 11 (by decide) (v := .reg .X8) rfl hrt)
          (qv 3 hi (by decide) rfl)
      · obtain ⟨hf, hrt⟩ := h11.l4 hi
        exact words3 (V 13 (by decide) (v := .reg .X13) rfl hf)
          (V 14 (by decide) (v := .reg .X9) rfl hrt)
          (qv 4 hi (by decide) rfl)
      · obtain ⟨hf, hrt⟩ := h11.l5 hi
        exact words3 (V 16 (by decide) (v := .reg .X14) rfl hf)
          (V 17 (by decide) (v := .reg .X10) rfl hrt) (qv 5 hi (by decide) rfl)
      · obtain ⟨hf, hrt⟩ := h11.l6 hi
        exact words3 (V 19 (by decide) (v := .reg .X12) rfl hf)
          (V 20 (by decide) (v := .reg .X11) rfl hrt) (qv 6 hi (by decide) rfl)
  · have hs := sameOutside_two hm hwf (b0 := o) (b2 := stackBelow m 16) rfl rfl hW
    intro p hp'
    exact (hs p hp').trans (congrArg (·.get? p) h11.dmem)

end

end NativeRustcVmArm.Layout.Ladder

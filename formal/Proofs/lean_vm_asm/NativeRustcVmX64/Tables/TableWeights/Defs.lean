module

public import NativeRustcVmX64.Tables.TableWeights.Exec
public import NativeRustcVmX64.Spec.Tables
public import NativeRustcVm.Tables.Weights
import NativeVm.Math.Tables.Rows
public meta import NativeRustcVmX64.Spec.Tables
public meta import NativeRustcVmX64.Tables.TableWeights.Exec

/-! The loop's coordinate model and frame representations. -/

namespace NativeRustcVmX64.Tables.TableWeights

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Tables NativeRustcVmX64.Arrays
open NativeRustcVm (wordOf wordsOf ewsOf ewOf)

@[expose] public section

variable (m0 : MachineData)

/-- The frame's base. -/
abbrev fb : BitVec 64 := stackBelow m0 F

/-- The frame's word at `o`. -/
def fw (st : MachineData) (o : Nat) : BitVec 64 :=
  (wordOf st.dmem (fb m0 + BitVec.ofNat 64 o)).toBitVec

/-- Height `j`'s word. -/
def hword (j : Nat) : BitVec 64 :=
  (wordOf m0.dmem (reg m0 .rsi + BitVec.ofNat 64 (8 * j))).toBitVec

/-- The heights. -/
def H : Array Nat := heightsOf m0.dmem (reg m0 .rsi)
/-- The equality point. -/
def E : Array EW := slice m0 (reg m0 .rdx) (reg m0 .rcx)
/-- The point. -/
def P : Array EW := slice m0 (reg m0 .r8) (reg m0 .r9)
/-- The point's length. -/
def n : Nat := (reg m0 .r9).toNat

/-- The weights after `c` coordinates. -/
def W (c : Nat) : Array EW := twPrefix (H m0) (E m0) (P m0) c

/-- Coordinate `c`'s challenge. -/
def ch (c : Nat) : EW := (P m0).getD c 0

/-- Coordinate `c`'s factor in a table taller than `c`. -/
def fac (c : Nat) : EW := 1 + (E m0).getD c 0 + ch m0 c

/-- The point's end. -/
def endp : BitVec 64 := reg m0 .r8 + BitVec.ofNat 64 (24 * n m0)

def kf : List (Nat × BitVec 64) :=
  [(88, reg m0 .rdi), (96, reg m0 .rdx), (168, reg m0 .rcx), (152, endp m0),
    (144, hword m0 0), (136, hword m0 1), (128, hword m0 2), (120, hword m0 3),
    (112, hword m0 4), (104, hword m0 5), (160, reg m0 .r8)]

def Fixed (st : MachineData) : Prop := ∀ p ∈ kf m0, fw m0 st p.1 = p.2

abbrev Bd (st : MachineData) : Prop := Body m0 F tableWeightsStack slots 0 0 st

def wE (st : MachineData) (o : Nat) : EW :=
  ewArg (fw m0 st o) (fw m0 st (o + 8)) (fw m0 st (o + 16))

def Weights (st : MachineData) (c : Nat) : Prop :=
  ∀ j < 6, wE m0 st (woff j) = (W m0 c).getD j 0

structure It (c : Nat) (st : MachineData) : Prop where
  body : Bd m0 st
  lt : c < n m0
  coord : reg st .r10 = BitVec.ofNat 64 c
  offset : reg st .rcx = BitVec.ofNat 64 (24 * c)
  point : reg st .r8 = reg m0 .r8
  fixed : Fixed m0 st
  weights : Weights m0 st c

structure Fin (st : MachineData) : Prop where
  body : Bd m0 st
  out : fw m0 st 88 = reg m0 .rdi
  weights : Weights m0 st (n m0)

def factor (c j : Nat) : EW :=
  if c < (H m0).getD j 0 then fac m0 c else ch m0 c

end

/-! ## The model -/

public section

variable {m0 : MachineData}

theorem six_tables : nTables = 6 := NativeVm.Math.Tables.tablesW_size

theorem size_H : (H m0).size = 6 := by simp [H, heightsOf, six_tables]

theorem size_P : (P m0).size = n m0 := by simp [P, slice, n]

theorem size_E : (E m0).size = (reg m0 .rcx).toNat := by simp [E, slice]

theorem H_getD {j : Nat} (hj : j < 6) : (H m0).getD j 0 = (hword m0 j).toNat := by
  simp [H, heightsOf, hword, six_tables, Array.getD, hj, wordsOf]

theorem getD_of_lt {α : Type} {a : Array α} {j : Nat} {d : α} (h : j < a.size) :
    a.getD j d = a[j] := by
  simp [Array.getD, h]

theorem W_succ {c j : Nat} (hc : c < n m0) (hj : j < 6) :
    (W m0 (c + 1)).getD j 0 =
      (W m0 c).getD j 0 * (if c < (H m0).getD j 0 then fac m0 c else ch m0 c) := by
  have hcP : c < (P m0).size := by rw [size_P]; exact hc
  have hW : (twPrefix (H m0) (E m0) (P m0) c).size = 6 := by rw [size_twPrefix, size_H]
  have hs' : (twStep (H m0) (E m0) (twPrefix (H m0) (E m0) (P m0) c) ((P m0)[c], c)).size = 6 := by
    rw [size_twStep _ _ _ _ (by rw [size_twPrefix]), size_H]
  unfold W fac ch
  rw [twPrefix_succ _ _ _ hcP, getD_of_lt (by omega), getElem_twStep,
    getD_of_lt (a := twPrefix (H m0) (E m0) (P m0) c) (by omega),
    getD_of_lt (a := H m0) (by rw [size_H]; omega), getD_of_lt (a := P m0) hcP]

theorem W_succ' {c j : Nat} (hc : c < n m0) (hj : j < 6) :
    (W m0 (c + 1)).getD j 0 =
      EW.mul ((W m0 c).getD j 0) (if c < (H m0).getD j 0 then fac m0 c else ch m0 c) :=
  W_succ hc hj

theorem W_zero {i : Nat} (hi : i < 6) : (W m0 0).getD i 0 = 1 := by
  unfold W
  rw [twPrefix_zero, getD_of_lt (by simp [size_H]; omega)]
  simp

theorem W_size (c : Nat) : (W m0 c).size = 6 := by
  unfold W; rw [size_twPrefix, size_H]

theorem tableWeights_W : tableWeights (H m0) (E m0) (P m0) = W m0 (n m0) := by
  rw [tableWeights_eq, size_P]; rfl

theorem ch_eq {c : Nat} (hc : c < n m0) :
    ch m0 c = (ewsOf m0.dmem (reg m0 .r8) (n m0))[c]'(by simp; exact hc) := by
  have hc' : c < (reg m0 .r9).toNat := hc
  simp only [ch, P, slice, n, getD_of_lt (show c < (ewsOf m0.dmem (reg m0 .r8) (reg m0 .r9).toNat).toArray.size by simpa using hc'), List.getElem_toArray]

theorem E_getD {c : Nat} (hc : c < (reg m0 .rcx).toNat) :
    (E m0).getD c 0 = (ewsOf m0.dmem (reg m0 .rdx) (reg m0 .rcx).toNat)[c]'(by simp; exact hc) := by
  simp only [E, slice, getD_of_lt (show c < (ewsOf m0.dmem (reg m0 .rdx) (reg m0 .rcx).toNat).toArray.size by simpa using hc), List.getElem_toArray]

theorem E_getD_ge {c : Nat} (hc : (reg m0 .rcx).toNat ≤ c) : (E m0).getD c 0 = 0 := by
  unfold E slice
  simp [Array.getD, show ¬ c < (reg m0 .rcx).toNat by omega]

theorem hF : F ≤ tableWeightsStack := by native_decide

theorem hMul : F + ewMulStack ≤ tableWeightsStack := by native_decide

theorem woff_bound {j : Nat} (hj : j < 6) : woff j + 24 ≤ 352 := by
  unfold woff
  omega

theorem weights_mem {j k : Nat} (hj : j < 6) (hne : j ≠ k) :
    woff j ∈ weightsExcept k ∧ woff j + 8 ∈ weightsExcept k ∧ woff j + 16 ∈ weightsExcept k := by
  have h : j ∈ (List.range 6).filter (· ≠ k) := List.mem_filter.mpr
    ⟨List.mem_range.mpr hj, by simpa using hne⟩
  exact ⟨List.mem_flatMap.mpr ⟨j, h, by simp⟩,
    List.mem_flatMap.mpr ⟨j, h, by simp⟩, List.mem_flatMap.mpr ⟨j, h, by simp⟩⟩

theorem kf_fst (m0 : MachineData) : (kf m0).map (·.1) = kfo := rfl

theorem kfo_bound : ∀ o ∈ kfo, 40 ≤ o ∧ o + 8 ≤ F + 8 := by native_decide

theorem Fixed.get {st : MachineData} (h : Fixed m0 st) {o : Nat} {v : BitVec 64}
    (hp : (o, v) ∈ kf m0) : fw m0 st o = v := h (o, v) hp

theorem Fixed.height {st : MachineData} (h : Fixed m0 st) {j : Nat} (hj : j < 6) :
    fw m0 st (hoff j) = hword m0 j := by
  match j, hj with
  | 0, _ => exact h.get (by simp [kf, hoff])
  | 1, _ => exact h.get (by simp [kf, hoff])
  | 2, _ => exact h.get (by simp [kf, hoff])
  | 3, _ => exact h.get (by simp [kf, hoff])
  | 4, _ => exact h.get (by simp [kf, hoff])
  | 5, _ => exact h.get (by simp [kf, hoff])

/-! ## The frame's words -/

/-- **A frame word** the environment loads. -/
theorem load_fw {env : Env} {st : MachineData} (h0 : env.regions[0]? = some (fb m0, F + 8))
    (hd : env.mem0 = st.dmem) (o : Nat) : env.load 0 o 8 = fw m0 st o := by
  rw [load8_eq, Env.base_eq h0, hd]; rfl

variable [Labels] in
/-- **A frame word a block wrote.** -/
theorem fw_write {env : Env} {st' : MachineData} {S : SState} (hm : Match env S st')
    (h0 : env.regions[0]? = some (fb m0, F + 8)) {o : Nat} (ho : o + 8 ≤ F + 8) {v : Sym}
    (hw : ∀ t < 8, findWrite 0 (o + t) S.mem = some (v, t)) : fw m0 st' o = v.eval env := by
  have := wordAt_of_write hm h0 ho hw
  unfold fw
  rw [NativeRustcVm.wordOf_of_wordAt this]

variable [Labels] in
/-- **A frame word a block did not write.** -/
theorem fw_keep {env : Env} {st st' : MachineData} {S : SState} (hm : Match env S st')
    (h0 : env.regions[0]? = some (fb m0, F + 8)) (hd : env.mem0 = st.dmem) {o : Nat}
    (ho : o + 8 ≤ F + 8) (h : firstOverlap 0 o 8 S.mem = none) : fw m0 st' o = fw m0 st o := by
  unfold fw
  rw [NativeRustcVm.wordOf_congr fun i hi ↦ ?_]
  rw [addr_add, hm.mem 0 (fb m0) (F + 8) h0 (o + i) (by omega)]
  unfold memByte
  rw [findWrite_none h (Nat.le_add_right o i) (by omega), ← addr_add, hd]

/-- The multiplier touches only the return-slot area and the result at offsets 16 through 39. -/
theorem fw_after_mul {st st' : MachineData} {o : Nat} (ho : 40 ≤ o) (hb : o + 8 ≤ F + 8)
    (hS : StackOk m0 tableWeightsStack) (hr : rspOf st = fb m0)
    (hd : Changes st st' ewMulStack (fb m0 + 16#64) 24) : fw m0 st' o = fw m0 st o := by
  have hstack := stackOk_mono hS hF
  have hbound : (fb m0).toNat + (F + 8) ≤ 2 ^ 64 := NativeRustcVmX64.Field.frame_noWrap hstack
  have hbase := stackBelow_toNat hstack.1
  have hdeep : ewMulStack ≤ (fb m0).toNat := by
    rw [hbase]
    have := hS.1
    have := hMul
    omega
  unfold fw
  apply congrArg UInt64.toBitVec
  apply NativeRustcVm.wordOf_congr
  intro i hi
  rw [addr_add]
  apply hd
  rintro (hout | hout)
  · have hh := inRange_sub (c := 16) (show NoWrap (fb m0) 40 by
      change (fb m0).toNat + 40 ≤ 2 ^ 64
      omega) (by native_decide) hout
    exact not_inRange_above (by omega) (by omega) hh
  · unfold stackBelow at hout
    rw [hr] at hout
    exact not_inRange_below hdeep (by omega) hout

theorem wE_eq (st : MachineData) (o : Nat) :
    wE m0 st o = ewOf st.dmem (fb m0 + BitVec.ofNat 64 o) := by
  let env := NativeRustcVmX64.Field.frameEnv m0 st F (fun _ ↦ 0) 0
  have h := ewOf_loads env 0 o
  exact (h.trans (by simp only [load_fw (m0 := m0) (st := st) (env := env) rfl rfl, wE])).symm

variable [Labels] in
theorem eval_scratch {env : Env} {st : MachineData}
    (h0 : env.regions[0]? = some (fb m0, F + 8)) (hd : env.mem0 = st.dmem) :
    ewArg ((L 16).eval env) ((L 24).eval env) ((L 32).eval env) = wE m0 st 16 := by
  simp only [L, Sym.eval, load_fw h0 hd, wE]

variable [Labels] in
theorem eval_L {st : MachineData} {ret : BitVec 64} {o : Nat} :
    (L o).eval (NativeRustcVmX64.Field.frameEnv m0 st F (fun _ ↦ 0) ret) = fw m0 st o :=
  load_fw rfl rfl o

variable [Labels] in
theorem wE_write {env : Env} {st' : MachineData} {S : SState} (hm : Match env S st')
    (h0 : env.regions[0]? = some (fb m0, F + 8)) {o : Nat} (ho : o + 24 ≤ F + 8)
    {a b c : Sym} (hw : WrE S o a b c) :
    wE m0 st' o = ewArg (a.eval env) (b.eval env) (c.eval env) := by
  unfold wE
  rw [fw_write hm h0 (by omega) hw.1, fw_write hm h0 (by omega) hw.2.1,
    fw_write hm h0 (by omega) hw.2.2]

variable [Labels] in
theorem wE_keep {env : Env} {st st' : MachineData} {S : SState} (hm : Match env S st')
    (h0 : env.regions[0]? = some (fb m0, F + 8)) (hd : env.mem0 = st.dmem)
    {o : Nat} (ho : o + 24 ≤ F + 8) (hs : KeepW S [o, o + 8, o + 16]) :
    wE m0 st' o = wE m0 st o := by
  unfold wE
  rw [fw_keep hm h0 hd (by omega) (hs _ (by simp)),
    fw_keep hm h0 hd (by omega) (hs _ (by simp)),
    fw_keep hm h0 hd (by omega) (hs _ (by simp))]

theorem Fixed.congr {st st' : MachineData} (h : Fixed m0 st)
    (he : ∀ o ∈ kfo, fw m0 st' o = fw m0 st o) : Fixed m0 st' := by
  intro p hp
  rw [he p.1 (kf_fst m0 ▸ List.mem_map_of_mem hp)]
  exact h p hp

theorem wE_after_mul {st st' : MachineData} {o : Nat} (ho : 40 ≤ o) (hb : o + 24 ≤ F + 8)
    (hS : StackOk m0 tableWeightsStack) (hr : rspOf st = fb m0)
    (hd : Changes st st' ewMulStack (fb m0 + 16#64) 24) : wE m0 st' o = wE m0 st o := by
  unfold wE
  rw [fw_after_mul ho (by omega) hS hr hd,
    fw_after_mul (by omega) (by omega) hS hr hd, fw_after_mul (by omega) (by omega) hS hr hd]

variable [Labels] in
/-- `cmp`'s unsigned below of two words. -/
theorem eval_ult (env : Env) (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]

variable [Labels] in
/-- The three limbs of a conditional move select one whole extension element. -/
theorem select_factor {env : Env} {c j : Nat} (hc : c < 2 ^ 64) (hj : j < 6)
    {i a0 a1 a2 b0 b1 b2 : Sym} (hi : i.eval env = BitVec.ofNat 64 c)
    (hh : (L (hoff j)).eval env = hword m0 j)
    (ha : ewArg (a0.eval env) (a1.eval env) (a2.eval env) = fac m0 c)
    (hb : ewArg (b0.eval env) (b1.eval env) (b2.eval env) = ch m0 c) :
    ewArg ((selected j i a0 b0).eval env) ((selected j i a1 b1).eval env)
      ((selected j i a2 b2).eval env) = factor m0 c j := by
  simp only [selected, Sym.eval, eval_ult, hi, hh, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc,
    ← H_getD hj, decide_eq_true_eq, factor]
  split <;> assumption
end

end NativeRustcVmX64.Tables.TableWeights

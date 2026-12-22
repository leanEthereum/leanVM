module

public import NativeRustcVmArm.Program.BlockValue.Exec
public import NativeRustcVmArm.Spec.Program
public import Bridge.NativeRustcVmArm.Code.Vm.Kmul.Names
public meta import NativeRustcVmArm.Program.BlockValue.Exec

/-!
# `block_value`: the model step by step, the reads, the states (AArch64)

From the entry state `m0` (`out` X0, the words X1, X2, the cursor X3, `low` X4, X5): the model's
loops one step at a time (`wordSum`, `positionsSum_succ`, `getW`, `getL`), the reads of a body
(`rd_word`, `rd_low`), the body (`Fr`, the frame with `out` and the cursor as outputs) and the
registers it keeps (`Base`), the loops' heads (`Cm` and its extensions `PSt`, `WSt`), and a block
writing its outputs (`Fr.of_out`).
-/

namespace NativeRustcVmArm.Program.BlockValue

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVmArm.Whir
open NativeRustcVm (Region wordOf wordsOf ewOf ewsOf WordAt EWAt)

@[expose] public section

/-- The stack `block_value` uses. -/
abbrev NB : Nat := programBlockValueStack

/-- The arguments. -/
abbrev oA (m0 : MachineData) : BitVec 64 := m0.regs.X0.toBitVec
abbrev wA (m0 : MachineData) : BitVec 64 := m0.regs.X1.toBitVec
abbrev wN (m0 : MachineData) : Nat := m0.regs.X2.toNat
abbrev cA (m0 : MachineData) : BitVec 64 := m0.regs.X3.toBitVec
abbrev lA (m0 : MachineData) : BitVec 64 := m0.regs.X4.toBitVec
abbrev lN (m0 : MachineData) : Nat := m0.regs.X5.toNat

/-- The program, `low`, the result. -/
abbrev prog (m0 : MachineData) : NativeVm.Model.Program := progOf m0 m0.regs.X1 m0.regs.X2
abbrev lowOf (m0 : MachineData) : Array EW := slice m0 m0.regs.X4 m0.regs.X5
abbrev res (m0 : MachineData) : Option (EW × Nat) := programBlockValueRes m0

/-- Word `j` and `low`'s element `j` at the entry. -/
def wd (m0 : MachineData) (j : Nat) : UInt64 := wordOf m0.dmem (wA m0 + BitVec.ofNat 64 (8 * j))
def lw (m0 : MachineData) (j : Nat) : EW := ewOf m0.dmem (lA m0 + BitVec.ofNat 64 (24 * j))

/-- The outputs: `out` and the cursor. -/
def outs (m0 : MachineData) : List Region := [⟨oA m0, 32⟩, ⟨cA m0, 8⟩]

/-- The frame's base. -/
def fbOf (m0 : MachineData) : BitVec 64 := m0.regs.SP.toBitVec - BitVec.ofNat 64 144

/-- A state of the body. -/
abbrev Fr (m0 st : MachineData) : Prop := Frame m0 144 NB slots (outs m0) st

/-- What every state of the body keeps: the frame, the arguments. -/
structure Base (m0 st : MachineData) : Prop where
  fr : Fr m0 st
  x0 : st.regs.X0 = m0.regs.X0
  x1 : st.regs.X1 = m0.regs.X1
  x2 : st.regs.X2 = m0.regs.X2
  x3 : st.regs.X3 = m0.regs.X3
  x4 : st.regs.X4 = m0.regs.X4
  x5 : st.regs.X5 = m0.regs.X5

/-- The values' loop: `cnt` values, `i` done, the cursor at `at`, the block's value `B` so far. -/
structure Cm (m0 : MachineData) (cnt i a : Nat) (B : EW) (st : MachineData) : Prop where
  base : Base m0 st
  x6 : st.regs.X6.toNat = cnt
  x23 : st.regs.X23.toNat = i
  x27 : st.regs.X27.toNat = a
  cur : WordAt st.dmem (cA m0) a.toUInt64
  x28 : st.regs.X28 = B.c0
  x26 : st.regs.X26 = B.c1
  x25 : st.regs.X25 = B.c2
  x29 : st.regs.X29 = 24
  hi : i < cnt
  hat : a ≤ wN m0

/-- The positions' loop (`b7`): the value, its positions left, their weights' sum so far. -/
structure PSt (m0 : MachineData) (cnt i a : Nat) (B : EW) (v : UInt64) (left : Nat) (s : EW)
    (st : MachineData) : Prop where
  cm : Cm m0 cnt i a B st
  x22 : st.regs.X22 = 4
  x19 : st.regs.X19 = v
  x9 : st.regs.X9.toNat = left
  hl : left ≠ 0
  x8 : st.regs.X8 = s.c0
  x21 : st.regs.X21 = s.c1
  x20 : st.regs.X20 = s.c2

/-- A word's positions (`b9`): the cursor past the word, its positions `P` shifted, `n` of it,
`k` left. -/
structure WSt (m0 : MachineData) (cnt i a : Nat) (B : EW) (v : UInt64) (left : Nat) (s : EW)
    (P : UInt64) (n k : Nat) (st : MachineData) : Prop where
  ps : PSt m0 cnt i a B v left s st
  x10 : st.regs.X10 = P
  x11 : st.regs.X11.toNat = n
  x12 : st.regs.X12.toNat = k
  hn : n = min left 4
  hk : 1 ≤ k ∧ k ≤ n

end

public section

variable {m0 : MachineData}

/-! ## The model, step by step -/

/-- The weights of `k` positions packed in `P` from its low 16 bits (`low`'s elements), added to
`s`: the loop over a word's positions. -/
@[expose] def wordSum (low : Array EW) (P : UInt64) : Nat → EW → Option EW
  | 0, s => some s
  | k + 1, s => (low[(P &&& 0xffff).toNat]?).bind fun w ↦ wordSum low (P >>> 16) k (s + w)

theorem shr16 (P : UInt64) {j : Nat} (hj : j < 3) :
    (P >>> (16 * j).toUInt64) >>> 16 = P >>> (16 * (j + 1)).toUInt64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat]
  rw [← Nat.shiftRight_add]
  congr 1
  interval_cases j <;> rfl

theorem foldlM_inner (low : Array EW) (P : UInt64) : ∀ (n j : Nat) (s : EW), j + n ≤ 4 →
    (List.range' j n).foldlM (fun sum k ↦
      (low[((P >>> (16 * k).toUInt64) &&& 0xffff).toNat]?).bind fun weight ↦ some (sum + weight)) s =
      wordSum low (P >>> (16 * j).toUInt64) n s
  | 0, _, _, _ => rfl
  | n + 1, j, s, h => by
    rw [List.range'_succ, List.foldlM_cons]
    simp only [wordSum]
    cases hw : low[((P >>> (16 * j).toUInt64) &&& 0xffff).toNat]? with
    | none => rfl
    | some w =>
      simp only [Option.bind_some]
      refine (foldlM_inner low P n (j + 1) (s + w) (by omega)).trans ?_
      cases n with
      | zero => rfl
      | succ n => rw [shr16 P (by omega)]

/-- **A word of positions**: its weights, then the positions left. -/
theorem positionsSum_succ (p : NativeVm.Model.Program) (low : Array EW) {left : Nat} (hl : left ≠ 0)
    (start : Nat) (sum : EW) :
    p.positionsSum low left start sum = (p.words[start]?).bind fun packed ↦
      (wordSum low packed (min left 4) sum).bind fun s ↦
        p.positionsSum low (left - min left 4) (start + 1) s := by
  rw [NativeVm.Model.Program.positionsSum, dite_eq_right_of_eq_false (eq_false hl)]
  cases p.words[start]? with
  | none => rfl
  | some packed =>
    have e := foldlM_inner low packed (min left packedPositions) 0 sum
      (by simp only [packedPositions]; omega)
    rw [Nat.mul_zero, Nat.toUInt64_eq, ← List.range_eq_range',
      show packed >>> UInt64.ofNat 0 = packed from UInt64.shiftRight_zero] at e
    exact congrArg (fun o ↦ o.bind fun s ↦ p.positionsSum low (left - min left 4) (start + 1) s) e

theorem positionsSum_zero (p : NativeVm.Model.Program) (low : Array EW) (start : Nat) (sum : EW) :
    p.positionsSum low 0 start sum = some (sum, start) := by
  rw [NativeVm.Model.Program.positionsSum, dite_eq_left_of_eq_true (eq_self 0)]

/-- The program's word `j`: the entry's, for `j` below the count. -/
theorem getW (j : Nat) : (prog m0).words[j]? = if j < wN m0 then some (wd m0 j) else none := by
  simp only [prog, progOf, List.getElem?_toArray, wordsOf, List.getElem?_map]
  by_cases h : j < m0.regs.X2.toNat
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [wN, wd, h]
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
    simp [wN, h]

/-- `low`'s element `j`. -/
theorem getL (j : Nat) : (lowOf m0)[j]? = if j < lN m0 then some (lw m0 j) else none := by
  simp only [lowOf, slice, List.getElem?_toArray, NativeRustcVm.ewsOf, List.getElem?_map]
  by_cases h : j < m0.regs.X5.toNat
  · rw [List.getElem?_eq_getElem (by simpa using h)]
    simp [lN, lw, h]
  · rw [List.getElem?_eq_none (by simp only [List.length_range]; omega)]
    simp [lN, h]

/-! ## The precondition -/

theorem pre_parts (h : ProgramBlockValuePre m0) :
    StackOk m0 NB ∧ AreaOk m0 (wA m0) (8 * wN m0) NB ∧
      SliceOk m0 m0.regs.X4 m0.regs.X5 NB ∧ AreaOk m0 (cA m0) 8 NB ∧ AreaOk m0 (oA m0) 32 NB ∧
      Apart (cA m0) 8 (oA m0) 32 ∧ Apart (cA m0) 8 (wA m0) (8 * wN m0) ∧
      Apart (cA m0) 8 (lA m0) (24 * lN m0) ∧ Apart (oA m0) 32 (wA m0) (8 * wN m0) ∧
      Apart (oA m0) 32 (lA m0) (24 * lN m0) :=
  h

theorem stack_eq : NB = 256 := rfl

theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 144 := by native_decide

theorem slots_ge : ∀ p ∈ slots, 48 ≤ p.1 := by native_decide

theorem x30_mem : XReg.X30 ∈ slots.map (·.2) :=
  List.mem_map.mpr ⟨(56, .X30), by simp [slots], rfl⟩

/-- The outputs, each apart from an area apart from both. -/
theorem outs_apart {a : BitVec 64} {n : Nat} (h : ProgramBlockValuePre m0)
    (ho : Apart (oA m0) 32 a n) (hc : Apart (cA m0) 8 a n) :
    ∀ r ∈ outs m0, Apart a n r.addr r.size ∧ NoWrap r.addr r.size := by
  obtain ⟨-, -, -, hc8, ho24, -⟩ := pre_parts h
  intro r hr
  simp only [outs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨NativeRustcVm.Apart.symm ho, ho24.1.2⟩
  · exact ⟨NativeRustcVm.Apart.symm hc, hc8.1.2⟩

/-! ## Reads -/

section
variable {st : MachineData}

/-- **Word `j`** in a body is the entry's. -/
theorem rd_word (h : ProgramBlockValuePre m0) (hfr : Fr m0 st) {j : Nat} (hj : j < wN m0) :
    wordOf st.dmem (wA m0 + BitVec.ofNat 64 (8 * j)) = wd m0 j := by
  obtain ⟨hS, hw, -, -, -, -, hcw, -, how, -⟩ := pre_parts h
  have hj' : j < m0.regs.X2.toNat := hj
  have ew : wN m0 = m0.regs.X2.toNat := rfl
  refine NativeRustcVm.wordOf_congr fun i hi ↦ ?_
  rw [NativeRustcVm.addr_add_add]
  exact hfr.get?_arg hS hw (outs_apart h how hcw) _ (by omega)

/-- **`low`'s element `j`** in a body is the entry's. -/
theorem rd_low (h : ProgramBlockValuePre m0) (hfr : Fr m0 st) {j : Nat} (hj : j < lN m0) :
    ewOf st.dmem (lA m0 + BitVec.ofNat 64 (24 * j)) = lw m0 j := by
  obtain ⟨hS, -, hl, -, -, -, -, hcl, -, hol⟩ := pre_parts h
  have hj' : j < m0.regs.X5.toNat := hj
  have el : lN m0 = m0.regs.X5.toNat := rfl
  refine NativeRustcVm.ewOf_congr fun i hi ↦ ?_
  rw [NativeRustcVm.addr_add_add]
  exact hfr.get?_arg hS hl (outs_apart h hol hcl) _ (by omega)

end

/-! ## Windows and environments -/

/-- A window of `l` bytes at `o` inside an area of `n` bytes. -/
theorem window {m : MachineData} {a : BitVec 64} {n o l : Nat} (hr : Readable m a n)
    (hl : o + l ≤ n) (hl0 : 0 < l) :
    Readable m (a + BitVec.ofNat 64 o) l ∧ (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  obtain ⟨hm, hw⟩ := hr
  unfold NoWrap at hw
  have ht : (a + BitVec.ofNat 64 o).toNat = a.toNat + o :=
    NativeRustcVm.toNat_add_ofNat (by omega)
  refine ⟨⟨fun j hj ↦ ?_, by unfold NoWrap; omega⟩, ht⟩
  rw [NativeRustcVm.addr_add]
  exact hm _ (by omega)

/-- An index scaled by `8` (`[xn, xm, lsl #3]`). -/
theorem memExtend3 (x : BitVec 64) :
    BitVec.ofInt 64 (x.apply_mem_extend ⟨.UXTX, .E3⟩) = BitVec.ofNat 64 (8 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.apply_mem_extend, BitVec.unsigned]
  rw [Int.shiftLeft_eq, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  push_cast
  omega

/-- `[x1, xi, lsl #3]` at index `j`: word `j`. -/
theorem wIdx_eval [Labels] {env : Env} {j : Nat} (hj : j < 2 ^ 61) (h1 : env.regs .X1 = wA m0)
    {i : XReg} (hi : env.regs i = BitVec.ofNat 64 j) :
    (wIdx i).eval env = wA m0 + BitVec.ofNat 64 (8 * j) := by
  simp only [wIdx, Sym.eval, BinOp.apply, UnOp.apply, Sym.low_W64, Sym.ext_W64, h1, hi,
    memExtend3, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega)]

/-- `umaddl` at index `j` computes the address of `low`'s element `j`. -/
theorem lIdx_eval [Labels] {env : Env} {j : Nat} (hj : j < 2 ^ 32) (h4 : env.regs .X4 = lA m0)
    (h13 : env.regs .X13 = BitVec.ofNat 64 j) (h29 : env.regs .X29 = 24#64) :
    lIdx.eval env = lA m0 + BitVec.ofNat 64 (24 * j) := by
  simp only [lIdx, Sym.eval, BinOp.apply, UnOp.apply, Sym.low_W64, Sym.ext_W64, h4, h13, h29,
    Sym.low_W32, Sym.ext_W32]
  rw [BitVec.add_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  simp only [MemWidth.bits, Nat.reducePow, Nat.reduceMod]
  have h64 : j % 18446744073709551616 = j := Nat.mod_eq_of_lt (by omega)
  have h32 : j % 4294967296 = j := Nat.mod_eq_of_lt hj
  rw [h64, h32, h64, Nat.mul_comm j 24]

/-- The cursor and word `j` (`rdS`'s regions). -/
theorem wf_rd [Labels] (h : ProgramBlockValuePre m0) {st : MachineData} (hfr : Fr m0 st) {j : Nat}
    (hj : j < wN m0) :
    (Env.ofMachine st [(cA m0, 8), (wA m0 + BitVec.ofNat 64 (8 * j), 8)]).WF := by
  obtain ⟨-, hw, -, hc, -, -, hcw, -⟩ := pre_parts h
  have hj' : j < m0.regs.X2.toNat := hj
  have ew : wN m0 = m0.regs.X2.toNat := rfl
  obtain ⟨hr, ht⟩ := window hw.1 (o := 8 * j) (l := 8) (by omega) (by native_decide)
  have hr' := hfr.readable hr
  have hc' := hfr.readable hc.1
  refine Env.wf_of ⟨⟨hc'.1, hc'.2⟩, ⟨hr'.1, hr'.2⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
  show Apart (cA m0) 8 (wA m0 + BitVec.ofNat 64 (8 * j)) 8
  unfold Apart at hcw ⊢
  rw [ht]
  omega

/-- `low`'s element `j` (`lowS`'s region). -/
theorem wf_low [Labels] (h : ProgramBlockValuePre m0) {st : MachineData} (hfr : Fr m0 st) {j : Nat}
    (hj : j < lN m0) : (Env.ofMachine st [(lA m0 + BitVec.ofNat 64 (24 * j), 24)]).WF := by
  obtain ⟨-, -, hl, -⟩ := pre_parts h
  have hj' : j < m0.regs.X5.toNat := hj
  have el : lN m0 = m0.regs.X5.toNat := rfl
  obtain ⟨hr, -⟩ := window hl.1 (o := 24 * j) (l := 24) (by omega) (by native_decide)
  exact wf_one (hfr.readable hr).1 (hfr.readable hr).2

/-- The cursor (`curS`'s region). -/
theorem wf_cur [Labels] (h : ProgramBlockValuePre m0) {st : MachineData} (hfr : Fr m0 st) :
    (Env.ofMachine st [(cA m0, 8)]).WF := by
  obtain ⟨-, -, -, hc, -⟩ := pre_parts h
  exact wf_one (hfr.readable hc.1).1 (hfr.readable hc.1).2

/-- `out` (`outS`'s region). -/
theorem wf_out [Labels] (h : ProgramBlockValuePre m0) {st : MachineData} (hfr : Fr m0 st) :
    (Env.ofMachine st [(oA m0, 32)]).WF := by
  obtain ⟨-, -, -, -, ho, -⟩ := pre_parts h
  exact wf_one (hfr.readable ho.1).1 (hfr.readable ho.1).2

/-- The frame (`frS`'s region). -/
theorem wf_fr [Labels] (h : ProgramBlockValuePre m0) {st : MachineData} (hfr : Fr m0 st) :
    (Env.ofMachine st [(fbOf m0, 144)]).WF := by
  obtain ⟨hS, -⟩ := pre_parts h
  obtain ⟨hfmap, hfnw, -⟩ := frame_ok hS (show 144 ≤ NB by native_decide)
  exact wf_one (hfr.readable ⟨hfmap, hfnw⟩).1 hfnw

/-- The frame and `out` (`exitS`'s regions). -/
theorem wf_exit [Labels] (h : ProgramBlockValuePre m0) {st : MachineData} (hfr : Fr m0 st) :
    (Env.ofMachine st [(fbOf m0, 144), (oA m0, 32)]).WF := by
  obtain ⟨hS, -, -, -, ho, -⟩ := pre_parts h
  have hF : 144 ≤ NB := by native_decide
  obtain ⟨hfmap, hfnw, hfe⟩ := frame_ok hS hF
  have hfr' := hfr.readable (show Readable m0 (fbOf m0) 144 from ⟨hfmap, hfnw⟩)
  have ho' := hfr.readable ho.1
  refine Env.wf_of ⟨⟨hfr'.1, hfr'.2⟩, ⟨ho'.1, ho'.2⟩, trivial⟩ (List.pairwise_pair.mpr ?_)
  have := apart_frame ho.2 hF hS.2.1
  have hfb : (fbOf m0).toNat = m0.regs.SP.toBitVec.toNat - 144 := hfe
  unfold Apart at this
  rw [hfe] at this
  show (fbOf m0).toNat + 144 ≤ (oA m0).toNat ∨ (oA m0).toNat + 32 ≤ (fbOf m0).toNat
  omega

/-- The frame matches `frS`. -/
theorem match_fr [Labels] (h : ProgramBlockValuePre m0) {st : MachineData} (hfr : Fr m0 st) :
    Match (Env.ofMachine st [(fbOf m0, 144)]) frS st := by
  obtain ⟨hS, -⟩ := pre_parts h
  exact match_ofMachine ⟨rfl, fun _ ↦ frame_aligned hS (show 144 ≤ NB by native_decide) rfl, trivial⟩
    (by rw [hfr.sp]; simp [Sym.eval, fbOf]) trivial trivial trivial trivial

/-! ## Blocks of the body -/

section
variable [Labels] {st st' : MachineData}

/-- A register a block kept. -/
theorem reg_kept {regions : List (BitVec 64 × Nat)} {S₀ S : SState}
    (hm₀ : Match (Env.ofMachine st regions) S₀ st) (hm : Match (Env.ofMachine st regions) S st')
    {r : XReg} (h₀ : S₀.reg r = some (.reg r)) (h : S.reg r = some (.reg r)) :
    st'.regs.getXReg r = st.regs.getXReg r :=
  Match.reg_eq hm₀ hm h₀ h

omit [Labels] in
/-- A block keeping X0 to X5 keeps a body's arguments. -/
theorem Base.of_keep (hb : Base m0 st) (hfr : Fr m0 st')
    (h : ∀ r ∈ [XReg.X0, .X1, .X2, .X3, .X4, .X5], st'.regs.getXReg r = st.regs.getXReg r) :
    Base m0 st' :=
  ⟨hfr, (h .X0 (by simp)).trans hb.x0, (h .X1 (by simp)).trans hb.x1,
    (h .X2 (by simp)).trans hb.x2, (h .X3 (by simp)).trans hb.x3, (h .X4 (by simp)).trans hb.x4,
    (h .X5 (by simp)).trans hb.x5⟩

/-- **A block writing the cursor** (region 0 of `rdS`) keeps a body. -/
theorem Fr.of_cur {env : Env} {S₀ S₁ : SState} (h : ProgramBlockValuePre m0) (hb : Fr m0 st)
    (hm₀ : Match env S₀ st) (hm : Match env S₁ st') (hwf : env.WF) (hd : st.dmem = env.mem0)
    (hk : keepsRegs S₀ S₁ (freeRegs slots) = true) (hr : env.regions[0]? = some (cA m0, 8))
    (hall : ∀ w ∈ S₁.mem, w.r = 0 ∧ w.off + w.n ≤ 8) : Fr m0 st' := by
  obtain ⟨hS, -, -, hc, -⟩ := pre_parts h
  have hF : 144 ≤ NB := by native_decide
  obtain ⟨-, hfnw, hfe⟩ := frame_ok hS hF
  refine hb.of_block hm₀ hm hwf hd hk hr le_rfl hall
    (fun p hp ↦ .inl ⟨⟨cA m0, 8⟩, by simp [outs], hp⟩) (fun q hq i hi ↦ ?_)
  have hap := apart_frame hc.2 hF hS.2.1
  have hq' := slots_le q hq
  rw [NativeRustcVm.addr_add_add]
  refine not_inRange_of_apart (n := 144) ?_ hfnw hc.1.2 (show q.1 + i < 144 by omega)
  have hfb : (fbOf m0).toNat = m0.regs.SP.toBitVec.toNat - 144 := hfe
  unfold Apart at hap ⊢; rw [hfe] at hap; show (fbOf m0).toNat + 144 ≤ _ ∨ _; omega

/-- **A block writing `out`** (region 0 of `outS`) keeps a body. -/
theorem Fr.of_out {env : Env} {S₀ S₁ : SState} (h : ProgramBlockValuePre m0) (hb : Fr m0 st)
    (hm₀ : Match env S₀ st) (hm : Match env S₁ st') (hwf : env.WF) (hd : st.dmem = env.mem0)
    (hk : keepsRegs S₀ S₁ (freeRegs slots) = true) (hr : env.regions[0]? = some (oA m0, 32))
    (hall : ∀ w ∈ S₁.mem, w.r = 0 ∧ w.off + w.n ≤ 32) : Fr m0 st' := by
  obtain ⟨hS, -, -, -, ho, -⟩ := pre_parts h
  have hF : 144 ≤ NB := by native_decide
  obtain ⟨-, hfnw, hfe⟩ := frame_ok hS hF
  refine hb.of_block hm₀ hm hwf hd hk hr le_rfl hall
    (fun p hp ↦ .inl ⟨⟨oA m0, 32⟩, by simp [outs], hp⟩) (fun q hq i hi ↦ ?_)
  have hap := apart_frame ho.2 hF hS.2.1
  have hq' := slots_le q hq
  rw [NativeRustcVm.addr_add_add]
  refine not_inRange_of_apart (n := 144) ?_ hfnw ho.1.2 (show q.1 + i < 144 by omega)
  have hfb : (fbOf m0).toNat = m0.regs.SP.toBitVec.toNat - 144 := hfe
  unfold Apart at hap ⊢; rw [hfe] at hap; show (fbOf m0).toNat + 144 ≤ _ ∨ _; omega

/-- **A block writing the frame below the slots** (`frS`) keeps a body. -/
theorem Fr.of_low {S₁ : SState} (h : ProgramBlockValuePre m0) (hb : Fr m0 st)
    (hm : Match (Env.ofMachine st [(fbOf m0, 144)]) S₁ st')
    (hk : keepsRegs frS S₁ (freeRegs slots) = true)
    (hall : ∀ w ∈ S₁.mem, w.r = 0 ∧ w.off + w.n ≤ 48) : Fr m0 st' := by
  obtain ⟨hS, -⟩ := pre_parts h
  have hF : 144 ≤ NB := by native_decide
  refine hb.of_block (match_fr h hb) hm (wf_fr h hb) rfl hk (r := 0) rfl (by native_decide) hall
    (fun p hp ↦ .inr (inRange_frame_sub hS hF (o := 0) (n := 48) (by omega)
      (by rw [NativeRustcVm.addr_add_zero]; exact hp)))
    (fun q hq j hj ↦ by
      have := not_inRange_slot hS hF (o := 0) (n := 48) (by omega) (slots_le q hq) hj
        (.inl (by have := slots_ge q hq; omega))
      rwa [NativeRustcVm.addr_add_zero] at this)

end

/-! ## Word facts -/

theorem toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem toUInt64_toNat {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by
  simp [Nat.toUInt64_eq]; omega

theorem add1_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : n + 1 < 2 ^ 64) :
    (x + BitVec.ofNat 64 1).toNat = n + 1 := by
  rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.one_mod]
  omega

theorem add2_toNat {x : BitVec 64} {n : Nat} (h : x.toNat = n) (hn : n + 2 < 2 ^ 64) :
    (x + BitVec.ofNat 64 2).toNat = n + 2 := by
  rw [BitVec.toNat_add, h, BitVec.toNat_ofNat]
  omega

/-- `x & 0xffff`. -/
theorem and_ffff (P : UInt64) : (P.toBitVec &&& BitVec.ofNat 64 65535).toNat = (P &&& 0xffff).toNat := rfl

/-- `lsr x, x, #r`. -/
theorem lsr_toNat (x : BitVec 64) {r : Nat} (hr : r < 64) :
    (evalUBFM (w := RegWidth.W64) x r 63).toNat = x.toNat >>> r := by
  have hx := x.isLt
  have hlt : x.toNat >>> r < 2 ^ (63 - r + 1) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos r), ← Nat.pow_add,
      show 63 - r + 1 + r = 64 by omega]
    exact hx
  simp [evalUBFM, RegWidth.bits, Nat.mod_eq_of_lt hr, show r ≤ 63 by omega, BitVec.take,
    Nat.mod_eq_of_lt hlt]
  exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hx

/-- `lsr #16`. -/
theorem lsr16 (P : UInt64) : UnOp.apply (.ubfm 16 63) .W64 P.toBitVec = (P >>> 16).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  simp only [UnOp.apply, Sym.ext_W64, Sym.low_W64]
  rw [lsr_toNat _ (by native_decide)]
  rfl

end

end NativeRustcVmArm.Program.BlockValue

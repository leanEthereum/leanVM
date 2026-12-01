module

public import X86.Pilot.FinishGrow
public import X86.Spec.Bytes
public import X86.Code.F.Grow_amortized_64a997ee
public import X86.Code.F.Grow_amortized_85c4b444
public meta import X86.Code.F.Grow_amortized_64a997ee
public meta import X86.Code.F.Grow_amortized_85c4b444
public meta import X86.Sym

/-!
# Pilot: `RawVecInner::grow_amortized`

`grow_amortized(self, len, additional, align, elem_size)` returns `Result<(), TryReserveError>` in RAX (`Ok` is
`usize::MAX`): `len + additional` overflowing gives `Err(CapacityOverflow)` (0) at once; else the new capacity
`max(min_non_zero_cap, max(2 * cap, len + additional))` goes to `finish_grow` with the current block, and on `Ok` the
header `(cap, ptr)` at `self` takes the new capacity and block, on `Err` RAX takes the error's word at 8. Two copies in
the binary (`lean_xmss`'s and `verifier`'s) have the same code up to their labels, each calling its own copy of
`finish_grow`: one proof (`spec`) over any code whose walks are the reference copy's, the call's label a parameter.

The walks: from the entry to the call (cut before it), the call, back from it. The frame (region 1, from 64 below
RSP): `finish_grow`'s return slot, a pad, its result (24 bytes at 16), three pushes, the return address; the callee's
stack lies below it in the window `W`.
-/

namespace X86.Pilot.GrowAmortized

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GrowKit
open X86.Pilot.FinishGrow (gt_iff pow2_le)

@[expose] public section

/-- The reference copy. -/
abbrev rc := X86.Code.F.Grow_amortized_64a997ee.code
abbrev rj := X86.Code.F.Grow_amortized_64a997ee.jumps

/-- `self` (region 0) and the frame (region 1). -/
def SA : SState := init [16, 72] [(.rdi, .ptr 0 0), (.rsp, .ptr 1 64)]
/-- Before the call. -/
def SC : SState := init [16, 72] [(.rsp, .ptr 1 8)]
/-- Back from the call. -/
def SB : SState := init [16, 72] [(.rbx, .ptr 0 0), (.r15, .ptr 1 16), (.rsp, .ptr 1 8)]

sym_walk wA := run rc rj [31] 0 SA
sym_walk wC := run rc rj [] 31 SC
sym_walk wB := run rc rj [] 32 SB

/-- `elem_size < 1025` as a byte. -/
def bS : Sym := .bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.reg .r8) (.lit 1025)) (.lit 1) (.lit 0))
/-- `min_non_zero_cap`. -/
def minS : Sym := .ite (.not (.cmp .eq .W64 (.reg .r8) (.lit 1)))
  (.bin .add .W64 (.bin .add .W64 bS (.bin .mul .W64 bS (.lit 2))) (.lit 1)) (.lit 8)
def twoS : Sym := .bin .add .W64 (.load 0 0 8) (.load 0 0 8)
def reqS : Sym := .bin .add .W64 (.reg .rdx) (.reg .rsi)
def maxS : Sym := .ite (.and (.not (.cmp .ult .W64 twoS reqS)) (.not (.cmp .eq .W64 twoS reqS))) twoS reqS
/-- The new capacity. -/
def ncS : Sym := .ite (.or (.cmp .ult .W64 minS maxS) (.cmp .eq .W64 minS maxS)) maxS minS
/-- No carry from `len + additional`. -/
def ncC : SBool := .not (.cmp .addC .W64 (.reg .rdx) (.reg .rsi))
/-- The result's tag not 1. -/
def okC : SBool := .not (.cmp .eq .W32 (.load 1 16 4) (.lit 1))

def pops : List (Reg64 × Nat) := [(.rbx, 40), (.r14, 48), (.r15, 56)]
def regs12 : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9, .rbx, .rbp, .r12, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 1 16) && wA.S0.reg .rsi == some (.load 0 0 8) &&
    wA.S0.reg .rdx == some (.load 0 8 8) && wA.S0.reg .rcx == some ncS && wA.S0.reg .r8 == some (.reg .rcx) &&
    wA.S0.reg .r9 == some (.reg .r8) && wA.S0.reg .rsp == some (.ptr 1 8) && wA.S0.reg .rbx == some (.ptr 0 0) &&
    wA.S0.reg .r14 == some ncS && wA.S0.reg .r15 == some (.ptr 1 16) && wA.S0.reg .rbp == some (.reg .rbp) &&
    wA.S0.reg .r12 == some (.reg .r12) && wA.S0.reg .r13 == some (.reg .r13) &&
    loadSym wA.S0.mem 1 40 8 == .reg .rbx && loadSym wA.S0.mem 1 48 8 == .reg .r14 &&
    loadSym wA.S0.mem 1 56 8 == .reg .r15 && writesWithin wA.S0 [(1, 40, 64)] && wA.S0.regions == [16, 72] &&
    wA.S1.reg .rax == some (.lit 0) && wA.S1.reg .rsp == some (.ptr 1 72) && csOk wA.S1 && wA.S1.mem == []) =
    true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 1 0) && regs12.all (fun q => wC.S0.reg q == some (.reg q)) &&
    writesWithin wC.S0 [(1, 0, 8)] && wC.S0.regions == [16, 72]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rax == some (.lit 18446744073709551615) && wB.S0.reg .rsp == some (.ptr 1 72) &&
    popsOk wB.S0 1 pops && loadSym wB.S0.mem 0 0 8 == .reg .r14 && loadSym wB.S0.mem 0 8 8 == .load 1 24 8 &&
    writesWithin wB.S0 [(0, 0, 16)] && wB.S0.regions == [16, 72] &&
    wB.S1.reg .rax == some (.load 1 24 8) && wB.S1.reg .rsp == some (.ptr 1 72) && popsOk wB.S1 1 pops &&
    wB.S1.mem == []) = true := by decide +kernel

/-! The other copy's walks. -/

theorem a3 : run X86.Code.F.Grow_amortized_85c4b444.code X86.Code.F.Grow_amortized_85c4b444.jumps [31] 0 SA =
    run rc rj [31] 0 SA := by
  decide +kernel
theorem c3 : run X86.Code.F.Grow_amortized_85c4b444.code X86.Code.F.Grow_amortized_85c4b444.jumps [] 31 SC =
    some [⟨[], wC.S0, .call X86.Code.F.Finish_grow_e8932da2.sym 32⟩] := by decide +kernel
theorem b3 : run X86.Code.F.Grow_amortized_85c4b444.code X86.Code.F.Grow_amortized_85c4b444.jumps [] 32 SB = run rc rj [] 32 SB := by
  decide +kernel

/-! ## Arithmetic -/

theorem ult_eq (x y : BitVec 64) : CmpOp.apply .ult .W64 x y = decide (x.toNat < y.toNat) := by
  simp [CmpOp.apply, BitVec.ult]

theorem eq_eq (x y : BitVec 64) : CmpOp.apply .eq .W64 x y = decide (x.toNat = y.toNat) := by
  simp only [CmpOp.apply, low_W64]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h, this]

/-- `min_non_zero_cap`: 8 for bytes, 4 up to 1 KiB elements, else 1. -/
def minNZ (e : Nat) : Nat := if e = 1 then 8 else if e < 1025 then 4 else 1

theorem minS_eval [Labels] (E : Env) : minS.eval E = BitVec.ofNat 64 (minNZ (E.regs .r8).toNat) := by
  have hb : bS.eval E = BitVec.ofNat 64 (if (E.regs .r8).toNat < 1025 then 1 else 0) := by
    show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if CmpOp.apply .ult .W64 (E.regs .r8) (BitVec.ofNat 64 1025)
      then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
    rw [ult_eq]
    by_cases h : (E.regs .r8).toNat < 1025
    · simp only [BitVec.toNat_ofNat, h, decide_true, ↓reduceIte, show 1025 % 2 ^ 64 = 1025 from rfl]; decide
    · simp only [BitVec.toNat_ofNat, h, decide_false, ↓reduceIte, show 1025 % 2 ^ 64 = 1025 from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte]; decide
  show (if (!(CmpOp.apply .eq .W64 (E.regs .r8) (BitVec.ofNat 64 1))) then BinOp.apply .add .W64
    (BinOp.apply .add .W64 (bS.eval E) (BinOp.apply .mul .W64 (bS.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 1)
    else BitVec.ofNat 64 8) = _
  rw [hb, eq_eq]
  unfold minNZ
  by_cases h1 : (E.regs .r8).toNat = 1
  · simp only [h1, BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 from rfl, decide_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]
  · by_cases h2 : (E.regs .r8).toNat < 1025
    · simp only [BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 from rfl, h1, h2, decide_false, Bool.not_false,
        ↓reduceIte]
      decide
    · simp only [BitVec.toNat_ofNat, show 1 % 2 ^ 64 = 1 from rfl, h1, h2, decide_false, Bool.not_false,
        ↓reduceIte]
      decide

theorem max_eval [Labels] (E : Env) (x y : Sym) :
    (Sym.ite (.and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))) x y).eval E =
      if (y.eval E).toNat < (x.eval E).toNat then x.eval E else y.eval E := by
  show (if (!(CmpOp.apply .ult .W64 (x.eval E) (y.eval E)) && !(CmpOp.apply .eq .W64 (x.eval E) (y.eval E)))
    then x.eval E else y.eval E) = _
  simp only [CmpOp.apply, low_W64]
  rw [gt_iff]
  by_cases h : (y.eval E).toNat < (x.eval E).toNat <;> simp [h]

theorem max2_eval [Labels] (E : Env) (x y : Sym) :
    (Sym.ite (.or (.cmp .ult .W64 x y) (.cmp .eq .W64 x y)) y x).eval E =
      if (x.eval E).toNat ≤ (y.eval E).toNat then y.eval E else x.eval E := by
  show (if (CmpOp.apply .ult .W64 (x.eval E) (y.eval E) || CmpOp.apply .eq .W64 (x.eval E) (y.eval E))
    then y.eval E else x.eval E) = _
  rw [ult_eq, eq_eq]
  by_cases h : (x.eval E).toNat ≤ (y.eval E).toNat
  · rcases Nat.lt_or_eq_of_le h with h' | h' <;> simp [h, h']
  · simp [h, show ¬(x.eval E).toNat < (y.eval E).toNat by omega, show (x.eval E).toNat ≠ (y.eval E).toNat by omega]

theorem ofNat_max {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 b).toNat < (BitVec.ofNat 64 a).toNat then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (max a b) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : b < a
  · simp [h, Nat.max_eq_left (Nat.le_of_lt h)]
  · simp [h, Nat.max_eq_right (by omega : a ≤ b)]

theorem ofNat_max2 {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat then BitVec.ofNat 64 b else BitVec.ofNat 64 a) =
      BitVec.ofNat 64 (max a b) := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  by_cases h : a ≤ b
  · simp [h, Nat.max_eq_right h]
  · simp [h, Nat.max_eq_left (by omega : b ≤ a)]

theorem minNZ_le (e : Nat) : 1 ≤ minNZ e ∧ minNZ e ≤ 8 := by
  unfold minNZ; split
  · decide
  · split <;> decide

/-- **The new capacity**, from its parts' values. -/
theorem ncS_eval [Labels] (E : Env) {cap req : Nat} (hc : cap < 2 ^ 63) (hr : req < 2 ^ 64)
    (h2 : twoS.eval E = BitVec.ofNat 64 (2 * cap)) (hq : reqS.eval E = BitVec.ofNat 64 req) :
    ncS.eval E = BitVec.ofNat 64 (max (minNZ (E.regs .r8).toNat) (max (2 * cap) req)) := by
  have h8 := minNZ_le (E.regs .r8).toNat
  have hm : maxS.eval E = BitVec.ofNat 64 (max (2 * cap) req) := by
    rw [maxS, max_eval, h2, hq, ofNat_max (by omega) hr]
  rw [ncS, max2_eval, hm, minS_eval, ofNat_max2 (by omega) (by omega)]

/-- A word that is 0 or 1 has its low four bytes so. -/
theorem wordN4 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {v : Nat} (hv : v < 2)
    (h : word d a = BitVec.ofNat 64 v) : wordN d a 4 = BitVec.ofNat 64 v := by
  have hb : ∀ i < 4, d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat ((BitVec.ofNat 64 v).toNat / 256 ^ i)) :=
    fun i hi => by
      have e := byteOf_word hm h (i := i) (by omega)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hm i (by omega))
      rw [hy] at e ⊢
      rw [← e]; rfl
  unfold wordN
  rw [loadInt_of_get? _ _ 4 _ hb, Option.getD_some]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

theorem okC_of [Labels] {E : Env} {x : BitVec 64} {v : Nat} (hv : v < 2) (h : (Sym.load 1 16 4).eval E = x)
    (hx : x = BitVec.ofNat 64 v) : okC.eval E = decide (v ≠ 1) := by
  show (!(CmpOp.apply .eq .W32 ((Sym.load 1 16 4).eval E) (BitVec.ofNat 64 1))) = _
  rw [h, hx]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

/-! ## The contract -/

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def lenOf (m : MachineData) : Nat := (reg m .rsi).toNat
def addOf (m : MachineData) : Nat := (reg m .rdx).toNat
def alignOf (m : MachineData) : Nat := (reg m .rcx).toNat
def elemOf (m : MachineData) : Nat := (reg m .r8).toNat
def capOf (m : MachineData) : Nat := (word m.dmem (selfOf m)).toNat
def ptrOf (m : MachineData) : BitVec 64 := word m.dmem (selfOf m + BitVec.ofNat 64 8)
/-- The current block's size, zero for none. -/
def osz (m : MachineData) : Nat := if capOf m = 0 then 0 else capOf m * elemOf m
/-- The new capacity. -/
def newCap (m : MachineData) : Nat := max (minNZ (elemOf m)) (max (2 * capOf m) (lenOf m + addOf m))
/-- The frame: `finish_grow`'s return slot, a pad, its result, three pushes, the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 64

section
variable [AllocModel]

/-- The window: the callee's stack and the frame; `stack + 200` bytes below RSP, then the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 200)

/-- The precondition: `align` a power of two, `elem_size` nonzero (the callers', the link-time optimizer dropping the
check); the current layout below `2 ^ 63` bytes (`RawVec`'s invariant); `self`'s 16 bytes and the window data memory,
not wrapping, apart from each other and the registry; the current block, when `cap` is nonzero, live with
`cap * elem_size` bytes, data memory, apart from the registry, the window and `self`; the stack aligned and DF clear,
as at a call. -/
structure Pre (m : MachineData) : Prop where
  al2 : alignOf m = 2 ^ (alignOf m).log2
  e0 : elemOf m ≠ 0
  capOk : capOf m * elemOf m < 2 ^ 63
  sp : stack + 200 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (W m) (stack + 208)
  wNw : NoWrap (W m) (stack + 208)
  wG : Apart (W m) (stack + 208) base size
  sMap : Mapped m.dmem (selfOf m) 16
  sNw : NoWrap (selfOf m) 16
  sG : Apart (selfOf m) 16 base size
  sW : Apart (selfOf m) 16 (W m) (stack + 208)
  own : capOf m ≠ 0 → ptrOf m ≠ 0 ∧ live m.dmem (ptrOf m) = some (capOf m * elemOf m) ∧
    Mapped m.dmem (ptrOf m) (capOf m * elemOf m) ∧ NoWrap (ptrOf m) (capOf m * elemOf m) ∧
    Apart (ptrOf m) (capOf m * elemOf m) base size ∧ Apart (ptrOf m) (capOf m * elemOf m) (W m) (stack + 208) ∧
    Apart (ptrOf m) (capOf m * elemOf m) (selfOf m) 16
  df : m.df = false

/-- The postcondition: `Ok` (`usize::MAX`) with `len + additional` not overflowing, the header's capacity the new one
and its block the old one moved (`Moved`); otherwise nothing allocated and the header untouched; every byte outside
`self`, the blocks, the registry and the window as it was; the callee-saved registers kept, every data byte outside
the old block still data memory. -/
def Post (m m' : MachineData) : Prop :=
  (reg m' .rax = BitVec.allOnes 64 → lenOf m + addOf m < 2 ^ 64 ∧
    word m'.dmem (selfOf m) = BitVec.ofNat 64 (newCap m) ∧
    Moved m.dmem m'.dmem (ptrOf m) (osz m) (word m'.dmem (selfOf m + BitVec.ofNat 64 8)) (newCap m * elemOf m)
      (alignOf m) ∧
    SameOutside m.dmem m'.dmem (fun q => InRange (selfOf m) 16 q ∨ InRange (ptrOf m) (osz m) q ∨
      InRange (word m'.dmem (selfOf m + BitVec.ofNat 64 8)) (newCap m * elemOf m) q ∨ InRange base size q ∨
      InRange (W m) (stack + 200) q)) ∧
  (reg m' .rax ≠ BitVec.allOnes 64 → Same m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun q => InRange base size q ∨ InRange (W m) (stack + 200) q)) ∧
  SavedOut m m' (InRange (ptrOf m) (osz m))

omit [AllocModel] in
theorem f72 (m : MachineData) : F m + BitVec.ofNat 64 72 = rspOf m + 8#64 := by
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [AllocModel] in
theorem f64 (m : MachineData) : F m + BitVec.ofNat 64 64 = rspOf m := BitVec.sub_add_cancel _ _

theorem geo {m : MachineData} (hpre : Pre m) :
    (W m).toNat = (rspOf m).toNat - (stack + 200) ∧ (F m).toNat = (rspOf m).toNat - 64 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.sp
  have hw := hpre.wNw
  unfold NoWrap at hw
  have e : (W m).toNat = (rspOf m).toNat - (stack + 200) := by
    unfold W; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  refine ⟨e, ?_, by omega⟩
  unfold F; rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega

/-- The old block misses the window, `self` and the registry. -/
theorem not_old {m : MachineData} (hpre : Pre m) {q : BitVec 64}
    (hq : InRange (W m) (stack + 208) q ∨ InRange (selfOf m) 16 q ∨ InRange base size q) :
    ¬InRange (ptrOf m) (osz m) q := by
  unfold osz
  split
  · exact Nat.not_lt_zero _
  · rename_i hc
    obtain ⟨-, -, -, hnw, hg, hw, ho⟩ := hpre.own hc
    have w0 := hpre.wNw; have o0 := hpre.sNw; have b0 := base_nw (self := ‹AllocModel›)
    unfold NoWrap Apart at *
    rcases hq with h | h | h <;> revert h <;> range_omega

theorem old_byte {m : MachineData} (hpre : Pre m) {i : Nat} (hi : i < osz m) :
    InRange (ptrOf m) (osz m) (ptrOf m + BitVec.ofNat 64 i) := by
  unfold osz at hi ⊢
  split
  · rename_i hc; simp only [hc, ↓reduceIte] at hi; exact absurd hi (Nat.not_lt_zero _)
  · rename_i hc
    simp only [hc, ↓reduceIte] at hi
    exact inRange_add (hpre.own hc).2.2.2.1 hi

theorem win_mapped {m : MachineData} (hpre : Pre m) {q : BitVec 64}
    (h : InRange (W m) (stack + 208) q ∨ InRange (selfOf m) 16 q) : (m.dmem.get? q).isSome := by
  rcases h with h | h
  · have w0 := hpre.wNw
    unfold NoWrap at w0
    rw [inRange_iff w0] at h
    have := hpre.wMap (q.toNat - (W m).toNat) (by omega)
    rwa [show W m + BitVec.ofNat 64 (q.toNat - (W m).toNat) = q from by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
  · have w0 := hpre.sNw
    unfold NoWrap at w0
    rw [inRange_iff w0] at h
    have := hpre.sMap (q.toNat - (selfOf m).toNat) (by omega)
    rwa [show selfOf m + BitVec.ofNat 64 (q.toNat - (selfOf m).toNat) = q from by
      apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this

/-! ## Back from the call -/

/-- Back from the call: the frame's words, `self` and the frame data memory. -/
structure AtB (m d : MachineData) : Prop where
  sp : rspOf d = F m + BitVec.ofNat 64 8
  bx : reg d .rbx = selfOf m
  r15 : reg d .r15 = F m + BitVec.ofNat 64 16
  bp : reg d .rbp = reg m .rbp
  r12 : reg d .r12 = reg m .r12
  r13 : reg d .r13 = reg m .r13
  wds : ∀ p ∈ pops, word d.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1
  ret : word d.dmem (F m + BitVec.ofNat 64 64) = word m.dmem (rspOf m)
  fMap : Mapped d.dmem (F m) 72
  fNw : NoWrap (F m) 72
  sMap : Mapped d.dmem (selfOf m) 16
  sNw : NoWrap (selfOf m) 16
  sF : Apart (selfOf m) 16 (F m) 72

omit [AllocModel] in
/-- **The walk back**: by the result's tag, the header written and `Ok`, or the error's word returned. -/
theorem backB [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hB : run c jt [] 32 SB = run rc rj [] 32 SB) {m : MachineData} {st : MachineState} (h : AtB m st.data)
    (hpc : st.pc = Host.addrOf (k + 32)) {v : Nat} (hv2 : v < 2)
    (hv : word st.data.dmem (F m + BitVec.ofNat 64 16) = BitVec.ofNat 64 v) :
    Eventually (stepX) (fun st3 => st3.pc = retOf m ∧ rspOf st3.data = rspOf m + 8#64 ∧
      (∀ r, calleeSaved r = true → reg st3.data r = reg m r) ∧ st3.data.df = st.data.df ∧
      Kept st.data.dmem st3.data.dmem ∧ SameOutside st.data.dmem st3.data.dmem (InRange (selfOf m) 16) ∧
      (v = 0 → reg st3.data .rax = BitVec.allOnes 64 ∧ word st3.data.dmem (selfOf m) = reg st.data .r14 ∧
        word st3.data.dmem (selfOf m + BitVec.ofNat 64 8) = word st.data.dmem (F m + BitVec.ofNat 64 24)) ∧
      (v = 1 → reg st3.data .rax = word st.data.dmem (F m + BitVec.ofNat 64 24) ∧
        st3.data.dmem = st.data.dmem)) st := by
  have hwf : (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨h.sMap, h.sNw⟩, ⟨h.fMap, h.fNw⟩, trivial⟩ (by simp [h.sF])
  have hm : Match (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0) SB st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.bx.trans (ptr0 rfl).symm, h.r15.trans (eval_ptr rfl 16).symm,
      h.sp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  have hok : okC.eval (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0) = decide (v ≠ 1) :=
    okC_of hv2 (load_eqN (r := 1) rfl h.fMap (by decide)) (wordN4 (h.fMap.shift (by decide)) hv2 hv)
  have h24 : (Sym.load 1 24 8).eval (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0) =
      word st.data.dmem (F m + BitVec.ofNat 64 24) := load_eq (r := 1) rfl h.fMap (by decide)
  have hsave : ∀ (S : SState) (st3 : MachineState),
      Match (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0) S st3.data →
      S.reg .rsp = some (.ptr 1 72) → popsOk S 1 pops = true →
      st3.pc = Int64.ofBitVec ((Sym.load 1 64 8).eval (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)]
        (fun _ => 0) 0)) →
      st3.pc = retOf m ∧ rspOf st3.data = rspOf m + 8#64 ∧ (∀ r, calleeSaved r = true → reg st3.data r = reg m r) ∧
        st3.data.df = st.data.df ∧ Kept st.data.dmem st3.data.dmem := by
    intro S st3 hm3 hsp hpops hpc3
    refine ⟨exit_ret (r := 1) (o := 64) rfl h.fMap (by decide) h.ret hpc3,
      exit_rsp hm3 (r := 1) (k := 72) rfl hsp (f72 m),
      exit_saved hm3 (r := 1) rfl h.fMap hpops (fun p hp => ⟨?_, h.wds p hp⟩) ?_, hm3.df, hm3.kept hwf⟩
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    · intro q hq hn
      have hq' : q = .rbp ∨ q = .r12 ∨ q = .r13 ∨ q ∈ pops.map Prod.fst := by
        cases q <;> simp_all [calleeSaved, pops]
      rcases hq' with rfl | rfl | rfl | h'
      · exact h.bp
      · exact h.r12
      · exact h.r13
      · exact (hn h').elim
  ok_split wB_ok with ax0 sp0 po0 l00 l08 ww0 rg0 ax1 sp1 po1 mm1
  refine walk_then hp (hB.trans wB) hwf (by walk_ret) hpc hm ⟨fun st3 ⟨hm3, hc, hpc3⟩ => .done _ ?_,
    fun st3 ⟨hm3, hc, hpc3⟩ => .done _ ?_, trivial⟩
  · have hc1 : okC.eval (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0) = true := hc.1
    rw [hok] at hc1
    have hv0 : v = 0 := by simp at hc1; omega
    obtain ⟨a1, a2, a3, a4, a5⟩ := hsave _ st3 hm3 sp0 po0 hpc3
    have hfr := hm3.sameOutside_range hwf ww0 (r := 0) (sz := 16) (lo := 0) (hi := 16) rfl h.sNw (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at hfr
    have hw : ∀ o, o + 8 ≤ 16 → word st3.data.dmem (selfOf m + BitVec.ofNat 64 o) =
        (loadSym wB.S0.mem 0 o 8).eval (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0) :=
      fun o ho => hm3.word hwf (r := 0) (sz := 16) (by rw [rg0]; rfl) rfl ho
    refine ⟨a1, a2, a3, a4, a5, hfr, fun _ => ⟨(hm3.regs .rax _ ax0).trans rfl, ?_, ?_⟩,
      fun h1 => absurd (hv0.symm.trans h1) (by decide)⟩
    · have e := hw 0 (by decide)
      simp only [BitVec.add_zero] at e
      rw [e, l00]; rfl
    · rw [hw 8 (by decide), l08, h24]
  · have hc1 : okC.eval (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0) = false := hc.1
    rw [hok] at hc1
    have hv1 : v = 1 := by simp at hc1; exact hc1
    obtain ⟨a1, a2, a3, a4, a5⟩ := hsave _ st3 hm3 sp1 po1 hpc3
    have hd := Match.dmem_eq hm3 hwf mm1
    refine ⟨a1, a2, a3, a4, a5, SameOutside.of_eq hd _, fun h0 => absurd (hv1.symm.trans h0) (by decide),
      fun _ => ⟨(hm3.regs .rax _ ax1).trans h24, hd⟩⟩

/-! ## To the call -/

/-- At `finish_grow`'s entry: the walks' registers and pushes, their writes in the frame, its arguments. -/
structure AtCall (m d : MachineData) : Prop where
  sp : rspOf d = F m
  bx : reg d .rbx = selfOf m
  r14 : reg d .r14 = BitVec.ofNat 64 (newCap m)
  r15 : reg d .r15 = F m + BitVec.ofNat 64 16
  bp : reg d .rbp = reg m .rbp
  r12 : reg d .r12 = reg m .r12
  r13 : reg d .r13 = reg m .r13
  wds : ∀ p ∈ pops, word d.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1
  fr : SameOutside m.dmem d.dmem (InRange (F m) 64)
  kept : Kept m.dmem d.dmem
  df : d.df = m.df
  out : FinishGrow.outOf d = F m + BitVec.ofNat 64 16
  cap : FinishGrow.capOf d = capOf m
  ptr : FinishGrow.ptrOf d = ptrOf m
  nc : FinishGrow.ncOf d = newCap m
  al : FinishGrow.alignOf d = alignOf m
  el : FinishGrow.elemOf d = elemOf m

/-- The walks' environment at the entry. -/
abbrev EA (m : MachineData) : Env := Env.ofMachine m [(selfOf m, 16), (F m, 72)] (fun _ => 0) 0

theorem frame_ok {m : MachineData} (hpre : Pre m) : Mapped m.dmem (F m) 72 ∧ NoWrap (F m) 72 ∧
    Apart (selfOf m) 16 (F m) 72 ∧ (∀ q, InRange (F m) 72 q → InRange (W m) (stack + 208) q) := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  have w0 := hpre.wNw; have sw := hpre.sW
  unfold NoWrap at w0
  unfold Apart at sw
  obtain ⟨h1, h2⟩ := part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := F m) (n := 72) (by omega) (by omega)
  exact ⟨h1, h2, by unfold Apart; omega, fun q h => by revert h; range_omega⟩

theorem wfA {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem) (vars : Nat → BitVec 64)
    (ret : BitVec 64) : (Env.ofMachine d [(selfOf m, 16), (F m, 72)] vars ret).WF := by
  obtain ⟨h1, h2, h3, -⟩ := frame_ok hpre
  exact Env.wf_of ⟨⟨hpre.sMap.of_kept hk, hpre.sNw⟩, ⟨h1.of_kept hk, h2⟩, trivial⟩ (by simp [h3])

theorem cap_lt {m : MachineData} (hpre : Pre m) : capOf m < 2 ^ 63 := by
  have h := hpre.capOk
  have := Nat.le_mul_of_pos_right (capOf m) (Nat.pos_of_ne_zero hpre.e0)
  omega

theorem newCap_lt {m : MachineData} (hpre : Pre m) (hreq : lenOf m + addOf m < 2 ^ 64) : newCap m < 2 ^ 64 := by
  have := cap_lt hpre
  have := minNZ_le (elemOf m)
  unfold newCap
  omega

theorem nc_eval [Labels] {m : MachineData} (hpre : Pre m) (hreq : lenOf m + addOf m < 2 ^ 64) :
    ncS.eval (EA m) = BitVec.ofNat 64 (newCap m) := by
  have hc := cap_lt hpre
  have hl : (EA m).load 0 0 8 = word m.dmem (selfOf m) := by
    have e := load_eq (m := m) (R := [(selfOf m, 16), (F m, 72)]) (vars := fun _ => 0) (ret := 0) (r := 0)
      (off := 0) rfl hpre.sMap (by decide)
    rwa [BitVec.add_zero] at e
  have h2 : twoS.eval (EA m) = BitVec.ofNat 64 (2 * capOf m) := by
    show BinOp.apply .add .W64 ((EA m).load 0 0 8) ((EA m).load 0 0 8) = _
    rw [hl]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold capOf at hc ⊢
    omega
  have hq : reqS.eval (EA m) = BitVec.ofNat 64 (lenOf m + addOf m) := by
    show BinOp.apply .add .W64 (reg m .rdx) (reg m .rsi) = _
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
    unfold lenOf addOf at hreq ⊢
    omega
  rw [ncS_eval (EA m) hc hreq h2 hq]
  rfl

/-- **The walk to the call**, from the cut, and the facts at `finish_grow`'s entry. -/
theorem toCall [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {l : Label} (hp : Placed c k)
    (hC : run c jt [] 31 SC = some [⟨[], wC.S0, .call l 32⟩]) {m : MachineData} (hpre : Pre m)
    (hreq : lenOf m + addOf m < 2 ^ 64) {st : MachineState} (hm : Match (EA m) wA.S0 st.data)
    (hpc : st.pc = Host.addrOf (k + 31)) {R : MachineState → Prop}
    (cont : ∀ st1 : MachineState, st1.pc = Labels.label l ∧ retOf st1.data = Host.addrOf (k + 32) →
      AtCall m st1.data → Eventually (stepX) R st1) :
    Eventually (stepX) R st := by
  obtain ⟨hFm, hFn, hsF, hFW⟩ := frame_ok hpre
  ok_split wA_ok with di0 si0 dx0 cx0 r80 r90 sp0 bx0 r140 r150 bp0 r120 r130 l40 l48 l56 ww0 rg0 ax1 sp1 cs1 mm1
  ok_split wC_ok with spc rgc wwc rrc
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  have hk : Kept m.dmem st.data.dmem := hm.kept hwf
  have hfr : SameOutside m.dmem st.data.dmem (InRange (F m + BitVec.ofNat 64 40) 24) :=
    hm.sameOutside_range hwf ww0 (r := 1) (sz := 72) (lo := 40) (hi := 64) rfl (hFn.mono (by decide)) (by decide)
  have hwfC := wfA hpre hk (fun _ => 0) (Host.addrOf (k + 32)).toBitVec
  have hsp : reg st.data .rsp = F m + BitVec.ofNat 64 8 := (hm.regs .rsp _ sp0).trans (eval_ptr rfl 8)
  have hmC : Match (Env.ofMachine st.data [(selfOf m, 16), (F m, 72)] (fun _ => 0) (Host.addrOf (k + 32)).toBitVec)
      SC st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial trivial
  refine walk_then hp hC hwfC (by walk_ret) hpc hmC ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwfC
  have hfr1 : SameOutside st.data.dmem st1.data.dmem (InRange (F m) 8) := by
    have e := hm1.sameOutside_range hwfC wwc (r := 1) (sz := 72) (lo := 0) (hi := 8) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at e
    exact e
  have hr : ∀ q ∈ regs12, reg st1.data q = reg st.data q := fun q hq =>
    hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp rgc q hq))
  have hl0 : ∀ o, o + 8 ≤ 16 → (EA m).load 0 o 8 = word m.dmem (selfOf m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hpre.sMap ho
  have hwd : ∀ p ∈ pops, word st1.data.dmem (F m + BitVec.ofNat 64 p.2) = reg m p.1 := by
    intro p hp
    have hp' : (p.2 = 40 ∧ loadSym wA.S0.mem 1 p.2 8 = .reg p.1) ∨ (p.2 = 48 ∧ loadSym wA.S0.mem 1 p.2 8 = .reg p.1) ∨
        (p.2 = 56 ∧ loadSym wA.S0.mem 1 p.2 8 = .reg p.1) := by
      simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact .inl ⟨rfl, l40⟩
      · exact .inr (.inl ⟨rfl, l48⟩)
      · exact .inr (.inr ⟨rfl, l56⟩)
    have h56 : 40 ≤ p.2 ∧ p.2 ≤ 56 := by omega
    rw [hfr1.word fun j hj h => by unfold NoWrap at hFn; revert h; range_omega,
      hm.word hwf (r := 1) (o := p.2) (sz := 72) (by rw [rg0]; rfl) rfl (by omega)]
    rcases hp' with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl
  have hnc := nc_eval hpre hreq
  refine cont st1 hpc1 ⟨(hm1.regs .rsp _ spc).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
    (hr .rbx (by simp [regs12])).trans ((hm.regs .rbx _ bx0).trans (ptr0 rfl)),
    (hr .r14 (by simp [regs12])).trans ((hm.regs .r14 _ r140).trans hnc),
    (hr .r15 (by simp [regs12])).trans ((hm.regs .r15 _ r150).trans (eval_ptr rfl 16)),
    (hr .rbp (by simp [regs12])).trans (hm.regs .rbp _ bp0), (hr .r12 (by simp [regs12])).trans (hm.regs .r12 _ r120),
    (hr .r13 (by simp [regs12])).trans (hm.regs .r13 _ r130), hwd, ?_, hk.trans hk1, hm1.df.trans hm.df,
    (hr .rdi (by simp [regs12])).trans ((hm.regs .rdi _ di0).trans (eval_ptr rfl 16)), ?_, ?_, ?_,
    congrArg BitVec.toNat ((hr .r8 (by simp [regs12])).trans (hm.regs .r8 _ r80)),
    congrArg BitVec.toNat ((hr .r9 (by simp [regs12])).trans (hm.regs .r9 _ r90))⟩
  · refine (hfr.trans hfr1).mono fun q h => ?_
    unfold NoWrap at hFn
    rcases h with h | h <;> revert h <;> range_omega
  · show (reg st1.data .rsi).toNat = _
    rw [(hr .rsi (by simp [regs12])).trans (hm.regs .rsi _ si0)]
    show ((EA m).load 0 0 8).toNat = _
    have e := hl0 0 (by decide)
    rw [BitVec.add_zero] at e
    rw [e]; rfl
  · show reg st1.data .rdx = _
    rw [(hr .rdx (by simp [regs12])).trans (hm.regs .rdx _ dx0)]
    exact hl0 8 (by decide)
  · show (reg st1.data .rcx).toNat = _
    rw [(hr .rcx (by simp [regs12])).trans ((hm.regs .rcx _ cx0).trans hnc), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (newCap_lt hpre hreq)

/-! ## The call and after -/

theorem fgW {m d : MachineData} (hpre : Pre m) (hA : AtCall m d) : FinishGrow.W d = W m := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  apply BitVec.eq_of_toNat_eq
  unfold FinishGrow.W
  rw [hA.sp, toNat_below (by omega), hF, hW]
  omega

omit [AllocModel] in
theorem fgOsz {m d : MachineData} (hA : AtCall m d) : FinishGrow.osz d = osz m := by
  unfold FinishGrow.osz osz; rw [hA.cap, hA.el]

theorem f16 {m : MachineData} (hpre : Pre m) : (F m + BitVec.ofNat 64 16).toNat = (rspOf m).toNat - 48 := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp
  rw [toNat_add_ofNat _ _ (by omega), hF]
  omega

/-- `finish_grow`'s precondition at its entry. -/
theorem fgPre {m d : MachineData} (hpre : Pre m) (hA : AtCall m d) : FinishGrow.Pre d := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp; have hal := hpre.al; have h16 := f16 hpre
  have w0 := hpre.wNw; have g := hpre.wG; have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at w0 b0
  unfold Apart at g
  have hWd := fgW hpre hA
  have hl : ∀ q, live d.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by revert h; range_omega
  obtain ⟨hom, hon⟩ := part_ok hpre.wMap hpre.wNw hA.kept (b := F m + BitVec.ofNat 64 16) (n := 24) (by omega)
    (by omega)
  have h8 := minNZ_le (elemOf m)
  refine ⟨by rw [hA.al]; exact hpre.al2, by rw [hA.el]; exact hpre.e0,
    by rw [hA.nc]; unfold newCap; omega, by rw [hA.sp, hF]; omega, by rw [hA.sp, hF]; omega,
    by rw [hWd]; exact (hpre.wMap.mono (by omega)).of_kept hA.kept, by rw [hWd]; exact hpre.wNw.mono (by omega),
    by rw [hWd]; exact hpre.wG.mono (by omega) (Nat.le_refl _), by rw [hA.out]; exact hom, by rw [hA.out]; exact hon,
    by rw [hA.out]; unfold Apart; omega, by rw [hA.out, hWd]; unfold Apart; omega, fun hc => ?_,
    hA.df.trans hpre.df⟩
  rw [hA.cap] at hc
  rw [hA.cap, hA.ptr, hA.el, hWd, hA.out]
  obtain ⟨hp0, hlive, hmap, hnw, hg, hw, -⟩ := hpre.own hc
  unfold Apart at hw
  exact ⟨hp0, by rw [hl]; exact hlive, hmap.of_kept hA.kept, hnw, hg, by unfold Apart; omega,
    by unfold Apart; omega⟩

/-- **After `finish_grow`**: the walk back, then the postcondition from its result. -/
theorem fromB [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : Placed c k)
    (hB : run c jt [] 32 SB = run rc rj [] 32 SB) {m d1 : MachineData} {st2 : MachineState} (hpre : Pre m)
    (hreq : lenOf m + addOf m < 2 ^ 64) (hA : AtCall m d1) (hQ : FinishGrow.Post d1 st2.data)
    (hsp2 : rspOf st2.data = rspOf d1 + 8#64) (hpc2 : st2.pc = Host.addrOf (k + 32)) :
    Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data) st2 := by
  obtain ⟨hW, hF, hE⟩ := geo hpre
  have hsp0 := hpre.sp; have h16 := f16 hpre
  obtain ⟨hFm, hFn, hsF, hFW⟩ := frame_ok hpre
  have w0 := hpre.wNw; have g := hpre.wG; have b0 := base_nw (self := ‹AllocModel›); have s0 := hpre.sNw
  have sg := hpre.sG; have sw := hpre.sW
  unfold NoWrap at w0 b0 s0
  unfold Apart at g sg sw
  have hWd := fgW hpre hA
  obtain ⟨hnf, hf, hsv⟩ := hQ
  rw [hA.out, hWd] at hnf
  rw [hA.out, hWd, hA.ptr, fgOsz hA, hA.al] at hf
  rw [hA.ptr, fgOsz hA] at hsv
  have hnsz : FinishGrow.nsz d1 = newCap m * elemOf m := by
    unfold FinishGrow.nsz; rw [hA.el, hA.nc, Nat.mul_comm]
  rw [hnsz] at hf
  have e24 : F m + BitVec.ofNat 64 16 + BitVec.ofNat 64 8 = F m + BitVec.ofNat 64 24 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e24] at hnf hf
  -- What `finish_grow` keeps.
  have hd1 : ∀ q, InRange (W m) (stack + 208) q ∨ InRange (selfOf m) 16 q → (d1.dmem.get? q).isSome :=
    fun q h => hA.kept _ (win_mapped hpre h)
  have hmap2 : ∀ q, InRange (W m) (stack + 208) q ∨ InRange (selfOf m) 16 q → (st2.data.dmem.get? q).isSome :=
    fun q h => hsv.2.1 q (not_old hpre (h.elim .inl (.inr ∘ .inl))) (hd1 q h)
  have hkeep : ∀ q, InRange (F m + BitVec.ofNat 64 40) 32 q ∨ InRange (selfOf m) 16 q →
      st2.data.dmem.get? q = d1.dmem.get? q := by
    intro q hq
    have hwin : InRange (W m) (stack + 208) q ∨ InRange (selfOf m) 16 q :=
      hq.elim (fun h => .inl (by revert h; range_omega)) .inr
    have hold := not_old hpre (hwin.elim .inl (.inr ∘ .inl))
    have hout : ¬InRange (F m + BitVec.ofNat 64 16) 24 q := by rcases hq with h | h <;> revert h <;> range_omega
    have hb : ¬InRange base size q := by rcases hq with h | h <;> revert h <;> range_omega
    have hw : ¬InRange (W m) (stack + 136) q := by rcases hq with h | h <;> revert h <;> range_omega
    by_cases hfit : FinishGrow.fits d1
    · rcases (hf hfit).2 with ⟨-, -, -, hso⟩ | ⟨-, hmv, hso⟩
      · exact hso q fun h => h.elim hout fun h => h.elim hb hw
      · have hn := hmv.not_new (hd1 q hwin) hold
        exact hso q fun h => h.elim hout fun h => h.elim hold fun h => h.elim hn fun h => h.elim hb hw
    · exact (hnf hfit).2.2.2 q fun h => h.elim (fun h => hout (h.mono (by omega))) hw
  have hB2 : AtB m st2.data := by
    refine ⟨hsp2.trans (by rw [hA.sp]), (hsv.1 .rbx rfl).trans hA.bx, (hsv.1 .r15 rfl).trans hA.r15,
      (hsv.1 .rbp rfl).trans hA.bp, (hsv.1 .r12 rfl).trans hA.r12, (hsv.1 .r13 rfl).trans hA.r13, fun p hp => ?_, ?_,
      fun i hi => hmap2 _ (.inl (hFW _ (inRange_add hFn hi))), hFn,
      fun i hi => hmap2 _ (.inr (inRange_add hpre.sNw hi)), hpre.sNw, hsF⟩
    · have hp' : 40 ≤ p.2 ∧ p.2 ≤ 56 := by
        simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> decide
      rw [word_congr fun i hi => hkeep _ (.inl (by unfold NoWrap at hFn; range_omega))]
      exact hA.wds p hp
    · rw [word_congr fun i hi => hkeep _ (.inl (by unfold NoWrap at hFn; range_omega)),
        hA.fr.word fun i hi h => by unfold NoWrap at hFn; revert h; range_omega, f64]
  have hl1 : ∀ q, live d1.dmem q = live m.dmem q := live_of_same hA.fr fun i hi h => by revert h; range_omega
  have hF64 : ∀ q, InRange (F m) 64 q → InRange (W m) (stack + 200) q := fun q h => by revert h; range_omega
  have hdf : st2.data.df = m.df := hsv.2.2.trans hA.df
  have hka : ∀ q, ¬InRange (ptrOf m) (osz m) q → (m.dmem.get? q).isSome → (st2.data.dmem.get? q).isSome :=
    fun q hq hs => hsv.2.1 q hq (hA.kept q hs)
  -- An error: the header untouched.
  have err : ∀ {v : BitVec 64}, v ≠ BitVec.allOnes 64 → Same d1.dmem st2.data.dmem →
      SameOutside d1.dmem st2.data.dmem (fun q => InRange (F m + BitVec.ofNat 64 16) 24 q ∨ InRange base size q ∨
        InRange (W m) (stack + 136) q) →
      word st2.data.dmem (F m + BitVec.ofNat 64 16) = BitVec.ofNat 64 1 →
      word st2.data.dmem (F m + BitVec.ofNat 64 24) = v →
      Eventually (stepX) (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data)
        st2 := by
    intro v hv hsame hso h0 h8
    refine Eventually.mono (backB hp hB hB2 hpc2 (v := 1) (by decide) h0)
      fun st3 ⟨a1, a2, a3, a4, a5, _, _, a8⟩ => ⟨a1, a2, ?_⟩
    obtain ⟨hax, hd⟩ := a8 rfl
    rw [h8] at hax
    refine ⟨fun h => absurd (hax.symm.trans h) hv, fun _ => ⟨fun q => by rw [hd, hsame, hl1], ?_⟩,
      ⟨a3, fun q hq hs => a5 q (hka q hq hs), a4.trans hdf⟩⟩
    rw [hd]
    refine (hA.fr.trans hso).mono fun q h => ?_
    rcases h with h | h | h | h
    · exact .inr (hF64 q h)
    · exact .inr (by revert h; range_omega)
    · exact .inl h
    · exact .inr (h.mono (by omega))
  by_cases hfit : FinishGrow.fits d1
  · obtain ⟨-, hr⟩ := hf hfit
    rcases hr with ⟨h0, h8, hsame, hso⟩ | ⟨h0, hmv, hso⟩
    · have hal := pow2_le hpre.al2 (reg m .rcx).isLt
      refine err (v := reg d1 .r8) (fun h => ?_) hsame hso h0 h8
      have e : (reg d1 .r8).toNat = alignOf m := hA.al
      rw [h] at e
      have : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := rfl
      omega
    · refine Eventually.mono (backB hp hB hB2 hpc2 (v := 0) (by decide) h0)
        fun st3 ⟨a1, a2, a3, a4, a5, a6, a7, _⟩ => ⟨a1, a2, ?_⟩
      obtain ⟨hax, hs0, hs8⟩ := a7 rfl
      have hl3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := live_of_same a6 fun i hi h => by
        revert h; range_omega
      refine ⟨fun _ => ⟨hreq, hs0.trans ((hsv.1 .r14 rfl).trans hA.r14), ?_, ?_⟩, fun h => absurd hax h,
        ⟨a3, fun q hq hs => a5 q (hka q hq hs), a4.trans hdf⟩⟩
      · rw [hs8]
        exact (hmv.pre hA.fr (fun q h => win_mapped hpre (.inl (hFW q (h.mono (by omega))))) hA.kept hl1
          fun i hi h => not_old hpre (.inl (hFW _ (h.mono (by omega)))) (old_byte hpre hi)).post a6
          (fun q h => ⟨win_mapped hpre (.inr h), not_old hpre (.inr (.inl h))⟩)
          (fun q h => hmap2 q (.inr h)) a5 hl3
      · rw [hs8]
        refine ((hA.fr.trans hso).trans a6).mono fun q h => ?_
        rcases h with (h | h | h | h | h | h) | h
        · exact .inr (.inr (.inr (.inr (hF64 q h))))
        · exact .inr (.inr (.inr (.inr (by revert h; range_omega))))
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (h.mono (by omega)))))
        · exact .inl h
  · obtain ⟨h0, h8, hsame, hso⟩ := hnf hfit
    refine err (v := 0) (by decide) hsame (hso.mono fun q h => ?_) h0 h8
    rcases h with h | h
    · exact .inl (h.mono (by omega))
    · exact .inr (.inr h)

omit [AllocModel] in
theorem ncC_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} : ncC.eval (Env.ofMachine m R vars ret) = true ↔ lenOf m + addOf m < 2 ^ 64 := by
  show (!(CmpOp.apply .addC .W64 (reg m .rdx) (reg m .rsi))) = true ↔ _
  simp only [CmpOp.apply, low_W64, BitVec.unsigned, BitVec.toNat_add, lenOf, addOf]
  rw [← Int.natCast_add]
  generalize hP : (reg m .rdx).toNat + (reg m .rsi).toNat = P
  rw [show (reg m .rsi).toNat + (reg m .rdx).toNat = P by omega]
  rcases Nat.lt_or_ge P (2 ^ 64) with h | h
  · rw [Nat.mod_eq_of_lt h]; simp [h]
  · simp; omega

/-- **The contract**: placed anywhere, a code whose walks are the reference copy's, calling `finish_grow` at `l`. -/
theorem spec [XHostV] {c : List Directive} {jt : List (Nat × Nat)} {k : Nat} {l : Label} (hp : Placed c k)
    (hA : run c jt [31] 0 SA = run rc rj [31] 0 SA) (hC : run c jt [] 31 SC = some [⟨[], wC.S0, .call l 32⟩])
    (hB : run c jt [] 32 SB = run rc rj [] 32 SB) (hfg : Spec (Labels.label l) FinishGrow.Pre FinishGrow.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  obtain ⟨hFm, hFn, hsF, hFW⟩ := frame_ok hpre
  have hwf := wfA hpre (Kept.refl m.dmem) (fun _ => 0) 0
  have hm : Match (EA m) SA m := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨(ptr0 rfl).symm, ((eval_ptr rfl 64).trans (f64 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with di0 si0 dx0 cx0 r80 r90 sp0 bx0 r140 r150 bp0 r120 r130 l40 l48 l56 ww0 rg0 ax1 sp1 cs1 mm1
  refine walk_then hp (hA.trans wA) hwf (by walk_ret) rfl hm ⟨fun st ⟨hm0, hc, hpc⟩ => ?_,
    fun st ⟨hm1, hc, hpc⟩ => .done _ ?_, trivial⟩
  · have hc1 : ncC.eval (EA m) = true := hc.1
    have hreq := ncC_eval.mp hc1
    exact toCall hp hC hpre hreq hm0 hpc fun st1 hpc1 hA1 =>
      call_leaf (env := EA m) hpc1 hfg (fgPre hpre hA1) fun st2 hpc2 hsp2 hQ => fromB hp hB hpre hreq hA1 hQ hsp2 hpc2
  · have hd := Match.dmem_eq hm1 hwf mm1
    have hax : reg st.data .rax ≠ BitVec.allOnes 64 := by
      rw [show reg st.data .rax = BitVec.ofNat 64 0 from hm1.regs .rax _ ax1]; decide
    refine ⟨exit_ret (r := 1) (o := 64) rfl hFm (by decide) (by rw [f64]) hpc,
      exit_rsp hm1 (r := 1) (k := 72) rfl sp1 (f72 m), fun h => absurd h hax,
      fun _ => ⟨fun q => by rw [hd]; rfl, SameOutside.of_eq hd _⟩,
      ⟨hm1.calleeSaved cs1, fun q _ hs => by rw [hd]; exact hs, hm1.df⟩⟩

end

end

end X86.Pilot.GrowAmortized

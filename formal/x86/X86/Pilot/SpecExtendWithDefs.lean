module

public import X86.Pilot.SpecExtendKit
public import X86.Pilot.SpecExtendTail
public import X86.Pilot.SpecExtendWithWalks

/-!
# `Vec<F128>::spec_extend_with`: the contract

`v.extend_with(n, value)` for `F128` (`self`, `n`, the value's first word; its second word folded to zero): nothing
when `n = 0`; when `n` exceeds `cap - len`, `grow_amortized(self, len, n, 8, 16)` (a `ud2` unless `Ok`); then `n`
copies `(value, 0)` past the elements and `len += n`. The precondition, the postcondition and the geometry of the frame.
-/

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.MallocKit

@[expose] public section

def selfOf (m : MachineData) : BitVec 64 := reg m .rdi
def nB (m : MachineData) : BitVec 64 := reg m .rsi
def nOf (m : MachineData) : Nat := (nB m).toNat
/-- The value's first word. -/
def valOf (m : MachineData) : BitVec 64 := reg m .rdx
def lenOf (m : MachineData) : Nat := lenW m.dmem (selfOf m)
def capOf (m : MachineData) : Nat := capW m.dmem (selfOf m)
def ptrOf (m : MachineData) : BitVec 64 := ptrW m.dmem (selfOf m)
/-- The old buffer. -/
def Old (m : MachineData) : BitVec 64 → Prop := InRange (ptrOf m) (oszW 16 m.dmem (selfOf m))
/-- The frame: the callee's return address, three pushes, the return address. -/
def F (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 32

/-- The caller's words: the restored pushes and the return address. -/
def ws (m : MachineData) : List (Nat × BitVec 64) :=
  [(8, reg m .rbx), (16, reg m .r14), (24, reg m .r15), (32, word m.dmem (rspOf m))]

section
variable [AllocModel]

/-- The window: `grow_amortized`'s, then the frame; `stack + 232` bytes below RSP, then the return address. -/
def WS (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 (stack + 232)

/-- The precondition: the window data memory, not wrapping, apart from the registry, the stack aligned as at a call;
the header (`Hdr`, 16-byte elements); a growth's new capacity `max 4 (max (2 cap) (len + n))` at most `isize::MAX`
bytes (the Rust panics otherwise); DF clear. -/
structure Pre (m : MachineData) : Prop where
  sp : stack + 232 ≤ (rspOf m).toNat
  al : (rspOf m).toNat % 16 = 8
  wMap : Mapped m.dmem (WS m) (stack + 240)
  wNw : NoWrap (WS m) (stack + 240)
  wG : Apart (WS m) (stack + 240) base size
  hdr : Hdr 16 m.dmem (selfOf m) (WS m) (stack + 240)
  fit : capOf m - lenOf m < nOf m → lenOf m + nOf m < 2 ^ 64 ∧
    max 4 (max (2 * capOf m) (lenOf m + nOf m)) * 16 ≤ 2 ^ 63 - 8
  df : m.df = false

/-- What the call changes: the header, the old and new buffers, the registry and the stack below the return
address. -/
def Chg (m : MachineData) (d : DataMem) (q : BitVec 64) : Prop :=
  InRange (selfOf m) 24 q ∨ Old m q ∨ InRange (ptrW d (selfOf m)) (capW d (selfOf m) * 16) q ∨
    InRange base size q ∨ InRange (WS m) (stack + 232) q

/-- The postcondition: room for the `n` elements (`Room`), `len + n` the new length, the `n` elements past the old
ones `(value, 0)`; every byte outside the header, the buffers, the registry and the stack as it was; the callee-saved
registers kept, every data byte outside the old buffer still data memory. -/
def Post (m m' : MachineData) : Prop :=
  Room 16 (nOf m) m.dmem m'.dmem (selfOf m) ∧
    word m'.dmem (selfOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenOf m + nOf m) ∧
    (∀ t < nOf m, word m'.dmem (ptrW m'.dmem (selfOf m) + BitVec.ofNat 64 (16 * (lenOf m + t))) = valOf m ∧
      word m'.dmem (ptrW m'.dmem (selfOf m) + BitVec.ofNat 64 (16 * (lenOf m + t) + 8)) = 0) ∧
    SameOutside m.dmem m'.dmem (Chg m m'.dmem) ∧ SavedOut m m' (Old m)

/-- The return's postcondition. -/
def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- The window's numbers. -/
theorem fz {m : MachineData} (h : Pre m) :
    (WS m).toNat = (rspOf m).toNat - (stack + 232) ∧ (F m).toNat = (rspOf m).toNat - 32 ∧
      (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧ stack + 232 ≤ (rspOf m).toNat := by
  have h0 := h.sp
  have h1 := h.wNw
  unfold NoWrap at h1
  have e1 : (WS m).toNat = (rspOf m).toNat - (stack + 232) := toNat_below h0
  exact ⟨e1, toNat_below (by omega), by omega, h0⟩

omit [AllocModel] in
theorem f40 (m : MachineData) : F m + BitVec.ofNat 64 40 = rspOf m + 8#64 := by
  unfold F
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

omit [AllocModel] in
theorem f32 (m : MachineData) : F m + BitVec.ofNat 64 32 = rspOf m := below_add _ _

/-- A range apart from the old buffer misses it. -/
theorem not_old {m : MachineData} (h : Pre m) {a : BitVec 64} {k : Nat} (ha : NoWrap a k)
    (hA : capOf m ≠ 0 → Apart a k (ptrOf m) (capOf m * 16)) : ∀ i < k, ¬Old m (a + BitVec.ofNat 64 i) := by
  intro i hi hx
  unfold Old oszW at hx
  by_cases hc : capOf m = 0
  · rw [show capW m.dmem (selfOf m) = 0 from hc] at hx
    exact absurd hx (Nat.not_lt_zero _)
  · have hc' : capW m.dmem (selfOf m) ≠ 0 := hc
    simp only [hc', ↓reduceIte] at hx
    obtain ⟨-, -, -, hnw, -, -, -⟩ := h.hdr.own hc
    exact not_inRange_of_apart (hA hc) ha hnw hi hx

/-- A part of the window misses the old buffer. -/
theorem win_not_old {m : MachineData} (h : Pre m) {b : BitVec 64} {k : Nat} (h1 : (WS m).toNat ≤ b.toNat)
    (h2 : b.toNat + k ≤ (WS m).toNat + (stack + 240)) : ∀ i < k, ¬Old m (b + BitVec.ofNat 64 i) := by
  refine not_old h (SpecExtend.nw_in h.wNw h2) fun hc => ?_
  obtain ⟨-, -, -, -, -, hap, -⟩ := h.hdr.own hc
  exact SpecExtend.apart_in hap.symm h1 h2

/-- The header misses the old buffer. -/
theorem hdr_not_old {m : MachineData} (h : Pre m) : ∀ i < 24, ¬Old m (selfOf m + BitVec.ofNat 64 i) :=
  not_old h h.hdr.sNw fun hc => by
    obtain ⟨-, -, -, -, -, -, hap⟩ := h.hdr.own hc
    exact hap.symm

/-- The frame and the header data memory at a later point. -/
theorem fsMapped {m : MachineData} (h : Pre m) {d : DataMem}
    (hd : ∀ q, ¬Old m q → (m.dmem.get? q).isSome → (d.get? q).isSome) :
    Mapped d (F m) 40 ∧ Mapped d (selfOf m) 24 := by
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 40 ≤ (WS m).toNat + (stack + 240) := by omega
  exact ⟨fun i hi => hd _ (win_not_old h hFW1 hFW2 i hi) (mapped_sub h.wMap h.wNw hFW1 hFW2 i hi),
    fun i hi => hd _ (hdr_not_old h i hi) (h.hdr.sMap i hi)⟩

/-- The frame within the window: not wrapping, apart from the header. -/
theorem frame_geo {m : MachineData} (h : Pre m) : NoWrap (F m) 40 ∧ Apart (F m) 40 (selfOf m) 24 := by
  obtain ⟨hW, hF, hE, hsp⟩ := fz h
  have hFW1 : (WS m).toNat ≤ (F m).toNat := by omega
  have hFW2 : (F m).toNat + 40 ≤ (WS m).toNat + (stack + 240) := by omega
  exact ⟨SpecExtend.nw_in h.wNw hFW2, SpecExtend.apart_in h.hdr.sW.symm hFW1 hFW2⟩

/-- The buffer's numbers once room is made for `n ≠ 0`. -/
structure Geo (m : MachineData) (d : DataMem) : Prop where
  c0 : capW d (selfOf m) * 16 ≠ 0
  le : lenOf m + nOf m ≤ capW d (selfOf m)
  pNw : NoWrap (ptrW d (selfOf m)) (capW d (selfOf m) * 16)
  pMap : Mapped d (ptrW d (selfOf m)) (capW d (selfOf m) * 16)
  pG : Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 16) base size
  pW : Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 16) (WS m) (stack + 240)
  pS : Apart (ptrW d (selfOf m)) (capW d (selfOf m) * 16) (selfOf m) 24

theorem roomGeo {m : MachineData} (h : Pre m) {d : DataMem} (hr : Room 16 (nOf m) m.dmem d (selfOf m))
    (hn : nOf m ≠ 0) : Geo m d := by
  have hr' := hr.room
  have hc : capW d (selfOf m) ≠ 0 := by intro h0; rw [h0] at hr'; omega
  obtain ⟨-, hnw, hmp, hg, -⟩ := hr.buf hc
  have hpos : 0 < capW d (selfOf m) * 16 := by omega
  exact ⟨by omega, by unfold lenOf; omega, hnw, hmp, hg,
    hr.apart h.wMap h.wNw (by omega) hpos (win_not_old h (Nat.le_refl _) (Nat.le_refl _)),
    hr.apart h.hdr.sMap h.hdr.sNw (by omega) hpos (hdr_not_old h)⟩

omit [AllocModel] in
theorem n0_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    {b : Bool} (hb : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0)).eval
      (Env.ofMachine m R vars ret) = b) : b = true ↔ nOf m = 0 := by
  rw [← hb]
  show (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg m .rsi) (reg m .rsi)) (BitVec.ofNat 64 0)) = true ↔ _
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self, beq_iff_eq]
  unfold nOf nB
  constructor
  · intro e; rw [e]; rfl
  · intro e; exact BitVec.eq_of_toNat_eq e

theorem grC_eval [Labels] {m : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} (h : Pre m) (hR : R[1]? = some (selfOf m, 24)) {b : Bool}
    (hb : grC.eval (Env.ofMachine m R vars ret) = b) : b = true ↔ capOf m - lenOf m < nOf m := by
  have h0 := load_eq (m := m) (vars := vars) (ret := ret) (r := 1) (off := 0) hR h.hdr.sMap (by decide)
  have h16 := load_eq (m := m) (vars := vars) (ret := ret) (r := 1) (off := 16) hR h.hdr.sMap (by decide)
  rw [BitVec.add_zero] at h0
  rw [← hb]
  show (!(CmpOp.apply .ult .W64 (reg m .rsi) (dS.eval (Env.ofMachine m R vars ret))) &&
    !(CmpOp.apply .eq .W64 (reg m .rsi) (dS.eval (Env.ofMachine m R vars ret)))) = true ↔ _
  simp only [CmpOp.apply, low_W64]
  rw [FinishGrow.gt_iff]
  show decide ((BinOp.apply .sub .W64 ((Env.ofMachine m R vars ret).load 1 0 8)
    ((Env.ofMachine m R vars ret).load 1 16 8)).toNat < (reg m .rsi).toNat) = true ↔ _
  rw [h0, h16]
  simp only [BinOp.apply, low_W64, ext_W64, decide_eq_true_eq]
  have hle := h.hdr.lenle
  unfold lenW capW at hle
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
  rfl

end

end

end X86.Pilot.SpecExtendWith

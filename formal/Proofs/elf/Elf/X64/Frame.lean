module

public import Bridge.Elf.X64.Basic
public import Elf.MemMono
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

/-!
# Data-memory monotonicity and framing for x86-64 `Host`

Lifts `NativeRustc.MemSub` / `NativeRustc.MemFrame` through Kraken's x86-64 operational semantics
(`Operation.interp`, `AvxOperation.interp`, `Directive.interp`, `Directives.interp`, `step1`)
and `Eventually`. Any execution that succeeds in a sub-memory `d₁ ⊆ d₂` succeeds identically in
`d₂`, preserving every byte outside `dom(d₁)`.
-/

namespace NativeRustcX64

open NativeRustc

public section

private theorem require_read_frame (addr : BitVec 64) (bytes : UInt64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).All P → (ok₂ ()).All Q)
    (h : (require_access require_read_access addr bytes ok₁).All P) :
    (require_access require_read_access addr bytes ok₂).All Q := by
  unfold require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + bytes.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Effects.All] at h ⊢
    exact hok h
  · simp only [hle, ↓reduceDIte, Effects.All] at h ⊢
    exact hok h

private theorem require_write_frame (addr : BitVec 64) (bytes : UInt64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).All P → (ok₂ ()).All Q)
    (h : (require_access require_write_access addr bytes ok₁).All P) :
    (require_access require_write_access addr bytes ok₂).All Q := by
  unfold require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + bytes.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Effects.All] at h ⊢
    exact hok h
  · simp only [hle, ↓reduceDIte, Effects.All] at h ⊢
    exact hok h

private theorem load_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (w : Width)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (m.load addr w ret₁).All P) :
    (({ m with dmem := d₂ }).load addr w ret₂).All Q := by
  unfold MachineData.load at h ⊢
  refine require_read_frame addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h1
    exact False.elim h1
  | some v =>
    rw [hl] at h1
    rw [loadInt_mono hf.sub hl]
    exact hret _ m d₂ hf h1

private theorem loadAvx_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (w : AvxWidth) (checkAlign : Bool)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (m.loadAvx addr w ret₁ checkAlign).All P) :
    (({ m with dmem := d₂ }).loadAvx addr w ret₂ checkAlign).All Q := by
  unfold MachineData.loadAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Effects.All] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_read_frame addr _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none =>
      rw [hl] at h1
      exact False.elim h1
    | some v =>
      rw [hl] at h1
      rw [loadInt_mono hf.sub hl]
      exact hret _ m d₂ hf h1

private theorem store_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) {w : Width} (v : w.type)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (m.store addr v ret₁).All P) :
    (({ m with dmem := d₂ }).store addr v ret₂).All Q := by
  unfold MachineData.store at h ⊢
  refine require_write_frame addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h1
    exact False.elim h1
  | some v₀ =>
    rw [hl] at h1
    rw [loadInt_mono hf.sub hl]
    exact hret { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
      (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_frame hf hl v.toInt) h1

private theorem storeAvx_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) {w : AvxWidth} (v : w.type)
    (checkAlign : Bool) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (m.storeAvx addr v ret₁ checkAlign).All P) :
    (({ m with dmem := d₂ }).storeAvx addr v ret₂ checkAlign).All Q := by
  unfold MachineData.storeAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Effects.All] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_write_frame addr _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none =>
      rw [hl] at h1
      exact False.elim h1
    | some v₀ =>
      rw [hl] at h1
      rw [loadInt_mono hf.sub hl]
      exact hret { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
        (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_frame hf hl v.toInt) h1

private theorem regOrMem_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
    (o : RegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (o.interp m p ret₁).All P) :
    (o.interp { m with dmem := d₂ } p ret₂).All Q := by
  cases o with
  | reg r => exact hret _ m d₂ hf h
  | mem a => exact load_frame hf _ w hret h

private theorem avxRegOrMem_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (o : AvxRegOrMem w) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (o.interp m p ret₁ checkAlign).All P) :
    (o.interp { m with dmem := d₂ } p ret₂ checkAlign).All Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact loadAvx_frame hf _ w checkAlign hret h

private theorem operand_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
    (o : Operand w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (o.interp m p ret₁).All P) :
    (o.interp { m with dmem := d₂ } p ret₂).All Q := by
  cases o with
  | regOrMem rm => exact regOrMem_frame rm p hf hret h
  | imm v => exact hret _ m d₂ hf h

private theorem avxOperand_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (o : AvxOperand w) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (o.interp m p ret₁ checkAlign).All P) :
    (o.interp { m with dmem := d₂ } p ret₂ checkAlign).All Q := by
  cases o with
  | regOrMem rm => exact avxRegOrMem_frame rm p checkAlign hf hret h

private theorem relRegOrMem_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem}
    (o : RelRegOrMem) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (o.interp m p ret₁).All P) :
    (o.interp { m with dmem := d₂ } p ret₂).All Q := by
  cases o with
  | rel c => exact hret _ m d₂ hf h
  | reg r => exact hret _ m d₂ hf h
  | mem a => exact load_frame hf _ .W64 hret h

private theorem bitOffset_frame [Labels] {w : Width}
    (o : BitOffset w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    {ret₁ ret₂ : Nat → Effects} {P Q : MachineState → Prop}
    (hret : ∀ n, (ret₁ n).All P → (ret₂ n).All Q)
    (h : (o.interp m p ret₁).All P) :
    (o.interp { m with dmem := d₂ } p ret₂).All Q := by
  cases o with
  | reg _ => exact hret _ h
  | imm _ => exact hret _ h

private theorem set_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
    (d : Dst w) (v : w.type) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (m.set d v p ret₁).All P) :
    (({ m with dmem := d₂ }).set d v p ret₂).All Q := by
  cases d with
  | reg r =>
    dsimp only [MachineData.set, MachineData.setReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact store_frame hf _ v hret h

private theorem set_status_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
    (d : Dst w) (v : w.type) (st : StatusFlags) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : ({ m with status := st }.set d v p ret₁).All P) :
    (({ { m with dmem := d₂ } with status := st }).set d v p ret₂).All Q :=
  set_frame (m := { m with status := st }) d v p hf hret h

private theorem setAvx_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool)
    {m : MachineData} {d₂ : DataMem} (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (m.setAvx d v p ret₁ checkAlign).All P) :
    (({ m with dmem := d₂ }).setAvx d v p ret₂ checkAlign).All Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvx, MachineData.setAvxReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact storeAvx_frame hf _ v checkAlign hret h

private theorem setAvxLegacy_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (d : AvxDst w) (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool)
    {m : MachineData} {d₂ : DataMem} (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (m.setAvxLegacy d v p ret₁ checkAlign).All P) :
    (({ m with dmem := d₂ }).setAvxLegacy d v p ret₂ checkAlign).All Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvxLegacy, MachineData.setAvxLegacyReg] at h ⊢
    refine hret _ d₂ ?_ h
    exact hf
  | mem a => exact storeAvx_frame hf _ v checkAlign hret h

private theorem foldl_stepString_dmem [AddressSize] (rs : List Reg64) (m : MachineData)
    (d₂ : DataMem) :
    rs.foldl (fun s r => s.stepString r 0) { m with dmem := d₂ } =
      { rs.foldl (fun s r => s.stepString r 0) m with dmem := d₂ } ∧
    (rs.foldl (fun s r => s.stepString r 0) m).dmem = m.dmem := by
  induction rs generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rs ih =>
    simpa [List.foldl, MachineData.stepString] using ih (m.stepString r 0)

private theorem repeatString_frame [AddressSize] {d₀ d₂₀ : DataMem}
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
      {P Q : MachineState → Prop},
      MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (∀ m₂ d₂'', MemFrame d₀ d₂₀ m₂.dmem d₂'' →
        (k₁ m₂).All P → (k₂ { m₂ with dmem := d₂'' }).All Q) →
      (step m₁ k₁).All P → (step { m₁ with dmem := d₂' } k₂).All Q)
    (count : Nat) {m : MachineData} {d₂ : DataMem} (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (h : (MachineData.repeatString step count m next₁).All P) :
    (MachineData.repeatString step count { m with dmem := d₂ } next₂).All Q := by
  induction count generalizing m d₂ with
  | zero => exact hnext m d₂ hf h
  | succ c ih =>
    unfold MachineData.repeatString at h ⊢
    exact hstep m d₂ hf (fun m₁ d₂' hf' h' =>
      ih (m := m₁.stepString .rcx (-1)) (d₂ := d₂') hf' h') h

private theorem repString_frame [address_size : AddressSize] {d₀ d₂₀ : DataMem}
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
      {P Q : MachineState → Prop},
      MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (∀ m₂ d₂'', MemFrame d₀ d₂₀ m₂.dmem d₂'' →
        (k₁ m₂).All P → (k₂ { m₂ with dmem := d₂'' }).All Q) →
      (step m₁ k₁).All P → (step { m₁ with dmem := d₂' } k₂).All Q)
    (rs : List Reg64) {m : MachineData} {d₂ : DataMem} (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (h : (MachineData.repString step rs m next₁).All P) :
    (MachineData.repString step rs { m with dmem := d₂ } next₂).All Q := by
  unfold MachineData.repString at h ⊢
  dsimp only at h ⊢
  by_cases hc : ((m.regs.get (.low .rcx address_size.address_size)).toNat == 0 &&
      address_size.address_size == .W32) = true
  · simp only [hc, ↓reduceIte, Effects.All] at h ⊢
    intro clear
    have hcl := h clear
    cases clear with
    | false => exact hnext m d₂ hf hcl
    | true =>
      obtain ⟨heq, hdmem⟩ := foldl_stepString_dmem (Reg64.rcx :: rs) m d₂
      simp only [↓reduceIte] at hcl ⊢
      rw [heq]
      refine hnext _ d₂ ?_ hcl
      rwa [hdmem]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact repeatString_frame step hstep _ hf hnext h

private theorem shiftCount_dmem [Labels] (c : ShiftCountExpr) (m : MachineData) (d₂ : DataMem)
    (p : Std.Rco Int64) (w : Width) :
    c.interpMasked { m with dmem := d₂ } p w = c.interpMasked m p w := by
  unfold ShiftCountExpr.interpMasked ShiftCountExpr.interp
  cases c <;> rfl

private theorem choice_frame {c : Prop} [Decidable c] {α : Type} [NondetSupportingType α]
    {v : α} {k₁ k₂ : α → Effects} {P Q : MachineState → Prop}
    (hk : ∀ x, (k₁ x).All P → (k₂ x).All Q)
    (h : (if c then k₁ v else undefined k₁).All P) :
    (if c then k₂ v else undefined k₂).All Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact hk v h
  · simp only [hc, ↓reduceIte, Effects.All] at h ⊢
    intro x
    exact hk x (h x)

private theorem operation_interp_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
    (op : Operation w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (hjmp : ∀ a m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (jmp₁ a m₁).All P → (jmp₂ a { m₁ with dmem := d₂' }).All Q)
    (h : (op.interp p m next₁ jmp₁).All P) :
    (op.interp p { m with dmem := d₂ } next₂ jmp₂).All Q := by
  cases op with
  | mov dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_frame dst v p hf1 hnext h1
  | movsx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_frame dst _ p hf1 hnext h1
  | movzx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_frame dst _ p hf1 hnext h1
  | push src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    exact store_frame (m := { m₁ with regs := m₁.regs.set64 .rsp (m₁.regs.get64 .rsp - w.bytesv) })
      hf1 _ v hnext h1
  | pop dst =>
    dsimp only [Operation.interp] at h ⊢
    refine load_frame hf _ w (fun v m₁ d₂' hf1 h1 => ?_) h
    exact set_frame (m := { m₁ with regs := m₁.regs.set64 .rsp (m.regs.get64 .rsp + w.bytesv) })
      dst v p hf1 hnext h1
  | movs rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.load (s.stringPtr .rsi) w (fun v s =>
        s.store (s.stringPtr .rdi) v (fun s =>
          next ((s.stepString .rsi delta).stepString .rdi delta)))
    have hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
        {P' Q' : MachineState → Prop},
        MemFrame d₀ d₂₀ m₁.dmem d₂' →
        (∀ m₂ d₂'', MemFrame d₀ d₂₀ m₂.dmem d₂'' →
          (k₁ m₂).All P' → (k₂ { m₂ with dmem := d₂'' }).All Q') →
        (step m₁ k₁).All P' → (step { m₁ with dmem := d₂' } k₂).All Q' := by
      intro m₁ d₂' k₁ k₂ P' Q' hf1 hk h1
      refine load_frame hf1 _ w (fun v _ _ hf2 h2 => ?_) h1
      refine store_frame hf2 _ v (fun _ d₂''' hf3 h3 => ?_) h2
      refine hk _ d₂''' ?_ h3
      exact hf3
    cases rep with
    | true => exact repString_frame step hstep [.rsi, .rdi] hf hnext h
    | false => exact hstep m d₂ hf hnext h
  | stos rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.store (s.stringPtr .rdi) (s.regs.get (.low .rax w)) (fun s =>
        next (s.stepString .rdi delta))
    have hstep : ∀ (m₁ : MachineData) (d₂' : DataMem) {k₁ k₂ : MachineData → Effects}
        {P' Q' : MachineState → Prop},
        MemFrame d₀ d₂₀ m₁.dmem d₂' →
        (∀ m₂ d₂'', MemFrame d₀ d₂₀ m₂.dmem d₂'' →
          (k₁ m₂).All P' → (k₂ { m₂ with dmem := d₂'' }).All Q') →
        (step m₁ k₁).All P' → (step { m₁ with dmem := d₂' } k₂).All Q' := by
      intro m₁ d₂' k₁ k₂ P' Q' hf1 hk h1
      refine store_frame hf1 _ _ (fun _ d₂'' hf2 h2 => ?_) h1
      refine hk _ d₂'' ?_ h2
      exact hf2
    cases rep with
    | true => exact repString_frame step hstep [.rdi] hf hnext h
    | false => exact hstep m d₂ hf hnext h
  | setcc cc dst =>
    dsimp only [Operation.interp] at h ⊢
    exact set_frame dst _ p hf hnext h
  | cmovcc cc dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun v m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | lea dst src =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | add dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_frame dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_frame dst _ _ p hf2 hnext h2
  | adc dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_frame dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_frame dst _ _ p hf2 hnext h2
  | adcx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | adox dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | inc dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact set_status_frame dst _ _ p hf1 hnext h1
  | dec dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact set_status_frame dst _ _ p hf1 hnext h1
  | neg dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    exact set_status_frame dst _ _ p hf1 hnext h1
  | sub dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_frame dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_frame dst _ _ p hf2 hnext h2
  | sbb dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_frame src p hf (fun a _ _ hf1 h1 => ?_) h
    refine regOrMem_frame dst p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    exact set_status_frame dst _ _ p hf2 hnext h2
  | cmp a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame a p hf (fun va _ _ hf1 h1 => ?_) h
    refine operand_frame b p hf1 (fun vb _ d₂'' hf2 h2 => ?_) h1
    refine hnext _ d₂'' ?_ h2
    exact hf2
  | mul src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> (dsimp only [MachineData.setReg] at h2 ⊢; refine hnext _ d₂' ?_ h2; exact hf1)
  | mulx r_hi r_lo src1 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src1 p hf (fun a _ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | imul1 src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> (dsimp only [MachineData.setReg] at h2 ⊢; refine hnext _ d₂' ?_ h2; exact hf1)
  | imul dst src1 src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src1 p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_frame src2 p hf1 (fun b _ _ hf2 h2 => ?_) h1
    refine set_frame _ _ p hf2 (fun _ d₂''' hf3 h3 => ?_) h2
    intro sf zf af pf
    refine hnext _ d₂''' ?_ (h3 sf zf af pf)
    exact hf3
  | test a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame a p hf (fun va _ _ hf1 h1 => ?_) h
    refine operand_frame b p hf1 (fun vb _ d₂'' hf2 h2 => ?_) h1
    intro af
    refine hnext _ d₂'' ?_ (h2 af)
    exact hf2
  | and dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_frame src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_frame dst _ _ p hf2 hnext (h2 af)
  | or dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_frame src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_frame dst _ _ p hf2 hnext (h2 af)
  | xor dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a _ _ hf1 h1 => ?_) h
    refine operand_frame src p hf1 (fun b m₂ d₂'' hf2 h2 => ?_) h1
    intro af
    exact set_status_frame dst _ _ p hf2 hnext (h2 af)
  | not dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a _ _ hf1 h1 => ?_) h
    exact set_frame dst _ p hf1 hnext h1
  | shl dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun cf h2 => ?_) (h1 af)
      refine choice_frame (fun of h3 => ?_) h2
      exact set_status_frame dst _ _ p hf1 hnext h3
  | shr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun cf h2 => ?_) (h1 af)
      refine choice_frame (fun of h3 => ?_) h2
      exact set_status_frame dst _ _ p hf1 hnext h3
  | sar dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun of h2 => ?_) (h1 af)
      exact set_status_frame dst _ _ p hf1 hnext h2
  | shrd dst src count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hgt : count.interpMasked m₁ p w > w.bits
      · simp only [hgt, ↓reduceIte, Effects.All] at h1 ⊢
        intro st v
        exact set_status_frame dst v st p hf1 hnext (h1 st v)
      · simp only [hgt, ↓reduceIte, Effects.All] at h1 ⊢
        intro af
        refine choice_frame (fun of h3 => ?_) (h1 af)
        exact set_status_frame dst _ _ p hf1 hnext h3
  | shld dst src count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hgt : count.interpMasked m₁ p w > w.bits
      · simp only [hgt, ↓reduceIte, Effects.All] at h1 ⊢
        intro st v
        exact set_status_frame dst v st p hf1 hnext (h1 st v)
      · simp only [hgt, ↓reduceIte, Effects.All] at h1 ⊢
        intro af
        refine choice_frame (fun of h3 => ?_) (h1 af)
        exact set_status_frame dst _ _ p hf1 hnext h3
  | rol dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun of h2 => ?_) h1
      exact set_status_frame dst _ _ p hf1 hnext h2
  | ror dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun of h2 => ?_) h1
      exact set_status_frame dst _ _ p hf1 hnext h2
  | rcr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun of h2 => ?_) h1
      exact set_status_frame dst _ _ p hf1 hnext h2
  | rcl dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only at h1 ⊢
    rw [shiftCount_dmem]
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_frame dst _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun of h2 => ?_) h1
      exact set_status_frame dst _ _ p hf1 hnext h2
  | bswap dst =>
    cases w with
    | W32 =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h
      exact hf
    | W64 =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h
      exact hf
    | W8 =>
      dsimp only [Operation.interp, Effects.All, MachineData.setReg] at h ⊢
      intro v
      refine hnext _ d₂ ?_ (h v)
      exact hf
    | W16 =>
      dsimp only [Operation.interp, Effects.All, MachineData.setReg] at h ⊢
      intro v
      refine hnext _ d₂ ?_ (h v)
      exact hf
  | bt base offset =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hw : (w == .W8) = true
    · simp only [hw, ↓reduceIte, Effects.All] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      refine bitOffset_frame offset p (fun _ h1 => ?_) h
      intro st
      refine hnext _ d₂ ?_ (h1 st)
      exact hf
  | bts base offset =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hw : (w == .W8) = true
    · simp only [hw, ↓reduceIte, Effects.All] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      refine bitOffset_frame offset p (fun _ h1 => ?_) h
      intro st
      dsimp only [MachineData.setReg] at h1 ⊢
      refine hnext _ d₂ ?_ (h1 st)
      exact hf
  | jcc cc l =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cc.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | jmp tgt =>
    dsimp only [Operation.interp] at h ⊢
    exact relRegOrMem_frame tgt p hf (fun _ _ _ hf1 h1 => hjmp _ _ _ hf1 h1) h
  | call tgt =>
    dsimp only [Operation.interp] at h ⊢
    refine relRegOrMem_frame tgt p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    exact store_frame (m := { m₁ with regs := m₁.regs.set64 .rsp (m₁.regs.get64 .rsp - Width.W64.bytesv) })
      hf1 _ _ (fun _ _ hf2 h2 => hjmp _ _ _ hf2 h2) h1
  | ret =>
    dsimp only [Operation.interp] at h ⊢
    refine load_frame hf _ .W64 (fun ra _ d₂' hf1 h1 => ?_) h
    refine hjmp _ _ d₂' ?_ h1
    exact hf1
  | cld =>
    dsimp only [Operation.interp] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | std =>
    dsimp only [Operation.interp] at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | nop _ => exact hnext _ _ hf h
  | nopalign _ _ => exact hnext _ _ hf h

private theorem avxOperation_interp_frame [Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (op : AvxOperation w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (h : (op.interp p m next₁).All P) :
    (op.interp p { m with dmem := d₂ } next₂).All Q := by
  cases op with
  | movups dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun v _ _ hf1 h1 => ?_) h
    exact setAvxLegacy_frame dst v p false hf1 hnext h1
  | vmovups dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun v _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst v p false hf1 hnext h1
  | movaps dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun v _ _ hf1 h1 => ?_) h
    exact setAvxLegacy_frame dst v p true hf1 hnext h1
  | subps dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun a _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun b _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | addps dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun a _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun b _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | movdqu dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun v _ _ hf1 h1 => ?_) h
    exact setAvxLegacy_frame dst v p false hf1 hnext h1
  | movdqa dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun v _ _ hf1 h1 => ?_) h
    exact setAvxLegacy_frame dst v p true hf1 hnext h1
  | paddd dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun a _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun b _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | pshufb dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun mv _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | pshufd dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun a _ _ hf1 h1 => ?_) h
    exact setAvxLegacy_frame dst _ p false hf1 hnext h1
  | palignr dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun lo _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun hi _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | pblendw dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | vmovdqu dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun v _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst v p false hf1 hnext h1
  | vmovIn _ dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun v _ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setAvxReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1
    exact hf1
  | vmovOut n dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    exact set_frame dst _ p hf hnext h
  | vmovq dst src =>
    unfold AvxOperation.interp MachineData.setAvxReg at h ⊢
    refine hnext _ d₂ ?_ h
    exact hf
  | vzeroupper =>
    unfold AvxOperation.interp at h ⊢
    exact @hnext { m with zmms := m.zmms.zeroUpper } d₂ hf h
  | sha256rnds2 dst src =>
    unfold AvxOperation.interp at h ⊢
    refine avxRegOrMem_frame src p true hf (fun abef _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun cdgh _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | sha256msg1 dst src =>
    unfold AvxOperation.interp at h ⊢
    refine avxRegOrMem_frame src p true hf (fun w4 _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun w0123 _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | sha256msg2 dst src =>
    unfold AvxOperation.interp at h ⊢
    refine avxRegOrMem_frame src p true hf (fun wv _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame dst p false hf1 (fun sums _ _ hf2 h2 => ?_) h1
    exact setAvxLegacy_frame dst _ p false hf2 hnext h2
  | vmovdqu32 dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun v _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst v p false hf1 hnext h1
  | vmovdqa32 dst src =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p true hf (fun v _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst v p true hf1 hnext h1
  | vpaddd dst src1 src2 =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vprord dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun a _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst _ p false hf1 hnext h1
  | vpsrld dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun a _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst _ p false hf1 hnext h1
  | vpternlogd dst src2 src3 imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src3 p false hf (fun c _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src2 p false hf1 (fun b _ _ hf2 h2 => ?_) h1
    refine avxRegOrMem_frame dst p false hf2 (fun a _ _ hf3 h3 => ?_) h2
    exact setAvx_frame dst _ p false hf3 hnext h3
  | vpclmulqdq dst src1 src2 imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vpxor dst src1 src2 =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vpxorq dst src1 src2 =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vpaddq dst src1 src2 =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vshufi64x2 dst src1 src2 imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vpermt2q dst idx src2 =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame idx p false hf1 (fun i _ _ hf2 h2 => ?_) h1
    refine avxRegOrMem_frame dst p false hf2 (fun a _ _ hf3 h3 => ?_) h2
    exact setAvx_frame dst _ p false hf3 hnext h3
  | vpermq dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun a _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst _ p false hf1 hnext h1
  | vperm2i128 dst src1 src2 imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vpextrq dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    exact set_frame dst _ p hf hnext h
  | vpternlogq dst src2 src3 imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src3 p false hf (fun c _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src2 p false hf1 (fun b _ _ hf2 h2 => ?_) h1
    refine avxRegOrMem_frame dst p false hf2 (fun a _ _ hf3 h3 => ?_) h2
    exact setAvx_frame dst _ p false hf3 hnext h3
  | vpshufd dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun a _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst _ p false hf1 hnext h1
  | vpsllq dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun a _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst _ p false hf1 hnext h1
  | vpsrlq dst src imm =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src p false hf (fun a _ _ hf1 h1 => ?_) h
    exact setAvx_frame dst _ p false hf1 hnext h1
  | vpunpcklqdq dst src1 src2 =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vpunpckhqdq dst src1 src2 =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun b _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2
  | vpshufb dst src1 src2 =>
    dsimp only [AvxOperation.interp] at h ⊢
    refine avxRegOrMem_frame src2 p false hf (fun m _ _ hf1 h1 => ?_) h
    refine avxRegOrMem_frame src1 p false hf1 (fun a _ _ hf2 h2 => ?_) h1
    exact setAvx_frame dst _ p false hf2 hnext h2

private theorem directive_interp_frame [Labels] {d₀ d₂₀ : DataMem}
    (d : Directive) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (hjmp : ∀ a m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (jmp₁ a m₁).All P → (jmp₂ a { m₁ with dmem := d₂' }).All Q)
    (h : (d.interp m p next₁ jmp₁).All P) :
    (d.interp { m with dmem := d₂ } p next₂ jmp₂).All Q := by
  cases d with
  | label _ => exact hnext _ _ hf h
  | instr i =>
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Effects.All] at h ⊢
    cases i with
    | regular addr_sz op_sz op =>
      letI : AddressSize := ⟨addr_sz⟩
      exact operation_interp_frame op p hf hnext hjmp h
    | avx addr_sz op_sz op =>
      letI : AddressSize := ⟨addr_sz⟩
      exact avxOperation_interp_frame op p hf hnext h
  | byteArray bs =>
    unfold Directive.interp at h ⊢
    by_cases he : bs.isEmpty = true
    · simp only [he, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Effects.All] at h
  | word n _ =>
    cases n with
    | zero => exact hnext _ _ hf h
    | succ _ => exact False.elim h

private theorem directives_interp_frame [Labels] {d₀ d₂₀ : DataMem}
    (ds : List (Kraken.Sized Directive)) (pc : Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ a m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ a m₁).All P → (ret₂ a { m₁ with dmem := d₂' }).All Q)
    (h : (Directives.interp ds m pc ret₁).All P) :
    (Directives.interp ds { m with dmem := d₂ } pc ret₂).All Q := by
  induction ds generalizing pc m d₂ with
  | nil => exact hret pc m d₂ hf h
  | cons hd tl ih =>
    unfold Directives.interp at h ⊢
    exact directive_interp_frame hd.directive ⟨pc, pc + .ofNat hd.size⟩ hf
      (fun m₁ d₂' hf' h' => ih (pc + .ofNat hd.size) hf' h') hret h

/-- Single-step data-memory framing for x86-64 `step1`. -/
theorem step1_frame_dmem [Host] {d₀ d₂₀ : DataMem} {m : MachineData} {pc : Int64}
    {d₂ : DataMem} {P Q : MachineState → Prop}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    (hstep : step1 Host.exe ⟨m, pc⟩ P)
    (hPQ : ∀ m₁ d₂' pc', MemFrame d₀ d₂₀ m₁.dmem d₂' → P ⟨m₁, pc'⟩ →
      Q ⟨{ m₁ with dmem := d₂' }, pc'⟩) :
    step1 Host.exe ⟨{ m with dmem := d₂ }, pc⟩ Q := by
  unfold step1 Executable.step at hstep ⊢
  exact directives_interp_frame _ pc hf
    (ret₁ := fun pc s => .done ⟨s, pc⟩) (ret₂ := fun pc s => .done ⟨s, pc⟩)
    (fun a m₁ d₂' hf' h' => hPQ m₁ d₂' a hf' h') hstep

/-- **Multi-step data-memory framing for x86-64 `Host`**: any execution that terminates in a
sub-memory `m.dmem ⊆ d₂` terminates identically in `d₂`, preserving every byte outside
`dom(m.dmem)` and the exact mapped domain of `m.dmem`. -/
theorem Eventually.frame_dmem [Host] {m : MachineData} {pc : Int64} {d₂ : DataMem}
    {Q : MachineState → Prop}
    (hsub : MemSub m.dmem d₂)
    (hev : Eventually (step1 Host.exe) Q ⟨m, pc⟩) :
    Eventually (step1 Host.exe)
      (fun st₂ => ∃ d₁',
        MemFrame m.dmem d₂ d₁' st₂.data.dmem ∧
        Q ⟨{ st₂.data with dmem := d₁' }, st₂.pc⟩)
      ⟨{ m with dmem := d₂ }, pc⟩ := by
  have hgen : ∀ (st : MachineState),
      Eventually (step1 Host.exe) Q st →
      ∀ (d₂' : DataMem), MemFrame m.dmem d₂ st.data.dmem d₂' →
      Eventually (step1 Host.exe)
        (fun st₂ => ∃ d₁',
          MemFrame m.dmem d₂ d₁' st₂.data.dmem ∧
          Q ⟨{ st₂.data with dmem := d₁' }, st₂.pc⟩)
        ⟨{ st.data with dmem := d₂' }, st.pc⟩ := by
    intro st h
    induction h with
    | done s hq =>
      intro d₂' hf
      exact Eventually.done _ ⟨s.data.dmem, hf, by simpa using hq⟩
    | step s mid hstep _ ih =>
      intro d₂' hf
      refine Eventually.step _ _ ?_ (fun _ hnext => hnext)
      exact step1_frame_dmem hf hstep (fun m₁ d₂'' pc' hf' hmid => ih ⟨m₁, pc'⟩ hmid d₂'' hf')
  exact hgen ⟨m, pc⟩ hev d₂ (MemFrame.init hsub)

/-- Convenience framing corollary lifting an execution on `restrictMemory d areas` to `d`. -/
theorem Eventually.frame_restrict [Host] {m : MachineData} {pc : Int64}
    {areas : List (BitVec 64 × Nat)} {Q : MachineState → Prop}
    (hev : Eventually (step1 Host.exe) Q ⟨{ m with dmem := restrictMemory m.dmem areas }, pc⟩) :
    Eventually (step1 Host.exe)
      (fun st₂ => ∃ d₁',
        MemFrame (restrictMemory m.dmem areas) m.dmem d₁' st₂.data.dmem ∧
        Q ⟨{ st₂.data with dmem := d₁' }, st₂.pc⟩)
      ⟨m, pc⟩ := by
  have h := Eventually.frame_dmem (m := { m with dmem := restrictMemory m.dmem areas })
    (d₂ := m.dmem) (restrictMemory_sub m.dmem areas) hev
  simpa using h

/-! ## Preservation of unmodeled x86-64 registers (`zmms` and `df`) -/

/-- Decidable check that a directive never modifies `zmms` or `df` (all non-`cld`/`std` scalar
instructions, labels, and data directives). -/
@[expose] def noZmmsDf : Directive → Bool
  | .label _ => true
  | .instr (.regular _ _ .cld) => false
  | .instr (.regular _ _ .std) => false
  | .instr (.regular _ _ _) => true
  | .instr (.avx _ _ _) => false
  | .byteArray _ => true
  | .word _ _ => true

/-- Size-preserving sentinel instruction whose `Effects.All` is `False` (`8-bit bt` is
unimplemented in Kraken). Replacing any `¬noZmmsDf` instruction with this sentinel preserves every
byte offset, address, and label while forbidding execution from ever stepping an AVX/`cld`/`std`
instruction. -/
@[expose] def unimplInstr : Instr :=
  .regular .W64 .W8 (.bt (.low .rax .W8) (.imm (.int64 0)))

/-- Replace every AVX/`cld`/`std` instruction with `unimplInstr`, leaving all other directives
unchanged. -/
@[expose] def stripZmmsDf (d : Directive) : Directive :=
  if noZmmsDf d then d else .instr unimplInstr

private theorem layout_size_strip (l : Layout) (d : Directive) (i : Nat) :
    l.size (stripZmmsDf d) i = l.size d i := by
  cases d with
  | label _ => rfl
  | byteArray _ => rfl
  | word _ _ => rfl
  | instr ins =>
    cases ins with
    | regular aw ow op =>
      cases op <;> rfl
    | avx _ _ _ => rfl

private theorem layout_apply_strip (l : Layout) (p : Program) :
    l.apply (p.map stripZmmsDf) =
      { startAddr := l.start
        program := (l.apply p).program.map fun sd =>
          { directive := stripZmmsDf sd.directive, size := sd.size } } := by
  simp only [Kraken.Layout.apply]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_mapIdx, layout_size_strip]

private theorem exe_sizeBefore_strip (l : Layout) (p : Program) (k : Nat) :
    (l.apply (p.map stripZmmsDf)).sizeBefore k = (l.apply p).sizeBefore k := by
  rw [layout_apply_strip]
  simp only [Kraken.Executable.sizeBefore, ← List.map_take, List.map_map]
  rfl

private theorem exe_addrOf_strip (l : Layout) (p : Program) (k : Nat) :
    (l.apply (p.map stripZmmsDf)).addrOf k = (l.apply p).addrOf k := by
  have hsb := exe_sizeBefore_strip l p k
  simp only [Kraken.Executable.addrOf, Kraken.Layout.apply] at hsb ⊢
  rw [hsb]

/-- Strip every AVX/`cld`/`std` instruction from a Kraken `Host`, preserving all addresses,
sizes, and labels. -/
@[expose, instance_reducible] def stripZmmsDfHost (h : Host) : Host where
  prog := h.prog.map stripZmmsDf
  layout := h.layout
  gotSlot := h.gotSlot
  addr_determines_offset := by
    intro j k haddr
    rw [exe_addrOf_strip, exe_addrOf_strip] at haddr
    rw [exe_sizeBefore_strip, exe_sizeBefore_strip]
    exact h.addr_determines_offset j k haddr

private theorem withAddresses_strip (l : Layout) (p : Program) :
    (l.apply (p.map stripZmmsDf)).withAddresses =
      (l.apply p).withAddresses.map fun a =>
        { directive := stripZmmsDf a.directive, size := a.size, addr := a.addr } := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq]
  rw [exe_addrOf_strip, layout_apply_strip]
  simp only [List.getElem?_map, Option.map_map]
  cases (l.apply p).program[i]? <;> rfl

private theorem stripZmmsDf_eq_label_iff (d : Directive) (lb : Label) :
    (stripZmmsDf d = .label lb) ↔ (d = .label lb) := by
  cases d with
  | label l => simp [stripZmmsDf, noZmmsDf]
  | byteArray _ => simp [stripZmmsDf, noZmmsDf]
  | word _ _ => simp [stripZmmsDf, noZmmsDf]
  | instr ins =>
    cases ins with
    | regular _ _ op => cases op <;> simp [stripZmmsDf, noZmmsDf]
    | avx _ _ _ => simp [stripZmmsDf, noZmmsDf]

private theorem findSome?_label_map_strip
    (xs : List (Kraken.Addressable Directive)) (lb : Label) :
    (xs.map fun a => { directive := stripZmmsDf a.directive, size := a.size, addr := a.addr :
        Kraken.Addressable Directive }).findSome?
      (fun x => if x.directive = .label lb then some x.addr else none) =
    xs.findSome? (fun x => if x.directive = .label lb then some x.addr else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.findSome?_cons, stripZmmsDf_eq_label_iff]
    split
    · rfl
    · exact ih

private theorem findIdx?_label_map_strip (p : Program) (lb : Label) :
    (p.map stripZmmsDf).findIdx? (· = .label lb) = p.findIdx? (· = .label lb) := by
  induction p with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.findIdx?_cons, stripZmmsDf_eq_label_iff]
    split
    · rfl
    · simp [ih]

/-- Label and GOT-slot resolution of `stripZmmsDfHost h` is identical to `h`. -/
theorem stripZmmsDfHost_labels (h : Host) :
    Executable.labels (@Host.exe (stripZmmsDfHost h)) h.gotSlot =
      Executable.labels (@Host.exe h) h.gotSlot := by
  simp only [Executable.labels]
  congr 1
  funext lb
  congr 1
  change (h.layout.apply (h.prog.map stripZmmsDf)).withAddresses.findSome? _ =
    (h.layout.apply h.prog).withAddresses.findSome? _
  rw [withAddresses_strip, findSome?_label_map_strip]

/-- Any `Placed` function whose directives all satisfy `noZmmsDf` transfers directly to
`stripZmmsDfHost h`. -/
theorem Placed.toStripZmmsDf [h : Host] {F : List Directive} {k : Nat}
    (hp : Placed F k) (hno : F.all noZmmsDf = true) :
    @Placed (stripZmmsDfHost h) F k := by
  have hmapF : F.map stripZmmsDf = F := by
    rw [List.all_eq_true] at hno
    clear hp
    induction F with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨by simp [stripZmmsDf, hno d List.mem_cons_self],
        ih (fun x hx => hno x (List.mem_cons_of_mem _ hx))⟩
  refine ⟨?_, ?_⟩
  · change F.IsInfixAt (h.prog.map stripZmmsDf) k
    rw [← hmapF]
    have hinf := hp.1
    rw [List.IsInfixAt, ← List.map_drop]
    exact hinf.map stripZmmsDf
  · intro j hj
    cases hdj : F[j] with
    | label l =>
      have h1 := hp.2 j hj
      rw [hdj] at h1
      change (h.prog.map stripZmmsDf).findIdx? (· = .label l) = some (k + j)
      rw [findIdx?_label_map_strip]
      exact h1
    | instr _ => trivial
    | byteArray _ => trivial
    | word _ _ => trivial

private theorem directivesAtAddress_strip (h : Host) (pc : Int64) :
    (@Host.exe (stripZmmsDfHost h)).directivesAtAddress pc =
      ((@Host.exe h).directivesAtAddress pc).map fun sd =>
        { directive := stripZmmsDf sd.directive, size := sd.size } := by
  change (h.layout.apply (h.prog.map stripZmmsDf)).directivesAtAddress pc =
    ((h.layout.apply h.prog).directivesAtAddress pc).map fun sd =>
      { directive := stripZmmsDf sd.directive, size := sd.size }
  simp only [Kraken.Executable.directivesAtAddress]
  rw [withAddresses_strip]
  generalize (h.layout.apply h.prog).withAddresses = xs
  have hdw : ∀ (ys : List (Kraken.Addressable Directive)),
      (ys.map fun a => { directive := stripZmmsDf a.directive, size := a.size, addr := a.addr :
          Kraken.Addressable Directive }).dropWhile (·.addr ≠ pc) =
      (ys.dropWhile (·.addr ≠ pc)).map fun a =>
        { directive := stripZmmsDf a.directive, size := a.size, addr := a.addr } := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.dropWhile_cons]
      split
      · exact ih
      · rfl
  have htw : ∀ (ys : List (Kraken.Addressable Directive)),
      (ys.map fun a => { directive := stripZmmsDf a.directive, size := a.size, addr := a.addr :
          Kraken.Addressable Directive }).takeWhile (·.addr = pc) =
      (ys.takeWhile (·.addr = pc)).map fun a =>
        { directive := stripZmmsDf a.directive, size := a.size, addr := a.addr } := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.takeWhile_cons]
      split
      · simp [ih]
      · rfl
  rw [hdw, htw, List.map_map, List.map_map]
  rfl

private theorem load_preserves_zmms_df {m : MachineData} (addr : BitVec 64) (w : Width)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (m.load addr w ret₁).All P) : (m.load addr w ret₂).All Q := by
  unfold MachineData.load at h ⊢
  refine require_read_frame addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h1; exact False.elim h1
  | some v => rw [hl] at h1; exact hret _ m rfl rfl h1

private theorem store_preserves_zmms_df {m : MachineData} (addr : BitVec 64) {w : Width}
    (v : w.type) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.store addr v ret₁).All P) : (m.store addr v ret₂).All Q := by
  unfold MachineData.store at h ⊢
  refine require_write_frame addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h1; exact False.elim h1
  | some _ => rw [hl] at h1; exact hret _ rfl rfl h1

private theorem regOrMem_preserves_zmms_df [Labels] [AddressSize] {w : Width}
    (o : RegOrMem w) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | reg _ => exact hret _ m rfl rfl h
  | mem _ => exact load_preserves_zmms_df _ w hret h

private theorem operand_preserves_zmms_df [Labels] [AddressSize] {w : Width}
    (o : Operand w) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | regOrMem rm => exact regOrMem_preserves_zmms_df rm p hret h
  | imm _ => exact hret _ m rfl rfl h

private theorem relRegOrMem_preserves_zmms_df [Labels] [AddressSize]
    (o : RelRegOrMem) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | rel _ => exact hret _ m rfl rfl h
  | reg _ => exact hret _ m rfl rfl h
  | mem _ => exact load_preserves_zmms_df _ .W64 hret h

private theorem set_preserves_zmms_df [Labels] [AddressSize] {w : Width}
    (d : Dst w) (v : w.type) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.set d v p ret₁).All P) : (m.set d v p ret₂).All Q := by
  cases d with
  | reg _ => exact hret _ rfl rfl h
  | mem _ => exact store_preserves_zmms_df _ v hret h

private theorem repeatString_preserves_zmms_df [AddressSize]
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop},
      (∀ m₂, m₂.zmms = m₁.zmms → m₂.df = m₁.df → (k₁ m₂).All P → (k₂ m₂).All Q) →
      (step m₁ k₁).All P → (step m₁ k₂).All Q)
    (count : Nat) {m : MachineData} {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (next₁ m₁).All P → (next₂ m₁).All Q)
    (h : (MachineData.repeatString step count m next₁).All P) :
    (MachineData.repeatString step count m next₂).All Q := by
  induction count generalizing m with
  | zero => exact hnext m rfl rfl h
  | succ c ih =>
    unfold MachineData.repeatString at h ⊢
    exact hstep m (fun m₁ hz hd h' => ih (m := m₁.stepString .rcx (-1))
      (fun m₂ hz' hd' h'' => hnext m₂ (hz'.trans hz) (hd'.trans hd) h'') h') h

private theorem repString_preserves_zmms_df [address_size : AddressSize]
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop},
      (∀ m₂, m₂.zmms = m₁.zmms → m₂.df = m₁.df → (k₁ m₂).All P → (k₂ m₂).All Q) →
      (step m₁ k₁).All P → (step m₁ k₂).All Q)
    (rs : List Reg64) {m : MachineData} {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (next₁ m₁).All P → (next₂ m₁).All Q)
    (h : (MachineData.repString step rs m next₁).All P) :
    (MachineData.repString step rs m next₂).All Q := by
  have hfold : ∀ (ls : List Reg64) (s : MachineData),
      (ls.foldl (fun s r => s.stepString r 0) s).zmms = s.zmms ∧
      (ls.foldl (fun s r => s.stepString r 0) s).df = s.df := by
    intro ls
    induction ls with
    | nil => intro s; exact ⟨rfl, rfl⟩
    | cons r ls ih => intro s; simpa [List.foldl, MachineData.stepString] using ih (s.stepString r 0)
  unfold MachineData.repString at h ⊢
  dsimp only at h ⊢
  by_cases hc : ((m.regs.get (.low .rcx address_size.address_size)).toNat == 0 &&
      address_size.address_size == .W32) = true
  · simp only [hc, ↓reduceIte, Effects.All] at h ⊢
    intro clear
    cases clear with
    | false => exact hnext m rfl rfl (h false)
    | true =>
      obtain ⟨hz, hd⟩ := hfold (Reg64.rcx :: rs) m
      exact hnext _ hz hd (h true)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact repeatString_preserves_zmms_df step hstep _ hnext h

private theorem operation_preserves_zmms_df [Labels] [AddressSize] {w : Width}
    (op : Operation w) (hno : noZmmsDf (.instr (.regular AddressSize.address_size w op)) = true)
    (p : Std.Rco Int64) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (next₁ m₁).All P → (next₂ m₁).All Q)
    (hjmp : ∀ a m₁, m₁.zmms = m.zmms → m₁.df = m.df → (jmp₁ a m₁).All P → (jmp₂ a m₁).All Q)
    (h : (op.interp p m next₁ jmp₁).All P) :
    (op.interp p m next₂ jmp₂).All Q := by
  cases op with
  | cld => cases hno
  | std => cases hno
  | mov dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_preserves_zmms_df src p (fun v m₁ hz hd h1 => ?_) h
    exact set_preserves_zmms_df dst v p (fun m₂ hz2 hd2 => hnext m₂ (hz2.trans hz) (hd2.trans hd)) h1
  | movsx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df src p (fun v m₁ hz hd h1 => ?_) h
    exact set_preserves_zmms_df dst _ p (fun m₂ hz2 hd2 => hnext m₂ (hz2.trans hz) (hd2.trans hd)) h1
  | movzx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df src p (fun v m₁ hz hd h1 => ?_) h
    exact set_preserves_zmms_df dst _ p (fun m₂ hz2 hd2 => hnext m₂ (hz2.trans hz) (hd2.trans hd)) h1
  | push src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_preserves_zmms_df src p (fun v m₁ hz hd h1 => ?_) h
    exact store_preserves_zmms_df _ v (fun m₂ hz2 hd2 => hnext m₂ (hz2.trans hz) (hd2.trans hd)) h1
  | pop dst =>
    dsimp only [Operation.interp] at h ⊢
    refine load_preserves_zmms_df _ w (fun v m₁ hz hd h1 => ?_) h
    exact set_preserves_zmms_df dst v p (fun m₂ hz2 hd2 => hnext m₂ (hz2.trans hz) (hd2.trans hd)) h1
  | movs rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.load (s.stringPtr .rsi) w (fun v s =>
        s.store (s.stringPtr .rdi) v (fun s =>
          next ((s.stepString .rsi delta).stepString .rdi delta)))
    have hstep : ∀ (m₁ : MachineData) {k₁ k₂ : MachineData → Effects} {P' Q' : MachineState → Prop},
        (∀ m₂, m₂.zmms = m₁.zmms → m₂.df = m₁.df → (k₁ m₂).All P' → (k₂ m₂).All Q') →
        (step m₁ k₁).All P' → (step m₁ k₂).All Q' := by
      intro m₁ k₁ k₂ P' Q' hk h1
      refine load_preserves_zmms_df _ w (fun v m₂ hz hd h2 => ?_) h1
      refine store_preserves_zmms_df _ v (fun m₃ hz2 hd2 h3 => ?_) h2
      exact hk _ (hz2.trans hz) (hd2.trans hd) h3
    cases rep with
    | true => exact repString_preserves_zmms_df step hstep [.rsi, .rdi] hnext h
    | false => exact hstep m hnext h
  | stos rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.store (s.stringPtr .rdi) (s.regs.get (.low .rax w)) (fun s =>
        next (s.stepString .rdi delta))
    have hstep : ∀ (m₁ : MachineData) {k₁ k₂ : MachineData → Effects} {P' Q' : MachineState → Prop},
        (∀ m₂, m₂.zmms = m₁.zmms → m₂.df = m₁.df → (k₁ m₂).All P' → (k₂ m₂).All Q') →
        (step m₁ k₁).All P' → (step m₁ k₂).All Q' := by
      intro m₁ k₁ k₂ P' Q' hk h1
      exact store_preserves_zmms_df _ _ (fun m₂ hz hd h2 => hk _ hz hd h2) h1
    cases rep with
    | true => exact repString_preserves_zmms_df step hstep [.rdi] hnext h
    | false => exact hstep m hnext h
  | setcc cc dst =>
    dsimp only [Operation.interp] at h ⊢
    exact set_preserves_zmms_df dst _ p hnext h
  | cmovcc cc dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_preserves_zmms_df src p (fun _ _ hz hd h1 => hnext _ hz hd h1) h
  | lea dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact hnext _ rfl rfl h
  | add dst src | adc dst src | sub dst src | sbb dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_preserves_zmms_df src p (fun _ _ hz hd h1 => ?_) h
    refine regOrMem_preserves_zmms_df dst p (fun _ _ hz2 hd2 h2 => ?_) h1
    exact set_preserves_zmms_df dst _ p (fun _ hz3 hd3 =>
      hnext _ (hz3.trans (hz2.trans hz)) (hd3.trans (hd2.trans hd))) h2
  | adcx dst src | adox dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_preserves_zmms_df src p (fun _ _ hz hd h1 => hnext _ hz hd h1) h
  | inc dst | dec dst | neg dst | not dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df dst p (fun _ _ hz hd h1 => ?_) h
    exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h1
  | cmp a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df a p (fun _ _ hz hd h1 => ?_) h
    exact operand_preserves_zmms_df b p (fun _ _ hz2 hd2 h2 =>
      hnext _ (hz2.trans hz) (hd2.trans hd) h2) h1
  | mul src | imul1 src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df src p (fun _ _ hz hd h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> exact hnext _ hz hd h2
  | mulx r_hi r_lo src1 =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_preserves_zmms_df src1 p (fun _ _ hz hd h1 => hnext _ hz hd h1) h
  | imul dst src1 src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df src1 p (fun _ _ hz hd h1 => ?_) h
    refine operand_preserves_zmms_df src2 p (fun _ _ hz2 hd2 h2 => ?_) h1
    refine set_preserves_zmms_df _ _ p (fun _ hz3 hd3 h3 => ?_) h2
    intro sf zf af pf
    exact hnext _ (hz3.trans (hz2.trans hz)) (hd3.trans (hd2.trans hd)) (h3 sf zf af pf)
  | test a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df a p (fun _ _ hz hd h1 => ?_) h
    refine operand_preserves_zmms_df b p (fun _ _ hz2 hd2 h2 => ?_) h1
    intro af
    exact hnext _ (hz2.trans hz) (hd2.trans hd) (h2 af)
  | and dst src | or dst src | xor dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df dst p (fun _ _ hz hd h1 => ?_) h
    refine operand_preserves_zmms_df src p (fun _ _ hz2 hd2 h2 => ?_) h1
    intro af
    exact set_preserves_zmms_df dst _ p (fun _ hz3 hd3 =>
      hnext _ (hz3.trans (hz2.trans hz)) (hd3.trans (hd2.trans hd))) (h2 af)
  | shl dst count | shr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df dst p (fun _ m₁ hz hd h1 => ?_) h
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun _ h2 => ?_) (h1 af)
      refine choice_frame (fun _ h3 => ?_) h2
      exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h3
  | sar dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df dst p (fun _ m₁ hz hd h1 => ?_) h
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_frame (fun _ h2 => ?_) (h1 af)
      exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h2
  | shrd dst src count | shld dst src count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df dst p (fun _ m₁ hz hd h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hgt : count.interpMasked m₁ p w > w.bits
      · simp only [hgt, ↓reduceIte, Effects.All] at h1 ⊢
        intro st v
        exact set_preserves_zmms_df dst v p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) (h1 st v)
      · simp only [hgt, ↓reduceIte, Effects.All] at h1 ⊢
        intro af
        refine choice_frame (fun _ h3 => ?_) (h1 af)
        exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h3
  | rol dst count | ror dst count | rcr dst count | rcl dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df dst p (fun _ m₁ hz hd h1 => ?_) h
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_frame (fun _ h2 => ?_) h1
      exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h2
  | bswap dst =>
    cases w with
    | W32 | W64 =>
      dsimp only [Operation.interp] at h ⊢
      exact hnext _ rfl rfl h
    | W8 | W16 =>
      dsimp only [Operation.interp, Effects.All] at h ⊢
      intro v
      exact hnext _ rfl rfl (h v)
  | bt base offset | bts base offset =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hw : (w == .W8) = true
    · simp only [hw, ↓reduceIte, Effects.All] at h
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases offset <;> (dsimp only [BitOffset.interp, Effects.All] at h ⊢; intro st; exact hnext _ rfl rfl (h st))
  | jcc cc l =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cc.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ rfl rfl h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ rfl rfl h
  | jmp tgt =>
    dsimp only [Operation.interp] at h ⊢
    exact relRegOrMem_preserves_zmms_df tgt p (fun _ _ hz hd h1 => hjmp _ _ hz hd h1) h
  | call tgt =>
    dsimp only [Operation.interp] at h ⊢
    refine relRegOrMem_preserves_zmms_df tgt p (fun _ _ hz hd h1 => ?_) h
    exact store_preserves_zmms_df _ _ (fun _ hz2 hd2 h2 => hjmp _ _ (hz2.trans hz) (hd2.trans hd) h2) h1
  | ret =>
    dsimp only [Operation.interp] at h ⊢
    exact load_preserves_zmms_df _ .W64 (fun _ _ hz hd h1 => hjmp _ _ hz hd h1) h
  | nop _ | nopalign _ _ =>
    exact hnext _ rfl rfl h

private theorem directive_strip_lift [Labels]
    (d : Directive) (p : Std.Rco Int64) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (next₁ m₁).All P → (next₂ m₁).All Q)
    (hjmp : ∀ a m₁, m₁.zmms = m.zmms → m₁.df = m.df → (jmp₁ a m₁).All P → (jmp₂ a m₁).All Q)
    (h : ((stripZmmsDf d).interp m p next₁ jmp₁).All P) :
    (d.interp m p next₂ jmp₂).All Q := by
  by_cases hno : noZmmsDf d = true
  · simp only [stripZmmsDf, hno, ↓reduceIte] at h
    cases d with
    | label _ => exact hnext m rfl rfl h
    | byteArray bs =>
      unfold Directive.interp at h ⊢
      by_cases he : bs.isEmpty = true
      · simp only [he, ↓reduceIte] at h ⊢; exact hnext m rfl rfl h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Effects.All] at h
    | word n _ =>
      cases n with
      | zero => exact hnext m rfl rfl h
      | succ _ => exact False.elim h
    | instr ins =>
      cases ins with
      | avx _ _ _ => cases hno
      | regular addr_sz op_sz op =>
        unfold Directive.interp Instr.interp at h ⊢
        simp only [Effects.All] at h ⊢
        letI : AddressSize := ⟨addr_sz⟩
        exact operation_preserves_zmms_df op hno p hnext hjmp h
  · simp only [stripZmmsDf, hno, Bool.false_eq_true, ↓reduceIte, unimplInstr] at h
    exact False.elim (by exact h)

private theorem directives_strip_lift [Labels]
    (ds : List (Kraken.Sized Directive)) (pc : Int64) {m : MachineData}
    {ret₁ ret₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ a m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ a m₁).All P → (ret₂ a m₁).All Q)
    (h : (Directives.interp (ds.map fun sd => { directive := stripZmmsDf sd.directive, size := sd.size })
      m pc ret₁).All P) :
    (Directives.interp ds m pc ret₂).All Q := by
  induction ds generalizing pc m with
  | nil => exact hret pc m rfl rfl h
  | cons hd tl ih =>
    simp only [List.map_cons, Directives.interp] at h ⊢
    exact directive_strip_lift hd.directive ⟨pc, pc + .ofNat hd.size⟩
      (fun m₁ hz hd' h' => ih (pc + .ofNat hd.size)
        (fun a m₂ hz2 hd2 => hret a m₂ (hz2.trans hz) (hd2.trans hd')) h')
      hret h

/-- Any step that succeeds in `stripZmmsDfHost h` succeeds identically in `h` and preserves both
`zmms` and `df`. -/
theorem step1_lift_stripZmmsDf [h : Host] {s : MachineState} {P Q : MachineState → Prop}
    (hstep : @step1 h.layout (Executable.labels (@Host.exe (stripZmmsDfHost h)) h.gotSlot)
      (@Host.exe (stripZmmsDfHost h)) s P)
    (hPQ : ∀ st', st'.data.zmms = s.data.zmms → st'.data.df = s.data.df → P st' → Q st') :
    step1 Host.exe s Q := by
  unfold step1 Executable.step at hstep ⊢
  rw [stripZmmsDfHost_labels h, directivesAtAddress_strip h] at hstep
  exact directives_strip_lift _ s.pc
    (ret₁ := fun pc s => .done ⟨s, pc⟩) (ret₂ := fun pc s => .done ⟨s, pc⟩)
    (fun a m₁ hz hd h' => hPQ ⟨m₁, a⟩ hz hd h') hstep

/-- **Multi-step lifting and `zmms`/`df` preservation**: any execution that succeeds in
`stripZmmsDfHost h` succeeds identically in the full host `h` (even when `h` contains arbitrary
AVX/`cld`/`std` instructions elsewhere) and preserves `zmms` and `df` from start to finish. -/
theorem Eventually.lift_stripZmmsDf [h : Host] {s : MachineState} {Q : MachineState → Prop}
    (hev : Eventually (@step1 h.layout (Executable.labels (@Host.exe (stripZmmsDfHost h)) h.gotSlot)
      (@Host.exe (stripZmmsDfHost h))) Q s) :
    Eventually (step1 Host.exe)
      (fun st => Q st ∧ st.data.zmms = s.data.zmms ∧ st.data.df = s.data.df) s := by
  induction hev with
  | done s' hq => exact Eventually.done _ ⟨hq, rfl, rfl⟩
  | step s' mid hstep _ ih =>
    refine Eventually.step _ _ ?_ (fun _ hnext => hnext)
    exact step1_lift_stripZmmsDf hstep fun st' hz hd hmid =>
      Eventually.mono (ih st' hmid) fun st ⟨hq, hz', hd'⟩ =>
        ⟨hq, hz'.trans hz, hd'.trans hd⟩

/-- Every step keeps the direction flag. -/
def DfKept [Host] : Prop := ∀ (s : MachineState) (Q : MachineState → Prop),
  step1 Host.exe s Q → step1 Host.exe s (fun s' ↦ Q s' ∧ s'.data.df = s.data.df)

private theorem stripZmmsDf_idem (d : Directive) : stripZmmsDf (stripZmmsDf d) = stripZmmsDf d := by
  unfold stripZmmsDf
  split
  · simp [*]
  · simp [unimplInstr, noZmmsDf]

/-- In `stripZmmsDfHost h` every step keeps the direction flag: no directive writes it. -/
theorem dfKept_stripZmmsDf (h : Host) : @DfKept (stripZmmsDfHost h) := by
  letI : Host := stripZmmsDfHost h
  intro s Q hstep
  unfold step1 Executable.step at hstep ⊢
  rw [directivesAtAddress_strip h] at hstep ⊢
  have hid : ∀ ds : List (Kraken.Sized Directive),
      (ds.map fun sd => { directive := stripZmmsDf sd.directive, size := sd.size :
        Kraken.Sized Directive }).map (fun sd => { directive := stripZmmsDf sd.directive, size := sd.size :
        Kraken.Sized Directive }) =
      ds.map fun sd => { directive := stripZmmsDf sd.directive, size := sd.size } := by
    intro ds
    simp [List.map_map, Function.comp_def, stripZmmsDf_idem]
  rw [← hid] at hstep
  exact directives_strip_lift _ s.pc
    (ret₁ := fun pc s => .done ⟨s, pc⟩) (ret₂ := fun pc s => .done ⟨s, pc⟩) (P := Q)
    (Q := fun s' ↦ Q s' ∧ s'.data.df = s.data.df)
    (fun a m₁ _ hd h' => ⟨h', hd⟩) hstep

/-- An execution of a host that keeps the direction flag keeps it throughout. -/
theorem Eventually.dfKept [Host] (hk : DfKept) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∧ st.data.df = s.data.df) s := by
  induction h with
  | done s' hq => exact Eventually.done _ ⟨hq, rfl⟩
  | step s' mid hstep _ ih =>
    refine Eventually.step _ (fun st => mid st ∧ st.data.df = s'.data.df) (hk _ _ hstep)
      fun st h₁ => Eventually.mono (ih st h₁.1) fun st₂ h₂ => ⟨h₂.1, h₂.2.trans h₁.2⟩

end

end NativeRustcX64

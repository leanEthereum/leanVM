module

public import Bridge.Elf.X64.Basic
public import Elf.MemMono
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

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

/-- A branch on a `Bool` is framed by framing both arms. -/
private theorem ite_All {c : Bool} {a₁ b₁ a₂ b₂ : Effects} {P Q : MachineState → Prop}
    (ha : a₁.All P → a₂.All Q) (hb : b₁.All P → b₂.All Q)
    (h : (if c = true then a₁ else b₁).All P) : (if c = true then a₂ else b₂).All Q := by
  cases c
  · exact hb h
  · exact ha h

/-! ### Division

`div` and `idiv` are restated here once, as a test for the divide error and the state they write, each read off the
registers, and the restatement is proved equal to the semantics by `rfl`. The frame proofs then reason about the
restatement for every width at once. Unfolding the semantics instead, as the other cases do, copies the quotient into
every field of the machine state, and elaborating that ran past 10 GB. -/

/-- A division's tail: a divide error, or the state `s` with any flags. -/
private def divTail (fault : Bool) (s : MachineData) (next : MachineData → Effects) : Effects :=
  if fault then .divide_error else .undefined fun status : StatusFlags => next { s with status }

/-- `div`'s dividend: `ax`, or `rdx:rax` at the width. -/
private def udivN (w : Width) (s : MachineData) : Nat :=
  match (generalizing := false) w with
  | .W8 => (s.regs.get (.low .rax .W16)).toNat
  | _ => (s.regs.get (.low .rdx w)).toNat * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat

/-- `div` faults on a zero divisor or a quotient that does not fit. -/
private def udivFault (w : Width) (b : w.type) (n : Nat) : Bool :=
  b == 0 || (BitVec.ofNat w.bits (n / b.toNat)).toNat != n / b.toNat

/-- `div`'s quotient and remainder, written to `al`/`ah` or `rax`/`rdx`. -/
private def udivSet (w : Width) (b : w.type) (n : Nat) (s : MachineData) : MachineData :=
  let q := n / b.toNat
  let r := n % b.toNat
  match (generalizing := false) w with
  | .W8 => s.setReg (.low .rax .W16) (BitVec.ofNat 8 r ++ BitVec.ofNat 8 q)
  | _ => (s.setReg (.low .rax w) (.ofNat _ q)).setReg (.low .rdx w) (.ofNat _ r)

/-- `idiv`'s dividend: `ax`, or `rdx:rax` at the width, signed. -/
private def sdivN (w : Width) (s : MachineData) : Int :=
  match (generalizing := false) w with
  | .W8 => (s.regs.get (.low .rax .W16)).toInt
  | _ => (s.regs.get (.low .rdx w)).toInt * 2 ^ w.bits + (s.regs.get (.low .rax w)).toNat

/-- `idiv` faults on a zero divisor or a quotient that does not fit. -/
private def sdivFault (w : Width) (b : w.type) (n : Int) : Bool :=
  b == 0 || (BitVec.ofInt w.bits (n.tdiv b.toInt)).toInt != n.tdiv b.toInt

/-- `idiv`'s quotient and remainder, written to `al`/`ah` or `rax`/`rdx`. -/
private def sdivSet (w : Width) (b : w.type) (n : Int) (s : MachineData) : MachineData :=
  let q := n.tdiv b.toInt
  let r := n.tmod b.toInt
  match (generalizing := false) w with
  | .W8 => s.setReg (.low .rax .W16) (BitVec.ofInt 8 r ++ BitVec.ofInt 8 q)
  | _ => (s.setReg (.low .rax w) (.ofInt _ q)).setReg (.low .rdx w) (.ofInt _ r)

private theorem interp_div [Kraken.Labels] [AddressSize] {w : Width} (src : RegOrMem w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    (Operation.div src).interp p s next jmp =
      src.interp s p (fun b s => divTail (udivFault w b (udivN w s)) (udivSet w b (udivN w s) s) next) :=
  rfl

private theorem interp_idiv [Kraken.Labels] [AddressSize] {w : Width} (src : RegOrMem w)
    (p : Std.Rco Int64) (s : MachineData) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    (Operation.idiv src).interp p s next jmp =
      src.interp s p (fun b s => divTail (sdivFault w b (sdivN w s)) (sdivSet w b (sdivN w s) s) next) :=
  rfl

private theorem udivN_dmem (w : Width) (s : MachineData) (d : DataMem) :
    udivN w { s with dmem := d } = udivN w s := by
  cases w <;> rfl

private theorem sdivN_dmem (w : Width) (s : MachineData) (d : DataMem) :
    sdivN w { s with dmem := d } = sdivN w s := by
  cases w <;> rfl

private theorem udivSet_dmem (w : Width) (b : w.type) (n : Nat) (s : MachineData) (d : DataMem) :
    udivSet w b n { s with dmem := d } = { udivSet w b n s with dmem := d } := by
  cases w <;> rfl

private theorem sdivSet_dmem (w : Width) (b : w.type) (n : Int) (s : MachineData) (d : DataMem) :
    sdivSet w b n { s with dmem := d } = { sdivSet w b n s with dmem := d } := by
  cases w <;> rfl

private theorem udivSet_dmem_eq (w : Width) (b : w.type) (n : Nat) (s : MachineData) :
    (udivSet w b n s).dmem = s.dmem := by
  cases w <;> rfl

private theorem sdivSet_dmem_eq (w : Width) (b : w.type) (n : Int) (s : MachineData) :
    (sdivSet w b n s).dmem = s.dmem := by
  cases w <;> rfl

private theorem udivSet_zmms_df (w : Width) (b : w.type) (n : Nat) (s : MachineData) :
    (udivSet w b n s).zmms = s.zmms ∧ (udivSet w b n s).df = s.df := by
  cases w <;> exact ⟨rfl, rfl⟩

private theorem sdivSet_zmms_df (w : Width) (b : w.type) (n : Int) (s : MachineData) :
    (sdivSet w b n s).zmms = s.zmms ∧ (sdivSet w b n s).df = s.df := by
  cases w <;> exact ⟨rfl, rfl⟩

/-- A division's tail frames when its states differ only in their data memory, which frames. -/
private theorem divTail_frame {d₀ d₂₀ : DataMem} {fault : Bool} {s : MachineData} {d₂ : DataMem}
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hf : MemFrame d₀ d₂₀ s.dmem d₂)
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (h : (divTail fault s next₁).All P) : (divTail fault { s with dmem := d₂ } next₂).All Q := by
  unfold divTail at h ⊢
  cases fault
  · intro st
    exact hnext { s with status := st } d₂ hf (h st)
  · exact h

/-- A division's tail keeps `zmms` and `df` when its state does. -/
private theorem divTail_preserves {m s : MachineData} {fault : Bool}
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hs : s.zmms = m.zmms ∧ s.df = m.df)
    (hnext : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (next₁ m₁).All P → (next₂ m₁).All Q)
    (h : (divTail fault s next₁).All P) : (divTail fault s next₂).All Q := by
  unfold divTail at h ⊢
  cases fault
  · intro st
    exact hnext _ hs.1 hs.2 (h st)
  · exact h

private theorem require_read_frame (addr : BitVec 64) (bytes : UInt64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).All P → (ok₂ ()).All Q)
    (h : (Kraken.require_access require_read_access addr bytes ok₁).All P) :
    (Kraken.require_access require_read_access addr bytes ok₂).All Q := by
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + bytes.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Kraken.Effects.All] at h ⊢
    exact hok h
  · simp only [hle, ↓reduceDIte, Kraken.Effects.All] at h ⊢
    exact hok h

private theorem require_write_frame (addr : BitVec 64) (bytes : UInt64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).All P → (ok₂ ()).All Q)
    (h : (Kraken.require_access require_write_access addr bytes ok₁).All P) :
    (Kraken.require_access require_write_access addr bytes ok₂).All Q := by
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + bytes.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Kraken.Effects.All] at h ⊢
    exact hok h
  · simp only [hle, ↓reduceDIte, Kraken.Effects.All] at h ⊢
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
  · simp only [ha, ↓reduceIte, Kraken.Effects.All] at h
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
  · simp only [ha, ↓reduceIte, Kraken.Effects.All] at h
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

private theorem regOrMem_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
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

private theorem avxRegOrMem_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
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

private theorem operand_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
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

private theorem avxShiftCount_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem}
    (c : AvxShiftCount) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : Nat → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (c.interp m p ret₁ checkAlign).All P) :
    (c.interp { m with dmem := d₂ } p ret₂ checkAlign).All Q := by
  cases c with
  | regOrMem rm =>
    exact avxRegOrMem_frame rm p checkAlign hf
      (fun v m₁ d₂' hf1 h1 => hret (v.take 64).toNat m₁ d₂' hf1 h1) h
  | imm8 _ => exact hret _ m d₂ hf h

private theorem relRegOrMem_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem}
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

private theorem rmw_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (w : Width) (op : w.type → Option w.type)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (m.rmw addr w op ret₁).All P) :
    (({ m with dmem := d₂ }).rmw addr w op ret₂).All Q := by
  unfold MachineData.rmw Kraken.Effects.rmw at h ⊢
  refine require_read_frame addr _ (fun h1 => ?_) h
  refine require_write_frame addr _ (fun h2 => ?_) h1
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h2
    exact False.elim h2
  | some i =>
    rw [hl] at h2
    rw [loadInt_mono hf.sub hl]
    dsimp only at h2 ⊢
    cases hop : op (BitVec.ofInt w.bits i) with
    | none =>
      rw [hop] at h2
      exact hret _ m d₂ hf h2
    | some v =>
      rw [hop] at h2
      exact hret _ { m with dmem := Mem.storeInt m.dmem addr w.bytes v.toInt }
        (Mem.storeInt d₂ addr w.bytes v.toInt) (storeInt_frame hf hl v.toInt) h2

private theorem set_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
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

private theorem set_status_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
    (d : Dst w) (v : w.type) (st : StatusFlags) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : ({ m with status := st }.set d v p ret₁).All P) :
    (({ { m with dmem := d₂ } with status := st }).set d v p ret₂).All Q :=
  set_frame (m := { m with status := st }) d v p hf hret h

private theorem setAvx_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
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

private theorem setAvxLegacy_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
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
  · simp only [hc, ↓reduceIte, Kraken.Effects.All] at h ⊢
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

private theorem bitTest_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
    (dst : RegOrMem w) (src : Operand w) (p : Std.Rco Int64)
    (update : Option (w.type → w.type → w.type)) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (h : (m.bitTest dst src p update next₁).All P) :
    (({ m with dmem := d₂ }).bitTest dst src p update next₂).All Q := by
  unfold MachineData.bitTest at h ⊢
  refine operand_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
  dsimp only at h1 ⊢
  cases dst with
  | reg r =>
    cases update with
    | none =>
      dsimp only [Kraken.Effects.All] at h1 ⊢
      intro st
      refine hnext _ d₂' ?_ (h1 st); exact hf1
    | some f =>
      dsimp only [Kraken.Effects.All, MachineData.setReg] at h1 ⊢
      intro st
      refine hnext _ d₂' ?_ (h1 st); exact hf1
  | mem a =>
    refine load_frame hf1 _ w (fun v m₂ d₂'' hf2 h2 => ?_) h1
    cases update with
    | none =>
      dsimp only [Kraken.Effects.All] at h2 ⊢
      intro st
      refine hnext _ d₂'' ?_ (h2 st); exact hf2
    | some f =>
      refine store_frame hf2 _ _ (fun m₃ d₃ hf3 h3 => ?_) h2
      dsimp only [Kraken.Effects.All] at h3 ⊢
      intro st
      refine hnext _ d₃ ?_ (h3 st); exact hf3

private theorem shiftCount_dmem [Kraken.Labels] (c : ShiftCountExpr) (m : MachineData) (d₂ : DataMem)
    (p : Std.Rco Int64) (w : Width) :
    c.interpMasked { m with dmem := d₂ } p w = c.interpMasked m p w := by
  unfold ShiftCountExpr.interpMasked ShiftCountExpr.interp
  cases c <;> rfl

private theorem choice_frame {c : Prop} [Decidable c] {α : Type} [Kraken.NondetSupportingType α]
    {v : α} {k₁ k₂ : α → Effects} {P Q : MachineState → Prop}
    (hk : ∀ x, (k₁ x).All P → (k₂ x).All Q)
    (h : (if c then k₁ v else undefined k₁).All P) :
    (if c then k₂ v else undefined k₂).All Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact hk v h
  · simp only [hc, ↓reduceIte, Kraken.Effects.All] at h ⊢
    intro x
    exact hk x (h x)

private theorem operation_interp_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : Width}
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
      · simp only [hgt, ↓reduceIte, Kraken.Effects.All] at h1 ⊢
        intro st v
        exact set_status_frame dst v st p hf1 hnext (h1 st v)
      · simp only [hgt, ↓reduceIte, Kraken.Effects.All] at h1 ⊢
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
      · simp only [hgt, ↓reduceIte, Kraken.Effects.All] at h1 ⊢
        intro st v
        exact set_status_frame dst v st p hf1 hnext (h1 st v)
      · simp only [hgt, ↓reduceIte, Kraken.Effects.All] at h1 ⊢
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
      dsimp only [Operation.interp, Kraken.Effects.All, MachineData.setReg] at h ⊢
      intro v
      refine hnext _ d₂ ?_ (h v)
      exact hf
    | W16 =>
      dsimp only [Operation.interp, Kraken.Effects.All, MachineData.setReg] at h ⊢
      intro v
      refine hnext _ d₂ ?_ (h v)
      exact hf
  | bt a b =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_frame a b p _ hf hnext h
  | bts dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_frame dst src p _ hf hnext h
  | btr dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_frame dst src p _ hf hnext h
  | btc dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_frame dst src p _ hf hnext h
  | div src =>
    rw [interp_div] at h ⊢
    refine regOrMem_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    rw [udivN_dmem, udivSet_dmem]
    exact divTail_frame (by rw [udivSet_dmem_eq]; exact hf1) hnext h1
  | idiv src =>
    rw [interp_idiv] at h ⊢
    refine regOrMem_frame src p hf (fun b m₁ d₂' hf1 h1 => ?_) h
    rw [sdivN_dmem, sdivSet_dmem]
    exact divTail_frame (by rw [sdivSet_dmem_eq]; exact hf1) hnext h1
  | tzcnt dst src | lzcnt dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | bsf dst src | bsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    have h2 := h1 st
    dsimp only at h2 ⊢
    cases hz : (a == 0) <;>
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, MachineData.setReg] at h2 ⊢
      refine hnext _ d₂' ?_ h2
      exact hf1
  | popcnt dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1
  | xchg dst src =>
    cases dst with
    | reg r =>
      dsimp only [Operation.interp, MachineData.setReg] at h ⊢
      refine hnext _ d₂ ?_ h; exact hf
    | mem a =>
      dsimp only [Operation.interp] at h ⊢
      refine rmw_frame hf _ w _ (fun old m₁ d₂' hf1 h1 => ?_) h
      dsimp only [MachineData.setReg] at h1 ⊢
      refine hnext _ d₂' ?_ h1; exact hf1
  | xadd dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    refine set_status_frame dst _ _ p hf1 (fun m₂ d₂'' hf2 h2 => ?_) h1
    by_cases hc : (dst == .reg src) = true
    · simp only [hc, ↓reduceIte] at h2 ⊢
      exact hnext _ d₂'' hf2 h2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, MachineData.setReg] at h2 ⊢
      refine hnext _ d₂'' ?_ h2; exact hf2
  | cmpxchg dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame dst p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    by_cases hc : (a == m.regs.get (.low .rax w)) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_status_frame dst _ _ p hf1 hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases dst with
      | reg r =>
        dsimp only [MachineData.setReg] at h1 ⊢
        refine hnext _ d₂' ?_ h1; exact hf1
      | mem _ =>
        refine set_status_frame _ _ _ p hf1 (fun m₂ d₂'' hf2 h2 => ?_) h1
        dsimp only [MachineData.setReg] at h2 ⊢
        refine hnext _ d₂'' ?_ h2; exact hf2
  | rorx dst src imm | shlx dst src imm | shrx dst src imm | sarx dst src imm =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1
  | jcc cc l =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cc.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ _ hf h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ _ hf h
  | jrcxz l =>
    dsimp only [Operation.interp] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact hjmp _ _ _ hf h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hnext _ _ hf h
  | loop cond l =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    rcases cond with _ | (_ | _) <;> dsimp only at h ⊢ <;>
    · refine ite_All (fun h' => ?_) (fun h' => ?_) h
      · refine hjmp _ _ d₂ ?_ h'; exact hf
      · refine hnext _ d₂ ?_ h'; exact hf
  | prefetch _ _ => exact hnext _ _ hf h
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
  | nop => exact hnext _ _ hf h
  | pause | fence _ => exact hnext _ _ hf h
  | ud2 => simp only [Operation.interp, Kraken.Effects.All] at h
  | cbw =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    refine hnext _ d₂ ?_ h; exact hf
  | lock op a =>
    cases op <;> dsimp only [Operation.interp] at h ⊢ <;>
    refine rmw_frame hf _ w _ (fun old m₁ d₂' hf1 h1 => ?_) h <;>
    dsimp only [MachineData.setReg] at h1 ⊢
    all_goals first
      | (refine hnext _ d₂' ?_ h1; exact hf1)
      | (by_cases hc : (old == m.regs.get (.low .rax w)) = true
         · simp only [hc, ↓reduceIte] at h1 ⊢
           refine hnext _ d₂' ?_ h1; exact hf1
         · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           refine hnext _ d₂' ?_ h1; exact hf1)
  | bzhi dst src _ | blsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | andn dst _ src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame src2 p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    intro st
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ (h1 st); exact hf1
  | pdep dst _ mask | pext dst _ mask =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_frame mask p hf (fun a m₁ d₂' hf1 h1 => ?_) h
    dsimp only [MachineData.setReg] at h1 ⊢
    refine hnext _ d₂' ?_ h1; exact hf1

/-- Reading the low `n` bits of an AVX operand (`AvxRegOrMem.interpLow`) frames. -/
private theorem interpLow_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (n : Width) (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : n.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (o.interpLow n m p ret₁).All P) :
    (o.interpLow n { m with dmem := d₂ } p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact load_frame hf _ n hret h

/-- Reading the low 64 bits of an AVX operand (`AvxRegOrMem.interp64`) frames. -/
private theorem interp64_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (o.interp64 m p ret₁).All P) :
    (o.interp64 { m with dmem := d₂ } p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a => exact load_frame hf _ .W64 hret h

/-- Reading the low `bytes` bytes of an AVX operand (`AvxRegOrMem.interpLowBytes`) frames. -/
private theorem interpLowBytes_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem}
    {w : AvxWidth} (o : AvxRegOrMem w) (bytes : Nat) (p : Std.Rco Int64) {m : MachineData}
    {d₂ : DataMem} (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {ret₁ ret₂ : BitVec (8 * bytes) → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (o.interpLowBytes bytes m p ret₁).All P) :
    (o.interpLowBytes bytes { m with dmem := d₂ } p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m d₂ hf h
  | mem a =>
    unfold AvxRegOrMem.interpLowBytes at h ⊢
    refine require_read_frame _ _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem ((a.interp m.regs p).zeroExtend 64) bytes with
    | none =>
      rw [hl] at h1
      exact False.elim h1
    | some v =>
      rw [hl] at h1
      rw [loadInt_mono hf.sub hl]
      exact hret _ m d₂ hf h1

/-- A right fold of framed steps over a list frames (`MachineData.loadMasked`). -/
private theorem foldr_frame {d₀ d₂₀ : DataMem} {α β : Type} (l : List α)
    {f₁ f₂ : α → (β → MachineData → Effects) → β → MachineData → Effects}
    {k₁ k₂ : β → MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (k₁ v m₁).All P → (k₂ v { m₁ with dmem := d₂' }).All Q)
    (hf : ∀ i {g₁ g₂ : β → MachineData → Effects},
      (∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
        (g₁ v m₁).All P → (g₂ v { m₁ with dmem := d₂' }).All Q) →
      ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
        (f₁ i g₁ v m₁).All P → (f₂ i g₂ v { m₁ with dmem := d₂' }).All Q) :
    ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (l.foldr f₁ k₁ v m₁).All P → (l.foldr f₂ k₂ v { m₁ with dmem := d₂' }).All Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

/-- A right fold of framed steps over a list frames (`MachineData.storeMasked`). -/
private theorem foldr_frame' {d₀ d₂₀ : DataMem} {α : Type} (l : List α)
    {f₁ f₂ : α → (MachineData → Effects) → MachineData → Effects}
    {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (k₁ m₁).All P → (k₂ { m₁ with dmem := d₂' }).All Q)
    (hf : ∀ i {g₁ g₂ : MachineData → Effects},
      (∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
        (g₁ m₁).All P → (g₂ { m₁ with dmem := d₂' }).All Q) →
      ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
        (f₁ i g₁ m₁).All P → (f₂ i g₂ { m₁ with dmem := d₂' }).All Q) :
    ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (l.foldr f₁ k₁ m₁).All P → (l.foldr f₂ k₂ { m₁ with dmem := d₂' }).All Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

private theorem loadMasked_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (n : Width) {w : AvxWidth}
    (mask : BitVec w.bits)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ v m₁).All P → (ret₂ v { m₁ with dmem := d₂' }).All Q)
    (h : (m.loadMasked addr n mask ret₁).All P) :
    (({ m with dmem := d₂ }).loadMasked addr n mask ret₂).All Q := by
  unfold MachineData.loadMasked at h ⊢
  exact foldr_frame _ hret (fun _ _ _ hg _ _ _ hf1 h1 =>
    ite_All (fun h2 => load_frame hf1 _ n (fun _ _ _ hf2 h3 => hg _ _ _ hf2 h3) h2)
      (fun h2 => hg _ _ _ hf1 h2) h1) _ _ _ hf h

private theorem storeMasked_frame {d₀ d₂₀ : DataMem} {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂) (addr : BitVec 64) (n : Width) {w : AvxWidth}
    (mask v : BitVec w.bits)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (ret₁ m₁).All P → (ret₂ { m₁ with dmem := d₂' }).All Q)
    (h : (m.storeMasked addr n mask v ret₁).All P) :
    (({ m with dmem := d₂ }).storeMasked addr n mask v ret₂).All Q := by
  unfold MachineData.storeMasked at h ⊢
  exact foldr_frame' _ hret (fun _ _ _ hg _ _ hf1 h1 =>
    ite_All (fun h2 => store_frame hf1 _ _ (fun _ _ hf2 h3 => hg _ _ hf2 h3) h2)
      (fun h2 => hg _ _ hf1 h2) h1) _ _ hf h

-- A failed alternative of the step tactic below, tried on a 512-bit operation, evaluates `2 ^ 512`
-- while it unifies.
set_option exponentiation.threshold 600 in
set_option maxRecDepth 4000 in
private theorem avxOperation_interp_frame [Kraken.Labels] [AddressSize] {d₀ d₂₀ : DataMem} {w : AvxWidth}
    (op : AvxOperation w) (p : Std.Rco Int64) {m : MachineData} {d₂ : DataMem}
    (hf : MemFrame d₀ d₂₀ m.dmem d₂)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁ d₂', MemFrame d₀ d₂₀ m₁.dmem d₂' →
      (next₁ m₁).All P → (next₂ { m₁ with dmem := d₂' }).All Q)
    (h : (op.interp p m next₁).All P) :
    (op.interp p { m with dmem := d₂ } next₂).All Q := by
  cases op
  all_goals
    dsimp only [AvxOperation.interp, MachineData.setAvxReg, MachineData.setAvxLegacyReg,
      MachineData.setReg] at h ⊢
    repeat
      first
      | with_reducible exact setAvx_frame _ _ p _ hf hnext h
      | with_reducible exact setAvxLegacy_frame _ _ p _ hf hnext h
      | with_reducible exact set_frame _ _ p hf hnext h
      | with_reducible exact store_frame hf _ _ hnext h
      | with_reducible exact storeMasked_frame hf _ _ _ _ hnext h
      | (with_reducible refine avxRegOrMem_frame _ p _ hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine avxShiftCount_frame _ p _ hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine regOrMem_frame _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interpLow_frame _ _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interp64_frame _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine interpLowBytes_frame _ _ p hf ?_ h; intro _ _ _ hf h)
      | (with_reducible refine load_frame hf _ _ ?_ h; intro _ _ _ hf h)
      | (with_reducible refine loadMasked_frame hf _ _ _ ?_ h; intro _ _ _ hf h)
    first
    | done
    | (refine hnext _ _ ?_ h; exact hf)

private theorem directive_interp_frame [Kraken.Labels] {d₀ d₂₀ : DataMem}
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
    simp only [Kraken.Effects.All] at h ⊢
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
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at h
  | word n _ =>
    cases n with
    | zero => exact hnext _ _ hf h
    | succ _ => exact False.elim h
  | align a pad =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i ha
      simp only [ha, ↓reduceIte]
      exact hnext _ _ hf h
    · rename_i ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hp
        simp only [hp, ↓reduceIte]
        exact hnext _ _ hf h
      · rename_i hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        cases pad with
        | none => exact False.elim h
        | some b =>
          dsimp only at h ⊢
          split at h
          · rename_i hb
            simp only [hb, ↓reduceIte, Kraken.Effects.All] at h ⊢
            exact hnext _ _ hf h
          · exact False.elim h
  | nop _ =>
    dsimp only [Directive.interp, Kraken.Effects.All] at h ⊢
    exact hnext _ _ hf h
  | nops n =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i hn
      simp only [hn, ↓reduceIte]
      exact hnext _ _ hf h
    · rename_i hn
      simp only [hn, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at h ⊢
      exact hnext _ _ hf h

private theorem directives_interp_frame [Kraken.Labels] {d₀ d₂₀ : DataMem}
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
instructions, labels, and data and padding directives). -/
@[expose] def noZmmsDf : Directive → Bool
  | .instr (.regular _ _ .cld) => false
  | .instr (.regular _ _ .std) => false
  | .instr (.avx _ _ _) => false
  | _ => true

/-- Only instructions are replaced. -/
theorem instr_of_not_noZmmsDf {d : Directive} (h : noZmmsDf d = false) :
    ∃ i, d = .instr i := by
  cases d with
  | instr i => exact ⟨i, rfl⟩
  | _ => simp [noZmmsDf] at h

/-- The directives a strip keeps (`ok`); the others are instructions, which it replaces by data
words of their size. -/
structure Keep where
  ok : Directive → Bool
  instr : ∀ {d : Directive}, ok d = false → ∃ i, d = .instr i

/-- The strip of the AVX, `cld` and `std` instructions (`noZmmsDf`). -/
@[expose] def zmmsDfKeep : Keep := ⟨noZmmsDf, instr_of_not_noZmmsDf⟩

/-- Replace an instruction `K` does not keep, of size `size`, with a data word of that size, leaving
every other directive unchanged. Kraken does not run a data word of positive size
(`.unimplemented`), so a run never steps the replaced instruction, and every byte offset, address
and label stays. -/
@[expose] def stripWith (K : Keep) (size : Nat) (d : Directive) : Directive :=
  if K.ok d then d else .word size (.int64 0)

/-- A sized directive stripped (`stripWith`). -/
@[expose] def stripSized (K : Keep) (sd : Kraken.Sized Directive) : Kraken.Sized Directive :=
  { directive := stripWith K sd.size sd.directive, size := sd.size }

variable (K : Keep)

private theorem size_stripSized (sd : Kraken.Sized Directive) : (stripSized K sd).size = sd.size := rfl

private theorem stripWith_of_ok {K : Keep} {size : Nat} {d : Directive} (h : K.ok d = true) :
    stripWith K size d = d := by
  simp [stripWith, h]

/-- The layout of a stripped host: `h`'s sizes, on the stripped program. -/
@[expose, instance_reducible]
def stripLayout (h : Host) (p : Program) : Kraken.Layout p where
  start := h.layout.start
  instrSize := h.layout.instrSize
  instrSize_pos := h.layout.instrSize_pos
  alignSize := h.layout.alignSize

/-- `h`'s program with every instruction `K` does not keep replaced by a data word of its size. -/
@[expose] def stripProg (h : Host) : Program :=
  (@Host.exe h).program.map fun sd => stripWith K sd.size sd.directive

private theorem stripProg_getElem? (h : Host) (i : Nat) :
    (stripProg K h)[i]? =
      h.prog[i]?.map fun d => stripWith K (@Kraken.Layout.size _ _ h.prog h.layout i) d := by
  simp only [stripProg, List.getElem?_map, Host.exe, Kraken.Layout.apply_getElem?, Option.map_map]
  rfl

private theorem stripLayout_size (h : Host) (i : Nat) :
    (stripLayout h (stripProg K h)).size i = @Kraken.Layout.size _ _ h.prog h.layout i := by
  unfold Kraken.Layout.size
  rw [stripProg_getElem?]
  cases hd : h.prog[i]? with
  | none => rfl
  | some d =>
    dsimp only [Option.map_some]
    cases hno : K.ok d with
    | true =>
      rw [stripWith_of_ok hno]
      cases d <;> rfl
    | false =>
      obtain ⟨ins, rfl⟩ := K.instr hno
      simp only [stripWith, hno, Bool.false_eq_true, ↓reduceIte, Kraken.Layout.size, hd]

/-- The stripped program laid out: `h`'s laid out program, each directive stripped. -/
private theorem apply_strip (h : Host) :
    (stripLayout h (stripProg K h)).apply (stripProg K h) =
      { startAddr := (@Host.exe h).startAddr
        program := (@Host.exe h).program.map (stripSized K) } := by
  simp only [Kraken.Layout.apply]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_mapIdx, List.getElem?_map, stripProg_getElem?, Host.exe,
    Kraken.Layout.apply_getElem?, stripLayout_size]
  cases h.prog[i]? <;> rfl

private theorem sizeBefore_map_stripSized (e : Executable) (k : Nat) :
    ({ startAddr := e.startAddr, program := e.program.map (stripSized K) } : Executable).sizeBefore k =
      e.sizeBefore k := by
  simp only [Kraken.Executable.sizeBefore, ← List.map_take, List.map_map]
  rfl

private theorem addrOf_map_stripSized (e : Executable) (k : Nat) :
    ({ startAddr := e.startAddr, program := e.program.map (stripSized K) } : Executable).addrOf k =
      e.addrOf k := by
  simp only [Kraken.Executable.addrOf, sizeBefore_map_stripSized]

/-- Strip every instruction `K` does not keep from a Kraken `Host`, preserving all addresses,
sizes, and labels. -/
@[expose, instance_reducible] def stripHost (h : Host) : Host where
  prog := stripProg K h
  layout := stripLayout h (stripProg K h)
  addr_determines_offset := by
    intro j k haddr
    rw [apply_strip] at haddr ⊢
    rw [addrOf_map_stripSized, addrOf_map_stripSized] at haddr
    rw [sizeBefore_map_stripSized, sizeBefore_map_stripSized]
    exact h.addr_determines_offset j k haddr

/-- Strip every AVX/`cld`/`std` instruction from a Kraken `Host` (`stripHost zmmsDfKeep`). -/
@[expose, reducible] def stripZmmsDfHost (h : Host) : Host := stripHost zmmsDfKeep h

private theorem exe_strip (h : Host) :
    @Host.exe (stripHost K h) =
      { startAddr := (@Host.exe h).startAddr
        program := (@Host.exe h).program.map (stripSized K) } :=
  apply_strip K h

/-- **Addresses are kept**: directive `k` of the stripped host is at its address in `h`. -/
theorem addrOf_stripHost (h : Host) (k : Nat) :
    @Host.addrOf (stripHost K h) k = @Host.addrOf h k := by
  show (@Host.exe (stripHost K h)).addrOf k = (@Host.exe h).addrOf k
  rw [exe_strip, addrOf_map_stripSized]

theorem addrOf_stripZmmsDfHost (h : Host) (k : Nat) :
    @Host.addrOf (stripZmmsDfHost h) k = @Host.addrOf h k :=
  addrOf_stripHost zmmsDfKeep h k

/-- A block of directives `K` keeps sits in the stripped program where it sits in `h`'s. -/
theorem isInfixAt_stripHost (h : Host) {b : List Directive} {k : Nat}
    (hb : b.IsInfixAt h.prog k) (hno : b.all K.ok = true) : b.IsInfixAt (stripHost K h).prog k := by
  rw [List.all_eq_true] at hno
  change b.IsInfixAt (stripProg K h) k
  have h1 := List.isInfixAt_iff_getElem?.mp hb
  refine List.isInfixAt_iff_getElem?.mpr fun i hi => ?_
  rw [stripProg_getElem?, h1 i hi, Option.map_some, stripWith_of_ok (hno _ (List.getElem_mem hi))]

/-- A block without AVX, `cld` or `std` instructions sits in the stripped program where it sits in
`h`'s. -/
theorem isInfixAt_stripZmmsDfHost (h : Host) {b : List Directive} {k : Nat}
    (hb : b.IsInfixAt h.prog k) (hno : b.all noZmmsDf = true) :
    b.IsInfixAt (stripZmmsDfHost h).prog k :=
  isInfixAt_stripHost zmmsDfKeep h hb hno

/-- An addressed directive stripped (`stripWith`). -/
private def stripAddr (a : Kraken.Addressable Directive) : Kraken.Addressable Directive :=
  { a with directive := stripWith K a.size a.directive }

private theorem withAddresses_strip (h : Host) :
    (@Host.exe (stripHost K h)).withAddresses =
      (@Host.exe h).withAddresses.map fun a => stripAddr K a := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq]
  rw [exe_strip, addrOf_map_stripSized]
  simp only [List.getElem?_map, Option.map_map]
  cases (@Host.exe h).program[i]? <;> rfl

private theorem stripWith_isLabel (size : Nat) (d : Directive) (lb : Label) :
    (stripWith K size d).isLabel lb = d.isLabel lb := by
  cases hno : K.ok d with
  | true => rw [stripWith_of_ok hno]
  | false =>
    obtain ⟨ins, rfl⟩ := K.instr hno
    simp [stripWith, hno, Kraken.Directive.isLabel]

private theorem stripWith_eq_label_iff (size : Nat) (d : Directive) (lb : Label) :
    (stripWith K size d = .label lb) ↔ (d = .label lb) := by
  rw [← Kraken.Directive.isLabel_iff, ← Kraken.Directive.isLabel_iff, stripWith_isLabel]

/-- Label and GOT-slot resolution of a stripped host is identical to `h`. -/
theorem stripHost_labels (h : Host) :
    @instLabelsOfHost (stripHost K h) = @instLabelsOfHost h := by
  simp only [instLabelsOfHost, Kraken.Executable.labels]
  congr 1
  funext lb
  rw [withAddresses_strip]
  induction (@Host.exe h).withAddresses with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, ih]
    simp only [stripAddr, stripWith_isLabel]

/-- Label and GOT-slot resolution of `stripZmmsDfHost h` is identical to `h`. -/
theorem stripZmmsDfHost_labels (h : Host) :
    @instLabelsOfHost (stripZmmsDfHost h) = @instLabelsOfHost h :=
  stripHost_labels zmmsDfKeep h

private theorem findIdx?_label_strip (h : Host) (lb : Label) :
    (stripProg K h).findIdx? (· = .label lb) = h.prog.findIdx? (· = .label lb) := by
  have hp : h.prog = (@Host.exe h).program.map (·.directive) :=
    (Kraken.Layout.map_directive_apply h.prog).symm
  rw [stripProg, hp, List.findIdx?_map, List.findIdx?_map]
  congr 1
  funext sd
  simp only [Function.comp_apply, stripWith_eq_label_iff]

/-- Any `Placed` function whose directives `K` all keeps transfers directly to `stripHost K h`. -/
theorem Placed.toStrip [h : Host] {F : List Directive} {k : Nat}
    (hp : Placed F k) (hno : F.all K.ok = true) :
    @Placed (stripHost K h) F k := by
  rw [List.all_eq_true] at hno
  refine ⟨?_, ?_⟩
  · change F.IsInfixAt (stripProg K h) k
    have h1 := List.isInfixAt_iff_getElem?.mp hp.1
    refine List.isInfixAt_iff_getElem?.mpr fun i hi => ?_
    rw [stripProg_getElem?, h1 i hi, Option.map_some,
      stripWith_of_ok (hno _ (List.getElem_mem hi))]
  · intro j hj
    cases hdj : F[j] with
    | label l =>
      have h1 := hp.2 j hj
      rw [hdj] at h1
      change (stripProg K h).findIdx? (· = .label l) = some (k + j)
      rw [findIdx?_label_strip]
      exact h1
    | _ => trivial

/-- Any `Placed` function whose directives all satisfy `noZmmsDf` transfers directly to
`stripZmmsDfHost h`. -/
theorem Placed.toStripZmmsDf [h : Host] {F : List Directive} {k : Nat}
    (hp : Placed F k) (hno : F.all noZmmsDf = true) :
    @Placed (stripZmmsDfHost h) F k :=
  hp.toStrip zmmsDfKeep hno

private theorem directivesAtAddress_strip (h : Host) (pc : Int64) :
    (@Host.exe (stripHost K h)).directivesAtAddress pc =
      ((@Host.exe h).directivesAtAddress pc).map (stripSized K) := by
  simp only [Kraken.Executable.directivesAtAddress]
  rw [withAddresses_strip]
  generalize (@Host.exe h).withAddresses = xs
  have hdw : ∀ (ys : List (Kraken.Addressable Directive)),
      (ys.map fun a => stripAddr K a).dropWhile (·.addr ≠ pc) =
      (ys.dropWhile (·.addr ≠ pc)).map fun a =>
        stripAddr K a := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have ha : (stripAddr K y).addr = y.addr := rfl
      simp only [List.map_cons, List.dropWhile_cons, ha]
      by_cases hy : y.addr = pc
      · rw [ite_eq_right (by simpa using hy), ite_eq_right (by simpa using hy)]
        rfl
      · rw [ite_eq_left (decide_eq_true hy), ite_eq_left (decide_eq_true hy)]
        exact ih
  have htw : ∀ (ys : List (Kraken.Addressable Directive)),
      (ys.map fun a => stripAddr K a).takeWhile (·.addr = pc) =
      (ys.takeWhile (·.addr = pc)).map fun a =>
        stripAddr K a := by
    intro ys
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have ha : (stripAddr K y).addr = y.addr := rfl
      simp only [List.map_cons, List.takeWhile_cons, ha]
      by_cases hy : y.addr = pc
      · rw [ite_eq_left (decide_eq_true hy), ite_eq_left (decide_eq_true hy), List.map_cons, ih]
      · rw [ite_eq_right (by simpa using hy), ite_eq_right (by simpa using hy)]
        rfl
  rw [hdw, htw, List.map_map, List.map_map]
  rfl

/-- An instruction of `h` at an address has positive size. -/
private theorem pos_of_mem_directivesAtAddress (h : Host) {pc : Int64} {sd : Kraken.Sized Directive}
    (hsd : sd ∈ (@Host.exe h).directivesAtAddress pc) (hno : K.ok sd.directive = false) :
    0 < sd.size := by
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress (layout := h.layout) h.prog hsd
  obtain ⟨ins, hi⟩ := K.instr hno
  simp only [Fin.getElem_fin] at hi
  simp only [Kraken.Layout.size, List.getElem?_eq_getElem i.isLt]
  rw [hi]
  exact h.layout.instrSize_pos i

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

private theorem regOrMem_preserves_zmms_df [Kraken.Labels] [AddressSize] {w : Width}
    (o : RegOrMem w) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | reg _ => exact hret _ m rfl rfl h
  | mem _ => exact load_preserves_zmms_df _ w hret h

private theorem operand_preserves_zmms_df [Kraken.Labels] [AddressSize] {w : Width}
    (o : Operand w) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | regOrMem rm => exact regOrMem_preserves_zmms_df rm p hret h
  | imm _ => exact hret _ m rfl rfl h

private theorem relRegOrMem_preserves_zmms_df [Kraken.Labels] [AddressSize]
    (o : RelRegOrMem) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q := by
  cases o with
  | rel _ => exact hret _ m rfl rfl h
  | reg _ => exact hret _ m rfl rfl h
  | mem _ => exact load_preserves_zmms_df _ .W64 hret h

private theorem set_preserves_zmms_df [Kraken.Labels] [AddressSize] {w : Width}
    (d : Dst w) (v : w.type) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.set d v p ret₁).All P) : (m.set d v p ret₂).All Q := by
  cases d with
  | reg _ => exact hret _ rfl rfl h
  | mem _ => exact store_preserves_zmms_df _ v hret h

private theorem rmw_preserves_zmms_df {m : MachineData} (addr : BitVec 64) (w : Width)
    (op : w.type → Option w.type)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.zmms = m.zmms → m₁.df = m.df → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (m.rmw addr w op ret₁).All P) : (m.rmw addr w op ret₂).All Q := by
  unfold MachineData.rmw Kraken.Effects.rmw at h ⊢
  refine require_read_frame addr _ (fun h1 => ?_) h
  refine require_write_frame addr _ (fun h2 => ?_) h1
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none =>
    rw [hl] at h2
    exact False.elim h2
  | some i =>
    rw [hl] at h2
    dsimp only at h2 ⊢
    cases hop : op (BitVec.ofInt w.bits i) with
    | none =>
      rw [hop] at h2
      exact hret _ _ rfl rfl h2
    | some v =>
      rw [hop] at h2
      exact hret _ _ rfl rfl h2

private theorem bitTest_preserves_zmms_df [Kraken.Labels] [AddressSize] {w : Width}
    (dst : RegOrMem w) (src : Operand w) (p : Std.Rco Int64)
    (update : Option (w.type → w.type → w.type)) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, m₁.zmms = m.zmms → m₁.df = m.df → (next₁ m₁).All P → (next₂ m₁).All Q)
    (h : (m.bitTest dst src p update next₁).All P) : (m.bitTest dst src p update next₂).All Q := by
  unfold MachineData.bitTest at h ⊢
  refine operand_preserves_zmms_df src p (fun b m₁ hz hd h1 => ?_) h
  dsimp only at h1 ⊢
  cases dst with
  | reg r =>
    cases update with
    | none =>
      dsimp only [Kraken.Effects.All] at h1 ⊢
      intro st
      refine hnext _ ?_ ?_ (h1 st); exact hz; exact hd
    | some f =>
      dsimp only [Kraken.Effects.All, MachineData.setReg] at h1 ⊢
      intro st
      refine hnext _ ?_ ?_ (h1 st); exact hz; exact hd
  | mem a =>
    refine load_preserves_zmms_df _ w (fun v m₂ hz2 hd2 h2 => ?_) h1
    cases update with
    | none =>
      dsimp only [Kraken.Effects.All] at h2 ⊢
      intro st
      refine hnext _ ?_ ?_ (h2 st); exact hz2.trans hz; exact hd2.trans hd
    | some f =>
      refine store_preserves_zmms_df _ _ (fun m₃ hz3 hd3 h3 => ?_) h2
      dsimp only [Kraken.Effects.All] at h3 ⊢
      intro st
      refine hnext _ ?_ ?_ (h3 st); exact hz3.trans (hz2.trans hz); exact hd3.trans (hd2.trans hd)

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
  · simp only [hc, ↓reduceIte, Kraken.Effects.All] at h ⊢
    intro clear
    cases clear with
    | false => exact hnext m rfl rfl (h false)
    | true =>
      obtain ⟨hz, hd⟩ := hfold (Reg64.rcx :: rs) m
      exact hnext _ hz hd (h true)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact repeatString_preserves_zmms_df step hstep _ hnext h

private theorem operation_preserves_zmms_df [Kraken.Labels] [AddressSize] {w : Width}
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
      · simp only [hgt, ↓reduceIte, Kraken.Effects.All] at h1 ⊢
        intro st v
        exact set_preserves_zmms_df dst v p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) (h1 st v)
      · simp only [hgt, ↓reduceIte, Kraken.Effects.All] at h1 ⊢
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
      dsimp only [Operation.interp, Kraken.Effects.All] at h ⊢
      intro v
      exact hnext _ rfl rfl (h v)
  | bt a b | bts a b | btr a b | btc a b =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_preserves_zmms_df a b p _ hnext h
  | div src =>
    rw [interp_div] at h ⊢
    refine regOrMem_preserves_zmms_df src p (fun b m₁ hz hd h1 => ?_) h
    have ⟨hz', hd'⟩ := udivSet_zmms_df w b (udivN w m₁) m₁
    exact divTail_preserves ⟨hz'.trans hz, hd'.trans hd⟩ hnext h1
  | idiv src =>
    rw [interp_idiv] at h ⊢
    refine regOrMem_preserves_zmms_df src p (fun b m₁ hz hd h1 => ?_) h
    have ⟨hz', hd'⟩ := sdivSet_zmms_df w b (sdivN w m₁) m₁
    exact divTail_preserves ⟨hz'.trans hz, hd'.trans hd⟩ hnext h1
  | tzcnt dst src | lzcnt dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df src p (fun _ _ hz hd h1 => ?_) h
    intro st
    refine hnext _ ?_ ?_ (h1 st); exact hz; exact hd
  | bsf dst src | bsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df src p (fun a _ hz hd h1 => ?_) h
    intro st
    have h2 := h1 st
    dsimp only at h2 ⊢
    cases ha : (a == 0) <;>
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      refine hnext _ ?_ ?_ h2
      · exact hz
      · exact hd
  | popcnt dst src | rorx dst src _ | shlx dst src _ | shrx dst src _ | sarx dst src _ =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_preserves_zmms_df src p (fun _ _ hz hd h1 => hnext _ hz hd h1) h
  | xchg dst src =>
    cases dst with
    | reg r =>
      dsimp only [Operation.interp] at h ⊢
      exact hnext _ rfl rfl h
    | mem a =>
      dsimp only [Operation.interp] at h ⊢
      exact rmw_preserves_zmms_df _ w _ (fun _ _ hz hd h1 => hnext _ hz hd h1) h
  | xadd dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df dst p (fun _ _ hz hd h1 => ?_) h
    refine set_preserves_zmms_df dst _ p (fun _ hz2 hd2 h2 => ?_) h1
    by_cases hc : (dst == .reg src) = true
    · simp only [hc, ↓reduceIte] at h2 ⊢
      exact hnext _ (hz2.trans hz) (hd2.trans hd) h2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact hnext _ (hz2.trans hz) (hd2.trans hd) h2
  | cmpxchg dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df dst p (fun a _ hz hd h1 => ?_) h
    by_cases hc : (a == m.regs.get (.low .rax w)) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_preserves_zmms_df dst _ p (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases dst with
      | reg r => exact hnext _ hz hd h1
      | mem _ =>
        exact set_preserves_zmms_df _ _ p
          (fun _ hz2 hd2 => hnext _ (hz2.trans hz) (hd2.trans hd)) h1
  | jrcxz l =>
    dsimp only [Operation.interp] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact hjmp _ _ rfl rfl h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hnext _ rfl rfl h
  | loop cond l =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    rcases cond with _ | (_ | _) <;> dsimp only at h ⊢ <;>
    · exact ite_All (fun h' => hjmp _ _ rfl rfl h') (fun h' => hnext _ rfl rfl h') h
  | prefetch _ _ => exact hnext _ rfl rfl h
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
  | nop =>
    exact hnext _ rfl rfl h
  | pause | fence _ => exact hnext _ rfl rfl h
  | ud2 => simp only [Operation.interp, Kraken.Effects.All] at h
  | cbw =>
    dsimp only [Operation.interp] at h ⊢
    exact hnext _ rfl rfl h
  | lock op a =>
    cases op <;> dsimp only [Operation.interp] at h ⊢ <;>
    refine rmw_preserves_zmms_df _ w _ (fun old _ hz hd h1 => ?_) h
    all_goals first
      | exact hnext _ hz hd h1
      | (by_cases hc : (old == m.regs.get (.low .rax w)) = true
         · simp only [hc, ↓reduceIte] at h1 ⊢
           exact hnext _ hz hd h1
         · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           exact hnext _ hz hd h1)
  | bzhi dst src _ | blsr dst src | andn dst _ src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_preserves_zmms_df src p (fun _ _ hz hd h1 => ?_) h
    intro st
    exact hnext _ hz hd (h1 st)
  | pdep dst _ mask | pext dst _ mask =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_preserves_zmms_df mask p (fun _ _ hz hd h1 => hnext _ hz hd h1) h

/-- A relation from a state the run reached to the one it started from (`R m₁ m`), reflexive and
transitive: what a step of a stripped host keeps. -/
structure Kept' (R : MachineData → MachineData → Prop) : Prop where
  refl : ∀ m, R m m
  trans : ∀ {m₁ m₂ m₃}, R m₃ m₂ → R m₂ m₁ → R m₃ m₁

/-- Instruction `ins`, run from `m`, reaches only states `R`-related to `m`. -/
def InstrKeeps [Kraken.Labels] (R : MachineData → MachineData → Prop) (ins : Instr) : Prop :=
  ∀ (m : MachineData) (p : Std.Rco Int64) {next₁ next₂ : MachineData → Effects}
    {jmp₁ jmp₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop},
    (∀ m₁, R m₁ m → (next₁ m₁).All P → (next₂ m₁).All Q) →
    (∀ a m₁, R m₁ m → (jmp₁ a m₁).All P → (jmp₂ a m₁).All Q) →
    (Directive.interp (.instr ins) m p next₁ jmp₁).All P →
    (Directive.interp (.instr ins) m p next₂ jmp₂).All Q

private theorem directive_strip_lift [Kraken.Labels] {R : MachineData → MachineData → Prop}
    (hR : Kept' R) (hins : ∀ ins, K.ok (.instr ins) = true → InstrKeeps R ins)
    (sd : Kraken.Sized Directive) (hpos : K.ok sd.directive = false → 0 < sd.size)
    (p : Std.Rco Int64) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁, R m₁ m → (next₁ m₁).All P → (next₂ m₁).All Q)
    (hjmp : ∀ a m₁, R m₁ m → (jmp₁ a m₁).All P → (jmp₂ a m₁).All Q)
    (h : ((stripSized K sd).directive.interp m p next₁ jmp₁).All P) :
    (sd.directive.interp m p next₂ jmp₂).All Q := by
  obtain ⟨d, size⟩ := sd
  dsimp only [stripSized] at h hpos ⊢
  cases hno : K.ok d with
  | true =>
    rw [stripWith_of_ok hno] at h
    cases d with
    | label _ => exact hnext m (hR.refl m) h
    | byteArray bs =>
      unfold Directive.interp at h ⊢
      by_cases he : bs.isEmpty = true
      · simp only [he, ↓reduceIte] at h ⊢; exact hnext m (hR.refl m) h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at h
    | word n _ =>
      cases n with
      | zero => exact hnext m (hR.refl m) h
      | succ _ => exact False.elim h
    | align a pad =>
      dsimp only [Directive.interp] at h ⊢
      split at h
      · rename_i ha
        simp only [ha, ↓reduceIte]
        exact hnext _ (hR.refl _) h
      · rename_i ha
        simp only [ha, Bool.false_eq_true, ↓reduceIte]
        split at h
        · rename_i hp
          simp only [hp, ↓reduceIte]
          exact hnext _ (hR.refl _) h
        · rename_i hp
          simp only [hp, Bool.false_eq_true, ↓reduceIte]
          cases pad with
          | none => exact False.elim h
          | some b =>
            dsimp only at h ⊢
            split at h
            · rename_i hb
              simp only [hb, ↓reduceIte, Kraken.Effects.All] at h ⊢
              exact hnext _ (hR.refl _) h
            · exact False.elim h
    | nop _ =>
      dsimp only [Directive.interp, Kraken.Effects.All] at h ⊢
      exact hnext _ (hR.refl _) h
    | nops n =>
      dsimp only [Directive.interp] at h ⊢
      split at h
      · rename_i hn
        simp only [hn, ↓reduceIte]
        exact hnext _ (hR.refl _) h
      · rename_i hn
        simp only [hn, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at h ⊢
        exact hnext _ (hR.refl _) h
    | instr ins => exact hins ins hno m p hnext hjmp h
  | false =>
    have hs := hpos hno
    simp only [stripWith, hno, Bool.false_eq_true, ↓reduceIte, Directive.interp] at h
    have hne : (size == 0) = false := by simpa using Nat.pos_iff_ne_zero.mp hs
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All] at h

private theorem directives_strip_lift [Kraken.Labels] {R : MachineData → MachineData → Prop}
    (hR : Kept' R) (hins : ∀ ins, K.ok (.instr ins) = true → InstrKeeps R ins)
    (ds : List (Kraken.Sized Directive))
    (hpos : ∀ sd ∈ ds, K.ok sd.directive = false → 0 < sd.size) (pc : Int64) {m : MachineData}
    {ret₁ ret₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ a m₁, R m₁ m → (ret₁ a m₁).All P → (ret₂ a m₁).All Q)
    (h : (Directives.interp (ds.map (stripSized K)) m pc ret₁).All P) :
    (Directives.interp ds m pc ret₂).All Q := by
  induction ds generalizing pc m with
  | nil => exact hret pc m (hR.refl m) h
  | cons hd tl ih =>
    simp only [List.map_cons, Directives.interp, size_stripSized] at h ⊢
    exact directive_strip_lift K hR hins hd (hpos hd List.mem_cons_self) ⟨pc, pc + .ofNat hd.size⟩
      (fun m₁ h1 h' => ih (fun sd hsd => hpos sd (List.mem_cons_of_mem _ hsd))
        (pc + .ofNat hd.size)
        (fun a m₂ h2 => hret a m₂ (hR.trans h2 h1)) h')
      hret h

/-- Any step that succeeds in `stripHost K h` succeeds identically in `h`, to a state `R`-related
to the start, when each instruction `K` keeps keeps `R`. -/
theorem step1_lift_strip [h : Host] {R : MachineData → MachineData → Prop} (hR : Kept' R)
    (hins : ∀ ins, K.ok (.instr ins) = true → InstrKeeps R ins) {s : MachineState}
    {P Q : MachineState → Prop} (hstep : step1 (@Host.exe (stripHost K h)) s P)
    (hPQ : ∀ st', R st'.data s.data → P st' → Q st') :
    step1 Host.exe s Q := by
  unfold step1 Executable.step at hstep ⊢
  have hL := stripHost_labels K h
  simp only [instLabelsOfHost] at hL
  dsimp only at hstep ⊢
  rw [hL, directivesAtAddress_strip K h] at hstep
  exact directives_strip_lift K hR hins _
    (fun sd hsd => pos_of_mem_directivesAtAddress K h hsd) s.pc
    (ret₁ := fun pc s => .done ⟨s, pc⟩) (ret₂ := fun pc s => .done ⟨s, pc⟩)
    (fun a m₁ h1 h' => hPQ ⟨m₁, a⟩ h1 h') hstep

/-- **Multi-step lifting**: any execution that succeeds in `stripHost K h` succeeds identically in
`h`, its end `R`-related to its start. -/
theorem Eventually.lift_strip [h : Host] {R : MachineData → MachineData → Prop} (hR : Kept' R)
    (hins : ∀ ins, K.ok (.instr ins) = true → InstrKeeps R ins) {s : MachineState}
    {Q : MachineState → Prop} (hev : Eventually (step1 (@Host.exe (stripHost K h))) Q s) :
    Eventually (step1 Host.exe) (fun st => Q st ∧ R st.data s.data) s := by
  induction hev with
  | done s' hq => exact Eventually.done _ ⟨hq, hR.refl _⟩
  | step s' mid hstep _ ih =>
    refine Eventually.step _ _ ?_ (fun _ hnext => hnext)
    exact step1_lift_strip K hR hins hstep fun st' h1 hmid =>
      Eventually.mono (ih st' hmid) fun st ⟨hq, h2⟩ => ⟨hq, hR.trans h2 h1⟩

/-! ### `zmms` and `df` -/

private theorem keptZmmsDf : Kept' fun m₁ m => m₁.zmms = m.zmms ∧ m₁.df = m.df :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h2 h1 => ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩⟩

private theorem instrKeeps_zmmsDf [Kraken.Labels] (ins : Instr) (hno : noZmmsDf (.instr ins) = true) :
    InstrKeeps (fun m₁ m => m₁.zmms = m.zmms ∧ m₁.df = m.df) ins := by
  intro m p next₁ next₂ jmp₁ jmp₂ P Q hnext hjmp h
  cases ins with
  | avx _ _ _ => cases hno
  | regular addr_sz op_sz op =>
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.All] at h ⊢
    letI : AddressSize := ⟨addr_sz⟩
    exact operation_preserves_zmms_df op hno p (fun m₁ hz hd => hnext m₁ ⟨hz, hd⟩)
      (fun a m₁ hz hd => hjmp a m₁ ⟨hz, hd⟩) h

/-- Any step that succeeds in `stripZmmsDfHost h` succeeds identically in `h` and preserves both
`zmms` and `df`. -/
theorem step1_lift_stripZmmsDf [h : Host] {s : MachineState} {P Q : MachineState → Prop}
    (hstep : step1 (@Host.exe (stripZmmsDfHost h)) s P)
    (hPQ : ∀ st', st'.data.zmms = s.data.zmms → st'.data.df = s.data.df → P st' → Q st') :
    step1 Host.exe s Q :=
  step1_lift_strip zmmsDfKeep keptZmmsDf instrKeeps_zmmsDf hstep fun st' h1 => hPQ st' h1.1 h1.2

/-- **Multi-step lifting and `zmms`/`df` preservation**: any execution that succeeds in
`stripZmmsDfHost h` succeeds identically in the full host `h` (even when `h` contains arbitrary
AVX/`cld`/`std` instructions elsewhere) and preserves `zmms` and `df` from start to finish. -/
theorem Eventually.lift_stripZmmsDf [h : Host] {s : MachineState} {Q : MachineState → Prop}
    (hev : Eventually (step1 (@Host.exe (stripZmmsDfHost h)))
      Q s) :
    Eventually (step1 Host.exe)
      (fun st => Q st ∧ st.data.zmms = s.data.zmms ∧ st.data.df = s.data.df) s :=
  Eventually.lift_strip zmmsDfKeep keptZmmsDf instrKeeps_zmmsDf hev

/-- Every step keeps the direction flag. -/
def DfKept [Host] : Prop := ∀ (s : MachineState) (Q : MachineState → Prop),
  step1 Host.exe s Q → step1 Host.exe s (fun s' ↦ Q s' ∧ s'.data.df = s.data.df)

private theorem ok_stripWith (size : Nat) (d : Directive) :
    K.ok (stripWith K size d) = true ∨ ∃ n v, stripWith K size d = .word n v := by
  unfold stripWith
  split
  · exact .inl ‹_›
  · exact .inr ⟨_, _, rfl⟩

/-- `K` keeps every directive but instructions. -/
private theorem ok_word (n : Nat) (v : ConstExpr) : K.ok (.word n v) = true := by
  cases hk : K.ok (.word n v) with
  | true => rfl
  | false => obtain ⟨i, hi⟩ := K.instr hk; cases hi

private theorem stripSized_idem (sd : Kraken.Sized Directive) :
    stripSized K (stripSized K sd) = stripSized K sd := by
  rcases ok_stripWith K sd.size sd.directive with h | ⟨n, v, h⟩
  · simp [stripSized, stripWith_of_ok h]
  · have h' : (stripSized K sd).directive = .word n v := h
    simp only [stripSized] at h' ⊢
    rw [h', stripWith_of_ok (ok_word K n v)]

/-- In `stripZmmsDfHost h` every step keeps the direction flag: no directive writes it. -/
theorem dfKept_stripZmmsDf (h : Host) : @DfKept (stripZmmsDfHost h) := by
  letI : Host := stripZmmsDfHost h
  intro s Q hstep
  unfold step1 Executable.step at hstep ⊢
  dsimp only at hstep ⊢
  rw [directivesAtAddress_strip zmmsDfKeep h] at hstep ⊢
  have hid : ∀ ds : List (Kraken.Sized Directive),
      (ds.map (stripSized zmmsDfKeep)).map (stripSized zmmsDfKeep) = ds.map (stripSized zmmsDfKeep) := by
    intro ds
    simp [List.map_map, Function.comp_def, stripSized_idem]
  rw [← hid] at hstep
  refine directives_strip_lift zmmsDfKeep keptZmmsDf instrKeeps_zmmsDf _ (fun sd hsd hno => ?_) s.pc
    (ret₁ := fun pc s => .done ⟨s, pc⟩) (ret₂ := fun pc s => .done ⟨s, pc⟩) (P := Q)
    (Q := fun s' ↦ Q s' ∧ s'.data.df = s.data.df)
    (fun a m₁ h1 h' => ⟨h', h1.2⟩) hstep
  obtain ⟨sd₀, -, rfl⟩ := List.mem_map.mp hsd
  rcases ok_stripWith zmmsDfKeep sd₀.size sd₀.directive with h1 | ⟨n, v, h1⟩
  · have h2 : zmmsDfKeep.ok (stripSized zmmsDfKeep sd₀).directive = true := h1
    rw [h2] at hno
    cases hno
  · have h2 : (stripSized zmmsDfKeep sd₀).directive = .word n v := h1
    rw [h2, ok_word] at hno
    cases hno

/-- An execution of a host that keeps the direction flag keeps it throughout. -/
theorem Eventually.dfKept [Host] (hk : DfKept) {Q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) Q s) :
    Eventually (step1 Host.exe) (fun st ↦ Q st ∧ st.data.df = s.data.df) s := by
  induction h with
  | done s' hq => exact Eventually.done _ ⟨hq, rfl⟩
  | step s' mid hstep _ ih =>
    refine Eventually.step _ (fun st => mid st ∧ st.data.df = s'.data.df) (hk _ _ hstep)
      fun st h₁ => Eventually.mono (ih st h₁.1) fun st₂ h₂ => ⟨h₂.1, h₂.2.trans h₁.2⟩

/-! ### `df` alone: AVX code -/

/-- Decidable check that a directive never modifies `df`: all but `cld` and `std`. -/
@[expose] def noDf : Directive → Bool
  | .instr (.regular _ _ .cld) => false
  | .instr (.regular _ _ .std) => false
  | _ => true

theorem instr_of_not_noDf {d : Directive} (h : noDf d = false) : ∃ i, d = .instr i := by
  cases d with
  | instr i => exact ⟨i, rfl⟩
  | _ => simp [noDf] at h

/-- The strip of the `cld` and `std` instructions (`noDf`). -/
@[expose] def dfKeep : Keep := ⟨noDf, instr_of_not_noDf⟩

/-- Strip every `cld`/`std` instruction from a Kraken `Host` (`stripHost dfKeep`): AVX code stays. -/
@[expose, reducible] def stripDfHost (h : Host) : Host := stripHost dfKeep h

/-- Label and GOT-slot resolution of `stripDfHost h` is identical to `h`. -/
theorem stripDfHost_labels (h : Host) : @instLabelsOfHost (stripDfHost h) = @instLabelsOfHost h :=
  stripHost_labels dfKeep h

/-- Any `Placed` function with no `cld` or `std` transfers directly to `stripDfHost h`. -/
theorem Placed.toStripDf [h : Host] {F : List Directive} {k : Nat} (hp : Placed F k)
    (hno : F.all noDf = true) : @Placed (stripDfHost h) F k :=
  hp.toStrip dfKeep hno

section
variable {b : Bool}

private theorem load_df {m : MachineData} (hm : m.df = b) (addr : BitVec 64) (w : Width)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (m.load addr w ret₁).All P) : (m.load addr w ret₂).All Q :=
  load_preserves_zmms_df addr w (fun v m₁ _ hd => hret v m₁ (hd.trans hm)) h

private theorem store_df {m : MachineData} (hm : m.df = b) (addr : BitVec 64) {w : Width}
    (v : w.type) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.df = b → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.store addr v ret₁).All P) : (m.store addr v ret₂).All Q :=
  store_preserves_zmms_df addr v (fun m₁ _ hd => hret m₁ (hd.trans hm)) h

private theorem loadAvx_df {m : MachineData} (hm : m.df = b) (addr : BitVec 64) (w : AvxWidth)
    (checkAlign : Bool) {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (m.loadAvx addr w ret₁ checkAlign).All P) : (m.loadAvx addr w ret₂ checkAlign).All Q := by
  unfold MachineData.loadAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.All] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_read_frame addr _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v => rw [hl] at h1; exact hret _ m hm h1

private theorem storeAvx_df {m : MachineData} (hm : m.df = b) (addr : BitVec 64) {w : AvxWidth}
    (v : w.type) (checkAlign : Bool) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.df = b → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.storeAvx addr v ret₁ checkAlign).All P) : (m.storeAvx addr v ret₂ checkAlign).All Q := by
  unfold MachineData.storeAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.All] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_write_frame addr _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some _ => rw [hl] at h1; exact hret _ hm h1

private theorem regOrMem_df [Kraken.Labels] [AddressSize] {w : Width} (o : RegOrMem w)
    (p : Std.Rco Int64) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁).All P) : (o.interp m p ret₂).All Q :=
  regOrMem_preserves_zmms_df o p (fun v m₁ _ hd => hret v m₁ (hd.trans hm)) h

private theorem set_df [Kraken.Labels] [AddressSize] {w : Width} (d : Dst w) (v : w.type)
    (p : Std.Rco Int64) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.df = b → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.set d v p ret₁).All P) : (m.set d v p ret₂).All Q :=
  set_preserves_zmms_df d v p (fun m₁ _ hd => hret m₁ (hd.trans hm)) h

private theorem avxRegOrMem_df [Kraken.Labels] [AddressSize] {w : AvxWidth} (o : AvxRegOrMem w)
    (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp m p ret₁ checkAlign).All P) : (o.interp m p ret₂ checkAlign).All Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact loadAvx_df hm _ w checkAlign hret h

private theorem avxShiftCount_df [Kraken.Labels] [AddressSize] (c : AvxShiftCount)
    (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : Nat → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (c.interp m p ret₁ checkAlign).All P) : (c.interp m p ret₂ checkAlign).All Q := by
  cases c with
  | regOrMem rm =>
    exact avxRegOrMem_df rm p checkAlign hm (fun v m₁ h1 h2 => hret (v.take 64).toNat m₁ h1 h2) h
  | imm8 _ => exact hret _ m hm h

private theorem interpLow_df [Kraken.Labels] [AddressSize] {w : AvxWidth} (n : Width)
    (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : n.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interpLow n m p ret₁).All P) : (o.interpLow n m p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact load_df hm _ n hret h

private theorem interp64_df [Kraken.Labels] [AddressSize] {w : AvxWidth} (o : AvxRegOrMem w)
    (p : Std.Rco Int64) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interp64 m p ret₁).All P) : (o.interp64 m p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact load_df hm _ .W64 hret h

private theorem interpLowBytes_df [Kraken.Labels] [AddressSize] {w : AvxWidth} (o : AvxRegOrMem w)
    (bytes : Nat) (p : Std.Rco Int64) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : BitVec (8 * bytes) → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (o.interpLowBytes bytes m p ret₁).All P) : (o.interpLowBytes bytes m p ret₂).All Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a =>
    unfold AvxRegOrMem.interpLowBytes at h ⊢
    refine require_read_frame _ _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem ((a.interp m.regs p).zeroExtend 64) bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v => rw [hl] at h1; exact hret _ m hm h1

private theorem foldr_df {α β : Type} (l : List α)
    {f₁ f₂ : α → (β → MachineData → Effects) → β → MachineData → Effects}
    {k₁ k₂ : β → MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ v m₁, m₁.df = b → (k₁ v m₁).All P → (k₂ v m₁).All Q)
    (hf : ∀ i {g₁ g₂ : β → MachineData → Effects},
      (∀ v m₁, m₁.df = b → (g₁ v m₁).All P → (g₂ v m₁).All Q) →
      ∀ v m₁, m₁.df = b → (f₁ i g₁ v m₁).All P → (f₂ i g₂ v m₁).All Q) :
    ∀ v m₁, m₁.df = b → (l.foldr f₁ k₁ v m₁).All P → (l.foldr f₂ k₂ v m₁).All Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

private theorem foldr_df' {α : Type} (l : List α)
    {f₁ f₂ : α → (MachineData → Effects) → MachineData → Effects}
    {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ m₁, m₁.df = b → (k₁ m₁).All P → (k₂ m₁).All Q)
    (hf : ∀ i {g₁ g₂ : MachineData → Effects},
      (∀ m₁, m₁.df = b → (g₁ m₁).All P → (g₂ m₁).All Q) →
      ∀ m₁, m₁.df = b → (f₁ i g₁ m₁).All P → (f₂ i g₂ m₁).All Q) :
    ∀ m₁, m₁.df = b → (l.foldr f₁ k₁ m₁).All P → (l.foldr f₂ k₂ m₁).All Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

private theorem loadMasked_df {m : MachineData} (hm : m.df = b) (addr : BitVec 64) (n : Width)
    {w : AvxWidth} (mask : BitVec w.bits)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, m₁.df = b → (ret₁ v m₁).All P → (ret₂ v m₁).All Q)
    (h : (m.loadMasked addr n mask ret₁).All P) : (m.loadMasked addr n mask ret₂).All Q := by
  unfold MachineData.loadMasked at h ⊢
  exact foldr_df _ hret (fun _ _ _ hg _ _ h1 h2 =>
    ite_All (fun h3 => load_df h1 _ n (fun _ _ h4 h5 => hg _ _ h4 h5) h3)
      (fun h3 => hg _ _ h1 h3) h2) _ _ hm h

private theorem storeMasked_df {m : MachineData} (hm : m.df = b) (addr : BitVec 64) (n : Width)
    {w : AvxWidth} (mask v : BitVec w.bits)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.df = b → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.storeMasked addr n mask v ret₁).All P) : (m.storeMasked addr n mask v ret₂).All Q := by
  unfold MachineData.storeMasked at h ⊢
  refine foldr_df' _ hret ?_ _ hm h
  intro _ _ _ hg _ h1 h2
  exact ite_All (fun h3 => store_df h1 _ _ (fun _ h4 h5 => hg _ h4 h5) h3)
    (fun h3 => hg _ h1 h3) h2

private theorem setAvx_df [Kraken.Labels] [AddressSize] {w : AvxWidth} (d : AvxDst w) (v : w.type)
    (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.df = b → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.setAvx d v p ret₁ checkAlign).All P) : (m.setAvx d v p ret₂ checkAlign).All Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvx, MachineData.setAvxReg] at h ⊢
    exact hret _ hm h
  | mem a => exact storeAvx_df hm _ v checkAlign hret h

private theorem setAvxLegacy_df [Kraken.Labels] [AddressSize] {w : AvxWidth} (d : AvxDst w)
    (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : m.df = b)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, m₁.df = b → (ret₁ m₁).All P → (ret₂ m₁).All Q)
    (h : (m.setAvxLegacy d v p ret₁ checkAlign).All P) :
    (m.setAvxLegacy d v p ret₂ checkAlign).All Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvxLegacy, MachineData.setAvxLegacyReg] at h ⊢
    exact hret _ hm h
  | mem a => exact storeAvx_df hm _ v checkAlign hret h

-- As `avxOperation_interp_frame`: a failed alternative on a 512-bit operation evaluates `2 ^ 512`.
set_option exponentiation.threshold 600 in
set_option maxRecDepth 4000 in
/-- **An AVX instruction keeps the direction flag.** -/
private theorem avxOperation_preserves_df [Kraken.Labels] [AddressSize] {w : AvxWidth}
    (op : AvxOperation w) (p : Std.Rco Int64) {m : MachineData} (hm : m.df = b)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, m₁.df = b → (next₁ m₁).All P → (next₂ m₁).All Q)
    (h : (op.interp p m next₁).All P) : (op.interp p m next₂).All Q := by
  cases op
  all_goals
    dsimp only [AvxOperation.interp, MachineData.setAvxReg, MachineData.setAvxLegacyReg,
      MachineData.setReg] at h ⊢
    repeat
      first
      | with_reducible exact setAvx_df _ _ p _ hm hnext h
      | with_reducible exact setAvxLegacy_df _ _ p _ hm hnext h
      | with_reducible exact set_df _ _ p hm hnext h
      | with_reducible exact store_df hm _ _ hnext h
      | with_reducible exact storeMasked_df hm _ _ _ _ hnext h
      | (with_reducible refine avxRegOrMem_df _ p _ hm ?_ h; intro _ _ hm h)
      | (with_reducible refine avxShiftCount_df _ p _ hm ?_ h; intro _ _ hm h)
      | (with_reducible refine regOrMem_df _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interpLow_df _ _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interp64_df _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interpLowBytes_df _ _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine load_df hm _ _ ?_ h; intro _ _ hm h)
      | (with_reducible refine loadMasked_df hm _ _ _ ?_ h; intro _ _ hm h)
    first
    | done
    | exact hnext _ hm h

end

private theorem keptDf : Kept' fun m₁ m => m₁.df = m.df :=
  ⟨fun _ => rfl, fun h2 h1 => h2.trans h1⟩

private theorem instrKeeps_df [Kraken.Labels] (ins : Instr) (hno : noDf (.instr ins) = true) :
    InstrKeeps (fun m₁ m => m₁.df = m.df) ins := by
  intro m p next₁ next₂ jmp₁ jmp₂ P Q hnext hjmp h
  cases ins with
  | avx addr_sz op_sz op =>
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.All] at h ⊢
    letI : AddressSize := ⟨addr_sz⟩
    exact avxOperation_preserves_df op p rfl hnext h
  | regular addr_sz op_sz op =>
    have hz : noZmmsDf (.instr (.regular addr_sz op_sz op)) = true := by
      cases op <;> first | rfl | exact hno
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.All] at h ⊢
    letI : AddressSize := ⟨addr_sz⟩
    exact operation_preserves_zmms_df op hz p (fun m₁ _ hd => hnext m₁ hd)
      (fun a m₁ _ hd => hjmp a m₁ hd) h

/-- **Lifting AVX code and keeping `df`**: any execution that succeeds in `stripDfHost h`
succeeds identically in `h` (even when `h` contains `cld` and `std` elsewhere) and keeps `df`. -/
theorem Eventually.lift_stripDf [h : Host] {s : MachineState} {Q : MachineState → Prop}
    (hev : Eventually (step1 (@Host.exe (stripDfHost h))) Q s) :
    Eventually (step1 Host.exe) (fun st => Q st ∧ st.data.df = s.data.df) s :=
  Eventually.lift_strip dfKeep keptDf instrKeeps_df hev

end

end NativeRustcX64

module

public import Elf.X64.Sym.Access
import all Elf.X64.Frame
import all Kraken.Mem
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics

open Kraken.X64 (Operation)

/-!
# A confined step changes only the bytes it may write

`step1Acc Rd Wr` checks each access Kraken's semantics asks for against `Rd` and `Wr`. `step1Acc_frame`: such a step
leaves every byte outside `Wr` as it was, mapped or not, so a run under it does (`Eventually.accFrame`). The proof goes
through the semantics as `Elf.X64.Frame`'s do: each instruction's stores follow their `require_write_access`, whose
span the check puts within `Wr` (`store_acc`, `storeAvx_acc`, `rmw_acc`), and the rest keeps memory.
-/

namespace NativeRustcX64

open NativeRustc

public section

/-- Memory outside `Wr` is the same in the state `m₁` as in `m`. -/
def SameW (Wr : BitVec 64 → Prop) (m₁ m : MachineData) : Prop :=
  ∀ a, ¬ Wr a → m₁.dmem.get? a = m.dmem.get? a

namespace SameW
variable {Wr : BitVec 64 → Prop} {m₁ m₂ m₃ : MachineData}

theorem of (h : m₁.dmem = m₂.dmem) : SameW Wr m₁ m₂ := fun _ _ => by rw [h]
theorem trans (h : SameW Wr m₁ m₂) (h' : SameW Wr m₂ m₃) : SameW Wr m₁ m₃ :=
  fun a ha => (h a ha).trans (h' a ha)

end SameW

section
variable {Rd Wr : BitVec 64 → Prop}

open Sym (SpanOk)

private theorem ite_acc {c : Bool} {a₁ b₁ a₂ b₂ : Effects} {P Q : MachineState → Prop}
    (ha : a₁.AllAcc Rd Wr P → a₂.AllAcc Rd Wr Q) (hb : b₁.AllAcc Rd Wr P → b₂.AllAcc Rd Wr Q)
    (h : (if c = true then a₁ else b₁).AllAcc Rd Wr P) : (if c = true then a₂ else b₂).AllAcc Rd Wr Q := by
  cases c
  · exact hb h
  · exact ha h

private theorem choice_acc {c : Prop} [Decidable c] {α : Type} [Kraken.NondetSupportingType α]
    {v : α} {k₁ k₂ : α → Effects} {P Q : MachineState → Prop}
    (hk : ∀ x, (k₁ x).AllAcc Rd Wr P → (k₂ x).AllAcc Rd Wr Q)
    (h : (if c then k₁ v else undefined k₁).AllAcc Rd Wr P) :
    (if c then k₂ v else undefined k₂).AllAcc Rd Wr Q := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h ⊢
    exact hk v h
  · simp only [hc, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
    intro x
    exact hk x (h x)

private theorem divTail_acc {m s : MachineData} {fault : Bool}
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop} (hs : SameW Wr s m)
    (hnext : ∀ m₁, SameW Wr m₁ m → (next₁ m₁).AllAcc Rd Wr P → (next₂ m₁).AllAcc Rd Wr Q)
    (h : (divTail fault s next₁).AllAcc Rd Wr P) : (divTail fault s next₂).AllAcc Rd Wr Q := by
  unfold divTail at h ⊢
  cases fault
  · intro st
    exact hnext _ hs (h st)
  · exact h

/-! ### The accesses -/

private theorem require_read_acc (addr : BitVec 64) (bytes : UInt64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (ok₁ ()).AllAcc Rd Wr P → (ok₂ ()).AllAcc Rd Wr Q)
    (h : (Kraken.require_access require_read_access addr bytes ok₁).AllAcc Rd Wr P) :
    (Kraken.require_access require_read_access addr bytes ok₂).AllAcc Rd Wr Q := by
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + bytes.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Kraken.Effects.AllAcc] at h ⊢
    exact ⟨h.1, hok h.2⟩
  · simp only [hle, ↓reduceDIte, Kraken.Effects.AllAcc] at h ⊢
    exact ⟨h.1, h.2.1, hok h.2.2⟩

/-- **A write's request puts its bytes within `Wr`.** -/
private theorem require_write_acc (addr : BitVec 64) (n : Nat) (hn : n < 2 ^ 64)
    {ok₁ ok₂ : Unit → Effects} {P Q : MachineState → Prop}
    (hok : (∀ i < n, Wr (addr + BitVec.ofNat 64 i)) → (ok₁ ()).AllAcc Rd Wr P → (ok₂ ()).AllAcc Rd Wr Q)
    (h : (Kraken.require_access require_write_access addr (UInt64.ofNat n) ok₁).AllAcc Rd Wr P) :
    (Kraken.require_access require_write_access addr (UInt64.ofNat n) ok₂).AllAcc Rd Wr Q := by
  have hb : (UInt64.ofNat n).toNat = n := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hn
  have ha := addr.isLt
  have hat : ∀ i, i < n → (addr + BitVec.ofNat 64 i).toNat = (addr.toNat + i) % 2 ^ 64 := fun i hi => by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hi hn)]
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : addr.toFin.castSucc.val + (UInt64.ofNat n).toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte, Kraken.Effects.AllAcc] at h ⊢
    refine ⟨h.1, hok (fun i hi => ?_) h.2⟩
    rw [hb] at hle
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hle
    have e := hat i hi
    rw [Nat.mod_eq_of_lt (by omega)] at e
    refine h.1 _ ?_ ?_ <;> simp only [Fin.val_castSucc, BitVec.val_toFin, hb, e] <;> omega
  · simp only [hle, ↓reduceDIte, Kraken.Effects.AllAcc] at h ⊢
    refine ⟨h.1, h.2.1, hok (fun i hi => ?_) h.2.2⟩
    rw [hb] at hle
    simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size] at hle
    have e := hat i hi
    by_cases hw : addr.toNat + i < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hw] at e
      refine h.1 _ ?_ ?_
      · simp only [Fin.val_castSucc, BitVec.val_toFin, e]; omega
      · simp only [Fin.val_last, UInt64.size, e]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at e
      refine h.2.1 _ (Nat.zero_le _) ?_
      simp only [Fin.val_castSucc, BitVec.val_toFin, UInt64.size, hb, e]
      omega

/-- A store within `Wr` keeps memory outside it. -/
private theorem storeInt_same {d : DataMem} {addr : BitVec 64} {n : Nat} (v : Int)
    (hw : ∀ i < n, Wr (addr + BitVec.ofNat 64 i)) {a : BitVec 64} (ha : ¬ Wr a) :
    (Mem.storeInt d addr n v).get? a = d.get? a := by
  unfold Mem.storeInt
  rw [get?_storeBytes]
  have hn : ((Int.toBytes n v).At addr).get? a = none := by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_eq_none fun hmem => ?_]
    obtain ⟨i, hi, rfl⟩ := (mem_At_iff _ addr a).mp hmem
    rw [Int.toBytes_length] at hi
    exact ha (hw i hi)
  rw [hn, Option.none_or]

/-! ### The scalar instructions -/

private theorem load_acc {m : MachineData} (addr : BitVec 64) (w : Width)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (m.load addr w ret₁).AllAcc Rd Wr P) : (m.load addr w ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.load at h ⊢
  refine require_read_acc addr _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h1; exact False.elim h1
  | some v => rw [hl] at h1; exact hret _ m (.of rfl) h1

private theorem store_acc {m : MachineData} (addr : BitVec 64) {w : Width}
    (v : w.type) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, SameW Wr m₁ m → (ret₁ m₁).AllAcc Rd Wr P → (ret₂ m₁).AllAcc Rd Wr Q)
    (h : (m.store addr v ret₁).AllAcc Rd Wr P) : (m.store addr v ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.store at h ⊢
  refine require_write_acc addr _ (by cases w <;> decide) (fun hw h1 => ?_) h
  cases hl : Mem.loadInt m.dmem addr w.bytes with
  | none => rw [hl] at h1; exact False.elim h1
  | some _ => rw [hl] at h1; exact hret _ (fun _ ha => storeInt_same _ hw ha) h1

private theorem regOrMem_acc [Kraken.Labels] [AddressSize] {w : Width}
    (o : RegOrMem w) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd Wr P) : (o.interp m p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | reg _ => exact hret _ m (.of rfl) h
  | mem _ => exact load_acc _ w hret h

private theorem operand_acc [Kraken.Labels] [AddressSize] {w : Width}
    (o : Operand w) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd Wr P) : (o.interp m p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | regOrMem rm => exact regOrMem_acc rm p hret h
  | imm _ => exact hret _ m (.of rfl) h

private theorem relRegOrMem_acc [Kraken.Labels] [AddressSize]
    (o : RelRegOrMem) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd Wr P) : (o.interp m p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | rel _ => exact hret _ m (.of rfl) h
  | reg _ => exact hret _ m (.of rfl) h
  | mem _ => exact load_acc _ .W64 hret h

private theorem set_acc [Kraken.Labels] [AddressSize] {w : Width}
    (d : Dst w) (v : w.type) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, SameW Wr m₁ m → (ret₁ m₁).AllAcc Rd Wr P → (ret₂ m₁).AllAcc Rd Wr Q)
    (h : (m.set d v p ret₁).AllAcc Rd Wr P) : (m.set d v p ret₂).AllAcc Rd Wr Q := by
  cases d with
  | reg _ => exact hret _ (.of rfl) h
  | mem _ => exact store_acc _ v hret h

private theorem rmw_acc {m : MachineData} (addr : BitVec 64) (w : Width)
    (op : w.type → Option w.type)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (m.rmw addr w op ret₁).AllAcc Rd Wr P) : (m.rmw addr w op ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.rmw Kraken.Effects.rmw at h ⊢
  refine require_read_acc addr _ (fun h1 => ?_) h
  refine require_write_acc addr _ (by cases w <;> decide) (fun hw h2 => ?_) h1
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
      exact hret _ _ (.of rfl) h2
    | some v =>
      rw [hop] at h2
      exact hret _ _ (fun _ ha => storeInt_same _ hw ha) h2

private theorem bitTest_acc [Kraken.Labels] [AddressSize] {w : Width}
    (dst : RegOrMem w) (src : Operand w) (p : Std.Rco Int64)
    (update : Option (w.type → w.type → w.type)) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, SameW Wr m₁ m → (next₁ m₁).AllAcc Rd Wr P → (next₂ m₁).AllAcc Rd Wr Q)
    (h : (m.bitTest dst src p update next₁).AllAcc Rd Wr P) : (m.bitTest dst src p update next₂).AllAcc Rd Wr Q := by
  unfold MachineData.bitTest at h ⊢
  refine operand_acc src p (fun b m₁ hz h1 => ?_) h
  dsimp only at h1 ⊢
  cases dst with
  | reg r =>
    cases update with
    | none =>
      dsimp only [Kraken.Effects.AllAcc] at h1 ⊢
      intro st
      refine hnext _ ?_ (h1 st); exact hz
    | some f =>
      dsimp only [Kraken.Effects.AllAcc, MachineData.setReg] at h1 ⊢
      intro st
      refine hnext _ ?_ (h1 st); exact hz
  | mem a =>
    refine load_acc _ w (fun v m₂ hz2 h2 => ?_) h1
    cases update with
    | none =>
      dsimp only [Kraken.Effects.AllAcc] at h2 ⊢
      intro st
      refine hnext _ ?_ (h2 st); exact hz2.trans hz
    | some f =>
      refine store_acc _ _ (fun m₃ hz3 h3 => ?_) h2
      dsimp only [Kraken.Effects.AllAcc] at h3 ⊢
      intro st
      refine hnext _ ?_ (h3 st); exact hz3.trans (hz2.trans hz)

private theorem repeatString_acc [AddressSize]
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop},
      (∀ m₂, SameW Wr m₂ m₁ → (k₁ m₂).AllAcc Rd Wr P → (k₂ m₂).AllAcc Rd Wr Q) →
      (step m₁ k₁).AllAcc Rd Wr P → (step m₁ k₂).AllAcc Rd Wr Q)
    (count : Nat) {m : MachineData} {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, SameW Wr m₁ m → (next₁ m₁).AllAcc Rd Wr P → (next₂ m₁).AllAcc Rd Wr Q)
    (h : (MachineData.repeatString step count m next₁).AllAcc Rd Wr P) :
    (MachineData.repeatString step count m next₂).AllAcc Rd Wr Q := by
  induction count generalizing m with
  | zero => exact hnext m (.of rfl) h
  | succ c ih =>
    unfold MachineData.repeatString at h ⊢
    exact hstep m (fun m₁ hz h' => ih (m := m₁.stepString .rcx (-1))
      (fun m₂ hz' h'' => hnext m₂ (hz'.trans hz) h'') h') h

private theorem repString_acc [address_size : AddressSize]
    (step : MachineData → (MachineData → Effects) → Effects)
    (hstep : ∀ (m₁ : MachineData) {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop},
      (∀ m₂, SameW Wr m₂ m₁ → (k₁ m₂).AllAcc Rd Wr P → (k₂ m₂).AllAcc Rd Wr Q) →
      (step m₁ k₁).AllAcc Rd Wr P → (step m₁ k₂).AllAcc Rd Wr Q)
    (rs : List Reg64) {m : MachineData} {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, SameW Wr m₁ m → (next₁ m₁).AllAcc Rd Wr P → (next₂ m₁).AllAcc Rd Wr Q)
    (h : (MachineData.repString step rs m next₁).AllAcc Rd Wr P) :
    (MachineData.repString step rs m next₂).AllAcc Rd Wr Q := by
  have hfold : ∀ (ls : List Reg64) (s : MachineData),
      SameW Wr (ls.foldl (fun s r => s.stepString r 0) s) s := by
    intro ls
    induction ls with
    | nil => intro s; exact .of rfl
    | cons r ls ih => intro s; exact (ih (s.stepString r 0)).trans (.of rfl)
  unfold MachineData.repString at h ⊢
  dsimp only at h ⊢
  by_cases hc : ((m.regs.get (.low .rcx address_size.address_size)).toNat == 0 &&
      address_size.address_size == .W32) = true
  · simp only [hc, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
    intro clear
    cases clear with
    | false => exact hnext m (.of rfl) (h false)
    | true =>
      have hz := hfold (Reg64.rcx :: rs) m
      exact hnext _ hz (h true)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact repeatString_acc step hstep _ hnext h

private theorem operation_acc [Kraken.Labels] [AddressSize] {w : Width}
    (op : Operation w)
    (p : Std.Rco Int64) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁, SameW Wr m₁ m → (next₁ m₁).AllAcc Rd Wr P → (next₂ m₁).AllAcc Rd Wr Q)
    (hjmp : ∀ a m₁, SameW Wr m₁ m → (jmp₁ a m₁).AllAcc Rd Wr P → (jmp₂ a m₁).AllAcc Rd Wr Q)
    (h : (op.interp p m next₁ jmp₁).AllAcc Rd Wr P) :
    (op.interp p m next₂ jmp₂).AllAcc Rd Wr Q := by
  cases op with
  | cld => exact hnext _ (.of rfl) h
  | std => exact hnext _ (.of rfl) h
  | mov dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_acc src p (fun v m₁ hz h1 => ?_) h
    exact set_acc dst v p (fun m₂ hz2 => hnext m₂ (hz2.trans hz)) h1
  | movsx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc src p (fun v m₁ hz h1 => ?_) h
    exact set_acc dst _ p (fun m₂ hz2 => hnext m₂ (hz2.trans hz)) h1
  | movzx dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc src p (fun v m₁ hz h1 => ?_) h
    exact set_acc dst _ p (fun m₂ hz2 => hnext m₂ (hz2.trans hz)) h1
  | push src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_acc src p (fun v m₁ hz h1 => ?_) h
    exact store_acc _ v (fun m₂ hz2 => hnext m₂ (hz2.trans hz)) h1
  | pop dst =>
    dsimp only [Operation.interp] at h ⊢
    refine load_acc _ w (fun v m₁ hz h1 => ?_) h
    exact set_acc dst v p (fun m₂ hz2 => hnext m₂ (hz2.trans hz)) h1
  | movs rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.load (s.stringPtr .rsi) w (fun v s =>
        s.store (s.stringPtr .rdi) v (fun s =>
          next ((s.stepString .rsi delta).stepString .rdi delta)))
    have hstep : ∀ (m₁ : MachineData) {k₁ k₂ : MachineData → Effects} {P' Q' : MachineState → Prop},
        (∀ m₂, SameW Wr m₂ m₁ → (k₁ m₂).AllAcc Rd Wr P' → (k₂ m₂).AllAcc Rd Wr Q') →
        (step m₁ k₁).AllAcc Rd Wr P' → (step m₁ k₂).AllAcc Rd Wr Q' := by
      intro m₁ k₁ k₂ P' Q' hk h1
      refine load_acc _ w (fun v m₂ hz h2 => ?_) h1
      refine store_acc _ v (fun m₃ hz2 h3 => ?_) h2
      exact hk _ (hz2.trans hz) h3
    cases rep with
    | true => exact repString_acc step hstep [.rsi, .rdi] hnext h
    | false => exact hstep m hnext h
  | stos rep =>
    dsimp only [Operation.interp] at h ⊢
    let delta : Int := if m.df then -w.bytes else w.bytes
    let step : MachineData → (MachineData → Effects) → Effects := fun s next =>
      s.store (s.stringPtr .rdi) (s.regs.get (.low .rax w)) (fun s =>
        next (s.stepString .rdi delta))
    have hstep : ∀ (m₁ : MachineData) {k₁ k₂ : MachineData → Effects} {P' Q' : MachineState → Prop},
        (∀ m₂, SameW Wr m₂ m₁ → (k₁ m₂).AllAcc Rd Wr P' → (k₂ m₂).AllAcc Rd Wr Q') →
        (step m₁ k₁).AllAcc Rd Wr P' → (step m₁ k₂).AllAcc Rd Wr Q' := by
      intro m₁ k₁ k₂ P' Q' hk h1
      exact store_acc _ _ (fun m₂ hz h2 => hk _ hz h2) h1
    cases rep with
    | true => exact repString_acc step hstep [.rdi] hnext h
    | false => exact hstep m hnext h
  | setcc cc dst =>
    dsimp only [Operation.interp] at h ⊢
    exact set_acc dst _ p hnext h
  | cmovcc cc dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_acc src p (fun _ _ hz h1 => hnext _ hz h1) h
  | lea dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact hnext _ (.of rfl) h
  | add dst src | adc dst src | sub dst src | sbb dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_acc src p (fun _ _ hz h1 => ?_) h
    refine regOrMem_acc dst p (fun _ _ hz2 h2 => ?_) h1
    exact set_acc dst _ p (fun _ hz3 =>
      hnext _ (hz3.trans (hz2.trans hz))) h2
  | adcx dst src | adox dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_acc src p (fun _ _ hz h1 => hnext _ hz h1) h
  | inc dst | dec dst | neg dst | not dst =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc dst p (fun _ _ hz h1 => ?_) h
    exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h1
  | cmp a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc a p (fun _ _ hz h1 => ?_) h
    exact operand_acc b p (fun _ _ hz2 h2 =>
      hnext _ (hz2.trans hz) h2) h1
  | mul src | imul1 src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc src p (fun _ _ hz h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> exact hnext _ hz h2
  | mulx r_hi r_lo src1 =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_acc src1 p (fun _ _ hz h1 => hnext _ hz h1) h
  | imul dst src1 src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc src1 p (fun _ _ hz h1 => ?_) h
    refine operand_acc src2 p (fun _ _ hz2 h2 => ?_) h1
    refine set_acc _ _ p (fun _ hz3 h3 => ?_) h2
    intro sf zf af pf
    exact hnext _ (hz3.trans (hz2.trans hz)) (h3 sf zf af pf)
  | test a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc a p (fun _ _ hz h1 => ?_) h
    refine operand_acc b p (fun _ _ hz2 h2 => ?_) h1
    intro af
    exact hnext _ (hz2.trans hz) (h2 af)
  | and dst src | or dst src | xor dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc dst p (fun _ _ hz h1 => ?_) h
    refine operand_acc src p (fun _ _ hz2 h2 => ?_) h1
    intro af
    exact set_acc dst _ p (fun _ hz3 =>
      hnext _ (hz3.trans (hz2.trans hz))) (h2 af)
  | shl dst count | shr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc dst p (fun _ m₁ hz h1 => ?_) h
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_acc (fun _ h2 => ?_) (h1 af)
      refine choice_acc (fun _ h3 => ?_) h2
      exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h3
  | sar dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc dst p (fun _ m₁ hz h1 => ?_) h
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_acc (fun _ h2 => ?_) (h1 af)
      exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h2
  | shrd dst src count | shld dst src count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc dst p (fun _ m₁ hz h1 => ?_) h
    dsimp only [Reg.interp] at h1 ⊢
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      by_cases hgt : count.interpMasked m₁ p w > w.bits
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro st v
        exact set_acc dst v p (fun _ hz2 => hnext _ (hz2.trans hz)) (h1 st v)
      · simp only [hgt, ↓reduceIte, Kraken.Effects.AllAcc] at h1 ⊢
        intro af
        refine choice_acc (fun _ h3 => ?_) (h1 af)
        exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h3
  | rol dst count | ror dst count | rcr dst count | rcl dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc dst p (fun _ m₁ hz h1 => ?_) h
    by_cases hc : (count.interpMasked m₁ p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      refine choice_acc (fun _ h2 => ?_) h1
      exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h2
  | bswap dst =>
    cases w with
    | W32 | W64 =>
      dsimp only [Operation.interp] at h ⊢
      exact hnext _ (.of rfl) h
    | W8 | W16 =>
      dsimp only [Operation.interp, Kraken.Effects.AllAcc] at h ⊢
      intro v
      exact hnext _ (.of rfl) (h v)
  | bt a b | bts a b | btr a b | btc a b =>
    dsimp only [Operation.interp] at h ⊢
    exact bitTest_acc a b p _ hnext h
  | div src =>
    rw [interp_div] at h ⊢
    refine regOrMem_acc src p (fun b m₁ hz h1 => ?_) h
    have hz' : SameW Wr _ m₁ := .of (udivSet_dmem_eq w b (udivN w m₁) m₁)
    exact divTail_acc (hz'.trans hz) hnext h1
  | idiv src =>
    rw [interp_idiv] at h ⊢
    refine regOrMem_acc src p (fun b m₁ hz h1 => ?_) h
    have hz' : SameW Wr _ m₁ := .of (sdivSet_dmem_eq w b (sdivN w m₁) m₁)
    exact divTail_acc (hz'.trans hz) hnext h1
  | tzcnt dst src | lzcnt dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc src p (fun _ _ hz h1 => ?_) h
    intro st
    refine hnext _ ?_ (h1 st); exact hz
  | bsf dst src | bsr dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc src p (fun a _ hz h1 => ?_) h
    intro st
    have h2 := h1 st
    dsimp only at h2 ⊢
    cases ha : (a == 0) <;>
    · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact hnext _ hz h2
  | popcnt dst src | rorx dst src _ | shlx dst src _ | shrx dst src _ | sarx dst src _ =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_acc src p (fun _ _ hz h1 => hnext _ hz h1) h
  | xchg dst src =>
    cases dst with
    | reg r =>
      dsimp only [Operation.interp] at h ⊢
      exact hnext _ (.of rfl) h
    | mem a =>
      dsimp only [Operation.interp] at h ⊢
      exact rmw_acc _ w _ (fun _ _ hz h1 => hnext _ hz h1) h
  | xadd dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc dst p (fun _ _ hz h1 => ?_) h
    refine set_acc dst _ p (fun _ hz2 h2 => ?_) h1
    by_cases hc : (dst == .reg src) = true
    · simp only [hc, ↓reduceIte] at h2 ⊢
      exact hnext _ (hz2.trans hz) h2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      exact hnext _ (hz2.trans hz) h2
  | cmpxchg dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc dst p (fun a _ hz h1 => ?_) h
    by_cases hc : (a == m.regs.get (.low .rax w)) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_acc dst _ p (fun _ hz2 => hnext _ (hz2.trans hz)) h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases dst with
      | reg r => exact hnext _ hz h1
      | mem _ =>
        exact set_acc _ _ p
          (fun _ hz2 => hnext _ (hz2.trans hz)) h1
  | jrcxz l =>
    dsimp only [Operation.interp] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      exact hjmp _ _ (.of rfl) h
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hnext _ (.of rfl) h
  | loop cond l =>
    dsimp only [Operation.interp, MachineData.setReg] at h ⊢
    rcases cond with _ | (_ | _) <;> dsimp only at h ⊢ <;>
    · exact ite_acc (fun h' => hjmp _ _ (.of rfl) h') (fun h' => hnext _ (.of rfl) h') h
  | prefetch _ _ => exact hnext _ (.of rfl) h
  | jcc cc l =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cc.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢; exact hjmp _ _ (.of rfl) h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢; exact hnext _ (.of rfl) h
  | jmp tgt =>
    dsimp only [Operation.interp] at h ⊢
    exact relRegOrMem_acc tgt p (fun _ _ hz h1 => hjmp _ _ hz h1) h
  | call tgt =>
    dsimp only [Operation.interp] at h ⊢
    refine relRegOrMem_acc tgt p (fun _ _ hz h1 => ?_) h
    exact store_acc _ _ (fun _ hz2 h2 => hjmp _ _ (hz2.trans hz) h2) h1
  | ret =>
    dsimp only [Operation.interp] at h ⊢
    exact load_acc _ .W64 (fun _ _ hz h1 => hjmp _ _ hz h1) h
  | nop =>
    exact hnext _ (.of rfl) h
  | pause | fence _ => exact hnext _ (.of rfl) h
  | ud2 => simp only [Operation.interp, Kraken.Effects.AllAcc] at h
  | cbw =>
    dsimp only [Operation.interp] at h ⊢
    exact hnext _ (.of rfl) h
  | lock op a =>
    cases op <;> dsimp only [Operation.interp] at h ⊢ <;>
    refine rmw_acc _ w _ (fun old _ hz h1 => ?_) h
    all_goals first
      | exact hnext _ hz h1
      | (by_cases hc : (old == m.regs.get (.low .rax w)) = true
         · simp only [hc, ↓reduceIte] at h1 ⊢
           exact hnext _ hz h1
         · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           exact hnext _ hz h1)
  | bzhi dst src _ | blsr dst src | andn dst _ src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_acc src p (fun _ _ hz h1 => ?_) h
    intro st
    exact hnext _ hz (h1 st)
  | pdep dst _ mask | pext dst _ mask =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_acc mask p (fun _ _ hz h1 => hnext _ hz h1) h

/-! ### The vector instructions -/

section
variable {m0 : MachineData}

private theorem load_accm {m : MachineData} (hm : SameW Wr m m0) (addr : BitVec 64) (w : Width)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (m.load addr w ret₁).AllAcc Rd Wr P) : (m.load addr w ret₂).AllAcc Rd Wr Q :=
  load_acc addr w (fun v m₁ hd => hret v m₁ (hd.trans hm)) h

private theorem store_accm {m : MachineData} (hm : SameW Wr m m0) (addr : BitVec 64) {w : Width}
    (v : w.type) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, SameW Wr m₁ m0 → (ret₁ m₁).AllAcc Rd Wr P → (ret₂ m₁).AllAcc Rd Wr Q)
    (h : (m.store addr v ret₁).AllAcc Rd Wr P) : (m.store addr v ret₂).AllAcc Rd Wr Q :=
  store_acc addr v (fun m₁ hd => hret m₁ (hd.trans hm)) h

private theorem loadAvx_accm {m : MachineData} (hm : SameW Wr m m0) (addr : BitVec 64) (w : AvxWidth)
    (checkAlign : Bool) {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (m.loadAvx addr w ret₁ checkAlign).AllAcc Rd Wr P) : (m.loadAvx addr w ret₂ checkAlign).AllAcc Rd Wr Q := by
  unfold MachineData.loadAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.AllAcc] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_read_acc addr _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v => rw [hl] at h1; exact hret _ m hm h1

private theorem storeAvx_accm {m : MachineData} (hm : SameW Wr m m0) (addr : BitVec 64) {w : AvxWidth}
    (v : w.type) (checkAlign : Bool) {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, SameW Wr m₁ m0 → (ret₁ m₁).AllAcc Rd Wr P → (ret₂ m₁).AllAcc Rd Wr Q)
    (h : (m.storeAvx addr v ret₁ checkAlign).AllAcc Rd Wr P) : (m.storeAvx addr v ret₂ checkAlign).AllAcc Rd Wr Q := by
  unfold MachineData.storeAvx at h ⊢
  by_cases ha : (checkAlign && !isAligned w.bytes addr) = true
  · simp only [ha, ↓reduceIte, Kraken.Effects.AllAcc] at h
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h ⊢
    refine require_write_acc addr _ (by cases w <;> decide) (fun hw h1 => ?_) h
    cases hl : Mem.loadInt m.dmem addr w.bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some _ => rw [hl] at h1; exact hret _ (.trans (fun _ ha => storeInt_same _ hw ha) hm) h1

private theorem regOrMem_accm [Kraken.Labels] [AddressSize] {w : Width} (o : RegOrMem w)
    (p : Std.Rco Int64) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁).AllAcc Rd Wr P) : (o.interp m p ret₂).AllAcc Rd Wr Q :=
  regOrMem_acc o p (fun v m₁ hd => hret v m₁ (hd.trans hm)) h

private theorem set_accm [Kraken.Labels] [AddressSize] {w : Width} (d : Dst w) (v : w.type)
    (p : Std.Rco Int64) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, SameW Wr m₁ m0 → (ret₁ m₁).AllAcc Rd Wr P → (ret₂ m₁).AllAcc Rd Wr Q)
    (h : (m.set d v p ret₁).AllAcc Rd Wr P) : (m.set d v p ret₂).AllAcc Rd Wr Q :=
  set_acc d v p (fun m₁ hd => hret m₁ (hd.trans hm)) h

private theorem avxRegOrMem_accm [Kraken.Labels] [AddressSize] {w : AvxWidth} (o : AvxRegOrMem w)
    (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (o.interp m p ret₁ checkAlign).AllAcc Rd Wr P) : (o.interp m p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact loadAvx_accm hm _ w checkAlign hret h

private theorem avxShiftCount_accm [Kraken.Labels] [AddressSize] (c : AvxShiftCount)
    (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : Nat → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (c.interp m p ret₁ checkAlign).AllAcc Rd Wr P) : (c.interp m p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases c with
  | regOrMem rm =>
    exact avxRegOrMem_accm rm p checkAlign hm (fun v m₁ h1 h2 => hret (v.take 64).toNat m₁ h1 h2) h
  | imm8 _ => exact hret _ m hm h

private theorem interpLow_accm [Kraken.Labels] [AddressSize] {w : AvxWidth} (n : Width)
    (o : AvxRegOrMem w) (p : Std.Rco Int64) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : n.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (o.interpLow n m p ret₁).AllAcc Rd Wr P) : (o.interpLow n m p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact load_accm hm _ n hret h

private theorem interp64_accm [Kraken.Labels] [AddressSize] {w : AvxWidth} (o : AvxRegOrMem w)
    (p : Std.Rco Int64) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (o.interp64 m p ret₁).AllAcc Rd Wr P) : (o.interp64 m p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a => exact load_accm hm _ .W64 hret h

private theorem interpLowBytes_accm [Kraken.Labels] [AddressSize] {w : AvxWidth} (o : AvxRegOrMem w)
    (bytes : Nat) (p : Std.Rco Int64) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : BitVec (8 * bytes) → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (o.interpLowBytes bytes m p ret₁).AllAcc Rd Wr P) : (o.interpLowBytes bytes m p ret₂).AllAcc Rd Wr Q := by
  cases o with
  | avx r => exact hret _ m hm h
  | mem a =>
    unfold AvxRegOrMem.interpLowBytes at h ⊢
    refine require_read_acc _ _ (fun h1 => ?_) h
    cases hl : Mem.loadInt m.dmem ((a.interp m.regs p).zeroExtend 64) bytes with
    | none => rw [hl] at h1; exact False.elim h1
    | some v => rw [hl] at h1; exact hret _ m hm h1

private theorem foldr_accm {α β : Type} (l : List α)
    {f₁ f₂ : α → (β → MachineData → Effects) → β → MachineData → Effects}
    {k₁ k₂ : β → MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ v m₁, SameW Wr m₁ m0 → (k₁ v m₁).AllAcc Rd Wr P → (k₂ v m₁).AllAcc Rd Wr Q)
    (hf : ∀ i {g₁ g₂ : β → MachineData → Effects},
      (∀ v m₁, SameW Wr m₁ m0 → (g₁ v m₁).AllAcc Rd Wr P → (g₂ v m₁).AllAcc Rd Wr Q) →
      ∀ v m₁, SameW Wr m₁ m0 → (f₁ i g₁ v m₁).AllAcc Rd Wr P → (f₂ i g₂ v m₁).AllAcc Rd Wr Q) :
    ∀ v m₁, SameW Wr m₁ m0 → (l.foldr f₁ k₁ v m₁).AllAcc Rd Wr P → (l.foldr f₂ k₂ v m₁).AllAcc Rd Wr Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

private theorem foldr_accm' {α : Type} (l : List α)
    {f₁ f₂ : α → (MachineData → Effects) → MachineData → Effects}
    {k₁ k₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hk : ∀ m₁, SameW Wr m₁ m0 → (k₁ m₁).AllAcc Rd Wr P → (k₂ m₁).AllAcc Rd Wr Q)
    (hf : ∀ i {g₁ g₂ : MachineData → Effects},
      (∀ m₁, SameW Wr m₁ m0 → (g₁ m₁).AllAcc Rd Wr P → (g₂ m₁).AllAcc Rd Wr Q) →
      ∀ m₁, SameW Wr m₁ m0 → (f₁ i g₁ m₁).AllAcc Rd Wr P → (f₂ i g₂ m₁).AllAcc Rd Wr Q) :
    ∀ m₁, SameW Wr m₁ m0 → (l.foldr f₁ k₁ m₁).AllAcc Rd Wr P → (l.foldr f₂ k₂ m₁).AllAcc Rd Wr Q := by
  induction l with
  | nil => exact hk
  | cons i is ih => exact hf i ih

private theorem loadMasked_accm {m : MachineData} (hm : SameW Wr m m0) (addr : BitVec 64) (n : Width)
    {w : AvxWidth} (mask : BitVec w.bits)
    {ret₁ ret₂ : w.type → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ v m₁, SameW Wr m₁ m0 → (ret₁ v m₁).AllAcc Rd Wr P → (ret₂ v m₁).AllAcc Rd Wr Q)
    (h : (m.loadMasked addr n mask ret₁).AllAcc Rd Wr P) : (m.loadMasked addr n mask ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.loadMasked at h ⊢
  exact foldr_accm _ hret (fun _ _ _ hg _ _ h1 h2 =>
    ite_acc (fun h3 => load_accm h1 _ n (fun _ _ h4 h5 => hg _ _ h4 h5) h3)
      (fun h3 => hg _ _ h1 h3) h2) _ _ hm h

private theorem storeMasked_accm {m : MachineData} (hm : SameW Wr m m0) (addr : BitVec 64) (n : Width)
    {w : AvxWidth} (mask v : BitVec w.bits)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, SameW Wr m₁ m0 → (ret₁ m₁).AllAcc Rd Wr P → (ret₂ m₁).AllAcc Rd Wr Q)
    (h : (m.storeMasked addr n mask v ret₁).AllAcc Rd Wr P) : (m.storeMasked addr n mask v ret₂).AllAcc Rd Wr Q := by
  unfold MachineData.storeMasked at h ⊢
  refine foldr_accm' _ hret ?_ _ hm h
  intro _ _ _ hg _ h1 h2
  exact ite_acc (fun h3 => store_accm h1 _ _ (fun _ h4 h5 => hg _ h4 h5) h3)
    (fun h3 => hg _ h1 h3) h2

private theorem setAvx_accm [Kraken.Labels] [AddressSize] {w : AvxWidth} (d : AvxDst w) (v : w.type)
    (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, SameW Wr m₁ m0 → (ret₁ m₁).AllAcc Rd Wr P → (ret₂ m₁).AllAcc Rd Wr Q)
    (h : (m.setAvx d v p ret₁ checkAlign).AllAcc Rd Wr P) : (m.setAvx d v p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvx, MachineData.setAvxReg] at h ⊢
    exact hret _ hm h
  | mem a => exact storeAvx_accm hm _ v checkAlign hret h

private theorem setAvxLegacy_accm [Kraken.Labels] [AddressSize] {w : AvxWidth} (d : AvxDst w)
    (v : w.type) (p : Std.Rco Int64) (checkAlign : Bool) {m : MachineData} (hm : SameW Wr m m0)
    {ret₁ ret₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ m₁, SameW Wr m₁ m0 → (ret₁ m₁).AllAcc Rd Wr P → (ret₂ m₁).AllAcc Rd Wr Q)
    (h : (m.setAvxLegacy d v p ret₁ checkAlign).AllAcc Rd Wr P) :
    (m.setAvxLegacy d v p ret₂ checkAlign).AllAcc Rd Wr Q := by
  cases d with
  | avx r =>
    dsimp only [MachineData.setAvxLegacy, MachineData.setAvxLegacyReg] at h ⊢
    exact hret _ hm h
  | mem a => exact storeAvx_accm hm _ v checkAlign hret h

-- As `Elf.X64.Frame`'s `avxOperation_interp_frame`: a failed alternative on a 512-bit operation evaluates `2 ^ 512`.
set_option exponentiation.threshold 600 in
/-- An AVX instruction keeps memory outside `Wr`. -/
private theorem avxOperation_acc [Kraken.Labels] [AddressSize] {w : AvxWidth}
    (op : AvxOperation w) (p : Std.Rco Int64) {m : MachineData} (hm : SameW Wr m m0)
    {next₁ next₂ : MachineData → Effects} {P Q : MachineState → Prop}
    (hnext : ∀ m₁, SameW Wr m₁ m0 → (next₁ m₁).AllAcc Rd Wr P → (next₂ m₁).AllAcc Rd Wr Q)
    (h : (op.interp p m next₁).AllAcc Rd Wr P) : (op.interp p m next₂).AllAcc Rd Wr Q := by
  cases op
  all_goals
    dsimp only [AvxOperation.interp, MachineData.setAvxReg, MachineData.setAvxLegacyReg,
      MachineData.setReg] at h ⊢
    repeat
      first
      | with_reducible exact setAvx_accm _ _ p _ hm hnext h
      | with_reducible exact setAvxLegacy_accm _ _ p _ hm hnext h
      | with_reducible exact set_accm _ _ p hm hnext h
      | with_reducible exact store_accm hm _ _ hnext h
      | with_reducible exact storeMasked_accm hm _ _ _ _ hnext h
      | (with_reducible refine avxRegOrMem_accm _ p _ hm ?_ h; intro _ _ hm h)
      | (with_reducible refine avxShiftCount_accm _ p _ hm ?_ h; intro _ _ hm h)
      | (with_reducible refine regOrMem_accm _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interpLow_accm _ _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interp64_accm _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine interpLowBytes_accm _ _ p hm ?_ h; intro _ _ hm h)
      | (with_reducible refine load_accm hm _ _ ?_ h; intro _ _ hm h)
      | (with_reducible refine loadMasked_accm hm _ _ _ ?_ h; intro _ _ hm h)
    first
    | done
    | exact hnext _ hm h

end

/-! ### A step -/

private theorem directive_acc [Kraken.Labels] (d : Directive) (p : Std.Rco Int64) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    {P Q : MachineState → Prop}
    (hnext : ∀ m₁, SameW Wr m₁ m → (next₁ m₁).AllAcc Rd Wr P → (next₂ m₁).AllAcc Rd Wr Q)
    (hjmp : ∀ a m₁, SameW Wr m₁ m → (jmp₁ a m₁).AllAcc Rd Wr P → (jmp₂ a m₁).AllAcc Rd Wr Q)
    (h : (d.interp m p next₁ jmp₁).AllAcc Rd Wr P) : (d.interp m p next₂ jmp₂).AllAcc Rd Wr Q := by
  cases d with
  | label _ => exact hnext _ (.of rfl) h
  | instr i =>
    unfold Directive.interp Instr.interp at h ⊢
    simp only [Kraken.Effects.AllAcc] at h ⊢
    cases i with
    | regular addr_sz op_sz op =>
      letI : AddressSize := ⟨addr_sz⟩
      exact operation_acc op p hnext hjmp h
    | avx addr_sz op_sz op =>
      letI : AddressSize := ⟨addr_sz⟩
      exact avxOperation_acc op p (.of rfl) hnext h
  | byteArray bs =>
    unfold Directive.interp at h ⊢
    by_cases he : bs.isEmpty = true
    · simp only [he, ↓reduceIte] at h ⊢; exact hnext _ (.of rfl) h
    · simp only [he, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllAcc] at h
  | word n _ =>
    cases n with
    | zero => exact hnext _ (.of rfl) h
    | succ _ => exact False.elim h
  | align a pad =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i ha
      simp only [ha, ↓reduceIte]
      exact hnext _ (.of rfl) h
    · rename_i ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hp
        simp only [hp, ↓reduceIte]
        exact hnext _ (.of rfl) h
      · rename_i hp
        simp only [hp, Bool.false_eq_true, ↓reduceIte]
        cases pad with
        | none => exact False.elim h
        | some b =>
          dsimp only at h ⊢
          split at h
          · rename_i hb
            simp only [hb, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
            exact hnext _ (.of rfl) h
          · exact False.elim h
  | nop _ =>
    dsimp only [Directive.interp, Kraken.Effects.AllAcc] at h ⊢
    exact hnext _ (.of rfl) h
  | nops n =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i hn
      simp only [hn, ↓reduceIte]
      exact hnext _ (.of rfl) h
    · rename_i hn
      simp only [hn, Bool.false_eq_true, ↓reduceIte, Kraken.Effects.AllAcc] at h ⊢
      exact hnext _ (.of rfl) h

private theorem directives_acc [Kraken.Labels] (ds : List (Kraken.Sized Directive)) (pc : Int64) {m : MachineData}
    {ret₁ ret₂ : Int64 → MachineData → Effects} {P Q : MachineState → Prop}
    (hret : ∀ a m₁, SameW Wr m₁ m → (ret₁ a m₁).AllAcc Rd Wr P → (ret₂ a m₁).AllAcc Rd Wr Q)
    (h : (Directives.interp ds m pc ret₁).AllAcc Rd Wr P) :
    (Directives.interp ds m pc ret₂).AllAcc Rd Wr Q := by
  induction ds generalizing pc m with
  | nil => exact hret pc m (.of rfl) h
  | cons hd tl ih =>
    unfold Directives.interp at h ⊢
    exact directive_acc hd.directive ⟨pc, pc + .ofNat hd.size⟩
      (fun m₁ h1 h' => ih (pc + .ofNat hd.size) (fun a m₂ h2 => hret a m₂ (h2.trans h1)) h') hret h

/-- **A step that writes only `Wr` leaves every other byte as it was**, mapped or not. -/
theorem step1Acc_frame [Host] {s : MachineState} {P : MachineState → Prop}
    (h : Sym.step1Acc Rd Wr Host.exe s P) :
    Sym.step1Acc Rd Wr Host.exe s fun s' => P s' ∧ SameOutside s.data.dmem s'.data.dmem Wr := by
  unfold Sym.step1Acc Executable.step at h ⊢
  exact directives_acc _ s.pc (ret₁ := fun pc s => .done ⟨s, pc⟩) (ret₂ := fun pc s => .done ⟨s, pc⟩)
    (fun _ _ h1 h' => ⟨h', h1⟩) h

end

end

end NativeRustcX64

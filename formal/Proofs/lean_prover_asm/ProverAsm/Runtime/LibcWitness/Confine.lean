module

public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Elf.X64.Sym.VecMem
import all Kraken.Mem

/-!
# A confined step changes only what it may write

`step1In` asks that each access of an instruction is in its footprint. It does not say in words that a byte outside
the write set keeps its value. `step1In_frame` says it, for a host whose program has only the instructions of `plainOp`
(a check that evaluates): each store goes through Kraken's `require_write_access`, whose span is in the write set, and
through no other way. Mapped bytes stay mapped.

`atomicAt_frame`: on such a host an atomic access, a load or a `lock`-prefixed instruction, changes only its word.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime
open Kraken.X64 (Operation)

public section

/-- `d'` is `d` but for bytes of `Wr`, and each byte mapped in `d` is mapped in `d'`. -/
@[expose] def Fr (Wr : BitVec 64 → Prop) (d d' : DataMem) : Prop := SameOutside d d' Wr ∧ Kept d d'

theorem Fr.refl (Wr : BitVec 64 → Prop) (d : DataMem) : Fr Wr d d := ⟨fun _ _ => rfl, fun _ h => h⟩

theorem Fr.trans {Wr : BitVec 64 → Prop} {d d' d'' : DataMem} (h : Fr Wr d d') (h' : Fr Wr d' d'') : Fr Wr d d'' :=
  ⟨fun p hp => (h'.1 p hp).trans (h.1 p hp), fun p hp => h'.2 p (h.2 p hp)⟩

/-! ## One access -/

theorem get?_storeInt_out {d : DataMem} {a p : BitVec 64} {n : Nat} (v : Int) (hn : n ≤ 2 ^ 64)
    (h : n ≤ (p - a).toNat) : (Mem.storeInt d a n v).get? p = d.get? p := by
  unfold Mem.storeInt
  rw [NativeRustcX64.Sym.get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; exact hn), Int.toBytes_length]
  exact ite_eq_right (by omega)

theorem isSome_storeInt {d : DataMem} (a : BitVec 64) {p : BitVec 64} {n : Nat} (v : Int) (hn : n ≤ 2 ^ 64)
    (h : (d.get? p).isSome) : ((Mem.storeInt d a n v).get? p).isSome := by
  by_cases hp : (p - a).toNat < n
  · unfold Mem.storeInt
    rw [NativeRustcX64.Sym.get?_storeBytes _ _ _ _ (by rw [Int.toBytes_length]; exact hn), Int.toBytes_length,
      ite_eq_left hp, List.getElem?_eq_getElem (by rw [Int.toBytes_length]; exact hp)]
    rfl
  · rw [get?_storeInt_out v hn (by omega)]
    exact h

section
variable {Rd Wr : BitVec 64 → Prop} {P Q : MachineState → Prop}

theorem read_fr (a : BitVec 64) (n : UInt64) {ok₁ ok₂ : Unit → Effects}
    (hok : AllIn Rd Wr P (ok₁ ()) → AllIn Rd Wr Q (ok₂ ()))
    (h : AllIn Rd Wr P (Kraken.require_access Kraken.Effects.require_read_access a n ok₁)) :
    AllIn Rd Wr Q (Kraken.require_access Kraken.Effects.require_read_access a n ok₂) := by
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  by_cases hle : a.toFin.castSucc.val + n.toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte] at h ⊢
    exact ⟨h.1, hok h.2⟩
  · simp only [hle, ↓reduceDIte] at h ⊢
    exact ⟨h.1, h.2.1, hok h.2.2⟩

/-- A store's request puts its bytes in the write set, whether it wraps around or not. -/
theorem write_fr (a : BitVec 64) {n : Nat} (hn : n ≤ 8) {ok₁ ok₂ : Unit → Effects}
    (hok : (∀ q, InRange a n q → Wr q) → AllIn Rd Wr P (ok₁ ()) → AllIn Rd Wr Q (ok₂ ()))
    (h : AllIn Rd Wr P (Kraken.require_access Kraken.Effects.require_write_access a (UInt64.ofNat n) ok₁)) :
    AllIn Rd Wr Q (Kraken.require_access Kraken.Effects.require_write_access a (UInt64.ofNat n) ok₂) := by
  have hz : UInt64.size = 2 ^ 64 := rfl
  have h8 : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  unfold Kraken.require_access at h ⊢
  dsimp only at h ⊢
  have ha := a.isLt
  by_cases hle : a.toFin.castSucc.val + (UInt64.ofNat n).toNat ≤ UInt64.size
  · simp only [hle, ↓reduceDIte] at h ⊢
    refine ⟨h.1, hok (fun q hq => h.1 q ?_ ?_) h.2⟩ <;>
    · simp only [Fin.val_castSucc, BitVec.val_toFin, h8, hz] at hle ⊢
      unfold InRange at hq
      rw [BitVec.toNat_sub] at hq
      have := q.isLt
      omega
  · simp only [hle, ↓reduceDIte] at h ⊢
    refine ⟨h.1, h.2.1, hok (fun q hq => ?_) h.2.2⟩
    simp only [Fin.val_castSucc, BitVec.val_toFin, h8, hz] at hle
    unfold InRange at hq
    rw [BitVec.toNat_sub] at hq
    have := q.isLt
    by_cases hq' : a.toNat ≤ q.toNat
    · refine h.1 q ?_ ?_
      · simpa only [Fin.val_castSucc, BitVec.val_toFin] using hq'
      · simp only [Fin.val_last, hz]
        exact this
    · refine h.2.1 q (Nat.zero_le _) ?_
      simp only [Fin.val_castSucc, BitVec.val_toFin, h8, hz]
      omega

theorem load_fr {m : MachineData} (a : BitVec 64) (w : Width) {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v, AllIn Rd Wr P (ret₁ v m) → AllIn Rd Wr Q (ret₂ v m))
    (h : AllIn Rd Wr P (m.load a w ret₁)) : AllIn Rd Wr Q (m.load a w ret₂) := by
  unfold MachineData.load at h ⊢
  refine read_fr a _ (fun h1 => ?_) h
  cases hl : Mem.loadInt m.dmem a w.bytes with
  | none => rw [hl] at h1; exact h1.elim
  | some v => rw [hl] at h1; exact hret _ h1

theorem store_fr {m : MachineData} (a : BitVec 64) {w : Width} (v : w.type) {ret₁ ret₂ : MachineData → Effects}
    (hret : ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → AllIn Rd Wr P (ret₁ m₁) → AllIn Rd Wr Q (ret₂ m₁))
    (h : AllIn Rd Wr P (m.store a v ret₁)) : AllIn Rd Wr Q (m.store a v ret₂) := by
  have hw : w.bytes ≤ 8 := by cases w <;> decide
  unfold MachineData.store at h ⊢
  refine write_fr a hw (fun hW h1 => ?_) h
  cases hl : Mem.loadInt m.dmem a w.bytes with
  | none => rw [hl] at h1; exact h1.elim
  | some _ =>
    rw [hl] at h1
    exact hret _ ⟨fun p hp => get?_storeInt_out _ (by omega) (Nat.le_of_not_lt fun hr => hp (hW p hr)),
      fun p hp => isSome_storeInt a _ (by omega) hp⟩ h1

/-- An atomic read-modify-write changes only its word. -/
theorem rmw_fr {m : MachineData} (a : BitVec 64) (w : Width) (op : w.type → Option w.type)
    {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v, ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → SameOutside m.dmem m₁.dmem (InRange a w.bytes) →
      AllIn Rd Wr P (ret₁ v m₁) → AllIn Rd Wr Q (ret₂ v m₁))
    (h : AllIn Rd Wr P (m.rmw a w op ret₁)) : AllIn Rd Wr Q (m.rmw a w op ret₂) := by
  have hw : w.bytes ≤ 8 := by cases w <;> decide
  unfold MachineData.rmw Kraken.Effects.rmw at h ⊢
  refine read_fr a _ (fun h1 => ?_) h
  refine write_fr a hw (fun hW h2 => ?_) h1
  cases hl : Mem.loadInt m.dmem a w.bytes with
  | none => rw [hl] at h2; exact h2.elim
  | some i =>
    rw [hl] at h2
    dsimp only at h2 ⊢
    cases hop : op (BitVec.ofInt w.bits i) with
    | none =>
      rw [hop] at h2
      exact hret _ _ (Fr.refl _ _) (fun _ _ => rfl) h2
    | some v =>
      rw [hop] at h2
      exact hret _ _ ⟨fun p hp => get?_storeInt_out _ (by omega) (Nat.le_of_not_lt fun hr => hp (hW p hr)),
        fun p hp => isSome_storeInt a _ (by omega) hp⟩
        (fun p hp => get?_storeInt_out _ (by omega) (Nat.le_of_not_lt hp)) h2

theorem choice_fr {α : Type} [Kraken.NondetSupportingType α] {c : Prop} [Decidable c] {a : α} {k₁ k₂ : α → Effects}
    (hk : ∀ v, AllIn Rd Wr P (k₁ v) → AllIn Rd Wr Q (k₂ v))
    (h : AllIn Rd Wr P (if c then k₁ a else .undefined k₁)) : AllIn Rd Wr Q (if c then k₂ a else .undefined k₂) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h ⊢
    exact hk a h
  · rw [ite_eq_right hc] at h ⊢
    exact fun v => hk v (h v)

section
variable [Kraken.Labels] [AddressSize]

theorem regOrMem_fr {w : Width} (o : RegOrMem w) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v, AllIn Rd Wr P (ret₁ v m) → AllIn Rd Wr Q (ret₂ v m))
    (h : AllIn Rd Wr P (o.interp m p ret₁)) : AllIn Rd Wr Q (o.interp m p ret₂) := by
  cases o with
  | reg _ => exact hret _ h
  | mem _ => exact load_fr _ w hret h

theorem operand_fr {w : Width} (o : Operand w) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v, AllIn Rd Wr P (ret₁ v m) → AllIn Rd Wr Q (ret₂ v m))
    (h : AllIn Rd Wr P (o.interp m p ret₁)) : AllIn Rd Wr Q (o.interp m p ret₂) := by
  cases o with
  | regOrMem rm => exact regOrMem_fr rm p hret h
  | imm _ => exact hret _ h

theorem relRegOrMem_fr (o : RelRegOrMem) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : BitVec 64 → MachineData → Effects}
    (hret : ∀ v, AllIn Rd Wr P (ret₁ v m) → AllIn Rd Wr Q (ret₂ v m))
    (h : AllIn Rd Wr P (o.interp m p ret₁)) : AllIn Rd Wr Q (o.interp m p ret₂) := by
  cases o with
  | rel _ => exact hret _ h
  | reg _ => exact hret _ h
  | mem _ => exact load_fr _ .W64 hret h

theorem set_fr {w : Width} (d : Dst w) (v : w.type) (p : Std.Rco Int64) {m : MachineData}
    {ret₁ ret₂ : MachineData → Effects}
    (hret : ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → AllIn Rd Wr P (ret₁ m₁) → AllIn Rd Wr Q (ret₂ m₁))
    (h : AllIn Rd Wr P (m.set d v p ret₁)) : AllIn Rd Wr Q (m.set d v p ret₂) := by
  cases d with
  | reg _ => exact hret _ (Fr.refl _ _) h
  | mem _ => exact store_fr _ v hret h

end

/-! ## One instruction -/

/-- The operations of the witness host's program and of its job. -/
@[expose] def plainOp {w : Width} : Operation w → Bool
  | .mov _ _ | .movzx _ _ | .lea _ _ | .add _ _ | .sub _ _ | .inc _ | .cmp _ _ | .mul _ | .imul _ _ _ | .test _ _
  | .or _ _ | .xor _ _ | .shl _ _ | .shr _ _ | .cmovcc _ _ _ | .jcc _ _ | .jmp _ | .call _ | .ret | .lock _ _ => true
  | _ => false

/-- A directive whose instruction, if it is one, is of `plainOp`. -/
@[expose] def plain : Directive → Bool
  | .instr (.regular _ _ op) => plainOp op
  | .instr _ => false
  | _ => true

theorem op_fr [Kraken.Labels] [AddressSize] {w : Width} (op : Operation w) (hp : plainOp op = true)
    (p : Std.Rco Int64) {m : MachineData} {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    (hnext : ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → AllIn Rd Wr P (next₁ m₁) → AllIn Rd Wr Q (next₂ m₁))
    (hjmp : ∀ a, ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → AllIn Rd Wr P (jmp₁ a m₁) → AllIn Rd Wr Q (jmp₂ a m₁))
    (h : AllIn Rd Wr P (op.interp p m next₁ jmp₁)) : AllIn Rd Wr Q (op.interp p m next₂ jmp₂) := by
  cases op with
  | mov dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact operand_fr src p (fun v => set_fr dst v p hnext) h
  | movzx dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_fr src p (fun v => set_fr dst _ p hnext) h
  | cmovcc cc dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_fr src p (fun _ h1 => hnext _ (Fr.refl _ _) h1) h
  | lea dst src =>
    dsimp only [Operation.interp] at h ⊢
    exact hnext _ (Fr.refl _ _) h
  | add dst src | sub dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine operand_fr src p (fun _ h1 => ?_) h
    refine regOrMem_fr dst p (fun _ h2 => ?_) h1
    exact set_fr dst _ p hnext h2
  | inc dst =>
    dsimp only [Operation.interp] at h ⊢
    exact regOrMem_fr dst p (fun _ h1 => set_fr dst _ p hnext h1) h
  | cmp a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_fr a p (fun _ h1 => ?_) h
    exact operand_fr b p (fun _ h2 => hnext _ (Fr.refl _ _) h2) h1
  | mul src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_fr src p (fun _ h1 => ?_) h
    intro sf zf af pf
    have h2 := h1 sf zf af pf
    cases w <;> exact hnext _ (Fr.refl _ _) h2
  | imul dst src1 src2 =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_fr src1 p (fun _ h1 => ?_) h
    refine operand_fr src2 p (fun _ h2 => ?_) h1
    refine set_fr _ _ p (fun _ hf h3 => ?_) h2
    intro sf zf af pf
    exact hnext _ hf (h3 sf zf af pf)
  | test a b =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_fr a p (fun _ h1 => ?_) h
    refine operand_fr b p (fun _ h2 => ?_) h1
    intro af
    exact hnext _ (Fr.refl _ _) (h2 af)
  | or dst src | xor dst src =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_fr dst p (fun _ h1 => ?_) h
    refine operand_fr src p (fun _ h2 => ?_) h1
    intro af
    exact set_fr dst _ p hnext (h2 af)
  | shl dst count | shr dst count =>
    dsimp only [Operation.interp] at h ⊢
    refine regOrMem_fr dst p (fun _ h1 => ?_) h
    by_cases hc : (count.interpMasked m p w == 0) = true
    · simp only [hc, ↓reduceIte] at h1 ⊢
      exact set_fr dst _ p hnext h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      intro af
      refine choice_fr (fun _ h2 => ?_) (h1 af)
      refine choice_fr (fun _ h3 => ?_) h2
      exact set_fr dst _ p hnext h3
  | jcc cc l =>
    dsimp only [Operation.interp] at h ⊢
    by_cases hc : cc.interp m.status = true
    · simp only [hc, ↓reduceIte] at h ⊢
      exact hjmp _ _ (Fr.refl _ _) h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact hnext _ (Fr.refl _ _) h
  | jmp tgt =>
    dsimp only [Operation.interp] at h ⊢
    exact relRegOrMem_fr tgt p (fun _ h1 => hjmp _ _ (Fr.refl _ _) h1) h
  | call tgt =>
    dsimp only [Operation.interp] at h ⊢
    refine relRegOrMem_fr tgt p (fun _ h1 => ?_) h
    exact store_fr _ _ (hjmp _) h1
  | ret =>
    dsimp only [Operation.interp] at h ⊢
    exact load_fr _ .W64 (fun _ h1 => hjmp _ _ (Fr.refl _ _) h1) h
  | lock op a =>
    cases op <;> dsimp only [Operation.interp] at h ⊢ <;>
    refine rmw_fr _ w _ (fun old _ hf _ h1 => ?_) h
    all_goals first
      | exact hnext _ hf h1
      | (by_cases hc : (old == m.regs.get (.low .rax w)) = true
         · simp only [hc, ↓reduceIte] at h1 ⊢
           exact hnext _ hf h1
         · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
           exact hnext _ hf h1)
  | _ => simp [plainOp] at hp

theorem directive_fr [Kraken.Labels] (d : Directive) (hp : plain d = true) (p : Std.Rco Int64) {m : MachineData}
    {next₁ next₂ : MachineData → Effects} {jmp₁ jmp₂ : Int64 → MachineData → Effects}
    (hnext : ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → AllIn Rd Wr P (next₁ m₁) → AllIn Rd Wr Q (next₂ m₁))
    (hjmp : ∀ a, ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → AllIn Rd Wr P (jmp₁ a m₁) → AllIn Rd Wr Q (jmp₂ a m₁))
    (h : AllIn Rd Wr P (d.interp m p next₁ jmp₁)) : AllIn Rd Wr Q (d.interp m p next₂ jmp₂) := by
  have hn := hnext m (Fr.refl _ _)
  cases d with
  | instr i =>
    cases i with
    | avx _ _ _ => simp [plain] at hp
    | regular addr_sz op_sz op =>
      unfold Directive.interp Instr.interp at h ⊢
      simp only [AllIn] at h ⊢
      letI : AddressSize := ⟨addr_sz⟩
      exact op_fr op hp p hnext hjmp h
  | label _ => exact hn h
  | byteArray bs =>
    dsimp only [Directive.interp] at h ⊢
    by_cases he : bs.isEmpty = true
    · simp only [he, ↓reduceIte] at h ⊢; exact hn h
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact h.elim
  | word n _ =>
    dsimp only [Directive.interp] at h ⊢
    by_cases he : (n == 0) = true
    · simp only [he, ↓reduceIte] at h ⊢; exact hn h
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h; exact h.elim
  | align a pad =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i ha
      simp only [ha, ↓reduceIte]
      exact hn h
    · rename_i ha
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      split at h
      · rename_i hp'
        simp only [hp', ↓reduceIte]
        exact hn h
      · rename_i hp'
        simp only [hp', Bool.false_eq_true, ↓reduceIte]
        cases pad with
        | none => exact h.elim
        | some b =>
          dsimp only at h ⊢
          split at h
          · rename_i hb
            simp only [hb, ↓reduceIte, AllIn] at h ⊢
            exact hn h
          · exact h.elim
  | nop _ =>
    dsimp only [Directive.interp, AllIn] at h ⊢
    exact hn h
  | nops n =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i hb
      simp only [hb, ↓reduceIte]
      exact hn h
    · rename_i hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte, AllIn] at h ⊢
      exact hn h

theorem directives_fr [Kraken.Labels] (ds : List (Kraken.Sized Directive)) (hp : ∀ sd ∈ ds, plain sd.directive = true)
    (pc : Int64) {m : MachineData} {ret₁ ret₂ : Int64 → MachineData → Effects}
    (hret : ∀ a, ∀ m₁ : MachineData, Fr Wr m.dmem m₁.dmem → AllIn Rd Wr P (ret₁ a m₁) → AllIn Rd Wr Q (ret₂ a m₁))
    (h : AllIn Rd Wr P (Directives.interp ds m pc ret₁)) : AllIn Rd Wr Q (Directives.interp ds m pc ret₂) := by
  induction ds generalizing pc m with
  | nil => exact hret pc m (Fr.refl _ _) h
  | cons hd tl ih =>
    simp only [Directives.interp] at h ⊢
    exact directive_fr hd.directive (hp hd List.mem_cons_self) _
      (fun m₁ h1 h' => ih (fun sd hsd => hp sd (List.mem_cons_of_mem _ hsd)) _
        (fun a m₂ h2 => hret a m₂ (h1.trans h2)) h') hret h

end

/-! ## One step of the host -/

theorem allIn_all {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {e : Effects} (h : AllIn Rd Wr P e) : e.All P := by
  induction e with
  | done a => exact h
  | undefined _ ih => exact fun v ↦ ih v (h v)
  | require_read_access _ _ ih => exact ih () h.2
  | require_write_access _ _ ih => exact ih () h.2
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

theorem all_allIn {P : MachineState → Prop} {e : Effects} (h : e.All P) :
    AllIn (fun _ ↦ True) (fun _ ↦ True) P e := by
  induction e with
  | done a => exact h
  | undefined _ ih => exact fun v ↦ ih v (h v)
  | require_read_access _ _ ih => exact ⟨fun _ _ _ ↦ trivial, ih () h⟩
  | require_write_access _ _ ih => exact ⟨fun _ _ _ ↦ trivial, ih () h⟩
  | require_exec_access _ _ ih => exact ih () h
  | _ => exact h.elim

section
variable [Host] {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop} {s : MachineState}

/-- **A confined step changes only what it may write**, and keeps mapped bytes mapped. -/
theorem step1In_frame (hall : Host.prog.all plain = true) (h : step1In Host.exe Rd Wr s P) :
    step1 Host.exe s fun s' => P s' ∧ Fr Wr s.data.dmem s'.data.dmem := by
  refine allIn_all (Rd := Rd) (Wr := Wr) ?_
  unfold step1In Executable.step at h
  unfold Executable.step
  dsimp only at h ⊢
  refine directives_fr (P := P) (Q := fun s' => P s' ∧ Fr Wr s.data.dmem s'.data.dmem) (ret₁ := fun pc s => .done ⟨s, pc⟩)
    (ret₂ := fun pc s => .done ⟨s, pc⟩) _ (fun sd hsd => ?_) s.pc (fun a m₁ hf h' => ⟨h', hf⟩) h
  obtain ⟨i, rfl, -⟩ := Kraken.Program.mem_directivesAtAddress (layout := Host.layout) Host.prog hsd
  exact List.all_eq_true.mp hall _ (List.getElem_mem _)

/-- **An atomic access on the host changes only its word**: the host's program has no `xchg`, so the access is a load, or
an instruction with a `lock` prefix. -/
theorem atomicAt_frame (hall : Host.prog.all plain = true) {L : List (BitVec 64 × Nat)} (ha : AtomicAt Host.exe L s)
    (h : step1 Host.exe s P) : step1 Host.exe s fun s' => P s' ∧ ∃ a ∈ L,
      SameOutside s.data.dmem s'.data.dmem (InRange a.1 a.2) := by
  obtain ⟨m, pc⟩ := s
  obtain ⟨k, i, sz, hk, hsz, hpc, a, haL, hf⟩ := ha
  rw [Host.exe_getElem?] at hk
  obtain ⟨d, hd, hd'⟩ := Option.map_eq_some_iff.mp hk
  obtain ⟨rfl, rfl⟩ := Kraken.Sized.mk.inj hd'
  have hp : plain (.instr i) = true := List.all_eq_true.mp hall _ (List.mem_of_getElem? hd)
  dsimp only at hpc hf
  subst hpc
  have hz : ∀ ret : Int64 → MachineData → Effects,
      Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k) ret =
        Directives.interp [{directive := .instr i, size := Host.layout.size k}] m (Host.addrOf k) ret := fun ret =>
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd hsz) m ret
  replace h : (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k)
    (fun pc s => .done ⟨s, pc⟩)).All P := h
  show (Directives.interp (Host.exe.directivesAtAddress (Host.addrOf k)) m (Host.addrOf k)
    (fun pc s => .done ⟨s, pc⟩)).All _
  rw [hz] at h ⊢
  simp only [Directives.interp, Directive.interp] at h ⊢
  cases i with
  | avx _ _ _ => exact hf.elim
  | regular as ow op =>
    cases op with
    | mov dst src =>
      cases dst with
      | mem _ => cases src <;> exact hf.elim
      | reg r =>
        cases src with
        | imm _ => exact hf.elim
        | regOrMem rm =>
          cases rm with
          | reg _ => exact hf.elim
          | mem e =>
            simp only [Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set,
              Kraken.Effects.All] at h ⊢
            unfold MachineData.load at h ⊢
            rw [Kraken.Effects.All_require_read_access] at h ⊢
            generalize Mem.loadInt m.dmem _ ow.bytes = o at h ⊢
            cases o with
            | none => exact h.elim
            | some v => exact ⟨h, a, haL, fun _ _ => rfl⟩
    | lock op e =>
      obtain ⟨hw, he⟩ := hf
      have hs : ∀ m₁ : MachineData, SameOutside m.dmem m₁.dmem (InRange (operandAddr as e m.regs
          ⟨Host.addrOf k, Host.addrOf k + .ofNat (Host.layout.size k)⟩) ow.bytes) →
          SameOutside m.dmem m₁.dmem (InRange a.1 a.2) := fun m₁ h1 => by
        have he' : operandAddr as e m.regs ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ = a.1 := he
        rw [Host.addrOf_succ hd] at he'
        rw [← hw, ← he']; exact h1
      refine allIn_all (Rd := fun _ ↦ True) (Wr := fun _ ↦ True) ?_
      replace h := all_allIn h
      simp only [Instr.interp, AllIn] at h ⊢
      cases op <;> dsimp only [Operation.interp] at h ⊢ <;>
      refine rmw_fr _ ow _ (fun old _ _ hso h1 => ?_) h
      all_goals first
        | exact ⟨h1, a, haL, hs _ hso⟩
        | (by_cases hc : (old == m.regs.get (.low .rax ow)) = true
           · simp only [hc, ↓reduceIte] at h1 ⊢
             exact ⟨h1, a, haL, hs _ hso⟩
           · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
             exact ⟨h1, a, haL, hs _ hso⟩)
    | xchg dst _ => simp [plain, plainOp] at hp
    | _ => exact hf.elim

end

end

end ProverAsm.Runtime.LibcWitness

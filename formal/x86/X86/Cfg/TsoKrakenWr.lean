module

public import X86.Cfg.TsoKrakenSim
public import X86.Cfg.TsoState
public meta import Lean.Elab.Tactic
import all Kraken.Mem

/-!
# A step that does not fault stores only to data memory: its syntactic destination is mapped

`Wr K R e`: if `e` does not fault, every address in `R` is in `K`. An operation whose syntax names a memory
destination (`opMemDst`, `avxMemDst`) stores there on every path, and a store that does not fault found its bytes
mapped, so its destination's bytes are data memory of the state it ran from (`wr_opMemDst`, `wr_avxMemDst`, and
`push`, `call`, `pop`). `wr_auto` applies the rules construct by construct.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- If `e` does not fault, every address in `R` is in `K`. -/
def Wr (K : DataMem) (R : BitVec 64 → Prop) (e : Effects) : Prop := e.All (fun _ ↦ True) → ∀ q, R q → q ∈ K

section
variable {K : DataMem} {R : BitVec 64 → Prop}

theorem wr_fail {e : Effects} (h : ¬ e.All fun _ ↦ True) : Wr K R e := fun hT ↦ (h hT).elim

theorem wr_unimplemented (m : String) : Wr K R (.unimplemented m) := wr_fail id
theorem wr_gp_unaligned (a : BitVec 64) (n : Nat) : Wr K R (.gp_unaligned a n) := wr_fail id
theorem wr_divide_error : Wr K R .divide_error := wr_fail id
theorem wr_invalid_opcode : Wr K R .invalid_opcode := wr_fail id

theorem wr_undefined {α : Type} {inst : NondetSupportingType α} {k : α → Effects} (h : ∀ x, Wr K R (k x)) :
    Wr K R (@undefined α inst k) := fun hT ↦ h (NondetSupportingType.from_hash 0) (hT _)

theorem wr_ite {c : Prop} [Decidable c] {a b : Effects} (h1 : c → Wr K R a) (h2 : ¬ c → Wr K R b) :
    Wr K R (if c then a else b) := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact h1 hc
  · rw [ite_eq_right hc]
    exact h2 hc

theorem wr_exec {sp : Std.Rco Int64} {k : Unit → Effects} (h : Wr K R (k ())) : Wr K R (require_exec_access sp k) :=
  h

theorem wr_read {a : BitVec 64} {b : UInt64} {k : Unit → Effects} (h : Wr K R (k ())) :
    Wr K R (require_access require_read_access a b k) := fun hT ↦ by
  rw [Effects.All_require_read_access] at hT
  exact h hT

theorem wr_write {a : BitVec 64} {b : UInt64} {k : Unit → Effects} (h : Wr K R (k ())) :
    Wr K R (require_access require_write_access a b k) := fun hT ↦ by
  rw [Effects.All_require_write_access] at hT
  exact h hT

/-- A byte of a range whose load succeeded is mapped. -/
theorem mem_of_loadInt {d : DataMem} {a q : BitVec 64} {n : Nat} {i : Int} (h : Mem.loadInt d a n = some i)
    (hq : InRange a n q) : q ∈ d := by
  have hs := isSome_of_loadInt h _ hq
  have hq' : a + BitVec.ofNat 64 (q - a).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [hq', ExtHashMap.get?_eq_getElem?, ← ExtHashMap.mem_iff_isSome_getElem?] at hs
  exact hs

theorem wr_store {s : MachineData} (hK : ∀ q, q ∈ s.dmem ↔ q ∈ K) {a : BitVec 64} {w : Width} {v : w.type}
    {k : MachineData → Effects} (hR : ∀ q, R q → InRange a w.bytes q) : Wr K R (s.store a v k) := by
  intro hT q hq
  unfold MachineData.store at hT
  rw [Effects.All_require_write_access] at hT
  revert hT
  cases h : Mem.loadInt s.dmem a w.bytes with
  | none => exact fun hT ↦ hT.elim
  | some i => exact fun _ ↦ (hK q).mp (mem_of_loadInt h (hR q hq))

theorem wr_storeAvx {s : MachineData} (hK : ∀ q, q ∈ s.dmem ↔ q ∈ K) {a : BitVec 64} {w : AvxWidth} {v : w.type}
    {k : MachineData → Effects} {ca : Bool} (hR : ∀ q, R q → InRange a w.bytes q) :
    Wr K R (s.storeAvx a v k ca) := by
  unfold MachineData.storeAvx
  refine wr_ite (fun _ ↦ wr_gp_unaligned _ _) fun _ hT q hq ↦ ?_
  rw [Effects.All_require_write_access] at hT
  revert hT
  cases h : Mem.loadInt s.dmem a w.bytes with
  | none => exact fun hT ↦ hT.elim
  | some i => exact fun _ ↦ (hK q).mp (mem_of_loadInt h (hR q hq))

theorem wr_load {s : MachineData} {a : BitVec 64} {w : Width} {k : w.type → MachineData → Effects}
    (h : ∀ v, Wr K R (k v s)) : Wr K R (s.load a w k) := by
  intro hT
  unfold MachineData.load at hT
  rw [Effects.All_require_read_access] at hT
  revert hT
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact fun hT ↦ hT.elim
  | some i => exact fun hT ↦ h _ hT

theorem wr_loadAvx {s : MachineData} {a : BitVec 64} {w : AvxWidth} {k : w.type → MachineData → Effects}
    {ca : Bool} (h : ∀ v, Wr K R (k v s)) : Wr K R (s.loadAvx a w k ca) := by
  unfold MachineData.loadAvx
  refine wr_ite (fun _ ↦ wr_gp_unaligned _ _) fun _ hT ↦ ?_
  rw [Effects.All_require_read_access] at hT
  revert hT
  cases hl : Mem.loadInt s.dmem a w.bytes with
  | none => exact fun hT ↦ hT.elim
  | some i => exact fun hT ↦ h _ hT

section
variable [Labels] [AddressSize] {s : MachineData} {p : Std.Rco Int64}

omit [Labels] [AddressSize] in
theorem wr_reg {w : Width} {r : Reg w} {k : w.type → MachineData → Effects} (h : ∀ v, Wr K R (k v s)) :
    Wr K R (r.interp s p k) := h _

theorem wr_rm {w : Width} {o : RegOrMem w} {k : w.type → MachineData → Effects} (h : ∀ v, Wr K R (k v s)) :
    Wr K R (o.interp s p k) := by
  cases o with
  | reg r => exact h _
  | mem a => exact wr_load h

theorem wr_operand {w : Width} {o : Operand w} {k : w.type → MachineData → Effects} (h : ∀ v, Wr K R (k v s)) :
    Wr K R (o.interp s p k) := by
  cases o with
  | regOrMem o => exact wr_rm h
  | imm c => exact h _

theorem wr_avxRm {w : AvxWidth} {o : AvxRegOrMem w} {k : w.type → MachineData → Effects} {ca : Bool}
    (h : ∀ v, Wr K R (k v s)) : Wr K R (o.interp s p k ca) := by
  cases o with
  | avx r => exact h _
  | mem a => exact wr_loadAvx h

theorem wr_avxOperand {w : AvxWidth} {o : AvxOperand w} {k : w.type → MachineData → Effects} {ca : Bool}
    (h : ∀ v, Wr K R (k v s)) : Wr K R (o.interp s p k ca) := by
  cases o with
  | regOrMem o => exact wr_avxRm h

theorem wr_narrow {o : AvxRegOrMem .W128} {bits : Nat} {k : BitVec 128 → MachineData → Effects}
    (h : ∀ v, Wr K R (k v s)) : Wr K R (o.interpNarrow bits s p k) := by
  cases o with
  | avx r => exact h _
  | mem a =>
    dsimp only [AvxRegOrMem.interpNarrow]
    split <;> first | exact wr_load fun _ ↦ h _ | exact wr_loadAvx h

theorem wr_relRm {o : RelRegOrMem} {k : BitVec 64 → MachineData → Effects} (h : ∀ v, Wr K R (k v s)) :
    Wr K R (o.interp s p k) := by
  cases o with
  | rel c => exact h _
  | reg r => exact h _
  | mem a => exact wr_load h

omit [AddressSize] in
theorem wr_bitOffset {w : Width} {o : BitOffset w} {k : Nat → Effects} (h : ∀ n, Wr K R (k n)) :
    Wr K R (o.interp s p k) := by
  cases o with
  | reg r => exact h _
  | imm c => exact h _

theorem wr_set_mem {w : Width} {a : AddrExpr} {v : w.type} {k : MachineData → Effects}
    (hK : ∀ q, q ∈ s.dmem ↔ q ∈ K) (hR : ∀ q, R q → InRange ((a.interp s.regs p).zeroExtend 64) w.bytes q) :
    Wr K R (s.set (.mem a) v p k) := wr_store hK hR

theorem wr_setAvx_mem {w : AvxWidth} {a : AddrExpr} {v : w.type} {k : MachineData → Effects} {ca : Bool}
    (hK : ∀ q, q ∈ s.dmem ↔ q ∈ K) (hR : ∀ q, R q → InRange ((a.interp s.regs p).zeroExtend 64) w.bytes q) :
    Wr K R (s.setAvx (.mem a) v p k ca) := wr_storeAvx hK hR

theorem wr_setAvxLegacy_mem {w : AvxWidth} {a : AddrExpr} {v : w.type} {k : MachineData → Effects} {ca : Bool}
    (hK : ∀ q, q ∈ s.dmem ↔ q ∈ K) (hR : ∀ q, R q → InRange ((a.interp s.regs p).zeroExtend 64) w.bytes q) :
    Wr K R (s.setAvxLegacy (.mem a) v p k ca) := wr_storeAvx hK hR

end

end

end

open Lean Elab Tactic Meta in
/-- `wr_step`: the rule of this module for the head of a `Wr` goal's effects; at the destination's store, its
bytes are closed by definitional unfolding. -/
elab "wr_step" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOfArity ``Wr 3 do throwError "wr_step: not a Wr goal"
  let e := tgt.getAppArgs[2]!.headBeta
  let some n := e.getAppFn.constName? | throwError "wr_step: unexpected head {e}"
  let t ← if n == ``MachineData.store then `(tactic| exact wr_store (fun _ ↦ Iff.rfl) fun _ h ↦ h)
    else if n == ``MachineData.storeAvx then `(tactic| exact wr_storeAvx (fun _ ↦ Iff.rfl) fun _ h ↦ h)
    else if n == ``MachineData.set then `(tactic| exact wr_set_mem (fun _ ↦ Iff.rfl) fun _ h ↦ h)
    else if n == ``MachineData.setAvx then `(tactic| exact wr_setAvx_mem (fun _ ↦ Iff.rfl) fun _ h ↦ h)
    else if n == ``MachineData.setAvxLegacy then `(tactic| exact wr_setAvxLegacy_mem (fun _ ↦ Iff.rfl) fun _ h ↦ h)
    else if n == ``MachineData.load then `(tactic| (refine wr_load fun _ ↦ ?_; try dsimp only))
    else if n == ``MachineData.loadAvx then `(tactic| (refine wr_loadAvx fun _ ↦ ?_; try dsimp only))
    else if n == ``Reg.interp then `(tactic| (refine wr_reg fun _ ↦ ?_; try dsimp only))
    else if n == ``RegOrMem.interp then `(tactic| (refine wr_rm fun _ ↦ ?_; try dsimp only))
    else if n == ``Operand.interp then `(tactic| (refine wr_operand fun _ ↦ ?_; try dsimp only))
    else if n == ``AvxRegOrMem.interp then `(tactic| (refine wr_avxRm fun _ ↦ ?_; try dsimp only))
    else if n == ``AvxOperand.interp then `(tactic| (refine wr_avxOperand fun _ ↦ ?_; try dsimp only))
    else if n == ``AvxRegOrMem.interpNarrow then `(tactic| (refine wr_narrow fun _ ↦ ?_; try dsimp only))
    else if n == ``RelRegOrMem.interp then `(tactic| (refine wr_relRm fun _ ↦ ?_; try dsimp only))
    else if n == ``BitOffset.interp then `(tactic| (refine wr_bitOffset fun _ ↦ ?_; try dsimp only))
    else if n == ``Effects.undefined then `(tactic| (refine wr_undefined fun _ ↦ ?_; try dsimp only))
    else if n == ``ite then `(tactic| refine wr_ite (fun _ ↦ ?_) (fun _ ↦ ?_))
    else if n == ``Effects.unimplemented then `(tactic| exact wr_unimplemented _)
    else if n == ``Effects.divide_error then `(tactic| exact wr_divide_error)
    else if n == ``Effects.invalid_opcode then `(tactic| exact wr_invalid_opcode)
    else if n == ``Effects.gp_unaligned then `(tactic| exact wr_gp_unaligned _ _)
    else throwError "wr_step: no rule for {n}"
  evalTactic t

/-- `wr_auto`: `wr_step` on every goal until none applies. -/
macro "wr_auto" : tactic => `(tactic| repeat' wr_step)

@[expose] public section

/-- **An operation with a memory destination stores there**: if it does not fault, the destination's bytes are data
memory. -/
theorem wr_opMemDst [Labels] [A : AddressSize] {w : Width} (op : Operation w) (p : Std.Rco Int64)
    (m : MachineData) {a : AddrExpr} (h : opMemDst op = some a) (next : MachineData → Effects)
    (jmp : Int64 → MachineData → Effects) :
    Wr m.dmem (InRange (memAddr A.address_size a m.regs p) w.bytes) (op.interp p m next jmp) := by
  unfold opMemDst at h
  split at h <;> cases h <;> simp only [Operation.interp] <;> wr_auto

/-- **A vector operation with a memory destination stores there.** -/
theorem wr_avxMemDst [Labels] [A : AddressSize] {w : AvxWidth} (op : AvxOperation w) (p : Std.Rco Int64)
    (m : MachineData) {a : AddrExpr} {n : Nat} (h : avxMemDst op = some (a, n)) (next : MachineData → Effects) :
    Wr m.dmem (InRange (memAddr A.address_size a m.regs p) n) (op.interp p m next) := by
  unfold avxMemDst at h
  split at h <;> cases h <;> simp only [AvxOperation.interp] <;> wr_auto

/-- **An instruction that is not a string instruction stores to every byte its syntax names**, if it does not
fault. -/
theorem wr_instrStores [Labels] (i : Instr) (hs : instrIsString i = false) (p : Std.Rco Int64) (m : MachineData)
    (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) :
    ∀ r ∈ instrStores i m.regs m.df p, Wr m.dmem (InRange r.1 r.2) (i.interp m p next jmp) := by
  intro r hr
  refine wr_exec ?_
  cases i with
  | regular asz w op =>
    letI A : AddressSize := ⟨asz⟩
    show Wr m.dmem (InRange r.1 r.2) (op.interp p m next jmp)
    dsimp only [instrStores] at hr
    split at hr
    · simp only [List.mem_singleton] at hr
      subst hr
      simp only [Operation.interp]
      wr_auto
    · simp only [List.mem_singleton] at hr
      subst hr
      simp only [Operation.interp]
      wr_auto
    · simp only [List.mem_singleton] at hr
      subst hr
      simp only [Operation.interp]
      wr_auto
    · simp [instrIsString] at hs
    · simp [instrIsString] at hs
    · split at hr
      · rename_i a ha
        simp only [List.mem_singleton] at hr
        subst hr
        exact wr_opMemDst op p m ha next jmp
      · cases hr
  | avx asz w op =>
    letI A : AddressSize := ⟨asz⟩
    show Wr m.dmem (InRange r.1 r.2) (op.interp p m next)
    dsimp only [instrStores] at hr
    split at hr
    · rename_i a n ha
      simp only [List.mem_singleton] at hr
      subst hr
      exact wr_avxMemDst op p m ha next
    · cases hr

end

end X86.Conc

module

public import X86.Basic
public meta import Lean.Elab.Tactic

/-!
# No step writes the FS base

Kraken writes the general-purpose registers only through `Reg64s.set64` (`set`, `setReg`, `stepString`, `push`,
`pop`, `call`, `ret`), and none of them is `fsBase`: every outcome of a step that does not fault keeps the FS base
(`FsK`, construct by construct as `X86.Conc.Sim`'s rules, applied by `fs_auto`; `fs_operation`, `fs_avxOperation`,
`step1_fs`). With external functions that keep it (`Alloc.Libc.fsKept`), so does the machine's step (`stepX_fs`),
every run (`eventually_fs`) and every contract (`Spec.fsKept`).
-/

namespace X86.Sym

open Std

@[expose] public section

/-- **`e` keeps the FS base `f`**: if every outcome of `e` satisfies `P`, each also has the FS base `f`. -/
def FsK (f : UInt64) (e : Effects) : Prop :=
  ∀ P, e.All P → e.All fun st ↦ P st ∧ st.data.regs.fsBase = f

@[simp] theorem set64_fsBase (s : Reg64s) (r : Reg64) (v : BitVec 64) : (s.set64 r v).fsBase = s.fsBase := by
  cases r <;> rfl

@[simp] theorem set_fsBase (s : Reg64s) {w : Width} (r : Reg w) (v : w.type) : (s.set r v).fsBase = s.fsBase := by
  unfold Reg64s.set
  split <;> exact set64_fsBase _ _ _

@[simp] theorem setReg_fsBase (s : MachineData) {w : Width} (r : Reg w) (v : w.type) :
    (s.setReg r v).regs.fsBase = s.regs.fsBase :=
  set_fsBase _ _ _

@[simp] theorem stepString_fsBase [AddressSize] (s : MachineData) (r : Reg64) (n : Int) :
    (s.stepString r n).regs.fsBase = s.regs.fsBase :=
  set_fsBase _ _ _

section
variable {f : UInt64}

theorem fsk_fail {e : Effects} (h : ∀ P, ¬ e.All P) : FsK f e := fun P hP ↦ (h P hP).elim

theorem fsk_unimplemented (m : String) : FsK f (.unimplemented m) := fsk_fail fun _ h ↦ h
theorem fsk_gp_unaligned (a : BitVec 64) (n : Nat) : FsK f (.gp_unaligned a n) := fsk_fail fun _ h ↦ h
theorem fsk_divide_error : FsK f .divide_error := fsk_fail fun _ h ↦ h
theorem fsk_invalid_opcode : FsK f .invalid_opcode := fsk_fail fun _ h ↦ h

theorem fsk_done {a : MachineState} (h : a.data.regs.fsBase = f) : FsK f (.done a) := fun _ hP ↦ ⟨hP, h⟩

theorem fsk_undefined {α : Type} {inst : NondetSupportingType α} {k : α → Effects} (h : ∀ x, FsK f (k x)) :
    FsK f (@undefined α inst k) := fun P hP x ↦ h x P (hP x)

theorem fsk_exec {sp : Std.Rco Int64} {k : Unit → Effects} (h : FsK f (k ())) : FsK f (require_exec_access sp k) :=
  h

theorem fsk_read {a : BitVec 64} {b : UInt64} {k : Unit → Effects} (h : FsK f (k ())) :
    FsK f (require_access require_read_access a b k) := fun P hP ↦ by
  rw [Effects.All_require_read_access] at hP ⊢
  exact h P hP

theorem fsk_write {a : BitVec 64} {b : UInt64} {k : Unit → Effects} (h : FsK f (k ())) :
    FsK f (require_access require_write_access a b k) := fun P hP ↦ by
  rw [Effects.All_require_write_access] at hP ⊢
  exact h P hP

theorem fsk_ite {c : Prop} [Decidable c] {a b : Effects} (h1 : c → FsK f a) (h2 : ¬ c → FsK f b) :
    FsK f (if c then a else b) := by
  by_cases hc : c
  · rw [ite_eq_left hc]
    exact h1 hc
  · rw [ite_eq_right hc]
    exact h2 hc

theorem fsk_dite {c : Prop} [Decidable c] {a : c → Effects} {b : ¬ c → Effects} (h1 : ∀ h, FsK f (a h))
    (h2 : ∀ h, FsK f (b h)) : FsK f (if h : c then a h else b h) := by
  by_cases hc : c
  · rw [dite_eq_left hc]
    exact h1 hc
  · rw [dite_eq_right hc]
    exact h2 hc

theorem fsk_load {s : MachineData} (hs : s.regs.fsBase = f) {a : BitVec 64} {w : Width}
    {k : w.type → MachineData → Effects} (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) :
    FsK f (s.load a w k) := by
  unfold MachineData.load
  refine fsk_read ?_
  show FsK f (match Mem.loadInt s.dmem a w.bytes with
      | some i => k (.ofInt _ i) s
      | none => nonmem_load s.dmem a w fun v dmem ↦ k v { s with dmem })
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact fsk_fail fun _ hP ↦ hP
  | some i => exact hk _ s hs

theorem fsk_store {s : MachineData} (hs : s.regs.fsBase = f) {a : BitVec 64} {w : Width} {v : w.type}
    {k : MachineData → Effects} (hk : ∀ t, t.regs.fsBase = f → FsK f (k t)) : FsK f (s.store a v k) := by
  unfold MachineData.store
  refine fsk_write ?_
  show FsK f (match Mem.loadInt s.dmem a w.bytes with
      | some _ => k { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt }
      | none => nonmem_store s.dmem a v fun dmem' ↦ k { s with dmem := dmem' })
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact fsk_fail fun _ hP ↦ hP
  | some i => exact hk _ hs

theorem fsk_loadAvx {s : MachineData} (hs : s.regs.fsBase = f) {a : BitVec 64} {w : AvxWidth}
    {k : w.type → MachineData → Effects} {ca : Bool} (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) :
    FsK f (s.loadAvx a w k ca) := by
  unfold MachineData.loadAvx
  refine fsk_ite (fun _ ↦ fsk_gp_unaligned _ _) fun _ ↦ fsk_read ?_
  show FsK f (match Mem.loadInt s.dmem a w.bytes with
      | some i => k (.ofInt _ i) s
      | none => unimplemented "AVX nonmem load not supported")
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact fsk_unimplemented _
  | some i => exact hk _ s hs

theorem fsk_storeAvx {s : MachineData} (hs : s.regs.fsBase = f) {a : BitVec 64} {w : AvxWidth} {v : w.type}
    {k : MachineData → Effects} {ca : Bool} (hk : ∀ t, t.regs.fsBase = f → FsK f (k t)) :
    FsK f (s.storeAvx a v k ca) := by
  unfold MachineData.storeAvx
  refine fsk_ite (fun _ ↦ fsk_gp_unaligned _ _) fun _ ↦ fsk_write ?_
  show FsK f (match Mem.loadInt s.dmem a w.bytes with
      | some _ => k { s with dmem := Mem.storeInt s.dmem a w.bytes v.toInt }
      | none => unimplemented "AVX nonmem store not supported")
  cases Mem.loadInt s.dmem a w.bytes with
  | none => exact fsk_unimplemented _
  | some i => exact hk _ hs

/-! ## Operands -/

section
variable [Labels] [AddressSize] {s : MachineData} (hs : s.regs.fsBase = f) {p : Std.Rco Int64}
include hs

omit [Labels] [AddressSize] in
theorem fsk_reg {w : Width} {r : Reg w} {k : w.type → MachineData → Effects}
    (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) : FsK f (r.interp s p k) := hk _ s hs

theorem fsk_rm {w : Width} {o : RegOrMem w} {k : w.type → MachineData → Effects}
    (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) : FsK f (o.interp s p k) := by
  cases o with
  | reg r => exact hk _ s hs
  | mem a => exact fsk_load hs hk

theorem fsk_operand {w : Width} {o : Operand w} {k : w.type → MachineData → Effects}
    (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) : FsK f (o.interp s p k) := by
  cases o with
  | regOrMem o => exact fsk_rm hs hk
  | imm c => exact hk _ s hs

theorem fsk_set {w : Width} {d : Dst w} {v : w.type} {k : MachineData → Effects}
    (hk : ∀ t, t.regs.fsBase = f → FsK f (k t)) : FsK f (s.set d v p k) := by
  cases d with
  | reg r => exact hk _ ((setReg_fsBase s r v).trans hs)
  | mem a => exact fsk_store hs hk

theorem fsk_setAvx {w : AvxWidth} {d : AvxDst w} {v : w.type} {k : MachineData → Effects} {ca : Bool}
    (hk : ∀ t, t.regs.fsBase = f → FsK f (k t)) : FsK f (s.setAvx d v p k ca) := by
  cases d with
  | avx r => exact hk _ hs
  | mem a => exact fsk_storeAvx hs hk

theorem fsk_setAvxLegacy {w : AvxWidth} {d : AvxDst w} {v : w.type} {k : MachineData → Effects} {ca : Bool}
    (hk : ∀ t, t.regs.fsBase = f → FsK f (k t)) : FsK f (s.setAvxLegacy d v p k ca) := by
  cases d with
  | avx r => exact hk _ hs
  | mem a => exact fsk_storeAvx hs hk

theorem fsk_avxRm {w : AvxWidth} {o : AvxRegOrMem w} {k : w.type → MachineData → Effects} {ca : Bool}
    (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) : FsK f (o.interp s p k ca) := by
  cases o with
  | avx r => exact hk _ s hs
  | mem a => exact fsk_loadAvx hs hk

theorem fsk_avxOperand {w : AvxWidth} {o : AvxOperand w} {k : w.type → MachineData → Effects} {ca : Bool}
    (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) : FsK f (o.interp s p k ca) := by
  cases o with
  | regOrMem o => exact fsk_avxRm hs hk

theorem fsk_narrow {o : AvxRegOrMem .W128} {bits : Nat} {k : BitVec 128 → MachineData → Effects}
    (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) : FsK f (o.interpNarrow bits s p k) := by
  cases o with
  | avx r => exact hk _ s hs
  | mem a =>
    have hn : ∀ w : Width, FsK f (s.load ((a.interp s.regs p).zeroExtend 64) w fun v s ↦ k (v.setWidth 128) s) :=
      fun w ↦ fsk_load hs fun v t h ↦ hk _ t h
    dsimp only [AvxRegOrMem.interpNarrow]
    split
    · exact hn .W8
    · exact hn .W16
    · exact hn .W32
    · exact hn .W64
    · exact fsk_loadAvx hs hk

theorem fsk_relRm {o : RelRegOrMem} {k : BitVec 64 → MachineData → Effects}
    (hk : ∀ v t, t.regs.fsBase = f → FsK f (k v t)) : FsK f (o.interp s p k) := by
  cases o with
  | rel c => exact hk _ s hs
  | reg r => exact hk _ s hs
  | mem a => exact fsk_load hs hk

end

theorem fsk_bitOffset [Labels] {w : Width} {o : BitOffset w} {s : MachineData} {p : Std.Rco Int64}
    {k : Nat → Effects} (hk : ∀ n, FsK f (k n)) : FsK f (o.interp s p k) := by
  cases o with
  | reg r => exact hk _
  | imm c => exact hk _

/-! ## The string loop -/

theorem foldl_stepString_fsBase [AddressSize] (l : List Reg64) (s : MachineData) (n : Int) :
    (l.foldl (fun s r ↦ s.stepString r n) s).regs.fsBase = s.regs.fsBase := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih => exact (ih (s.stepString r n)).trans (stepString_fsBase s r n)

theorem fsk_repeatString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects}
    (hstep : ∀ t k, t.regs.fsBase = f → (∀ t, t.regs.fsBase = f → FsK f (k t)) → FsK f (step t k))
    (count : Nat) : ∀ (s : MachineData) (k : MachineData → Effects), s.regs.fsBase = f →
      (∀ t, t.regs.fsBase = f → FsK f (k t)) → FsK f (MachineData.repeatString step count s k) := by
  induction count with
  | zero => exact fun s k hs hk ↦ hk s hs
  | succ n ih =>
    exact fun s k hs hk ↦ hstep s _ hs fun t ht ↦ ih (t.stepString .rcx (-1)) k
      ((stepString_fsBase t _ _).trans ht) hk

theorem fsk_repString [AddressSize] {step : MachineData → (MachineData → Effects) → Effects} {rs : List Reg64}
    (hstep : ∀ t k, t.regs.fsBase = f → (∀ t, t.regs.fsBase = f → FsK f (k t)) → FsK f (step t k))
    {s : MachineData} (hs : s.regs.fsBase = f) {k : MachineData → Effects}
    (hk : ∀ t, t.regs.fsBase = f → FsK f (k t)) : FsK f (MachineData.repString step rs s k) := by
  unfold MachineData.repString
  refine fsk_ite (fun _ ↦ fsk_undefined fun clear ↦ ?_) fun _ ↦ fsk_repeatString hstep _ s k hs hk
  cases clear
  · exact hk s hs
  · exact hk _ ((foldl_stepString_fsBase (Reg64.rcx :: rs) s 0).trans hs)

end

end

/-! ## `fs_auto` -/

section
open Lean Elab Tactic Meta

/-- Closes a goal `t.regs.fsBase = f` for a state `t` built from one the context has the fact for. -/
macro "fs_close" : tactic => `(tactic| first
  | assumption
  | (simp only [set64_fsBase, set_fsBase, setReg_fsBase, stepString_fsBase, MachineData.setReg]; assumption))

/-- The rule for a construct, by the head constant of the effects. -/
meta def fsRule (n : Name) : TacticM (Option (TSyntax `tactic)) := do
  let hk := mkIdent `hk
  let r3 (r : Name) : TacticM (TSyntax `tactic) :=
    `(tactic| (refine $(mkIdent r) ?_ fun _ _ _ ↦ ?_; fs_close; try dsimp only))
  let r2 (r : Name) : TacticM (TSyntax `tactic) :=
    `(tactic| (refine $(mkIdent r) ?_ fun _ _ ↦ ?_; fs_close; try dsimp only))
  if n == ``Effects.done then return some (← `(tactic| (refine fsk_done ?_; fs_close)))
  if n == ``Reg.interp then return some (← r3 ``fsk_reg)
  if n == ``RegOrMem.interp then return some (← r3 ``fsk_rm)
  if n == ``Operand.interp then return some (← r3 ``fsk_operand)
  if n == ``MachineData.set then return some (← r2 ``fsk_set)
  if n == ``MachineData.load then return some (← r3 ``fsk_load)
  if n == ``MachineData.store then return some (← r2 ``fsk_store)
  if n == ``RelRegOrMem.interp then return some (← r3 ``fsk_relRm)
  if n == ``AvxRegOrMem.interp then return some (← r3 ``fsk_avxRm)
  if n == ``AvxOperand.interp then return some (← r3 ``fsk_avxOperand)
  if n == ``AvxRegOrMem.interpNarrow then return some (← r3 ``fsk_narrow)
  if n == ``MachineData.setAvx then return some (← r2 ``fsk_setAvx)
  if n == ``MachineData.setAvxLegacy then return some (← r2 ``fsk_setAvxLegacy)
  if n == ``MachineData.loadAvx then return some (← r3 ``fsk_loadAvx)
  if n == ``MachineData.storeAvx then return some (← r2 ``fsk_storeAvx)
  if n == ``MachineData.repString then
    return some (← `(tactic|
      (refine fsk_repString (fun _ _ _ $hk:ident ↦ ?_) ?_ fun _ _ ↦ ?_; rotate_left; fs_close; try dsimp only)))
  if n == ``BitOffset.interp then return some (← `(tactic| (refine fsk_bitOffset fun _ ↦ ?_; try dsimp only)))
  if n == ``Effects.undefined then return some (← `(tactic| (refine fsk_undefined fun _ ↦ ?_; try dsimp only)))
  if n == ``ite then return some (← `(tactic| refine fsk_ite (fun _ ↦ ?_) (fun _ ↦ ?_)))
  if n == ``dite then return some (← `(tactic| refine fsk_dite (fun _ ↦ ?_) (fun _ ↦ ?_)))
  if n == ``Effects.unimplemented then return some (← `(tactic| exact fsk_unimplemented _))
  if n == ``Effects.divide_error then return some (← `(tactic| exact fsk_divide_error))
  if n == ``Effects.invalid_opcode then return some (← `(tactic| exact fsk_invalid_opcode))
  if n == ``Effects.gp_unaligned then return some (← `(tactic| exact fsk_gp_unaligned _ _))
  return none

/-- `fs_step`: the rule for the head of a goal `FsK f e`, or a continuation hypothesis (`hn` the next instruction's,
`hj` a jump's, `hk` a string loop's) at an applied local, after splitting what it depends on. -/
elab "fs_step" : tactic => withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  unless tgt.isAppOfArity ``FsK 2 do throwError "fs_step: not an FsK goal"
  let e := tgt.getAppArgs[1]!.headBeta
  match e.getAppFn with
  | .const n _ =>
    match ← fsRule n with
    | some t => evalTactic t
    | none => throwError "fs_step: no rule for {n}"
  | .fvar _ =>
    let hn := mkIdent `hn
    let hj := mkIdent `hj
    let hk := mkIdent `hk
    evalTactic (← `(tactic| first
      | (refine $hn _ ?_; fs_close)
      | (refine $hj _ _ ?_; fs_close)
      | (refine $hk _ ?_; fs_close)
      | split))
  | _ => throwError "fs_step: unexpected head {e}"

/-- `fs_auto`: `fs_step` on every goal until none applies. -/
macro "fs_auto" : tactic => `(tactic| repeat' fs_step)

end

/-! ## Every operation, every step -/

@[expose] public section

variable {f : UInt64}

/-- **A general-purpose operation keeps the FS base.** -/
theorem fs_operation [Labels] [AddressSize] {w : Width} (op : Operation w) (p : Std.Rco Int64) {s : MachineData}
    (hs : s.regs.fsBase = f) {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ t, t.regs.fsBase = f → FsK f (next t)) (hj : ∀ pc t, t.regs.fsBase = f → FsK f (jmp pc t)) :
    FsK f (op.interp p s next jmp) := by
  cases op
  case bswap => cases w <;> simp only [Operation.interp] <;> fs_auto
  case cmpxchg _ d _ | xadd _ d _ => cases d <;> simp only [Operation.interp] <;> fs_auto
  case btc d o => cases d <;> rcases o with (_ | _) | _ <;> simp only [Operation.interp] <;> fs_auto
  all_goals simp only [Operation.interp]
  all_goals fs_auto

/-- **A vector operation keeps the FS base.** -/
theorem fs_avxOperation [Labels] [AddressSize] {w : AvxWidth} (op : AvxOperation w) (p : Std.Rco Int64)
    {s : MachineData} (hs : s.regs.fsBase = f) {next : MachineData → Effects}
    (hn : ∀ t, t.regs.fsBase = f → FsK f (next t)) : FsK f (op.interp p s next) := by
  cases op
  all_goals simp only [AvxOperation.interp]
  all_goals fs_auto

theorem fs_instr [Labels] (i : Instr) (p : Std.Rco Int64) {s : MachineData} (hs : s.regs.fsBase = f)
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ t, t.regs.fsBase = f → FsK f (next t)) (hj : ∀ pc t, t.regs.fsBase = f → FsK f (jmp pc t)) :
    FsK f (i.interp s p next jmp) := by
  refine fsk_exec ?_
  cases i with
  | regular asz w op =>
    letI : AddressSize := ⟨asz⟩
    exact fs_operation op p hs hn hj
  | avx asz w op =>
    letI : AddressSize := ⟨asz⟩
    exact fs_avxOperation op p hs hn

theorem fs_directive [Labels] (d : Directive) (p : Std.Rco Int64) {s : MachineData} (hs : s.regs.fsBase = f)
    {next : MachineData → Effects} {jmp : Int64 → MachineData → Effects}
    (hn : ∀ t, t.regs.fsBase = f → FsK f (next t)) (hj : ∀ pc t, t.regs.fsBase = f → FsK f (jmp pc t)) :
    FsK f (d.interp s p next jmp) := by
  cases d with
  | instr i => exact fs_instr i p hs hn hj
  | label _ => exact hn s hs
  | byteArray bs => exact fsk_ite (fun _ ↦ hn s hs) fun _ ↦ fsk_unimplemented _
  | word n c =>
    cases n with
    | zero => exact hn s hs
    | succ n => exact fsk_unimplemented _

theorem fs_directives [Labels] (ds : List (Kraken.Sized Directive)) :
    ∀ (s : MachineData) (pc : Int64), s.regs.fsBase = f → ∀ {ret : Int64 → MachineData → Effects},
      (∀ pc t, t.regs.fsBase = f → FsK f (ret pc t)) → FsK f (Directives.interp ds s pc ret) := by
  induction ds with
  | nil => exact fun s pc hs _ hr ↦ hr pc s hs
  | cons d ds ih => exact fun s pc hs _ hr ↦ fs_directive d.directive _ hs (fun t h ↦ ih t _ h hr) hr

/-- **Kraken's step keeps the FS base.** -/
theorem step1_fs [Layout] [Labels] (e : Executable) {s : MachineState} {P : MachineState → Prop}
    (h : step1 e s P) : step1 e s fun st ↦ P st ∧ st.data.regs.fsBase = s.data.regs.fsBase :=
  fs_directives _ s.data s.pc rfl (fun pc t ht ↦ fsk_done (a := ⟨t, pc⟩) ht) P h

/-! ## The machine -/

section
variable [XHost0]

/-- Every external function of the host keeps the FS base (`Alloc.Libc.fsKept`). -/
def ExtFs : Prop := ∀ a c, XHost0.ext a = some c → ∀ m m', c.post m m' → m'.regs.fsBase = m.regs.fsBase

/-- **The machine's step keeps the FS base.** -/
theorem stepX_fs (hx : ExtFs) {s : MachineState} {P : MachineState → Prop} (h : stepX s P) :
    stepX s fun st ↦ P st ∧ st.data.regs.fsBase = s.data.regs.fsBase := by
  unfold stepX at h ⊢
  cases hc : XHost0.ext s.pc with
  | none =>
    rw [hc] at h
    exact step1_fs Host.exe h
  | some c =>
    rw [hc] at h
    exact ⟨h.1, h.2.1, fun d hp hr ↦ ⟨h.2.2 d hp hr, hx _ c hc _ _ hp⟩⟩

/-- **Every run keeps the FS base.** -/
theorem eventually_fs (hx : ExtFs) {p : MachineState → Prop} {s : MachineState} (h : Eventually stepX p s) :
    Eventually stepX (fun st ↦ p st ∧ st.data.regs.fsBase = s.data.regs.fsBase) s := by
  induction h with
  | done s h => exact .done s ⟨h, rfl⟩
  | step s mid hs _ ih =>
    exact .step s _ (stepX_fs hx hs) fun s' ⟨hm, hf⟩ ↦
      Eventually.mono (ih s' hm) fun _ ⟨hp, hf'⟩ ↦ ⟨hp, hf'.trans hf⟩

/-- **A contract keeps the FS base.** -/
theorem Spec.fsKept (hx : ExtFs) {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop}
    (h : Spec e P Q) : Spec e P fun m m' ↦ Q m m' ∧ m'.regs.fsBase = m.regs.fsBase :=
  fun m hm ↦ Eventually.mono (eventually_fs hx (h m hm)) fun _ ⟨⟨h1, h2, h3⟩, hf⟩ ↦ ⟨h1, h2, h3, hf⟩

end

end

end X86.Sym

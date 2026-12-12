module

public import NativeRustcVmX64.Tables.Common
public import NativeRustcVmX64.Code.Vm.TableColumnClaims
public import NativeRustcVmX64.Code.Vm.PushClaim.Names
public import NativeRustcVmX64.Rodata

/-!
# `table_column_claims`'s blocks on x86-64

Each table tests its value count, sets the point and the end pointer, and walks the values. A
value is loaded before the bitmap bounds check. In-range columns are tested against the bitmap;
only real columns reach `push_claim`. Both paths advance the value pointer and column counter.
-/

namespace NativeRustcVmX64.Tables.ColumnClaims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Arrays
open NativeRustcVmX64.Vm.TableColumnClaims

@[expose] public section

/-- The caller's return address is at offset `80`; its callee's is at offset `0`. -/
abbrev F : Nat := 80

/-- The pushed registers' slots. -/
def slots : List (Nat × Reg64) :=
  [(72, .rbp), (64, .r15), (56, .r14), (48, .r13), (40, .r12), (32, .rbx)]

/-- The three register layouts: a bitmap address loaded in the loop, held in RBX, or the final
loop with its success flag held in BPL. -/
inductive Regs where
  | direct | held | last
  deriving DecidableEq

def Regs.a : Regs → Reg64 | .direct => .rbp | _ => .r13
def Regs.c : Regs → Reg64 | .held => .rbp | _ => .rbx
def Regs.p : Regs → Reg64 | .direct => .r15 | _ => .r12
def Regs.l : Regs → Reg64 | .direct => .r12 | _ => .r15

def Regs.bitmap : Regs → Sym
  | .held => .reg .rbx
  | _ => .label (itemLabel .keccakVirtual)

/-- The evaluations' byte length and the frame with the evaluations at its saved pointer. -/
abbrev evB : Nat := 15264
abbrev evPtr : Sym := .load 0 16 8
abbrev clPtr : Sym := .load 0 24 8

def evalS (x : Sym) (known : List (Reg64 × Sym) := []) : SState :=
  init [F + 8, evB] ((.rsp, .ptr 0 8) :: known) [] [] [(x, 1, 0)]

abbrev regsS : SState := init []

def prologue : List Directive := b0.take 8
def firstCount : List Directive := b0.drop 8

/-- The registers' symbolic values. -/
def RegsAre (S : SState) (l : List (Reg64 × Sym)) : Prop := ∀ p ∈ l, S.reg p.1 = some p.2

instance (S : SState) (l : List (Reg64 × Sym)) : Decidable (RegsAre S l) := by
  unfold RegsAre; infer_instance

/-- Every write in region 0 below `L`. -/
def InFrame (S : SState) (L : Nat) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ L

instance (S : SState) (L : Nat) : Decidable (InFrame S L) := by
  unfold InFrame; infer_instance

/-- Every register outside `rs` is still its atom. -/
def KeptBut (S : SState) (rs : List Reg64) : Prop :=
  (allRegs.all fun r ↦ rs.any (· == r) || S.reg r == some (.reg r)) = true

instance (S : SState) (rs : List Reg64) : Decidable (KeptBut S rs) := by
  unfold KeptBut; infer_instance

/-- The normal forms certified by the symbolic executor. -/
def BlockOk (d : List Directive) (s : SState) (x : Exit) (P : SState → Prop) : Prop :=
  match exec d s with
  | some (s', x') => x' = x ∧ P s'
  | none => False

instance (d : List Directive) (s : SState) (x : Exit) (P : SState → Prop)
    [∀ s', Decidable (P s')] : Decidable (BlockOk d s x P) := by
  unfold BlockOk
  split <;> infer_instance

/-- A placed block and its symbolic certificate, with its fallthrough address explicit. -/
def PlacedStep [Host] (s : SState) (x : Exit) (P : SState → Prop) (pc next : Int64) : Prop :=
  ∃ (d : List Directive) (k : Nat), d.IsInfixAt Host.prog k ∧ pc = Host.addrOf k ∧
    next = Host.addrOf (k + d.length) ∧ BlockOk d s x P

/-- Symbolic length and count test of one table. -/
def ltW (o b : Nat) : SBool := .cmp .ult .W64 (.load 1 o 8) (.lit b)

def valBytes (t : Nat) : Sym :=
  let off := 2544 * t + 488
  .ite (ltW off 129) (.bin .shl .W64 (.load 1 off 8) (.lit 4)) (.lit 0)

def emptyTest (t : Nat) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (valBytes t) (valBytes t)) (.lit 0)

/-- `x + o` or `o + x`, according to the instruction's operand order. -/
def addE (x : Sym) (o : Nat) (sw : Bool) : Sym :=
  if sw then .bin .add .W64 (.lit o) x else .bin .add .W64 x (.lit o)

def valueStart (R : Regs) (t : Nat) (x : Sym) : Sym :=
  let o := 2544 * t + 496
  let lt := ltW (o - 8) 129
  match R with
  | .direct => .ite lt.not (.lit 8) (addE x o false)
  | .held => .ite lt (addE x o true) (.reg .r13)
  | .last => .ite lt (addE x o false) (.reg .r13)

def CountRegs (R : Regs) (t : Nat) (x : Sym) (S : SState) : Prop :=
  RegsAre S ([(R.a, valueStart R t x), (.r14, valBytes t), (.rsp, .ptr 0 8)] ++
    if R = .last then [(.rbp, .bin .merge .W8 (.reg .rbp) (.lit 1)), (.rsi, evPtr)] else [])

instance (R : Regs) (t : Nat) (x : Sym) (S : SState) : Decidable (CountRegs R t x S) := by
  unfold CountRegs; infer_instance

def CountOk (R : Regs) (t : Nat) (S : SState) : Prop :=
  CountRegs R t evPtr S ∧ S.mem = []

instance (R : Regs) (t : Nat) (S : SState) : Decidable (CountOk R t S) := by
  unfold CountOk; infer_instance

def FirstCountOk (S : SState) : Prop :=
  CountRegs .direct 0 (.reg .rdi) S ∧ InFrame S 32 ∧
    (∀ i < 8, findWrite 0 (16 + i) S.mem = some (.reg .rdi, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) S.mem = some (.reg .rsi, i))

instance (S : SState) : Decidable (FirstCountOk S) := by unfold FirstCountOk; infer_instance

def PointS (R : Regs) : SState :=
  evalS evPtr (if R = .last then [(.rsi, evPtr)] else [])

def pointStart (R : Regs) (t : Nat) : Sym :=
  let lt := ltW (2544 * t) 31
  let p := addE evPtr (2544 * t + 8) (R = .last)
  if R = .direct then .ite lt.not (.reg .r13) p else .ite lt p (.lit 8)

def endPtr (R : Regs) : Sym := .bin .add .W64 (.reg R.a) (.reg .r14)

def PointOk (R : Regs) (t : Nat) (S : SState) : Prop :=
  RegsAre S ([(R.p, pointStart R t), (R.l, .ite (ltW (2544 * t) 31).not (.lit 0) (.load 1 (2544 * t) 8)),
    (.r14, endPtr R), (R.c, .lit 0), (R.a, .reg R.a), (.rsp, .ptr 0 8)] ++
    match R with
    | .direct => []
    | .held => [(.rbx, .label (itemLabel .keccakVirtual))]
    | .last => [(.rbp, .reg .rbp)]) ∧ S.mem = []

instance (R : Regs) (t : Nat) (S : SState) : Decidable (PointOk R t S) := by
  unfold PointOk; infer_instance

def LoadS (R : Regs) : SState := elemS F (.reg R.a) 0

def overBitmap (R : Regs) (b : Nat) : SBool :=
  let c := Sym.reg R.c
  let z := Sym.lit (193 - b)
  (.cmp .ult .W64 c z : SBool).not.and (.cmp .eq .W64 c z : SBool).not

def LoadOk (S : SState) : Prop :=
  RegsAre S [(.r8, .load 1 0 8), (.r9, .load 1 8 8), (.rsp, .ptr 0 8)] ∧
    KeptBut S [.r8, .r9, .rsp] ∧ S.mem = []

instance (S : SState) : Decidable (LoadOk S) := by unfold LoadOk; infer_instance

def bitmapExpr (R : Regs) (b : Nat) : Sym :=
  .bin .add .W64 (.bin .add .W64 (.reg R.c) R.bitmap) (.lit b)

def BitmapS (R : Regs) (b : Nat) : SState := init [1] [] [] [] [(bitmapExpr R b, 0, 0)]

def bitmapZero : SBool := .cmp .eq .W8 (.load 0 0 1) (.lit 0)

def NoWrite (rs : List Reg64) (S : SState) : Prop := KeptBut S rs ∧ S.mem = []

instance (rs : List Reg64) (S : SState) : Decidable (NoWrite rs S) := by unfold NoWrite; infer_instance

def callColumn (R : Regs) (b : Nat) : Sym := .bin .add .W64 (.reg R.c) (.lit b)

def PushOk (R : Regs) (b : Nat) (S : SState) : Prop :=
  RegsAre S [(.rdi, clPtr), (.rsi, callColumn R b), (.rdx, .reg R.p), (.rcx, .reg R.l),
    (.r8, .reg .r8), (.r9, .reg .r9), (.rsp, .ptr 0 0)] ∧
    KeptBut S [.rdi, .rsi, .rdx, .rcx, .rsp] ∧ InFrame S 8

instance (R : Regs) (b : Nat) (S : SState) : Decidable (PushOk R b S) := by unfold PushOk; infer_instance

def failed : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

def nextValue (R : Regs) : Sym := .bin .add .W64 (.lit 16) (.reg R.a)
def nextIndex (R : Regs) : Sym := .bin .add .W64 (.reg R.c) (.lit 1)
def atEnd (R : Regs) : SBool := .cmp .eq .W64 (nextValue R) (.reg .r14)

def AdvanceOk (R : Regs) (S : SState) : Prop :=
  RegsAre S [(R.a, nextValue R), (R.c, nextIndex R)] ∧ NoWrite [R.a, R.c] S

instance (R : Regs) (S : SState) : Decidable (AdvanceOk R S) := by unfold AdvanceOk; infer_instance

def EpilogueOk (S : SState) : Prop :=
  restores slots F S = true ∧ S.mem = [] ∧ RegsAre S [(.rax, .un .trunc .W32 (.reg .rbp))]

instance (S : SState) : Decidable (EpilogueOk S) := by unfold EpilogueOk; infer_instance

def PrologueOk (S : SState) : Prop :=
  (∀ p ∈ slots, p.1 + 8 ≤ F ∧ ∀ i < 8, findWrite 0 (p.1 + i) S.mem = some (.reg p.2, i)) ∧
    InFrame S F ∧ RegsAre S [(.rsp, .ptr 0 8), (.rdi, .reg .rdi), (.rsi, .reg .rsi)]

instance (S : SState) : Decidable (PrologueOk S) := by unfold PrologueOk; infer_instance

end

public section

theorem BlockOk.run {d s x P} (h : BlockOk d s x P) : ∃ s', exec d s = some (s', x) ∧ P s' := by
  unfold BlockOk at h
  split at h
  · obtain ⟨rfl, hp⟩ := h
    exact ⟨_, ‹_›, hp⟩
  · exact False.elim h

theorem PlacedStep.run [Host] {s x P pc next} (h : PlacedStep s x P pc next)
    {env : Env} {st : MachineState} {Q : MachineState → Prop}
    (hwf : env.WF) (hret : ∀ l, x = .call l → env.ret = next.toBitVec)
    (hm : Match env s st.data) (hpc : st.pc = pc)
    (cont : ∀ st' S, Match env S st'.data → P S → PcOk env x next st' →
      Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  obtain ⟨d, k, hk, rfl, rfl, hok⟩ := h
  obtain ⟨S, hx, hp⟩ := hok.run
  exact exec_at hk hx hwf hret hpc hm fun st' hm' hc ↦ cont st' S hm' hp hc

theorem slots_ok : ∀ p ∈ slots, 32 ≤ p.1 ∧ p.1 + 8 ≤ F := by decide

theorem freeRegs_slots : freeRegs slots = [] := by decide

theorem KeptBut.reg_eq [Labels] {st st' : MachineData} {rs : List Reg64} {S : SState}
    {regions : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64} {ret : BitVec 64}
    (hk : KeptBut S rs) (hm : Match (Env.ofMachine st regions vars ret) S st')
    {r : Reg64} (hr : r ∉ rs) : reg st' r = reg st r := by
  have h := List.all_eq_true.mp hk r (mem_allRegs r)
  have hnone : rs.any (· == r) = false := List.any_eq_false.mpr fun x hx he ↦
    hr (Reg64.eq_of_beq he ▸ hx)
  rw [hnone, Bool.false_or, beq_iff_eq] at h
  exact hm.regs r _ h

end

end NativeRustcVmX64.Tables.ColumnClaims
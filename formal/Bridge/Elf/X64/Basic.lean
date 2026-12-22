module

public import Bridge.Elf.X64.Host

/-!
# Contracts of rustc's x86-64 functions

A function's contract `Spec entry P Q`: from its entry, in a state satisfying `P`, the machine
inevitably returns to the address at RSP (`retOf`, the 8 bytes `call` pushed), with RSP 8 above
its value at entry (the return address popped), in a state that `Q` relates to the one it was
entered in. A call site applies its callee's contract (`Spec.apply`) where the symbolic executor
leaves it at the callee's entry with the return address at RSP.

A label's address is its first `.label` directive's (`label_eq_addrOf`), the way Kraken resolves
branch targets (`Kraken.Executable.labels`).

The memory predicates: `Mapped d a n`, the `n` bytes from `a` are data memory; `BytesAt d a bs`,
they hold `bs`; `SameOutside d d' R`, `d'` agrees with `d` outside the addresses `R` holds.

`Mathlib.Data.BitVec` supplies the ring instances used by address arithmetic proofs.
-/

namespace NativeRustcX64

open Kraken (label!)

@[expose] public section

/-- The label of a symbol's GOT slot: the relocation `sym@GOTPCREL`, as Kraken's parser reads
`movq sym@GOTPCREL(%rip), %reg`. -/
def gotLabel (l : Label) : Label := l ++ "@GOTPCREL"

/-- RSP's value. -/
def rspOf (m : MachineData) : BitVec 64 := m.regs.get64 .rsp

/-- Where `ret` goes from `m`: the 8 bytes at RSP, as Kraken's `ret` reads them. -/
def retOf (m : MachineData) : Int64 :=
  Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt m.dmem (rspOf m) 8).getD 0))

/-- **A function's contract**: from `entry`, in any state `m` satisfying `P`, the machine
inevitably reaches the return address `retOf m`, with RSP 8 above its value in `m`, in a state
`m'` with `Q m m'`. -/
def Spec [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ⟨m, entry⟩

/-- The registers the System V ABI asks a function to preserve besides RSP: RBX, RBP, R12 to
R15. -/
def calleeSaved : Reg64 → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Every byte of data memory of `d` is still data memory in `d'`. -/
def Kept (d d' : DataMem) : Prop := ∀ p, (d.get? p).isSome → (d'.get? p).isSome

/-- What a function keeps: `m'` holds the callee-saved registers of `m`, and every byte of data
memory of `m`. (RSP after the return, 8 above `m`'s, is `Spec`'s.) -/
def Saved (m m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ Kept m.dmem m'.dmem

/-- The `n` bytes from `a` are data memory. -/
def Mapped (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome

/-- The bytes from `a` are `bs`. -/
def BytesAt (d : DataMem) (a : BitVec 64) (bs : List UInt8) : Prop :=
  ∀ i (h : i < bs.length), d.get? (a + BitVec.ofNat 64 i) = some bs[i]

/-- The address `p` is one of the `n` bytes from `a`. -/
def InRange (a : BitVec 64) (n : Nat) (p : BitVec 64) : Prop := (p - a).toNat < n

/-- `d'` agrees with `d` at every address outside `R`. -/
def SameOutside (d d' : DataMem) (R : BitVec 64 → Prop) : Prop :=
  ∀ p, ¬ R p → d'.get? p = d.get? p

/-- The stack: the `n` bytes below RSP and the 8 bytes at RSP (the return address) data memory
that does not wrap around. -/
def StackOk (m : MachineData) (n : Nat) : Prop :=
  n ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
    Mapped m.dmem (rspOf m - BitVec.ofNat 64 n) (n + 8)

section
variable [Host]

/-- Directive `d` of a function placed at `k`, its `j`th: if a label, the first of that name in
the program is it. -/
def labelFirst (k j : Nat) : Directive → Prop
  | .label l => Host.prog.findIdx? (· = .label l) = some (k + j)
  | _ => True

instance (k j : Nat) : (d : Directive) → Decidable (labelFirst k j d)
  | .label _ => inferInstanceAs (Decidable (_ = some (k + j)))
  | .instr _ => isTrue trivial
  | .byteArray _ => isTrue trivial
  | .word _ _ => isTrue trivial
  | .align _ _ => isTrue trivial
  | .nop _ => isTrue trivial
  | .nops _ => isTrue trivial

/-- A function's code `F` sits in the program from directive `k`, and each of its labels is the
first of that name in the program, so that a branch to it lands in `F`. -/
def Placed (F : List Directive) (k : Nat) : Prop :=
  F.IsInfixAt Host.prog k ∧ ∀ j (h : j < F.length), labelFirst k j F[j]

instance (F : List Directive) (k : Nat) : Decidable (Placed F k) :=
  inferInstanceAs (Decidable (F.IsPrefix (Host.prog.drop k) ∧
    ∀ j (h : j < F.length), labelFirst k j F[j]))

end

end

public section

/-- The return address `ret` reads, from the 8 bytes at RSP. -/
theorem retOf_of_loadInt {m : MachineData} {x : BitVec 64}
    (h : Mem.loadInt m.dmem (rspOf m) 8 = some (x.toNat : Int)) : retOf m = Int64.ofBitVec x := by
  rw [retOf, h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

variable [Host]

/-- A call site: the machine at the callee's entry, in a state satisfying the callee's
precondition, inevitably reaches the return address at its RSP, with RSP 8 above, in a state the
callee's postcondition relates to it. -/
theorem Spec.apply {entry : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : Spec entry P Q) {s : MachineState}
    (hpc : s.pc = entry) (hP : P s.data) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf s.data ∧
      rspOf st.data = rspOf s.data + 8#64 ∧ Q s.data st.data) s := by
  obtain ⟨m, pc⟩ := s
  subst hpc
  exact h m hP

/-- Sequencing: what inevitably reaches `p`, from where each state of `p` inevitably reaches `q`,
inevitably reaches `q`. -/
theorem Eventually.bind {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) p s)
    (k : ∀ s', p s' → Eventually (step1 Host.exe) q s') :
    Eventually (step1 Host.exe) q s :=
  eventually_trans _ p q s h k

/-- Weakening the goal. -/
theorem Eventually.mono {p q : MachineState → Prop} {s : MachineState}
    (h : Eventually (step1 Host.exe) p s) (k : ∀ s', p s' → q s') :
    Eventually (step1 Host.exe) q s :=
  eventually_weaken _ p q s k h

/-! ## Labels -/

/-- **A label's address**: the address of the first `.label l` directive. -/
theorem label_eq_addrOf {l : Label} {k : Nat}
    (h : Host.prog.findIdx? (· = .label l) = some k) :
    label! l = Host.addrOf k := by
  have hk : Host.prog.findIdx? (·.isLabel l) = some k := by
    rw [← h]
    congr 1
    funext d
    exact Bool.eq_iff_iff.mpr (by simp [Kraken.Directive.isLabel_iff])
  exact Kraken.Labels.label!_of_label? (Kraken.label?_eq_some_addrOf hk)

/-- A label of a placed function is at its directive's address. -/
theorem Placed.label {F : List Directive} {k : Nat} (h : Placed F k) {j : Nat} {l : Label}
    (hj : F[j]? = some (.label l)) : label! l = Host.addrOf (k + j) := by
  obtain ⟨hjl, hF⟩ := List.getElem?_eq_some_iff.mp hj
  have := h.2 j hjl
  rw [hF] at this
  exact label_eq_addrOf this

end

end NativeRustcX64

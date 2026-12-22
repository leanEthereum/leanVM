module

public import ProverAsm.Bus.X64.Balance.Forms.Cuts
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Contract.Bus.Balance

/-!
# `prove_balance`'s forms: the facts its cuts carry

Every cut's facts start with `Base`: the direction flag clear, the inputs as at the entry (`InputsKept`), ghost 29
the spans' address (stack argument 7), the runtime at some `σ` (`RtAt`) and `Snap`: the facts `X` of the part
before (`BalanceB`'s, which the part after reads, `BalanceC2`'s) on a snapshot `σS`, `dS` of the runtime and
memory, with what changed since: the runtime owns only what it owned or what was not data memory then, it keeps
the snapshot's live blocks, and a byte changed only if the runtime owned it, it was not data memory, or it is below
the pushes (the frame and the callees' stacks, `Below`). `X` reads the ghosts below 78 but the claims' (34 to 36),
which this part keeps.

The blocks this part allocates, `L` (`Blocks`: apart, handed out since the entry, live): a coefficients' block `CoefOk`
(`24 n` zero bytes, aligned to 8); a finished table `FormOk` (its `BusForm::new(n)`'s nine words at `b + 72 t`); a
finished side `SideOk` (its forms' block and its six tables).
-/

namespace ProverAsm.Bus.X64.Balance.Forms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64

@[expose] public section

/-- The facts of the part before: on the ghosts, a runtime state and memory. -/
abbrev XFacts : Type := (Nat → BitVec 64) → RtState → DataMem → Prop

/-- The ghosts `X` reads: below 78, but the claims' (34 to 36). -/
def XGhost (j : Nat) : Prop := j < 78 ∧ j ≠ 34 ∧ j ≠ 35 ∧ j ≠ 36

/-- Below the pushes: the frame's first 2416 bytes and the stack below it. -/
def Below (S : Nat) (m0 : MachineData) (p : BitVec 64) : Prop := InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 48) p

/-- The inputs as at the entry. -/
def InputsKept (a : BalanceArgs) (m0 : MachineData) (d : DataMem) : Prop :=
  ∀ p, a.inputs p → d.get? p = m0.dmem.get? p

/-- **The part before's facts, on a snapshot**: `X` held at `σS`, `dS` with ghosts that agree with `g` where `X`
reads them; since then the runtime owns only what it owned or what was not data memory, keeps the live blocks, and
a byte changed only if the runtime owned it, it was not data memory, or it is `Below`. -/
def Snap (X : XFacts) (S : Nat) (m0 : MachineData) (σ : RtState) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∃ σS dS gS, X gS σS dS ∧ (∀ j, XGhost j → gS j = g j) ∧ KeepsLive σS σ ∧
    (∀ p, σ.own p → σS.own p ∨ dS.get? p = none) ∧
    ∀ p, d.get? p ≠ dS.get? p → σS.own p ∨ dS.get? p = none ∨ Below S m0 p

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (X : XFacts)

/-- What every cut of this part has, with its own facts `Q` on the runtime's state. -/
def Base (Q : RtState → (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ InputsKept a m0 d.dmem ∧ g 29 = BitVec.ofNat 64 (stackArg m0 7) ∧
    ∃ σ, RtAt rt σ0 m0 σ d ∧ Snap X S m0 σ g d.dmem ∧ Q σ g d

/-- **The start's facts** (3467), as the part before gives them: `X` on the current state. -/
def PS (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ InputsKept a m0 d.dmem ∧ g 29 = BitVec.ofNat 64 (stackArg m0 7) ∧
    ∃ σ, RtAt rt σ0 m0 σ d ∧ X g σ d.dmem

end

/-- **The blocks this part allocated**, `L`: pairwise apart, each handed out since the entry and live. -/
def Blocks (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (L : List (BitVec 64 × Nat)) : Prop :=
  L.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) ∧ ∀ x ∈ L, NewBlk σ0 m0 σ d x.1 x.2 ∧ x ∈ σ.live

section
variable (d : DataMem) (L : List (BitVec 64 × Nat))

/-- **A coefficients' block** of `n` elements, one of `L`: `24 n` zero bytes, aligned to 8. -/
def CoefOk (p : BitVec 64) (n : Nat) : Prop :=
  (p, 24 * n) ∈ L ∧ p.toNat % 8 = 0 ∧ BytesAt d p (List.replicate (24 * n) 0)

/-- **A finished table** `t`'s `BusForm::new(n_t)` at `b + 72 t`, its coefficients at `p`: the coefficients' `Vec`
(`n_t`, `p`, `n_t`), the products' (`0`, `8`, `0`), the constant's three zero words. -/
def FormOk (b : BitVec 64) (t : Nat) (p : BitVec 64) : Prop :=
  UsizeAt d (off b (72 * t)) (wd t) ∧ UsizeAt d (off b (72 * t + 8)) p.toNat ∧
    UsizeAt d (off b (72 * t + 16)) (wd t) ∧ UsizeAt d (off b (72 * t + 24)) 0 ∧
    UsizeAt d (off b (72 * t + 32)) 8 ∧ ∀ j < 4, UsizeAt d (off b (72 * t + 40 + 8 * j)) 0

/-- **A finished side**: its forms' block at `b`, one of `L`, aligned to 16, and its six tables. -/
def SideOk (b : BitVec 64) : Prop :=
  (b, 432) ∈ L ∧ b.toNat % 16 = 0 ∧ ∀ t < 6, ∃ p, CoefOk d L p (wd t) ∧ FormOk d b t p

/-- The sides before `s` finished, their blocks at ghosts `78 + s'`. -/
def SidesOk (g : Nat → BitVec 64) (s : Nat) : Prop := ∀ s' < s, SideOk d L (g (78 + s'))

/-- The current side's tables before `t` finished: their coefficients at ghosts `210 + t'`. -/
def TablesOk (g : Nat → BitVec 64) (t : Nat) : Prop := ∀ t' < t, CoefOk d L (g (210 + t')) (wd t')

end

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (X : XFacts)

/-- A cut's facts on the blocks `L` this part allocated, with its own `Q`. -/
def BaseL (Q : List (BitVec 64 × Nat) → (Nat → BitVec 64) → DataMem → Prop) :
    (Nat → BitVec 64) → MachineData → Prop :=
  Base rt S σ0 m0 a X fun σ g d => ∃ L, Blocks σ0 m0 σ d L ∧ Q L g d.dmem

/-- **After side `s`'s `malloc(432)`**: the sides before finished; a nonnull result one of the blocks, aligned to
16. -/
def PM (s : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  BaseL rt S σ0 m0 a X fun L g d => SidesOk d L g s ∧ (g 201 ≠ 0 → (g 201, 432) ∈ L ∧ (g 201).toNat % 16 = 0)

/-- The current side's forms' block (ghost `78 + s`), one of the blocks, aligned to 16. -/
def FormsBlk (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (s : Nat) : Prop :=
  (g (78 + s), 432) ∈ L ∧ (g (78 + s)).toNat % 16 = 0

/-- **Side `s`'s forms' block**. -/
def PB (s : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  BaseL rt S σ0 m0 a X fun L g d => SidesOk d L g s ∧ FormsBlk L g s

/-- **After table `t`'s `__rust_alloc`**: the tables before finished; a nonnull result one of the blocks,
aligned to 8. -/
def PA (s t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  BaseL rt S σ0 m0 a X fun L g d => SidesOk d L g s ∧ FormsBlk L g s ∧ TablesOk d L g t ∧
    (g 200 ≠ 0 → (g 200, 24 * wd t) ∈ L ∧ (g 200).toNat % 8 = 0)

/-- **After table `t`'s `memset`**: its coefficients' block, all but the last element zero. -/
def PZ (s t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  BaseL rt S σ0 m0 a X fun L g d => SidesOk d L g s ∧ FormsBlk L g s ∧ TablesOk d L g t ∧
    (g 200, 24 * wd t) ∈ L ∧ (g 200).toNat % 8 = 0 ∧ BytesAt d (g 200) (List.replicate (24 * wd t - 24) 0)

/-- **At the sides loop's head** (`cD 0`): the three sides finished. -/
def PD : (Nat → BitVec 64) → MachineData → Prop :=
  BaseL rt S σ0 m0 a X fun L g d => SidesOk d L g 3

end

end

end ProverAsm.Bus.X64.Balance.Forms

module

public import ProverAsm.Bus.X64.Balance.Forms.Cuts
public import ProverAsm.Bus.X64.Balance.Call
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

/-- The stack arguments' words this part's successors read: 6 the owners' address (ghost 28), 7 the spans' (29). -/
def ArgsG (m0 : MachineData) (g : Nat → BitVec 64) : Prop :=
  g 28 = BitVec.ofNat 64 (stackArg m0 6) ∧ g 29 = BitVec.ofNat 64 (stackArg m0 7)

/-- The stack arguments' words, across a step that keeps the ghosts the part before reads. -/
theorem ArgsG.keep {m0 : MachineData} {g g' : Nat → BitVec 64} (h : ArgsG m0 g)
    (hg : ∀ j, XGhost j → g' j = g j) : ArgsG m0 g' :=
  ⟨(hg 28 (by unfold XGhost; decide)).trans h.1, (hg 29 (by unfold XGhost; decide)).trans h.2⟩

/-- The byte `p` is in one of the blocks `L`. -/
def InBlk (L : List (BitVec 64 × Nat)) (p : BitVec 64) : Prop :=
  ∃ x ∈ L, x.1.toNat ≤ p.toNat ∧ p.toNat < x.1.toNat + x.2

/-- **The part before's facts, on a snapshot**: `X` held at `σS`, `dS` with ghosts that agree with `g` where `X`
reads them; since then data memory is kept, the runtime owns only what it owned or what was not data memory, keeps
the live blocks, and a byte changed only if the runtime owned it, it was not data memory, or it is `Below`; the
blocks `L` allocated since were the runtime's or not data memory. -/
def Snap (X : XFacts) (S : Nat) (m0 : MachineData) (σ : RtState) (g : Nat → BitVec 64) (d : DataMem)
    (L : List (BitVec 64 × Nat)) : Prop :=
  ∃ σS dS gS, X gS σS dS ∧ (∀ j, XGhost j → gS j = g j) ∧ KeepsLive σS σ ∧ Kept dS d ∧
    (∀ p, σ.own p → σS.own p ∨ dS.get? p = none) ∧
    (∀ p, d.get? p ≠ dS.get? p → σS.own p ∨ dS.get? p = none ∨ Below S m0 p) ∧
    ∀ p, InBlk L p → σS.own p ∨ dS.get? p = none

/-- **The blocks this part allocated**, `L`: pairwise apart, each nonempty, handed out since the entry and live. -/
def Blocks (σ0 : RtState) (m0 : MachineData) (σ : RtState) (d : MachineData) (L : List (BitVec 64 × Nat)) : Prop :=
  L.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) ∧ ∀ x ∈ L, 0 < x.2 ∧ NewBlk σ0 m0 σ d x.1 x.2 ∧ x ∈ σ.live

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (X : XFacts)

/-- **The state's facts**: the runtime at `σ`, the entry's data memory kept, the part before's facts on a snapshot,
the blocks `L` this part allocated, the inputs as at the entry. -/
def StateOk (σ : RtState) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  RtAt rt σ0 m0 σ d ∧ Kept m0.dmem d.dmem ∧ Snap X S m0 σ g d.dmem L ∧ Blocks σ0 m0 σ d L ∧
    InputsKept a m0 d.dmem

/-- What every cut of this part has: the state's facts with the blocks it allocated, the current side's `Lc`
(newest first, the side's forms' block last) before the older sides' `Lo`, and its own facts `Q` on them. -/
def Base (Q : List (BitVec 64 × Nat) → List (BitVec 64 × Nat) → (Nat → BitVec 64) → DataMem → Prop)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ ArgsG m0 g ∧ ∃ σ Lc Lo, StateOk rt S σ0 m0 a X σ (Lc ++ Lo) g d ∧ Q Lc Lo g d.dmem

/-- **The start's facts** (3467), as the part before gives them: `X` on the current state. -/
def PS (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ InputsKept a m0 d.dmem ∧ ArgsG m0 g ∧ ∃ σ, RtAt rt σ0 m0 σ d ∧ X g σ d.dmem

end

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

/-- **The tables before `t` finished** in the forms' block at `b`, their coefficients' blocks among `L`. -/
def TablesOk (b : BitVec 64) (t : Nat) : Prop := ∀ t' < t, ∃ p, CoefOk d L p (wd t') ∧ FormOk d b t' p

/-- **The current side's tables before `t` finished**: their coefficients' blocks, at ghosts `210 + t'`, among `L`. -/
def CurOk (g : Nat → BitVec 64) (t : Nat) : Prop := ∀ t' < t, CoefOk d L (g (210 + t')) (wd t')

/-- **A finished side**: its forms' block at `b`, one of `L`, aligned to 16, and its six tables. -/
def SideOk (b : BitVec 64) : Prop := (b, 432) ∈ L ∧ b.toNat % 16 = 0 ∧ TablesOk d L b 6

/-- The sides before `s` finished, their blocks at ghosts `78 + s'`. -/
def SidesOk (g : Nat → BitVec 64) (s : Nat) : Prop := ∀ s' < s, SideOk d L (g (78 + s'))

end

section
variable [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (a : BalanceArgs) (X : XFacts)

/-- The block a nonnull result names: none for a null one. -/
def got (p : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := if p = 0 then [] else [(p, n)]

/-- **After side `s`'s `malloc(432)`**: the sides before finished; a nonnull result the current block, aligned to
16. -/
def PM (s : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  Base rt S σ0 m0 a X fun Lc Lo g d => SidesOk d Lo g s ∧ Lc = got (g 201) 432 ∧ (g 201).toNat % 16 = 0

/-- **Side `s`'s forms' block** (ghost `78 + s`), aligned to 16. -/
def PB (s : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  Base rt S σ0 m0 a X fun Lc Lo g d => SidesOk d Lo g s ∧ Lc = [(g (78 + s), 432)] ∧ (g (78 + s)).toNat % 16 = 0

/-- **After table `t`'s `__rust_alloc`**: the tables before finished (their blocks `Lt`); a nonnull result the
newest block, aligned to 8. -/
def PA (s t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  Base rt S σ0 m0 a X fun Lc Lo g d => SidesOk d Lo g s ∧ (g (78 + s)).toNat % 16 = 0 ∧
    ∃ Lt, Lc = got (g 200) (24 * wd t) ++ Lt ++ [(g (78 + s), 432)] ∧ CurOk d Lt g t ∧ (g 200).toNat % 8 = 0

/-- **After table `t`'s `memset`**: its coefficients' block the newest, all but its last element zero. -/
def PZ (s t : Nat) : (Nat → BitVec 64) → MachineData → Prop :=
  Base rt S σ0 m0 a X fun Lc Lo g d => SidesOk d Lo g s ∧ (g (78 + s)).toNat % 16 = 0 ∧
    ∃ Lt, Lc = (g 200, 24 * wd t) :: Lt ++ [(g (78 + s), 432)] ∧ CurOk d Lt g t ∧ (g 200).toNat % 8 = 0 ∧
      BytesAt d (g 200) (List.replicate (24 * wd t - 24) 0)

/-- **At the sides loop's head** (`cD 0`): the three sides finished; the claims' `Vec` empty (capacity `0`, buffer
`8`, length `0`, ghosts 34 to 36). -/
def PD : (Nat → BitVec 64) → MachineData → Prop :=
  Base rt S σ0 m0 a X fun Lc Lo g d => SidesOk d Lo g 3 ∧ Lc = [] ∧
    g 34 = 0 ∧ g 35 = BitVec.ofNat 64 8 ∧ g 36 = 0

end

/-! ## The snapshot along the part -/

/-- **The snapshot at the start**: `X` on the current state, no blocks. -/
theorem Snap.init {X : XFacts} {S : Nat} {m0 : MachineData} {σ : RtState} {g : Nat → BitVec 64} {d : DataMem}
    (h : X g σ d) : Snap X S m0 σ g d [] :=
  ⟨σ, d, g, h, fun _ _ => rfl, fun _ h => h, fun _ h => h, fun _ h => .inl h, fun _ h => absurd rfl h,
    fun _ ⟨_, h, _⟩ => by cases h⟩

/-- **The snapshot one step on**: the ghosts `X` reads kept, the live blocks kept, data memory kept, the runtime
owning only what it owned or what was not data memory, a byte changed only if the runtime owned it, it was not data
memory, it is `Below` or in a block; the blocks `L'` the runtime's or not data memory before the step, or the old
ones'. -/
theorem Snap.step {X : XFacts} {S : Nat} {m0 : MachineData} {σ σ' : RtState} {g g' : Nat → BitVec 64}
    {d d' : DataMem} {L L' : List (BitVec 64 × Nat)} (h : Snap X S m0 σ g d L) (hg : ∀ j, XGhost j → g' j = g j)
    (hl : KeepsLive σ σ') (hk : Kept d d') (ho : ∀ p, σ'.own p → σ.own p ∨ d.get? p = none)
    (hc : ∀ p, d'.get? p ≠ d.get? p → σ.own p ∨ d.get? p = none ∨ Below S m0 p ∨ InBlk L' p)
    (hL : ∀ p, InBlk L' p → InBlk L p ∨ σ.own p ∨ d.get? p = none) : Snap X S m0 σ' g' d' L' := by
  obtain ⟨σS, dS, gS, hX, hgS, hlS, hkS, hoS, hcS, hLS⟩ := h
  have hnone : ∀ p, d.get? p = none → dS.get? p = none := fun p hp => by
    cases h0 : dS.get? p with
    | none => rfl
    | some _ => have := hkS p (by rw [h0]; rfl); rw [hp] at this; cases this
  have hown : ∀ p, σ.own p ∨ d.get? p = none → σS.own p ∨ dS.get? p = none := fun p hp =>
    hp.elim (hoS p) fun h => .inr (hnone p h)
  have hL' : ∀ p, InBlk L' p → σS.own p ∨ dS.get? p = none := fun p hp =>
    (hL p hp).elim (hLS p) (hown p)
  refine ⟨σS, dS, gS, hX, fun j hj => (hgS j hj).trans (hg j hj).symm, fun b hb => hl b (hlS b hb),
    hkS.trans hk, fun p hp => hown p (ho p hp), fun p hp => ?_, hL'⟩
  by_cases h1 : d.get? p = dS.get? p
  · rw [← h1] at hp
    rcases hc p hp with h | h | h | h
    · exact (hoS p h).imp_right .inl
    · exact .inr (.inl (hnone p h))
    · exact .inr (.inr h)
    · exact (hL' p h).imp_right .inl
  · exact hcS p h1

/-! ## The blocks -/

/-- No blocks. -/
theorem Blocks.nil {σ0 : RtState} {m0 : MachineData} {σ : RtState} {d : MachineData} : Blocks σ0 m0 σ d [] :=
  ⟨List.Pairwise.nil, fun _ h => by cases h⟩

/-- **The blocks across a step** that keeps them live, keeps data memory and gives the runtime none of them. -/
theorem Blocks.step {σ0 : RtState} {m0 : MachineData} {σ σ' : RtState} {d d' : MachineData}
    {L : List (BitVec 64 × Nat)} (h : Blocks σ0 m0 σ d L) (hl : KeepsLive σ σ') (hk : Kept d.dmem d'.dmem)
    (ho : ∀ x ∈ L, ∀ i < x.2, ¬σ'.own (x.1 + BitVec.ofNat 64 i)) : Blocks σ0 m0 σ' d' L :=
  ⟨h.1, fun x hx => ⟨(h.2 x hx).1, ⟨fun i hi => hk _ ((h.2 x hx).2.1.1 i hi), (h.2 x hx).2.1.2.1,
    fun i hi => ⟨((h.2 x hx).2.1.2.2 i hi).1, ho x hx i hi⟩⟩, hl x (h.2 x hx).2.2⟩⟩

/-- **A block handed out**, apart from the blocks before (theirs were not the runtime's and were data memory). -/
theorem Blocks.cons {σ0 : RtState} {m0 : MachineData} {σ σ' : RtState} {d d' : MachineData}
    {L : List (BitVec 64 × Nat)} (h : Blocks σ0 m0 σ d L) {p : BitVec 64} {n : Nat} (hn : 0 < n)
    (hnew : ∀ i < n, σ.own (p + BitVec.ofNat 64 i) ∨ (d.dmem.get? (p + BitVec.ofNat 64 i)).isNone)
    (hb : NewBlk σ0 m0 σ' d' p n) (hlive : (p, n) ∈ σ'.live) (hL : Blocks σ0 m0 σ' d' L) :
    Blocks σ0 m0 σ' d' ((p, n) :: L) := by
  refine ⟨List.Pairwise.cons (fun x hx => ?_) hL.1, fun x hx => ?_⟩
  · have hx' := h.2 x hx
    refine Classical.byContradiction fun hap => ?_
    have hxn : 0 < x.2 := hx'.1
    obtain ⟨q, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart hn hxn hap
    obtain ⟨i, hi, rfl⟩ := addr_of_range h1 h2
    obtain ⟨j, hj, hj'⟩ := addr_of_range h3 h4
    rcases hnew i hi with ho | hu
    · exact (hx'.2.1.2.2 j hj).2 (hj' ▸ ho)
    · have := hx'.2.1.1 j hj
      rw [← hj', Option.isNone_iff_eq_none.mp hu] at this
      cases this
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hn, hb, hlive⟩
    · exact hL.2 x hx

end

end ProverAsm.Bus.X64.Balance.Forms

module

public import ProverAsm.Bus.X64.Sort.Tail
public import ProverAsm.Contract.Sort.Unstable
public import ProverAsm.Model.Sort.Quick
public import ProverAsm.Commit.X64.Finish.Kit
public import Elf.X64.Sym.Cfg.RtKeep

/-!
# The unstable quicksorts: what their cuts' facts share

`core::slice::sort::unstable::quicksort::quicksort` of elements `At` of `sz` bytes, ordered by `Le`, its frame `F`
bytes below the return address. Over the slice `xs` the function was called on, at `v0` (RDI at the entry):

- `Pre`: `QuicksortPre`, the slice's bytes data memory.
- `Out`: the function's outer memory: the runtime's, the stack below the frame, the slice (which the recursion
  writes); the heap part `H` the slice too. `Fr` the frame's bytes, `Sl` the slice's.
- `RtNow σc`: the runtime's state `σc` now, after the calls: `RtPost` from the entry but for the registers.
- `Loop pre cur`: the loop's state: the slice holds `pre ++ cur`, a permutation of `xs`; `pre` is done, `cur` at `v`
  (ghost 20) of `n` (ghost 21) elements; the ancestor pivot (ghost 23, `AncOk`) none, the entry's (`pre` empty) or
  the last of `pre`. The limit (ghost 22) at most `L` (`Lim`), after its decrement at most `L - 1` (`Lim1`).
- `PLp`, `PM3`, `Piv`: the loop's head, after `median3_rec` (its result ghost 28), the pivot chosen (its offset
  ghost 24). `Part`: a partition's state, the pivot at the front of `cur`.
-/

namespace ProverAsm.Bus.X64.Sort.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort

set_option Elab.async false

@[expose] public section

section
variable {α : Type} (At : DataMem → BitVec 64 → α → Prop) (sz F : Nat) (Le : α → α → Prop)

/-- The precondition: `QuicksortPre`, the slice's bytes data memory. -/
def Pre [Kraken.Labels] (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) : Prop :=
  QuicksortPre rt S σ At sz Le L xs m0 ∧ Mapped m0.dmem (reg m0 .rdi) (sz * xs.length)

/-- The function's outer memory: the runtime's, the stack below the frame, the slice. -/
def Out (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - F) a ∨ InRange (reg m0 .rdi) (sz * xs.length) a

/-- The heap part: the slice. -/
abbrev H (xs : List α) (m0 : MachineData) : (Nat → BitVec 64) → BitVec 64 → Prop := Hs m0 sz xs.length

/-- The frame's bytes, the `F` below the entry's RSP. -/
def Fr (m0 : MachineData) (a : BitVec 64) : Prop := InRange (rspOf m0 - BitVec.ofNat 64 F) F a

/-- The slice's bytes. -/
def Sl (xs : List α) (m0 : MachineData) (a : BitVec 64) : Prop := InRange (reg m0 .rdi) (sz * xs.length) a

/-- The runtime now, at `σc`, and memory since the entry: `RtPost` but for the registers, the slice the bytes given,
which the runtime owns none of. -/
def RtNow [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) (σc : RtState)
    (d : MachineData) : Prop :=
  rt.Inv σc d.dmem ∧ LiveApart σc d.dmem ∧
    SameOutside m0.dmem d.dmem
      (fun p ↦ σ.own p ∨ scratch m0 S p ∨ InRange (reg m0 .rdi) (sz * xs.length) p ∨ (m0.dmem.get? p).isNone) ∧
    (∀ p, σc.own p → σ.own p ∨ (m0.dmem.get? p).isNone) ∧ GotSlots σc d.dmem ∧ σc.live = σ.live ∧
    (∀ p, InRange (reg m0 .rdi) (sz * xs.length) p → ¬σc.own p) ∧ SameThreads σ σc

/-- The ancestor pivot `a` of the loop over `cur` after `pre`: none; the entry's, before the first partition; or the
last of `pre`, the pivot the last partition placed. -/
def AncOk (m0 : MachineData) (a : BitVec 64) (pre cur : List α) : Prop :=
  a = 0 ∨ (pre = [] ∧ a = reg m0 .rdx ∧ a ≠ 0 ∧ ∃ p, At m0.dmem a p ∧ ∀ x ∈ cur, Le p x) ∨
    (pre ≠ [] ∧ a = off (reg m0 .rdi) (sz * (pre.length - 1)))

/-- The loop's state: the slice holds `pre ++ cur`, a permutation of `xs`, `pre` done; `cur` at ghost 20, its
length ghost 21; the ancestor pivot ghost 23. -/
def Loop (xs : List α) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) (pre cur : List α) : Prop :=
  ElemsAt At sz d.dmem (reg m0 .rdi) (pre ++ cur) ∧ (pre ++ cur).Perm xs ∧ Model.Sort.Done Le pre cur ∧
    g 20 = off (reg m0 .rdi) (sz * pre.length) ∧ g 21 = BitVec.ofNat 64 cur.length ∧ AncOk At sz Le m0 (g 23) pre cur

/-- The limit, ghost 22: below `2^32`, at most `B`. -/
def Lim (B : Nat) (g : Nat → BitVec 64) : Prop := (g 22).toNat < 2 ^ 32 ∧ (g 22).toNat ≤ B

/-- The limit after its decrement: at most `L - 1`, `L` not `0`. -/
def Lim1 (L : Nat) (g : Nat → BitVec 64) : Prop := 0 < L ∧ Lim (L - 1) g

variable [Kraken.Labels] (rt : Runtime) (S L : Nat) (σ : RtState) (xs : List α) (m0 : MachineData)

/-- At the loop's head: the loop's state, the runtime now, the direction flag clear, at least `33` elements. -/
def PLp (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ 33 ≤ (g 21).toNat ∧ Lim L g ∧
    ∃ σc pre cur, RtNow sz rt S σ xs m0 σc d ∧ Loop At sz Le xs m0 g d pre cur

/-- After `median3_rec`: the limit not `0`, the pivot's address (ghost 28) an element of `cur`. -/
def PM3 (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PLp At sz Le rt S L σ xs m0 g d ∧ 0 < (g 22).toNat ∧ ∃ i, i < (g 21).toNat ∧ g 28 = off (g 20) (sz * i)

/-- The pivot chosen, element `i` of `cur` at the offset ghost 24, the limit decremented; `Q` of `pre`, `cur`, `i`. -/
def Piv (Q : List α → List α → Nat → Prop) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  d.df = false ∧ 33 ≤ (g 21).toNat ∧ Lim1 L g ∧ ∃ σc pre cur i, RtNow sz rt S σ xs m0 σc d ∧
    Loop At sz Le xs m0 g d pre cur ∧ i < cur.length ∧ g 24 = BitVec.ofNat 64 (sz * i) ∧ Q pre cur i

/-- At the ancestor pivot's test: one, the entry's (`born` false) or one the function placed. -/
def PAn (born : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Piv At sz Le rt S L σ xs m0 (fun pre _ _ => g 23 ≠ 0 ∧ (born = true ↔ pre ≠ [])) g d

/-- **A partition's state**: the slice `pre ++ p :: M`, `M` the partition so far of `ys` (the slice after the pivot
`p` went to the front); in the equal partition (`eq`) the pivot at most every element. -/
structure Part (eq : Bool) (g : Nat → BitVec 64) (d : MachineData) (σc : RtState) (pre : List α) (p : α)
    (ys M : List α) : Prop where
  now : RtNow sz rt S σ xs m0 σc d
  df : d.df = false
  lim : Lim1 L g
  mem : ElemsAt At sz d.dmem (reg m0 .rdi) (pre ++ p :: M)
  perm : (pre ++ p :: ys).Perm xs
  done : Model.Sort.Done Le pre (p :: ys)
  anc : AncOk At sz Le m0 (g 23) pre (p :: ys)
  low : eq = true → ∀ y ∈ ys, Le p y
  v : g 20 = off (reg m0 .rdi) (sz * pre.length)
  n : g 21 = BitVec.ofNat 64 (ys.length + 1)
  big : 32 ≤ ys.length

end

/-! ## Leaves and cuts -/

/-- `n` bytes at `b` inside the slice. -/
def InSl {α : Type} (sz : Nat) (xs : List α) (m0 : MachineData) (b : BitVec 64) (n : Nat) : Prop :=
  ∃ o, o + n ≤ sz * xs.length ∧ b = reg m0 .rdi + BitVec.ofNat 64 o

/-- A leaf's writes: the frame's `F` bytes, or bytes of a region inside the slice. -/
def LimOk [Kraken.Labels] {α : Type} (sz F : Nat) (xs : List α) (m0 : MachineData) (A : Cut2)
    (g : Nat → BitVec 64) (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ F) ∨ ∃ b n, (A.regions g)[q.1]? = some (b, n) ∧ q.2.2 ≤ n ∧ InSl sz xs m0 b n

/-- A cut's region beyond the frame: a part of the slice when born, else outside the outer memory and the stack,
data memory at the entry. -/
def RegOk [Kraken.Labels] {α : Type} (sz F S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) (B : Cut2)
    (r : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  0 < n ∧ NoWrap b n ∧ (r ∈ B.born → InSl sz xs m0 b n) ∧
    (r ∉ B.born → ∀ i < n, ¬Out sz F S σ xs m0 (b + BitVec.ofNat 64 i) ∧
      (m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome ∧ ¬scratchRet m0 S (b + BitVec.ofNat 64 i))

/-- A cut of the function. -/
abbrev AtQ [Host] {α : Type} (sz F k S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) (c : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m0 F (Out sz F S σ xs m0) (H sz xs m0) c P g st (rtRel σ.own)

/-- Where the function's run ends: its return with `SortPost`, or `Stp`. -/
abbrev DonePS [Host] (Stp : MachineState → Prop) {α : Type} (At : DataMem → BitVec 64 → α → Prop) (sz : Nat)
    (Le : α → α → Prop) (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) :
    MachineState → Prop :=
  DoneS Stp rt S σ At sz (List.Pairwise Le) xs m0

/-- Where the function's run ends: its return with `SortPost`, or a stop entry. -/
abbrev DoneP [Host] {α : Type} (At : DataMem → BitVec 64 → α → Prop) (sz : Nat) (Le : α → α → Prop)
    (rt : Runtime) (S : Nat) (σ : RtState) (xs : List α) (m0 : MachineData) : MachineState → Prop :=
  ProverAsm.Bus.X64.Sort.Done rt S σ At sz (List.Pairwise Le) xs m0

/-- A cut's facts replaced by others that hold. -/
theorem AtQ.withP [Host] {α : Type} {sz F k S : Nat} {σ : RtState} {xs : List α} {m0 : MachineData} {c : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtQ sz F k S σ xs m0 c P g st) (hP : P' g st.data) : AtQ sz F k S σ xs m0 c P' g st :=
  ⟨hA.pc, hA.fixed, hA.wf, hA.m, hA.kept, hA.frame, hA.outer, hA.born, hP⟩

/-- The pivot's facts weakened. -/
theorem Piv.mono [Kraken.Labels] {α : Type} {At : DataMem → BitVec 64 → α → Prop} {sz : Nat} {Le : α → α → Prop}
    {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List α} {m0 : MachineData}
    {Q Q' : List α → List α → Nat → Prop} (hQ : ∀ pre cur i, Q pre cur i → Q' pre cur i) {g : Nat → BitVec 64}
    {d : MachineData} (h : Piv At sz Le rt S L σ xs m0 Q g d) : Piv At sz Le rt S L σ xs m0 Q' g d := by
  obtain ⟨h1, h2, h3, σc, pre, cur, i, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, σc, pre, cur, i, h4, h5, h6, h7, hQ _ _ _ h8⟩

theorem ww_of_edgeOk2 [Kraken.Labels] {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ' A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

theorem ww_of_tailOk [Kraken.Labels] {F : Nat} {A : Cut} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (h : ProverAsm.Commit.X64.Finish.tailOk F A Sy lim = true) : writesWithin Sy lim = true := by
  simp only [ProverAsm.Commit.X64.Finish.tailOk, Bool.and_eq_true] at h
  exact h.1.2

theorem ww_of_callOk2 [Kraken.Labels] {σ' : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {res : List (Reg64 × Nat)} {resM lim clim cp : List (Nat × Nat × Nat)}
    (h : callOk2 σ' res resM A B p Sy lim clim cp = true) : writesWithin Sy lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

end

end ProverAsm.Bus.X64.Sort.Qs

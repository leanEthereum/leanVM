module

public import X86.Pilot.StackOpenBasisDefs

/-!
# `stack_open::open`'s basis: a claim's pattern, directives 353 to 479 (interface)

The asm (claim `c` in RBX, RBP its slot of the `Vec<&StackClaim>`, R12 the patterns' pointer, frame 328/336/344 the
patterns' `Vec`):

- 353 to 361: `eq_part(&frame 688, point, offset, 0..6)` (`At362`, `pi` in a block).
- 362 to 368: the length check (64, `try_into`), `memcpy(&frame 1264, gamma.ptr, 1024)` (`At369`, R15 the block).
- 369 to 372: `free(gamma.ptr)` when its capacity is nonzero (`At373`).
- 373 to 379: RBP to the next slot, RDI `c + 1`, R14 the patterns' count `L`, R13 `1048 L`, RAX the patterns' end,
  RCX the first (`At380 c 0`).
- 380 to 399, the search: at pattern `j` (RCX) the end gives `At415`; else the elements' loop (385, RCX `32 + 16 e`,
  R15 pattern `j`) compares element `e` of its `pi` with frame `1264 + 16 e`: a difference goes to `At380 c (j + 1)`,
  all 64 equal to `At400 c j`.
- 400 to 414: `c` pushed on pattern `j`'s claims (`grow_one` when full), to 442.
- 415 to 441: `malloc(8)` for `vec![c]`, `grow_one` of the patterns when full, the new `Pattern` written at index `L`
  (`memcpy` of `pi`), the count `L + 1`, to 442.
- 442 to 445: RBX `c + 1`; the next claim (`At353 (c + 1)`), or 446 to 478: `from_elem` of `A` and the rows'
  loop's frame words (`At479 0`).

`Fix353` is what every cut keeps; `piOf m c` claim `c`'s `pi` (`eqPart point offset 0 6`), `patL m c` the patterns'
count before it. Steps `H353` to `H442`; `b353` composes them (the search by `Sym.loop` on `66 (L - j) + 65` at 380
and `66 (L - j) + 64 - e` at 385).
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
  X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenSpec X86.Pilot.StackOpenHead

@[expose] public section

/-- Claim `c`'s `pi`: `eq_part(point, offset, 0..6)`. -/
def piOf [XHostV] (m : MachineData) (c : Nat) : List V :=
  eqPart ((claimsOf m).getD c ⟨0, []⟩).point ((claimsOf m).getD c ⟨0, []⟩).offset 0 6

/-- The patterns' count before claim `c`. -/
def patL [XHostV] (m : MachineData) (c : Nat) : Nat := (patsTo (claimsOf m) c).length

/-- Pattern `j`'s `pi` before claim `c`. -/
def patPi [XHostV] (m : MachineData) (c j : Nat) : List V := ((patsTo (claimsOf m) c).getD j ⟨[], []⟩).pi

section
variable [XHostV] [AllocModel]

/-- Claim `c`'s slot of the `Vec<&StackClaim>` (frame 296). -/
def slotP (m : MachineData) (d : DataMem) (c : Nat) : BitVec 64 := at' (word d (at' (B m) 296)) (8 * c)

/-- **What every cut of claim `c`'s pattern keeps**: `FixB`, `c ≤ n`, frame 8 the slots' end, 96 `n`, the terms'
blocks owned, the loop's base state. -/
structure Fix353 (C : Callees) (K : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  fx : FixB C K m lam phi st
  lt : c < clN m + 1
  w8 : word st.data.dmem (at' (B m) 8) = slotP m st.data.dmem (clN m + 1)
  w96 : word st.data.dmem (at' (B m) 96) = BitVec.ofNat 64 (clN m)
  own : TermsOwn m st.data.dmem (at' (B m) 304)
  base : ∃ sb, BaseB C K m lam phi sb st

/-- The registers through the search: RBX `c`, RBP the next slot, R12 the patterns' pointer, RDI `c + 1`, R14 the
count `L`, R13 `1048 L`, RAX the patterns' end. -/
structure Reg380 (m : MachineData) (c : Nat) (d : MachineData) : Prop where
  rbx : reg d .rbx = BitVec.ofNat 64 c
  rbp : reg d .rbp = slotP m d.dmem (c + 1)
  r12 : reg d .r12 = word d.dmem (at' (B m) 336)
  rdi : reg d .rdi = BitVec.ofNat 64 (c + 1)
  r14 : reg d .r14 = BitVec.ofNat 64 (patL m c)
  r13 : reg d .r13 = BitVec.ofNat 64 (1048 * patL m c)
  rax : reg d .rax = at' (word d.dmem (at' (B m) 336)) (1048 * patL m c)

/-- **Claim `c`'s state `s0` at cut 353 and what the steps since keep**: `Fix353` and the terms at `s0`; written only
the stack, the registry and bytes not data memory at `s0` (`pi`'s block among them); data memory and its registry
entries kept; the frame words but 688 to 712 and 1264 to 2288, and the terms' header and the powers' kept. -/
structure Prev353 (C : Callees) (K : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (s0 st : MachineState) :
    Prop where
  f : Fix353 C K m lam phi c s0
  terms : TermsAt s0.data.dmem (at' (B m) 304) (tAt m c 0)
  fr : SameOutside s0.data.dmem st.data.dmem fun q =>
    ((rspOf m).toNat - (stack + 5464 + K) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) ∨ InRange base size q ∨
      s0.data.dmem.get? q = none
  kp : Kept s0.data.dmem st.data.dmem
  lv : ∀ q, (s0.data.dmem.get? q).isSome → live st.data.dmem q = live s0.data.dmem q
  kw : ∀ o, o + 8 ≤ 5424 → (o + 8 ≤ 688 ∨ 712 ≤ o) → (o + 8 ≤ 1264 ∨ 2288 ≤ o) →
    word st.data.dmem (at' (B m) o) = word s0.data.dmem (at' (B m) o)
  kb : ∀ q, InRange (at' (B m) 304) 80 q ∨ InRange (at' (B m) 1128) 24 q → st.data.dmem.get? q = s0.data.dmem.get? q
  blk : ∀ q, InRange (ptrAt st.data.dmem (at' (B m) 688)) (capAt st.data.dmem (at' (B m) 688) * 16) q →
    s0.data.dmem.get? q = none

/-- **Cut 362**, back from `eq_part`: RBX `c`, RBP its slot, R12 the patterns' pointer; `pi` at frame 688 in an owned
block of 64 elements; the terms with the first `c` claims' patterns. -/
structure At362 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 362)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  rbp : reg st.data .rbp = slotP m st.data.dmem c
  r12 : reg st.data .r12 = word st.data.dmem (at' (B m) 336)
  gLen : lenAt st.data.dmem (at' (B m) 688) = 64
  gam : vecE st.data.dmem (at' (B m) 688) = piOf m c
  gO : OwnV m st.data.dmem (at' (B m) 688) 16
  prev : ∃ s0, Prev353 C K m lam phi c s0 st

/-- **Cut 369**, back from `memcpy`: as 362, R15 `pi`'s block, `pi` also at frame 1264. -/
structure At369 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 369)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  rbp : reg st.data .rbp = slotP m st.data.dmem c
  r12 : reg st.data .r12 = word st.data.dmem (at' (B m) 336)
  r15 : reg st.data .r15 = ptrAt st.data.dmem (at' (B m) 688)
  gO : OwnV m st.data.dmem (at' (B m) 688) 16
  pi : esAt st.data.dmem (at' (B m) 1264) 64 = piOf m c
  prev : ∃ s0, Prev353 C K m lam phi c s0 st

/-- **Cut 373**, `pi`'s block freed: `pi` at frame 1264. -/
structure At373 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 373)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rbx : reg st.data .rbx = BitVec.ofNat 64 c
  rbp : reg st.data .rbp = slotP m st.data.dmem c
  r12 : reg st.data .r12 = word st.data.dmem (at' (B m) 336)
  pi : esAt st.data.dmem (at' (B m) 1264) 64 = piOf m c

/-- **Cut 380**, the search at pattern `j ≤ L` (RCX), the patterns before it different from `pi`. -/
structure At380 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 380)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rg : Reg380 m c st.data
  pi : esAt st.data.dmem (at' (B m) 1264) 64 = piOf m c
  jl : j ≤ patL m c
  rcx : reg st.data .rcx = at' (word st.data.dmem (at' (B m) 336)) (1048 * j)
  ne : ∀ j' < j, patPi m c j' ≠ piOf m c

/-- **Cut 385**, pattern `j < L`'s element `e < 64` next (R15 the pattern, RCX `32 + 16 e`), the elements before it
equal to `pi`'s. -/
structure At385 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c j e : Nat)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 385)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rg : Reg380 m c st.data
  pi : esAt st.data.dmem (at' (B m) 1264) 64 = piOf m c
  jl : j < patL m c
  el : e < 64
  r15 : reg st.data .r15 = at' (word st.data.dmem (at' (B m) 336)) (1048 * j)
  rcx : reg st.data .rcx = BitVec.ofNat 64 (32 + 16 * e)
  ne : ∀ j' < j, patPi m c j' ≠ piOf m c
  eq : ∀ e' < e, (patPi m c j).getD e' 0 = (piOf m c).getD e' 0

/-- **Cut 400**, pattern `j` is `pi`'s, the first such (R15 it). -/
structure At400 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c j : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 400)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rg : Reg380 m c st.data
  jl : j < patL m c
  r15 : reg st.data .r15 = at' (word st.data.dmem (at' (B m) 336)) (1048 * j)
  ne : ∀ j' < j, patPi m c j' ≠ piOf m c
  hit : patPi m c j = piOf m c

/-- **Cut 415**, no pattern is `pi`'s. -/
structure At415 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 415)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m c 0)
  rg : Reg380 m c st.data
  pi : esAt st.data.dmem (at' (B m) 1264) 64 = piOf m c
  ne : ∀ j' < patL m c, patPi m c j' ≠ piOf m c

/-- **Cut 442**, claim `c` added (`patsTo (c + 1)`): RDI `c + 1`, RBP the next slot, R12 the patterns' pointer. -/
structure At442 (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c : Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 442)
  f : Fix353 C K m lam phi c st
  terms : TermsAt st.data.dmem (at' (B m) 304) (tAt m (c + 1) 0)
  rdi : reg st.data .rdi = BitVec.ofNat 64 (c + 1)
  rbp : reg st.data .rbp = slotP m st.data.dmem (c + 1)
  r12 : reg st.data .r12 = word st.data.dmem (at' (B m) 336)

/-! ## The steps -/

/-- **`eq_part(point, offset, 0..6)`**. -/
def H353 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At353 C K k m lam phi c st → Eventually stepX (At362 C K k m lam phi c) st

/-- **The length check and `memcpy`**. -/
def H362 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At362 C K k m lam phi c st → Eventually stepX (At369 C K k m lam phi c) st

/-- **`free(gamma.ptr)`**. -/
def H369 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At369 C K k m lam phi c st → Eventually stepX (At373 C K k m lam phi c) st

/-- **Into the search**. -/
def H373 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At373 C K k m lam phi c st → Eventually stepX (At380 C K k m lam phi c 0) st

/-- **A pattern of the search**: its elements' loop, or none left. -/
def H380 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c j st, At380 C K k m lam phi c j st →
    Eventually stepX (fun st' => At385 C K k m lam phi c j 0 st' ∨ At415 C K k m lam phi c st') st

/-- **An element**: the next, a difference (the next pattern), or all equal. -/
def H385 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c j e st, At385 C K k m lam phi c j e st →
    Eventually stepX (fun st' => At385 C K k m lam phi c j (e + 1) st' ∨ At400 C K k m lam phi c j st' ∨
      At380 C K k m lam phi c (j + 1) st') st

/-- **A match**: `c` pushed on its claims. -/
def H400 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c j st, At400 C K k m lam phi c j st →
    Eventually stepX (At442 C K k m lam phi c) st

/-- **No match**: a new pattern. -/
def H415 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At415 C K k m lam phi c st → Eventually stepX (At442 C K k m lam phi c) st

/-- **The next claim**, or `A` and the rows' loop. -/
def H442 (C : Callees) (K k : Nat) : Prop :=
  ∀ m, Pre C K m → ∀ lam phi c st, At442 C K k m lam phi c st →
    Eventually stepX (fun st' => At353 C K k m lam phi (c + 1) st' ∨ At479 C K k m lam phi 0 st') st

/-! ## The composition -/

/-- The search's cuts with their measure. -/
def Srch (C : Callees) (K k : Nat) (m : MachineData) (lam : V) (phi : List V) (c n : Nat) (st : MachineState) :
    Prop :=
  (∃ j, At380 C K k m lam phi c j st ∧ n = 66 * (patL m c - j) + 65) ∨
    (∃ j e, At385 C K k m lam phi c j e st ∧ n = 66 * (patL m c - j) + 64 - e)

/-- **The search**: to a match or none. -/
theorem search {C : Callees} {K k : Nat} (h380 : H380 C K k) (h385 : H385 C K k) {m : MachineData}
    (hpre : Pre C K m) {lam : V} {phi : List V} {c : Nat} {st : MachineState}
    (a : At380 C K k m lam phi c 0 st) :
    Eventually stepX (fun st' => (∃ j, At400 C K k m lam phi c j st') ∨ At415 C K k m lam phi c st') st := by
  refine Sym.loop (I := Srch C K k m lam phi c) (fun n s hs => ?_) (Or.inl ⟨0, a, rfl⟩)
  rcases hs with ⟨j, a1, rfl⟩ | ⟨j, e, a1, rfl⟩
  · refine (h380 m hpre lam phi c j s a1).mono fun s' h => ?_
    rcases h with h | h
    · have := h.jl
      exact .inr ⟨66 * (patL m c - j) + 64, by omega, .inr ⟨j, 0, h, by omega⟩⟩
    · exact .inl (.inr h)
  · have hj := a1.jl
    have he := a1.el
    refine (h385 m hpre lam phi c j e s a1).mono fun s' h => ?_
    rcases h with h | h | h
    · exact .inr ⟨66 * (patL m c - j) + 64 - (e + 1), by omega, .inr ⟨j, e + 1, h, rfl⟩⟩
    · exact .inl (.inl ⟨j, h⟩)
    · exact .inr ⟨66 * (patL m c - (j + 1)) + 65, by omega, .inl ⟨j + 1, h, rfl⟩⟩

/-- **`B353` from its steps.** -/
theorem b353 {C : Callees} {K k : Nat} (h353 : H353 C K k) (h362 : H362 C K k) (h369 : H369 C K k)
    (h373 : H373 C K k) (h380 : H380 C K k) (h385 : H385 C K k) (h400 : H400 C K k) (h415 : H415 C K k)
    (h442 : H442 C K k) : B353 C K k := by
  intro m hpre lam phi c st a
  refine Eventually.bind (h353 m hpre lam phi c st a) fun st1 a1 => ?_
  refine Eventually.bind (h362 m hpre lam phi c st1 a1) fun st2 a2 => ?_
  refine Eventually.bind (h369 m hpre lam phi c st2 a2) fun st3 a3 => ?_
  refine Eventually.bind (h373 m hpre lam phi c st3 a3) fun st4 a4 => ?_
  refine Eventually.bind (search h380 h385 hpre a4) fun st5 a5 => ?_
  have to442 : Eventually stepX (At442 C K k m lam phi c) st5 := by
    rcases a5 with ⟨j, a5⟩ | a5
    · exact h400 m hpre lam phi c j st5 a5
    · exact h415 m hpre lam phi c st5 a5
  exact Eventually.bind to442 fun st6 a6 => h442 m hpre lam phi c st6 a6

end

end

end X86.Pilot.StackOpenBasis

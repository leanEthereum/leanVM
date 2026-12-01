module

public import X86.Pilot.EqSumsCuts

/-!
# `multilinear::eq_sums`: the steps and their composition

One proposition per step between the cuts of `EqSumsCuts` (a walk, joined at a call by the callee's contract, or a
`DIV`), and the contract from them (`spec_of`) by the two loops: the combine loop over the blocks (`H152`, over
`blocks - b`) and the XOR loop over the slots (`H162`, over `cols - u`). The steps from 122 to the combine loop's end
take `cols > 0`; with no column `w102` goes to 134 without a sums' block, `w134` to 181, and the skip loop (`Z221`,
over `blocks - b`) to 184.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym

@[expose] public section

variable [XHostV] [AllocModel] (D k : Nat)

/-- The entry: walk `w0`, `eq_table(lo)`. -/
def EntryOk : Prop :=
  ∀ m, Pre D m → Eventually stepX (fun st => ∃ lo, A21 D k m lo st) ⟨m, Host.addrOf k⟩

/-- `w21`, `eq_table(hi)`. -/
def S21 : Prop :=
  ∀ m, Pre D m → ∀ lo st, A21 D k m lo st → Eventually stepX (fun st' => ∃ hi, A28 D k m lo hi st') st

/-- `w28` (the copies, `rows`, the closure), `DIV` at 64 or 32 bits. -/
def S28 : Prop :=
  ∀ m, Pre D m → ∀ lo hi st, A28 D k m lo hi st →
    Eventually stepX (fun st' => ADiv D k 61 m lo hi st' ∨ ADiv D k 66 m lo hi st') st

/-- The 64-bit `DIV`'s jump to 66. -/
def S61 : Prop :=
  ∀ m, Pre D m → ∀ lo hi st, ADiv D k 61 m lo hi st → Eventually stepX (ADiv D k 66 m lo hi) st

/-- `w66`: `blocks`, to the slots' `malloc`. -/
def S66 : Prop :=
  ∀ m, Pre D m → ∀ lo hi st, ADiv D k 66 m lo hi st → Eventually stepX (A81 D k m lo hi) st

/-- `w81`, `malloc(24 blocks)`. -/
def S81 : Prop :=
  ∀ m, Pre D m → ∀ lo hi st, A81 D k m lo hi st → Eventually stepX (fun st' => ∃ a, A84 D k m lo hi a st') st

/-- `w84`: the null check, the slots' capacity. -/
def S84 : Prop :=
  ∀ m, Pre D m → ∀ lo hi a st, A84 D k m lo hi a st → Eventually stepX (A88 D k m lo hi a) st

/-- `w88`: the closure, `dispatch` over `New_call_39`. -/
def S88 : Prop :=
  ∀ m, Pre D m → ∀ lo hi a st, A88 D k m lo hi a st →
    Eventually stepX (fun st' => ∃ ps, A102 D k m lo hi a ps st') st

/-- `w102`: the size check, `malloc(16 cols)`, or with no column to 134. -/
def S102 : Prop :=
  ∀ m, Pre D m → ∀ lo hi a ps st, A102 D k m lo hi a ps st →
    Eventually stepX (fun st' => (0 < cN m ∧ ∃ s, A122 D k m lo hi a s ps st') ∨ Z134 D k m lo hi a st') st

/-- No column: `w134` to 181. -/
def Z134S : Prop :=
  ∀ m, Pre D m → ∀ lo hi a st, Z134 D k m lo hi a st → Eventually stepX (Z181 D k m lo hi a) st

/-- No column: `w181` to the skip loop. -/
def Z181S : Prop :=
  ∀ m, Pre D m → ∀ lo hi a st, Z181 D k m lo hi a st → Eventually stepX (Z221 D k m lo hi a 0) st

/-- No column: `w221`, slot `b` skipped. -/
def Z221S : Prop :=
  ∀ m, Pre D m → ∀ lo hi a b st, Z221 D k m lo hi a b st →
    Eventually stepX (fun st' => Z221 D k m lo hi a (b + 1) st' ∨ A184 D k m lo hi a (n64 8) st') st

/-- `w122`: the null check, the sums' capacity. -/
def S122 : Prop :=
  ∀ m, Pre D m → 0 < cN m → ∀ lo hi a s ps st, A122 D k m lo hi a s ps st →
    Eventually stepX (A134 D k m lo hi a s ps) st

/-- `w134`: `memset`. -/
def S134 : Prop :=
  ∀ m, Pre D m → 0 < cN m → ∀ lo hi a s ps st, A134 D k m lo hi a s ps st →
    Eventually stepX (A142 D k m lo hi a s ps) st

/-- `w142`: to the combine loop. -/
def S142 : Prop :=
  ∀ m, Pre D m → 0 < cN m → ∀ lo hi a s ps st, A142 D k m lo hi a s ps st →
    Eventually stepX (H152 D k m lo hi a s ps 0) st

/-- `w152`: block `b`'s header, to the XOR loop. -/
def S152 : Prop :=
  ∀ m, Pre D m → 0 < cN m → ∀ lo hi a s ps b st, H152 D k m lo hi a s ps b st →
    Eventually stepX (H162 D k m lo hi a s ps b 0) st

/-- `w162`: one slot XORed in; after the last, `free(ps b)`. -/
def S162 : Prop :=
  ∀ m, Pre D m → 0 < cN m → ∀ lo hi a s ps b u st, H162 D k m lo hi a s ps b u st →
    Eventually stepX (fun st' => H162 D k m lo hi a s ps b (u + 1) st' ∨ A180 D k m lo hi a s ps b st') st

/-- `w180`: the next block, or past the last. -/
def S180 : Prop :=
  ∀ m, Pre D m → 0 < cN m → ∀ lo hi a s ps b st, A180 D k m lo hi a s ps b st →
    Eventually stepX (fun st' => H152 D k m lo hi a s ps (b + 1) st' ∨ A184 D k m lo hi a s st') st

/-- `w184`: `free(slots)`. -/
def S184 : Prop :=
  ∀ m, Pre D m → ∀ lo hi a s st, A184 D k m lo hi a s st → Eventually stepX (A189 D k m lo hi s) st

/-- `w189`: the output, `free(hi)`. -/
def S189 : Prop :=
  ∀ m, Pre D m → ∀ lo hi s st, A189 D k m lo hi s st → Eventually stepX (A199 D k m lo s) st

/-- `w199`: `free(lo)`. -/
def S199 : Prop :=
  ∀ m, Pre D m → ∀ lo s st, A199 D k m lo s st → Eventually stepX (A204 D k m s) st

/-- `w204`: the pops, the return. -/
def S204 : Prop :=
  ∀ m, Pre D m → ∀ s st, A204 D k m s st → Eventually stepX (Ret D m) st

/-- Every step. -/
structure Steps : Prop where
  entry : EntryOk D k
  s21 : S21 D k
  s28 : S28 D k
  s61 : S61 D k
  s66 : S66 D k
  s81 : S81 D k
  s84 : S84 D k
  s88 : S88 D k
  s102 : S102 D k
  z134 : Z134S D k
  z181 : Z181S D k
  z221 : Z221S D k
  s122 : S122 D k
  s134 : S134 D k
  s142 : S142 D k
  s152 : S152 D k
  s162 : S162 D k
  s180 : S180 D k
  s184 : S184 D k
  s189 : S189 D k
  s199 : S199 D k
  s204 : S204 D k

section loops
variable {D k} (hs : Steps D k) {m : MachineData} (hpre : Pre D m)
include hs hpre

/-- **The skip loop** (no column): from slot `b`'s head, past the loop. -/
theorem zLoop {lo hi a : BitVec 64} {b : Nat} (st : MachineState) (hH : Z221 D k m lo hi a b st) :
    Eventually stepX (A184 D k m lo hi a (n64 8)) st :=
  Sym.loop (Q := A184 D k m lo hi a (n64 8)) (fun n st => ∃ b, Z221 D k m lo hi a b st ∧ n = bk m - b)
    (fun _ st ⟨b, hH, hn⟩ => Eventually.mono (hs.z221 m hpre lo hi a b st hH) fun _ h => h.elim
      (fun hH' => .inr ⟨bk m - (b + 1), by have := hH.lt; omega, b + 1, hH', rfl⟩) .inl) ⟨b, hH, rfl⟩

variable (hc0 : 0 < cN m)
include hc0

/-- **The XOR loop**: from slot `u`'s head, `free(ps b)`'s return. -/
theorem xorLoop {lo hi a s : BitVec 64} {ps : Nat → BitVec 64} {b u : Nat} (st : MachineState)
    (hH : H162 D k m lo hi a s ps b u st) : Eventually stepX (A180 D k m lo hi a s ps b) st :=
  Sym.loop (Q := A180 D k m lo hi a s ps b) (fun n st => ∃ u, H162 D k m lo hi a s ps b u st ∧ n = cN m - u)
    (fun _ st ⟨u, hH, hn⟩ => Eventually.mono (hs.s162 m hpre hc0 lo hi a s ps b u st hH) fun _ h => h.elim
      (fun hH' => .inr ⟨cN m - (u + 1), by have := hH.ul; omega, u + 1, hH', rfl⟩) .inl) ⟨u, hH, rfl⟩

/-- **The combine loop**: from block `b`'s head, past the loop. -/
theorem combLoop {lo hi a s : BitVec 64} {ps : Nat → BitVec 64} {b : Nat} (st : MachineState)
    (hH : H152 D k m lo hi a s ps b st) : Eventually stepX (A184 D k m lo hi a s) st :=
  Sym.loop (Q := A184 D k m lo hi a s) (fun n st => ∃ b, H152 D k m lo hi a s ps b st ∧ n = bk m - b)
    (fun _ st ⟨b, hH, hn⟩ => Eventually.bind (hs.s152 m hpre hc0 lo hi a s ps b st hH) fun st1 h1 =>
      Eventually.bind (xorLoop hs hpre hc0 st1 h1) fun st2 h2 =>
        Eventually.mono (hs.s180 m hpre hc0 lo hi a s ps b st2 h2) fun _ h => h.elim
          (fun hH' => .inr ⟨bk m - (b + 1), by have := hH.lp.lt; omega, b + 1, hH', rfl⟩) .inl) ⟨b, hH, rfl⟩

end loops

/-- **The contract from the steps.** -/
theorem spec_of {D k : Nat} (hs : Steps D k) : Spec (Host.addrOf k) (Pre D) (Post D) := by
  intro m hpre
  refine Eventually.bind (hs.entry m hpre) fun st1 ⟨lo, h1⟩ => ?_
  refine Eventually.bind (hs.s21 m hpre lo st1 h1) fun st2 ⟨hi, h2⟩ => ?_
  refine Eventually.bind (hs.s28 m hpre lo hi st2 h2) fun st3 h3 => ?_
  refine Eventually.bind (h3.elim (fun h => hs.s61 m hpre lo hi _ h) (fun h => .done _ h)) fun st4 h4 => ?_
  refine Eventually.bind (hs.s66 m hpre lo hi st4 h4) fun st5 h5 => ?_
  refine Eventually.bind (hs.s81 m hpre lo hi st5 h5) fun st6 ⟨a, h6⟩ => ?_
  refine Eventually.bind (hs.s84 m hpre lo hi a st6 h6) fun st7 h7 => ?_
  refine Eventually.bind (hs.s88 m hpre lo hi a st7 h7) fun st8 ⟨ps, h8⟩ => ?_
  refine Eventually.bind (hs.s102 m hpre lo hi a ps st8 h8) fun st9 h9 => ?_
  refine Eventually.bind (p := fun st => ∃ s, A184 D k m lo hi a s st) ?_ fun st13 ⟨s, h13⟩ => ?_
  · rcases h9 with ⟨hc0, s, h9⟩ | h9
    · refine Eventually.bind (hs.s122 m hpre hc0 lo hi a s ps st9 h9) fun st10 h10 => ?_
      refine Eventually.bind (hs.s134 m hpre hc0 lo hi a s ps st10 h10) fun st11 h11 => ?_
      refine Eventually.bind (hs.s142 m hpre hc0 lo hi a s ps st11 h11) fun st12 h12 => ?_
      exact Eventually.mono (combLoop hs hpre hc0 st12 h12) fun st h => ⟨s, h⟩
    · refine Eventually.bind (hs.z134 m hpre lo hi a st9 h9) fun st10 h10 => ?_
      refine Eventually.bind (hs.z181 m hpre lo hi a st10 h10) fun st11 h11 => ?_
      exact Eventually.mono (zLoop hs hpre st11 h11) fun st h => ⟨n64 8, h⟩
  refine Eventually.bind (hs.s184 m hpre lo hi a s st13 h13) fun st14 h14 => ?_
  refine Eventually.bind (hs.s189 m hpre lo hi s st14 h14) fun st15 h15 => ?_
  refine Eventually.bind (hs.s199 m hpre lo s st15 h15) fun st16 h16 => ?_
  exact Eventually.mono (hs.s204 m hpre s st16 h16) fun _ h => h

end

end X86.Pilot.EqSums

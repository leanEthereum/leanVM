/-
  LeanVM.Guest.Image.Code

  An instruction's record in the bytecode's image: its fields, what they say, and the kernel's check
  that a list of records is a list of instructions'.
-/

module

public import LeanVM.Guest.Image.Rec
public import Statement.LeanIsa

/-!
# The bytecode's records

The bytecode's image holds a **record** per instruction, in program order (`Data.blocks` joined).
From the low bits: the record's pc (20 bits), the instruction's kind (3 bits: `xor`, `mul`, `set`,
`deref`, `jump`, `keccak`), its offsets (24 bits each, from bit 23), then a `set`'s limbs (64 bits
each, from bit 47), a `deref`'s mode (2 bits, at 95), or a `KECCAK`'s parities and output cells
(1, 1 and 2 bits, from 215). As in the core IR's records (`Rec.lean`), the pc comes first so that
records differ in their low bits, and a field never moves.

`CodeOf r pc i`: record `r` is instruction `i`'s at `pc` (`instrOf` reads it back). `codeOk is rs pc`
checks, field by field, that the records `rs` are the instructions `is`', from `pc` on
(`codeOk_spec`); a list joined from slices is checked slice by slice (`codeOk_append`).
-/

namespace LeanVM.Guest.Image

open LeanVM.Semantics LeanVM.Guest.Local

@[expose] public section

namespace Code

/-- The record's pc. -/
def pos (r : ℕ) : ℕ := bits r 0 20

/-- The record's kind. -/
def kind (r : ℕ) : ℕ := bits r 20 3

/-- Offset `k`. -/
def off (r k : ℕ) : ℕ := bits r (Nat.add 23 (Nat.mul 24 k)) 24

/-- A `set`'s low limb. -/
def imm0 (r : ℕ) : ℕ := bits r 47 64

/-- A `set`'s high limb. -/
def imm1 (r : ℕ) : ℕ := bits r 111 64

/-- A `deref`'s mode. -/
def mode (r : ℕ) : ℕ := bits r 95 2

/-- A `KECCAK`'s input parity. -/
def inOdd (r : ℕ) : ℕ := bits r 215 1

/-- A `KECCAK`'s output parity. -/
def outOdd (r : ℕ) : ℕ := bits r 216 1

/-- A `KECCAK`'s output cells. -/
def cells (r : ℕ) : ℕ := bits r 217 2

end Code

/-- A `deref` mode's code. -/
def modeCode : DerefMode → ℕ
  | .cell => 0
  | .pc => 1
  | .fp => 2

/-- The `deref` mode of a code. -/
def modeOf (m : ℕ) : DerefMode := if m = 0 then .cell else if m = 1 then .pc else .fp

/-- A `KECCAK`'s output cells' code. -/
def cellsCode : KeccakOutputCells → ℕ
  | .one => 0
  | .two => 1
  | .all => 2

/-- The output cells of a code. -/
def cellsOf (m : ℕ) : KeccakOutputCells := if m = 0 then .one else if m = 1 then .two else .all

/-- The instruction a record holds. -/
def instrOf (r : ℕ) : OffsetInstruction :=
  if Code.kind r = 0 then .xor (Code.off r 0) (Code.off r 1) (Code.off r 2)
  else if Code.kind r = 1 then .mul (Code.off r 0) (Code.off r 1) (Code.off r 2)
  else if Code.kind r = 2 then .set (Code.off r 0) (Code.imm0 r) (Code.imm1 r)
  else if Code.kind r = 3 then .deref (Code.off r 0) (Code.off r 1) (Code.off r 2) (modeOf (Code.mode r))
  else if Code.kind r = 4 then .jump (Code.off r 0) (Code.off r 1) (Code.off r 2)
  else .keccak (Code.off r 0) (Code.off r 1) (Code.off r 2) (Code.off r 3) (Code.off r 4) (Code.off r 5)
    (Code.off r 6) (Code.off r 7) (Code.inOdd r = 1) (Code.outOdd r = 1) (cellsOf (Code.cells r))

/-- **Record `r` is instruction `i`'s, at `pc`.** -/
structure CodeOf (r pc : ℕ) (i : OffsetInstruction) : Prop where
  pos : Code.pos r = pc
  instr : instrOf r = i

/-! ## The check -/

/-- Offsets `a`, `b`, `c` are the record's first three. -/
noncomputable def off3 (r a b c : ℕ) : Bool :=
  Nat.beq (Code.off r 0) a && Nat.beq (Code.off r 1) b && Nat.beq (Code.off r 2) c

/-- **The check of `CodeOf r pc i`.** -/
noncomputable def instrOk (r pc : ℕ) (i : OffsetInstruction) : Bool :=
  Nat.beq (Code.pos r) pc &&
  OffsetInstruction.casesOn (motive := fun _ ↦ Bool) i
    (fun a b c ↦ Nat.beq (Code.kind r) 0 && off3 r a b c)
    (fun a b c ↦ Nat.beq (Code.kind r) 1 && off3 r a b c)
    (fun o k0 k1 ↦ Nat.beq (Code.kind r) 2 && Nat.beq (Code.off r 0) o && Nat.beq (Code.imm0 r) k0 &&
      Nat.beq (Code.imm1 r) k1)
    (fun a b c m ↦ Nat.beq (Code.kind r) 3 && off3 r a b c && Nat.beq (Code.mode r) (modeCode m))
    (fun a b c ↦ Nat.beq (Code.kind r) 4 && off3 r a b c)
    (fun m0 m1 m2 m3 t b c o io oo w ↦ Nat.beq (Code.kind r) 5 && off3 r m0 m1 m2 && Nat.beq (Code.off r 3) m3 &&
      Nat.beq (Code.off r 4) t && Nat.beq (Code.off r 5) b && Nat.beq (Code.off r 6) c && Nat.beq (Code.off r 7) o &&
      Nat.beq (Code.inOdd r) io.toNat && Nat.beq (Code.outOdd r) oo.toNat && Nat.beq (Code.cells r) (cellsCode w))

/-- **The records `rs` are the instructions `is`', from `pc` on**, as many, ending at `pc'`. -/
noncomputable def codeOk (is : List OffsetInstruction) : List ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ ↦ List ℕ → ℕ → ℕ → Bool)
    (fun rs pc pc' ↦ Nat.beq pc pc' && List.rec (motive := fun _ ↦ Bool) true (fun _ _ _ ↦ false) rs)
    (fun i _ k rs pc pc' ↦ List.rec (motive := fun _ ↦ Bool) false
      (fun r rs _ ↦ seqN pc fun pc ↦ instrOk r pc i && k rs (Nat.succ pc) pc') rs) is

/-! ## What the check shows -/

theorem modeOf_modeCode (m : DerefMode) : modeOf (modeCode m) = m := by cases m <;> rfl

theorem cellsOf_cellsCode (w : KeccakOutputCells) : cellsOf (cellsCode w) = w := by cases w <;> rfl

/-- **What `instrOk` checks.** -/
theorem instrOk_spec {r pc : ℕ} {i : OffsetInstruction} (h : instrOk r pc i = true) : CodeOf r pc i := by
  unfold instrOk at h
  rw [Bool.and_eq_true] at h
  refine ⟨Nat.eq_of_beq_eq_true h.1, ?_⟩
  have h := h.2
  cases i <;> simp only [off3, Bool.and_eq_true, Nat.beq_eq] at h <;>
    simp [instrOf, h, modeOf_modeCode, cellsOf_cellsCode]

/-- **What `codeOk` checks.** -/
theorem codeOk_spec : ∀ (is : List OffsetInstruction) (rs : List ℕ) (pc pc' : ℕ), codeOk is rs pc pc' = true →
    rs.length = is.length ∧ pc' = pc + is.length ∧ ∀ n (h : n < is.length), CodeOf (rs.getD n 0) (pc + n) is[n]
  | [], [], pc, pc', h => by
    change (Nat.beq pc pc' && true) = true at h
    simp only [Bool.and_true, Nat.beq_eq] at h
    exact ⟨rfl, by simp [h], fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | [], _ :: _, _, _, h => by
    change (_ && false) = true at h
    simp at h
  | _ :: _, [], _, _, h => by cases h
  | i :: is, r :: rs, pc, pc', h => by
    change (seqN pc fun pc ↦ instrOk r pc i && codeOk is rs (Nat.succ pc) pc') = true at h
    rw [seqN_eq, Bool.and_eq_true] at h
    obtain ⟨hl, hpc, hrest⟩ := codeOk_spec is rs (pc + 1) pc' h.2
    refine ⟨by simp [hl], by simp [hpc]; omega, fun n hn ↦ ?_⟩
    cases n with
    | zero => simpa using instrOk_spec h.1
    | succ n =>
      have := hrest n (by simpa using hn)
      rw [show pc + 1 + n = pc + (n + 1) by omega] at this
      simpa using this

/-- **Two pieces**: the first's records and instructions to `pc'`, then the second's from it. -/
theorem codeOk_append : ∀ (is is' : List OffsetInstruction) (rs rs' : List ℕ) (pc pc' pc'' : ℕ),
    codeOk is rs pc pc' = true → codeOk is' rs' pc' pc'' = true → codeOk (is ++ is') (rs ++ rs') pc pc'' = true
  | [], is', [], rs', pc, pc', pc'', h, h' => by
    change (Nat.beq pc pc' && true) = true at h
    simp only [Bool.and_true, Nat.beq_eq] at h
    subst h
    exact h'
  | [], _, _ :: _, _, _, _, _, h, _ => by
    change (_ && false) = true at h
    simp at h
  | _ :: _, _, [], _, _, _, _, h, _ => by cases h
  | i :: is, is', r :: rs, rs', pc, pc', pc'', h, h' => by
    change (seqN pc fun pc ↦ instrOk r pc i && codeOk is rs (Nat.succ pc) pc') = true at h
    change (seqN pc fun pc ↦ instrOk r pc i && codeOk (is ++ is') (rs ++ rs') (Nat.succ pc) pc'') = true
    rw [seqN_eq, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, codeOk_append is is' rs rs' (pc + 1) pc' pc'' h.2 h'⟩

/-- **Two slices of blocks**: blocks `a` to `a'` of `bs` and their records to `pc'`, then the blocks
from `a'` on. -/
theorem codeOk_cut {bs : List (List OffsetInstruction)} {a n a' pc pc' pc'' : ℕ} {rs rs' : List ℕ}
    (h1 : codeOk ((bs.drop a).take n).flatten rs pc pc' = true) (ha : a + n = a')
    (h2 : codeOk (bs.drop a').flatten rs' pc' pc'' = true) : codeOk (bs.drop a).flatten (rs ++ rs') pc pc'' = true := by
  have hd : (bs.drop a).drop n = bs.drop a' := by rw [List.drop_drop, ha]
  rw [← List.take_append_drop n (bs.drop a), List.flatten_append, hd]
  exact codeOk_append _ _ _ _ _ _ _ h1 h2

end
end LeanVM.Guest.Image

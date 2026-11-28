/-
  LeanVM.Guest.B2C.Cplc.Sound

  The local completeness check's rules are sound: an offset whose lane passes holds on any memory
  where the facts its block can cite are in force.
-/

module

public import LeanVM.Guest.B2C.Cplc.Check
public import LeanVM.Guest.CheckSound
public import LeanVM.Guest.CoreLemmas

/-!
# What a passing lane means

On a memory `L` and a frame at `g^fp`, the facts a lane of block `B` can cite are **in force**
(`InForce`) when each record they decode to holds of `L`: the fixed cells (`StatHolds`), the
header, the powers of `g`, every atom whose block encloses `B` (`AtomHolds`, the record's
`Check.LAtom`'s meaning), every call in scope's callee frame (`CallHolds`: its pointer cell, return
registers, argument and return cells, self cells), every table read in scope and every chained
arm's (`TabHolds`), and a loop helper's next frame (`NxHolds`).

Then an instruction whose lane passes `laneOk` holds (`laneOk_sound`): a non-jump satisfies
`Guest.Holds` at its absolute pc, a jump's cells hold words of `K` (`TagJust`). The check reads
cells in 16-bit fields, so it binds an instruction's operands only through equalities with them,
except a `SET`'s low limb and a `KECCAK`'s input cells, compared through a number (`cstEq`) and a
packed list (`packL`): those need the instruction's `Canon` (a `SET`'s `k0 < 2^64`, `KECCAK`
inputs below `2^16`), which the rule checks too (`instrOk_canon`).
-/

namespace LeanVM.Guest.B2C.Cplc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Packed

@[expose] public section

/-! ## Meanings -/

section Sem

variable {κ : ℕ} (L : MemoryImage κ) (fp : ℕ)

/-- The word of frame cell `o`. -/
noncomputable abbrev rd (o : ℕ) : Option E := L.read (addressOfIndex fp * addressOfIndex o)

/-- The word a constant's number `k0 + 2^64·k1` names. -/
def wordOf (c : ℕ) : E := OffsetInstruction.immediateWord (c % 2 ^ 64) (c / 2 ^ 64)

/-- Cell `o` holds a word of `K`. -/
def InKAt (o : ℕ) : Prop := ∃ v, rd L fp o = some v ∧ IsInK v

/-- A fixed cell's code `s` (`statC`): `4c + 2` the constant `c`, `4e + 1` the address
`g^(fp + e)`; any nonzero code a word. -/
def StatHolds (o s : ℕ) : Prop :=
  (Nat.land s 3 = 2 → rd L fp o = some (wordOf (Nat.shiftRight s 2))) ∧
  (Nat.land s 3 = 1 → rd L fp o = some (ofK (addressOfIndex (fp + Nat.shiftRight s 2)))) ∧
  (s ≠ 0 → ∃ v, rd L fp o = some v)

/-- **What an atom record says** (`Local.AtomRec`; kind `0`, or past `10`, nothing): the meaning
of its `Check.LAtom` on its cells. -/
def AtomHolds (D : CD) (x : ℕ) : Prop :=
  (kind x = 1 → rd L fp (c0 x) = some (wordOf (cstOf D x))) ∧
  (kind x = 2 → ∃ va vb, rd L fp (c1 x) = some va ∧ rd L fp (c2 x) = some vb ∧
    rd L fp (c0 x) = some (va + vb)) ∧
  (kind x = 3 → ∃ va vb, rd L fp (c1 x) = some va ∧ rd L fp (c2 x) = some vb ∧
    rd L fp (c0 x) = some (va * vb)) ∧
  (kind x = 4 → ∃ v, rd L fp (c0 x) = some v ∧ rd L fp (c1 x) = some v) ∧
  (kind x = 5 → ∃ pv vd, rd L fp (c1 x) = some pv ∧ IsInK pv ∧ rd L fp (c0 x) = some vd ∧
    L.read (pv.limb 0 * addressOfIndex (aux x)) = some vd) ∧
  (kind x = 6 → ∃ vx vi, rd L fp (c0 x) = some vx ∧ rd L fp (c1 x) = some vi ∧
    rd L fp (c2 x) = some (vx * vi) ∧ vx * vi = 1) ∧
  (kind x = 7 → ∃ vx vy v1 v2, rd L fp (c0 x) = some vx ∧ IsInK vx ∧ rd L fp (c1 x) = some vy ∧
    IsInK vy ∧ rd L fp (c2 x) = some v1 ∧ rd L fp (c3 x) = some v2 ∧
    L.read (vx.limb 0 * addressOfIndex 0) = some v1 ∧ L.read (vy.limb 0 * addressOfIndex 0) = some v2 ∧
    rd L fp (c4 x) = some (vx * vy)) ∧
  (kind x = 8 → InKAt L fp (c0 x) ∧ InKAt L fp (c1 x)) ∧
  (kind x = 9 → ∃ inO outO : Bool, c1 x = (bif inO then 1 else 0) + (bif outO then 2 else 0) ∧
    ∃ oc : KeccakOutputCells, oc.cellCount = c2 x ∧ ∃ input output : Fin 13 → E,
    (∀ c : Fin 13, rd L fp (bits (gv wWide D.wide (aux x)) (16 * c.val) 16) = some (input c)) ∧
    (∀ c : Fin 13, c.val < oc.cellCount → rd L fp (c0 x + c.val) = some (output c)) ∧
    KeccakCellsRelation input inO output outO oc) ∧
  (kind x = 10 → rd L fp (c0 x) = some (ofK (addressOfIndex (fp + c1 x))))

/-- **What call `i`'s record `x` says**: its callee frame pointer cell holds `g^kfp`, whose frame
holds the return registers (`g^(entry + r)`, `g^fp`), the argument and return cells of the frame
table, and, the callee's self cells by the self table. -/
def CallHolds (D : CD) (i x : ℕ) : Prop :=
  ∃ kfp, rd L fp (cQ x) = some (ofK (addressOfIndex kfp)) ∧
    L.read (addressOfIndex kfp * addressOfIndex 0) = some (ofK (addressOfIndex (D.entry + cR x))) ∧
    L.read (addressOfIndex kfp * addressOfIndex 1) = some (ofK (addressOfIndex fp)) ∧
    (∀ o2 < D.ff, Nat.land (gv wFrame D.frame (i * D.ff + o2)) 3 = 1 →
      ∃ v, rd L fp (Nat.shiftRight (gv wFrame D.frame (i * D.ff + o2)) 2) = some v ∧
        L.read (addressOfIndex kfp * addressOfIndex o2) = some v) ∧
    (∀ o2, 0 < o2 → o2 < 256 → cKind x ≠ ctlDispatch →
      gv wSelf D.self (cCallee x * 256) = cTgt x + 2 → gv wSelf D.self (cCallee x * 256 + o2) = 1 →
      L.read (addressOfIndex kfp * addressOfIndex o2) = some (ofK (addressOfIndex kfp)))

/-- A table read: cell `t` holds, in `K`, the word read through the selector cell `s` at `b`. -/
def TabHolds (t s b : ℕ) : Prop :=
  ∃ p w, rd L fp s = some p ∧ IsInK p ∧ rd L fp t = some w ∧ IsInK w ∧
    L.read (p.limb 0 * addressOfIndex b) = some w

/-- The next frame's cell `o` by its code `n` (`nxC`): a value's or a header cell's word, or the
next frame's pointer. -/
def NxHolds (D : CD) (o n : ℕ) : Prop :=
  ((Nat.land n 3 = 1 ∨ Nat.land n 3 = 2) → ∃ v, rd L fp (Nat.shiftRight n 2) = some v ∧
    L.read (addressOfIndex (fp + D.fs) * addressOfIndex o) = some v) ∧
  (n = 3 → L.read (addressOfIndex (fp + D.fs) * addressOfIndex o) = some (ofK (addressOfIndex (fp + D.fs))))

/-- **The facts a lane of block `B` can cite are in force.** -/
structure InForce (D : CD) (P : PowTree) (B : ℕ) : Prop where
  pows : P.Ok
  hdr : ∀ o, o ≤ 1 → ∃ v, rd L fp o = some v ∧ (D.main = false → IsInK v)
  stat : ∀ o, StatHolds L fp o (statC D o)
  atom : ∀ a, AtomHolds L fp D (atomIn D B a)
  call : ∀ i, callIn D B i ≠ 0 → CallHolds L fp D i (callIn D B i)
  tab : ∀ i, tabIn D B i ≠ 0 → TabHolds L fp (cTgt (tabIn D B i)) (cSel (tabIn D B i)) (cBase (tabIn D B i))
  chain : ∀ a, chainIn D B a ≠ 0 →
    TabHolds L fp (bits (chainIn D B a) 0 16) (bits (chainIn D B a) 16 16) (bits (chainIn D B a) 32 32)
  nx : ∀ o, NxHolds L fp D o (nxC D o)

/-- The operands the check compares through a number or a packed list are canonical. -/
def Canon : OffsetInstruction → Prop
  | .set _ k0 _ => k0 < 2 ^ 64
  | .keccak m0 m1 m2 m3 tail b8 cap _ _ _ _ => ∀ c ∈ keccakIns m0 m1 m2 m3 tail b8 cap, c < 65536
  | _ => True

/-- **What a lane of tag `t` gives the instruction at absolute pc `pc`**: a jump's cells hold words
of `K` (a branch's condition cell is the skeleton's); any other instruction's operands are
canonical and it holds. -/
def TagJust (t pc : ℕ) : OffsetInstruction → Prop
  | .jump oc od of => t ≠ 0 → InKAt L fp od ∧ InKAt L fp of ∧ (t ≠ 42 → InKAt L fp oc)
  | ins => t ≠ 0 → Canon ins ∧ Guest.Holds L pc (addressOfIndex fp) ins

end Sem

/-! ## Arithmetic of the fields -/

theorem bits_eq (x o w : ℕ) : bits x o w = x / 2 ^ o % 2 ^ w := by
  show Nat.land (x >>> o) (2 ^ w - 1) = _
  rw [show Nat.land (x >>> o) (2 ^ w - 1) = (x >>> o) &&& (2 ^ w - 1) from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

theorem bits_lt (x o w : ℕ) : bits x o w < 2 ^ w := by
  rw [bits_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos w)

theorem land3 (s : ℕ) : Nat.land s 3 = s % 4 := by
  show s &&& (2 ^ 2 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]

theorem shr (s k : ℕ) : Nat.shiftRight s k = s / 2 ^ k := Nat.shiftRight_eq_div_pow s k

theorem gv_eq (w : ℕ) (t : PTree) (k : ℕ) : gv w t k = (PTree.get w t k).getD 0 := natSeq_eq _ _

theorem gpow_add (a b : ℕ) : addressOfIndex (a + b) = addressOfIndex a * addressOfIndex b := by
  simp [Parameters.addressOfIndex, pow_add]

theorem inK_ofK (a : K) : IsInK (ofK a) := (isInK_iff _).mpr ⟨a, rfl⟩

theorem imm1 : OffsetInstruction.immediateWord 1 0 = 1 := (imm_of_ofBits rfl).trans ofK_one

theorem wordOf_eq {k0 k1 : ℕ} (h : k0 < 2 ^ 64) :
    wordOf (k0 + 2 ^ 64 * k1) = OffsetInstruction.immediateWord k0 k1 := by
  have h1 : (k0 + 2 ^ 64 * k1) % 2 ^ 64 = k0 := by omega
  have h2 : (k0 + 2 ^ 64 * k1) / 2 ^ 64 = k1 := by omega
  rw [wordOf, h1, h2]

theorem wordOf_inK {c : ℕ} (h : c < 2 ^ 64) : IsInK (wordOf c) := by
  have := wordOf_eq (k1 := 0) h
  rw [Nat.mul_zero, Nat.add_zero] at this
  rw [this, imm_of_ofBits rfl]; exact inK_ofK _

theorem code_shr {c : ℕ} : Nat.shiftRight (4 * c + 2) 2 = c := by rw [shr]; omega
theorem code_land {c : ℕ} : Nat.land (4 * c + 2) 3 = 2 := by rw [land3]; omega
theorem code_shr1 {c : ℕ} : Nat.shiftRight (4 * c + 1) 2 = c := by rw [shr]; omega
theorem code_land1 {c : ℕ} : Nat.land (4 * c + 1) 3 = 1 := by rw [land3]; omega

/-! ## The cited facts -/

section Facts

variable {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {D : CD} {P : PowTree} {B : ℕ}

theorem beq_t {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

theorem gpEq_sound (hP : P.Ok) {k0 e : ℕ} (h : gpEq P k0 e = true) :
    OffsetInstruction.immediateWord k0 0 = ofK (addressOfIndex e) := by
  unfold gpEq at h
  cases hb : Nat.beq k0 1
  · rw [hb] at h
    cases hf : PowTree.find P k0 with
    | none => rw [hf] at h; cases h
    | some x =>
      rw [hf] at h
      obtain rfl := beq_t h
      exact imm_of_ofBits (PowTree.find_ok hP hf)
  · rw [hb] at h
    obtain rfl := beq_t hb
    obtain rfl := beq_t h
    rw [imm1, gpow_zero', ofK_one]

/-- An atom cited in block `B`. -/
theorem atom_of (hF : InForce L fp D P B) (a : ℕ) : AtomHolds L fp D (atomIn D B a) := hF.atom a

theorem cstEq_sound (hF : InForce L fp D P B) {o r k0 k1 : ℕ} (h : cstEq D B o r k0 k1 = true)
    (hk : k0 < 2 ^ 64) : rd L fp o = some (OffsetInstruction.immediateWord k0 k1) := by
  unfold cstEq at h
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.pow_eq] at h
  cases hr : Nat.beq r 0
  · rw [hr, Bool.cond_false, natSeq_eq] at h
    have hA := atom_of hF (r - 1)
    generalize atomIn D B (r - 1) = x at h hA
    simp only [Bool.or_eq_true, Bool.and_eq_true, and_assoc] at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · have := hA.1 (beq_t h1)
      rw [beq_t h2, beq_t h3, wordOf_eq hk] at this
      exact this
    · obtain ⟨vx, vi, -, -, e3, e4⟩ := hA.2.2.2.2.2.1 (beq_t h1)
      rw [beq_t h2] at e3
      rw [beq_t h3, beq_t h4, imm1, e3, e4]
  · rw [hr, Bool.cond_true] at h
    have hs := hF.stat o
    rw [beq_t h] at hs
    have := hs.1 code_land
    rw [code_shr, wordOf_eq hk] at this
    exact this

theorem keccak_pos (oc : KeccakOutputCells) : 0 < oc.cellCount := by
  cases oc <;> decide

theorem known_sound (hF : InForce L fp D P B) {o r : ℕ} (h : known D B o r = true) :
    ∃ v, rd L fp o = some v := by
  unfold known at h
  simp only [Nat.sub_eq] at h
  cases hr : Nat.beq r 0
  · rw [hr, Bool.cond_false] at h
    have hA := atom_of hF (r - 1)
    generalize atomIn D B (r - 1) = x at h hA
    unfold keyOf at h
    rw [natSeq_eq] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, or_assoc, and_assoc] at h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩ | ⟨h1, h3⟩
    · rw [← beq_t h3]
      have hk : kind x = 1 ∨ kind x = 2 ∨ kind x = 3 := by omega
      rcases hk with hk | hk | hk
      · exact ⟨_, hA.1 hk⟩
      · obtain ⟨_, _, -, -, e⟩ := hA.2.1 hk; exact ⟨_, e⟩
      · obtain ⟨_, _, -, -, e⟩ := hA.2.2.1 hk; exact ⟨_, e⟩
    · rw [← beq_t h3]
      obtain ⟨_, _, -, -, e, -⟩ := hA.2.2.2.2.1 (beq_t h1); exact ⟨_, e⟩
    · rcases h1 with h1 | h1
      · obtain ⟨v, e1, e2⟩ := hA.2.2.2.1 (beq_t h1)
        rcases h3 with h3 | h3
        · rw [← beq_t h3]; exact ⟨_, e1⟩
        · rw [← beq_t h3]; exact ⟨_, e2⟩
      · obtain ⟨⟨v, e1, -⟩, ⟨w, e2, -⟩⟩ := hA.2.2.2.2.2.2.2.1 (beq_t h1)
        rcases h3 with h3 | h3
        · rw [← beq_t h3]; exact ⟨_, e1⟩
        · rw [← beq_t h3]; exact ⟨_, e2⟩
    · rw [← beq_t h3]
      obtain ⟨_, _, -, -, e, -⟩ := hA.2.2.2.2.2.1 (beq_t h1); exact ⟨_, e⟩
    · obtain ⟨vx, vy, _, _, e1, -, e2, -⟩ := hA.2.2.2.2.2.2.1 (beq_t h1)
      rcases h3 with h3 | h3
      · rw [← beq_t h3]; exact ⟨_, e1⟩
      · rw [← beq_t h3]; exact ⟨_, e2⟩
    · rw [← beq_t h3]
      rcases h1 with h1 | h1
      · obtain ⟨inO, outO, -, oc, -, input, output, -, hout, -⟩ := hA.2.2.2.2.2.2.2.2.1 (beq_t h1)
        have := hout ⟨0, by have := keccak_pos oc; omega⟩ (keccak_pos oc)
        exact ⟨_, by simpa using this⟩
      · exact ⟨_, hA.2.2.2.2.2.2.2.2.2 (beq_t h1)⟩
  · rw [hr, Bool.cond_true] at h
    simp only [Bool.or_eq_true, Nat.ble_eq, Bool.not_eq_true'] at h
    rcases h with h | h
    · obtain ⟨v, hv, -⟩ := hF.hdr o h; exact ⟨v, hv⟩
    · exact (hF.stat o).2.2 (fun e ↦ by rw [e] at h; exact absurd h (by decide))

theorem beq_f {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := fun e ↦ by
  subst e; rw [Nat.beq_refl] at h; cases h

theorem same_sound (hF : InForce L fp D P B) {a b r : ℕ} (h : same D B a b r = true) :
    ∃ v, rd L fp a = some v ∧ rd L fp b = some v := by
  unfold same at h
  cases hab : Nat.beq a b
  · rw [hab, Bool.cond_false, natSeq_eq] at h
    have hA := atom_of hF (Nat.sub r 1)
    generalize atomIn D B (Nat.sub r 1) = x at h hA
    simp only [Bool.and_eq_true, Bool.not_eq_true', and_assoc] at h
    obtain ⟨-, h1, h2⟩ := h
    obtain ⟨v, e1, e2⟩ := hA.2.2.2.1 (beq_t h1)
    simp only [pairEq, Bool.or_eq_true, Bool.and_eq_true] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← beq_t h3, ← beq_t h4]; exact ⟨v, e1, e2⟩
    · rw [← beq_t h3, ← beq_t h4]; exact ⟨v, e2, e1⟩
  · rw [hab, Bool.cond_true] at h
    obtain rfl := beq_t hab
    obtain ⟨v, hv⟩ := known_sound hF h
    exact ⟨v, hv, hv⟩

theorem eqv_sound (hF : InForce L fp D P B) {a b r : ℕ} (h : eqv D B a b r = true) :
    rd L fp a = rd L fp b := by
  unfold eqv at h
  cases hr : Nat.beq r 0
  · rw [hr, Bool.cond_false, natSeq_eq] at h
    have hA := atom_of hF (Nat.sub r 1)
    generalize atomIn D B (Nat.sub r 1) = x at h hA
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨v, e1, e2⟩ := hA.2.2.2.1 (beq_t h1)
    simp only [pairEq, Bool.or_eq_true, Bool.and_eq_true] at h2
    rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [← beq_t h3, ← beq_t h4, e1, e2]
    · rw [← beq_t h3, ← beq_t h4, e1, e2]
  · rw [hr, Bool.cond_true] at h
    rw [beq_t h]

theorem shr66 {s : ℕ} (h : Nat.shiftRight s 66 = 0) : Nat.shiftRight s 2 < 2 ^ 64 := by
  rw [shr] at h ⊢
  have : s < 2 ^ 66 := by
    rcases Nat.lt_or_ge s (2 ^ 66) with h' | h'
    · exact h'
    · have := Nat.div_pos h' (Nat.two_pow_pos 66); omega
  omega

/-- **A cell `cellK` accepts holds a word of `K`.** -/
theorem cellK_sound (hF : InForce L fp D P B) {o w : ℕ} (h : cellK D B o w = true) : InKAt L fp o := by
  unfold cellK at h
  simp only [natSeq_eq, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', or_assoc,
    and_assoc] at h
  rcases h with ⟨-, h1, h2⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · obtain ⟨v, hv, hK⟩ := hF.hdr o h1
    exact ⟨v, hv, hK h2⟩
  · have hs := hF.stat o
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact ⟨_, hs.2.1 (beq_t h1), inK_ofK _⟩
    · exact ⟨_, hs.1 (beq_t h1), wordOf_inK (shr66 (beq_t h2))⟩
  · have hA := atom_of hF (bits w 3 18)
    generalize atomIn D B (bits w 3 18) = x at h1 hA
    rcases h1 with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← beq_t h2]
      exact ⟨_, hA.1 (beq_t h1), wordOf_inK (Nat.blt_eq.mp h3)⟩
    · obtain ⟨vx, vy, _, _, e1, k1, e2, k2, -⟩ := hA.2.2.2.2.2.2.1 (beq_t h1)
      rcases h2 with h2 | h2
      · rw [← beq_t h2]; exact ⟨_, e1, k1⟩
      · rw [← beq_t h2]; exact ⟨_, e2, k2⟩
    · obtain ⟨k1, k2⟩ := hA.2.2.2.2.2.2.2.1 (beq_t h1)
      rcases h2 with h2 | h2
      · rw [← beq_t h2]; exact k1
      · rw [← beq_t h2]; exact k2
    · rw [← beq_t h2]
      exact ⟨_, hA.2.2.2.2.2.2.2.2.2 (beq_t h1), inK_ofK _⟩
    · rw [← beq_t h2]
      obtain ⟨vx, vi, -, -, e3, e4⟩ := hA.2.2.2.2.2.1 (beq_t h1)
      exact ⟨_, e3, by rw [e4, ← ofK_one]; exact inK_ofK _⟩
  · have hx := beq_f h1
    obtain ⟨kfp, hq, -⟩ := hF.call _ hx
    rw [← beq_t h2]
    exact ⟨_, hq, inK_ofK _⟩
  · obtain ⟨p, v, -, -, hv, hK, -⟩ := hF.tab _ (beq_f h1)
    rw [← beq_t h2]
    exact ⟨_, hv, hK⟩
  · obtain ⟨p, v, -, -, hv, hK, -⟩ := hF.chain _ (beq_f h1)
    rw [← beq_t h2]
    exact ⟨_, hv, hK⟩
  · have := (hF.nx (o - D.fs)).2 (beq_t h2)
    rw [← gpow_add, show fp + D.fs + (o - D.fs) = fp + o by omega, gpow_add] at this
    exact ⟨_, this, inK_ofK _⟩

end Facts

/-! ## Instructions -/

section Instr

variable {κ : ℕ} {L : MemoryImage κ} {fp : ℕ} {D : CD} {P : PowTree} {B : ℕ}

theorem natSeq_ex {k : ℕ → Bool} {n : ℕ} (h : natSeq n k = true) : ∃ m, m = n ∧ k m = true :=
  ⟨n, rfl, by rwa [natSeq_eq] at h⟩

theorem cond_lt {c : Bool} {a b n : ℕ} (ha : a < n) (hb : b < n) : (bif c then a else b) < n := by
  cases c <;> assumption

theorem packL_cons {a : ℕ} (ha : a < 65536) (l : List ℕ) : packL (a :: l) = a + 2 ^ 16 * packL l := by
  show Nat.lor (Nat.land a 65535) (Nat.shiftLeft (packL l) 16) = _
  have h1 : Nat.land a 65535 = a := by
    show a &&& (2 ^ 16 - 1) = a
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt ha
  rw [h1, show Nat.lor a (Nat.shiftLeft (packL l) 16) = packL l <<< 16 ||| a from Nat.lor_comm _ _,
    ← Nat.shiftLeft_add_eq_or_of_lt (show a < 2 ^ 16 from ha), Nat.shiftLeft_eq]
  ring

theorem packL_bits : ∀ (l : List ℕ), (∀ c ∈ l, c < 65536) → ∀ k, bits (packL l) (16 * k) 16 = l.getD k 0
  | [], _, k => by simp [packL, bits_eq]
  | a :: l, h, k => by
    have ha := h a List.mem_cons_self
    rw [packL_cons ha, bits_eq]
    cases k with
    | zero => simp; omega
    | succ k =>
      rw [List.getD_cons_succ, ← packL_bits l (fun c hc ↦ h c (List.mem_cons_of_mem _ hc)) k, bits_eq,
        show 16 * (k + 1) = 16 + 16 * k by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem char2' (a b : E) : a + (a + b) = b := by
  rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]

theorem holds_xor {pc a b d : ℕ} {va vb vd : E} (ha : rd L fp a = some va) (hb : rd L fp b = some vb)
    (hd : rd L fp d = some vd) (h : vd = va + vb) : Guest.Holds L pc (addressOfIndex fp) (.xor a b d) :=
  ⟨va, vb, ha, hb, h ▸ hd⟩

theorem perm3_holds {pc a b d p q r : ℕ} (h : perm3 a b d p q r = true) {vx vy : E}
    (hq : rd L fp q = some vx) (hr : rd L fp r = some vy) (hp : rd L fp p = some (vx + vy)) :
    Guest.Holds L pc (addressOfIndex fp) (.xor a b d) := by
  simp only [perm3, pairEq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, or_assoc] at h
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact holds_xor hp hq hr (by rw [add_comm vx vy, add_assoc, CharTwo.add_self_eq_zero, add_zero])
  · exact holds_xor hp hr hq (by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])
  · exact holds_xor hq hp hr (char2' vx vy).symm
  · exact holds_xor hq hr hp rfl
  · exact holds_xor hr hp hq (by rw [add_comm vx vy]; exact (char2' vy vx).symm)
  · exact holds_xor hr hq hp (add_comm vx vy)

theorem mul_pair {pc a b x y d : ℕ} (h : pairEq x y a b = true) {vx vy : E}
    (hx : rd L fp x = some vx) (hy : rd L fp y = some vy) (hd : rd L fp d = some (vx * vy)) :
    Guest.Holds L pc (addressOfIndex fp) (.mul a b d) := by
  simp only [pairEq, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨vx, vy, hx, hy, hd⟩
  · exact ⟨vy, vx, hy, hx, by rw [mul_comm vy vx]; exact hd⟩

theorem holds_mulK {pc a b d e1 e2 : ℕ} (ha : rd L fp a = some (ofK (addressOfIndex (fp + e1))))
    (hb : rd L fp b = some (ofK (addressOfIndex e2))) (hd : rd L fp d = some (ofK (addressOfIndex (fp + (e1 + e2))))) :
    Guest.Holds L pc (addressOfIndex fp) (.mul a b d) :=
  ⟨_, _, ha, hb, by rw [ofK_gpow_mul, Nat.add_assoc]; exact hd⟩

theorem xor_sound (hF : InForce L fp D P B) {pc t r1 r2 a b d : ℕ}
    (h : instrOk D P pc B t r1 r2 (.xor a b d) = true) : Guest.Holds L (D.entry + pc) (addressOfIndex fp) (.xor a b d) := by
  simp only [instrOk, natSeq_eq, Bool.and_eq_true] at h
  have hA := atom_of hF (Nat.sub r1 1)
  generalize atomIn D B (Nat.sub r1 1) = x at h hA
  obtain ⟨⟨⟨-, -⟩, h1⟩, h2⟩ := h
  obtain ⟨va, vb, e1, e2, e3⟩ := hA.2.1 (beq_t h1)
  exact perm3_holds h2 e1 e2 e3

theorem set_sound (hF : InForce L fp D P B) {pc t r1 r2 o k0 k1 : ℕ}
    (h : instrOk D P pc B t r1 r2 (.set o k0 k1) = true) (hk : k0 < 2 ^ 64) :
    Guest.Holds L (D.entry + pc) (addressOfIndex fp) (.set o k0 k1) := by
  simp only [instrOk, Bool.and_eq_true] at h
  exact cstEq_sound hF h.1.2 hk

theorem keccak_sound (hF : InForce L fp D P B) {pc t r1 r2 m0 m1 m2 m3 tail b8 cap out : ℕ}
    {inOdd outOdd : Bool} {oC : KeccakOutputCells}
    (h : instrOk D P pc B t r1 r2 (.keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd oC) = true)
    (hc : ∀ c ∈ keccakIns m0 m1 m2 m3 tail b8 cap, c < 65536) :
    Guest.Holds L (D.entry + pc) (addressOfIndex fp) (.keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd oC) := by
  simp only [instrOk, natSeq_eq, Bool.and_eq_true] at h
  have hA := atom_of hF (Nat.sub r1 1)
  generalize atomIn D B (Nat.sub r1 1) = x at h hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, h1⟩, h2⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨inO, outO, ho, oc, hoc, input, output, hin, hout, hrel⟩ := hA.2.2.2.2.2.2.2.2.1 (beq_t h1)
  obtain rfl : oc = oC := Core.cellCount_injective (by rw [hoc, beq_t h4])
  have hio : inO = inOdd ∧ outO = outOdd := by
    rw [beq_t h3] at ho
    cases inO <;> cases outO <;> cases inOdd <;> cases outOdd <;> simp at ho ⊢
  obtain ⟨rfl, rfl⟩ := hio
  refine ⟨input, output, fun c ↦ ?_, fun c hc' ↦ ?_, hrel⟩
  · have := hin c
    rw [beq_t h5, packL_bits _ hc, keccakIns_getD _ _ _ _ _ _ _ c.isLt] at this
    exact this
  · have := hout c hc'
    rw [beq_t h2] at this
    exact this

theorem mul_sound (hF : InForce L fp D P B) {pc t r1 r2 a b d : ℕ}
    (h : instrOk D P pc B t r1 r2 (.mul a b d) = true) : Guest.Holds L (D.entry + pc) (addressOfIndex fp) (.mul a b d) := by
  simp only [instrOk] at h
  rw [natSeq_eq] at h
  have hA := atom_of hF (Nat.sub r1 1)
  generalize atomIn D B (Nat.sub r1 1) = x at h hA
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.add_eq, Nat.sub_eq, or_assoc, and_assoc] at h
  rcases h with ⟨-, -, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩ | ⟨-, -, h1, h2, h3⟩ |
    ⟨-, h1, h2⟩ | ⟨-, h1, h2, h3⟩
  · obtain ⟨va, vb, e1, e2, e3⟩ := hA.2.2.1 (beq_t h1)
    rw [beq_t h2] at e3
    exact mul_pair h3 e1 e2 e3
  · obtain ⟨vx, vi, e1, e2, e3, -⟩ := hA.2.2.2.2.2.1 (beq_t h1)
    rw [beq_t h2] at e3
    exact mul_pair h3 e1 e2 e3
  · obtain ⟨vx, vy, -, -, e1, -, e2, -, -, -, -, -, e3⟩ := hA.2.2.2.2.2.2.1 (beq_t h1)
    rw [beq_t h2] at e3
    exact mul_pair h3 e1 e2 e3
  · -- a product by a frame address
    have hd := hA.2.2.2.2.2.2.2.2.2 (beq_t h1)
    rw [beq_t h2] at hd
    obtain ⟨kw, -, h3⟩ := natSeq_ex h3
    obtain ⟨k0, hk0, h3⟩ := natSeq_ex h3
    obtain ⟨e1, he1, h3⟩ := natSeq_ex h3
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at h3
    obtain ⟨⟨⟨⟨h4, -⟩, h6⟩, h7⟩, h8⟩ := h3
    have hk : k0 < 2 ^ 64 := hk0 ▸ bits_lt _ _ _
    have hb := cstEq_sound hF h8 hk
    rw [gpEq_sound hF.pows h7] at hb
    have ha : rd L fp a = some (ofK (addressOfIndex (fp + (e1 - 1)))) := by
      have hne := beq_f h4
      rw [natSeq_eq] at he1
      cases hw : Nat.beq (gv wXw D.xw pc) 0
      · rw [hw, Bool.cond_false, natSeq_eq] at he1
        have hy := atom_of hF (Nat.sub (gv wXw D.xw pc) 1)
        generalize atomIn D B (Nat.sub (gv wXw D.xw pc) 1) = y at he1 hy
        cases hc : (Nat.beq (kind y) 10 && Nat.beq (c0 y) a)
        · rw [hc, Bool.cond_false] at he1; exact absurd he1 hne
        · rw [hc, Bool.cond_true] at he1
          simp only [Bool.and_eq_true] at hc
          have := hy.2.2.2.2.2.2.2.2.2 (beq_t hc.1)
          rw [beq_t hc.2] at this
          rw [he1]; simpa using this
      · rw [hw, Bool.cond_true, natSeq_eq] at he1
        cases hc : Nat.beq (Nat.land (statC D a) 3) 1
        · rw [hc, Bool.cond_false] at he1; exact absurd he1 hne
        · rw [hc, Bool.cond_true] at he1
          rw [he1]; simpa using (hF.stat a).2.1 (beq_t hc)
    have hne := beq_f h4
    refine holds_mulK ha hb ?_
    rw [show fp + (e1 - 1 + (c1 x + 1 - e1)) = fp + c1 x by omega]
    exact hd
  · obtain ⟨v, e1, e2⟩ := same_sound hF h2
    have hb := cstEq_sound hF h1 (by norm_num)
    rw [imm1] at hb
    exact ⟨v, 1, e1, hb, by rw [mul_one]; exact e2⟩
  · rw [natSeq_eq, natSeq_eq, natSeq_eq, natSeq_eq] at h3
    simp only [Bool.and_eq_true, Nat.ble_eq] at h3
    obtain ⟨⟨⟨⟨h4, -⟩, h6⟩, h7⟩, h8⟩ := h3
    have hb := cstEq_sound hF h8 (bits_lt _ _ _)
    rw [gpEq_sound hF.pows h7] at hb
    have ha := (hF.stat a).2.1 (beq_t h4)
    have hd := (hF.nx (d - D.fs)).2 (beq_t h2)
    rw [← gpow_add, show fp + D.fs + (d - D.fs) = fp + d by omega, gpow_add] at hd
    refine holds_mulK ha hb ?_
    rw [show fp + (Nat.shiftRight (statC D a) 2 + (D.fs - Nat.shiftRight (statC D a) 2)) = fp + D.fs by omega]
    exact hd

theorem deref_holds {pc o1 o2 o3 : ℕ} {mode : DerefMode} {p v3 : E}
    (h1 : rd L fp o1 = some p) (hK : IsInK p) (h3 : rd L fp o3 = some v3)
    (h2 : L.read (p.limb 0 * addressOfIndex o2) = some (derefSource mode ⟨addressOfIndex pc, addressOfIndex fp⟩ v3)) :
    Guest.Holds L pc (addressOfIndex fp) (.deref o1 o2 o3 mode) :=
  ⟨p, v3, h1, hK, h3, h2⟩

theorem limb0 (a : K) : (ofK a).limb 0 = a := by simp

theorem frame_read {kfp o : ℕ} {v : E} (h : L.read (addressOfIndex kfp * addressOfIndex o) = some v) :
    L.read ((ofK (addressOfIndex kfp)).limb 0 * addressOfIndex o) = some v := by
  rw [limb0]; exact h

/-- The next frame's cell `o`, `fs ≤ o`, whose code is `3`, holds the next frame's pointer. -/
theorem nx_self (hF : InForce L fp D P B) {o : ℕ} (h1 : D.fs ≤ o) (h2 : nxC D (o - D.fs) = 3) :
    rd L fp o = some (ofK (addressOfIndex (fp + D.fs))) := by
  have hd := (hF.nx (o - D.fs)).2 h2
  rw [← gpow_add, show fp + D.fs + (o - D.fs) = fp + o by omega, gpow_add] at hd
  exact hd

/-- A cell of the frame `g^(fp + e)` at `0` is the frame's cell `e`. -/
theorem own_read {e : ℕ} {v : E} (h : rd L fp e = some v) :
    L.read ((ofK (addressOfIndex (fp + e))).limb 0 * addressOfIndex 0) = some v := by
  rw [limb0, gpow_zero', mul_one, gpow_add]; exact h

theorem derefCell_sound (hF : InForce L fp D P B) {pc t r1 r2 o1 o2 o3 : ℕ}
    (h : instrOk D P pc B t r1 r2 (.deref o1 o2 o3 .cell) = true) :
    Guest.Holds L (D.entry + pc) (addressOfIndex fp) (.deref o1 o2 o3 .cell) := by
  simp only [instrOk, Bool.or_eq_true, Bool.and_eq_true, or_assoc] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨⟨-, ho⟩, h⟩ | ⟨⟨⟨-, ho1⟩, ho2⟩, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ |
    ⟨⟨⟨-, ho⟩, hs⟩, hk⟩ | ⟨⟨⟨-, h1⟩, h2⟩, h⟩
  · -- a load
    rw [natSeq_eq] at h
    have hA := atom_of hF (Nat.sub r1 1)
    generalize atomIn D B (Nat.sub r1 1) = x at h hA
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨pv, vd, e1, hK, e2, e3⟩ := hA.2.2.2.2.1 (beq_t h1)
    rw [beq_t h3] at e1; rw [beq_t h2] at e2; rw [beq_t h4] at e3
    exact deref_holds e1 hK e2 e3
  · -- a range check's table read
    rw [natSeq_eq] at h
    have hA := atom_of hF (Nat.sub r1 1)
    generalize atomIn D B (Nat.sub r1 1) = x at h hA
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := h
    obtain ⟨vx, vy, v1, v2, ex, kx, ey, ky, e1, e2, rx, ry, -⟩ := hA.2.2.2.2.2.2.1 (beq_t h1)
    rw [beq_t h2]
    rcases h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [beq_t h4] at ex; rw [beq_t h5] at e1
      exact deref_holds ex kx e1 rx
    · rw [beq_t h4] at ey; rw [beq_t h5] at e2
      exact deref_holds ey ky e2 ry
  · -- an argument or a return in a callee frame
    simp only [natSeq_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.add_eq, Nat.mul_eq, Nat.sub_eq] at h
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨kfp, hq, -, -, hfr, -⟩ := hF.call _ (beq_f h1)
    obtain ⟨v, ev, ek⟩ := hfr o2 (Nat.blt_eq.mp ho) (beq_t h3)
    rw [beq_t h2] at hq
    rw [eqv_sound hF h4] at ev
    exact deref_holds hq (inK_ofK _) ev (frame_read ek)
  · -- a callee's self cell
    simp only [natSeq_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.add_eq, Nat.mul_eq, Nat.sub_eq,
      and_assoc] at h
    obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨kfp, hq, -, -, -, hself⟩ := hF.call _ (beq_f h1)
    have ek := hself o2 (Nat.blt_eq.mp ho1) (Nat.blt_eq.mp ho2) (beq_f h2) (beq_t h5) (beq_t h6)
    rw [beq_t h3] at hq
    have hq3 := hq
    rw [← beq_t h4] at hq3
    exact deref_holds hq (inK_ofK _) hq3 (frame_read ek)
  · -- a callee's return address
    simp only [natSeq_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.add_eq, Nat.sub_eq] at h
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4, h5⟩ := h
    obtain ⟨kfp, hq, hpc, -⟩ := hF.call _ (beq_f h1)
    rw [beq_t h2] at hq
    have hk : (bif Nat.beq r2 0 then bits (statC D o3) 2 64
        else bif Nat.beq (kind (atomIn D B (r2 - 1))) 1 then bits (cstOf D (atomIn D B (r2 - 1))) 0 64 else 1) <
        2 ^ 64 := cond_lt (bits_lt _ _ _) (cond_lt (bits_lt _ _ _) (by norm_num))
    have e3 := cstEq_sound hF h5 hk
    rw [gpEq_sound hF.pows h4] at e3
    rw [beq_t h3]
    exact deref_holds hq (inK_ofK _) e3 (frame_read hpc)
  · -- a table read
    rw [natSeq_eq] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨p, w, ep, kp, ew, kw, er⟩ := hF.tab _ (beq_f h1)
    rw [beq_t h3] at ep; rw [beq_t h2] at ew; rw [beq_t h4] at er
    exact deref_holds ep kp ew er
  · -- a chained arm's table read
    rw [natSeq_eq] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨p, w, ep, kp, ew, kw, er⟩ := hF.chain _ (beq_f h1)
    rw [beq_t h3] at ep; rw [beq_t h2] at ew; rw [beq_t h4] at er
    exact deref_holds ep kp ew er
  · -- a frame address's cell `0`, the frame's own cell
    obtain ⟨v, hv⟩ := known_sound hF hk
    simp only [Nat.add_eq, Nat.mul_eq] at hs
    have e1 := (hF.stat o1).2.1 (by rw [beq_t hs]; exact code_land1)
    rw [beq_t hs, code_shr1] at e1
    rw [beq_t ho]
    exact deref_holds e1 (inK_ofK _) hv (own_read hv)
  · -- the next frame's cell
    have e1 := nx_self hF (Nat.ble_eq.mp h1) (beq_t h2)
    rw [natSeq_eq] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
    have hn := (hF.nx o2).1
    rcases h with ⟨h3, h4⟩ | ⟨⟨h3, h4⟩, -⟩
    · obtain ⟨v, ev, ek⟩ := hn (.inl (beq_t h3))
      rw [eqv_sound hF h4] at ev
      exact deref_holds e1 (inK_ofK _) ev (frame_read ek)
    · obtain ⟨v, ev, ek⟩ := hn (.inr (beq_t h3))
      rw [beq_t h4] at ev
      exact deref_holds e1 (inK_ofK _) ev (frame_read ek)

theorem derefFp_sound (hF : InForce L fp D P B) {pc t r1 r2 o1 o2 o3 : ℕ}
    (h : instrOk D P pc B t r1 r2 (.deref o1 o2 o3 .fp) = true) :
    Guest.Holds L (D.entry + pc) (addressOfIndex fp) (.deref o1 o2 o3 .fp) := by
  simp only [instrOk, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨-, ho⟩, h⟩, hk⟩ | ⟨⟨⟨-, ho⟩, hk⟩, h⟩
  · rw [natSeq_eq] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨-, h1⟩, h2⟩ := h
    obtain ⟨kfp, hq, -, hfp, -⟩ := hF.call _ (beq_f h1)
    obtain ⟨v, hv⟩ := known_sound hF hk
    rw [beq_t h2] at hq
    rw [beq_t ho]
    exact deref_holds hq (inK_ofK _) hv (frame_read hfp)
  · rw [natSeq_eq] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨v, hv⟩ := known_sound hF hk
    have e1 := (hF.stat o1).2.1 (beq_t h1)
    have e2 := (hF.stat (Nat.shiftRight (statC D o1) 2)).2.1 (by rw [beq_t h2]; rfl)
    rw [beq_t h2, show Nat.shiftRight 1 2 = 0 from rfl, Nat.add_zero] at e2
    rw [beq_t ho]
    exact deref_holds e1 (inK_ofK _) hv (own_read e2)

theorem derefPc_sound (hF : InForce L fp D P B) {pc t r1 r2 o1 o2 o3 : ℕ}
    (h : instrOk D P pc B t r1 r2 (.deref o1 o2 o3 .pc) = true) :
    Guest.Holds L (D.entry + pc) (addressOfIndex fp) (.deref o1 o2 o3 .pc) := by
  simp only [instrOk, Bool.and_eq_true, natSeq_eq, Bool.not_eq_true', Nat.add_eq, Nat.sub_eq] at h
  obtain ⟨⟨⟨-, ho⟩, ⟨⟨⟨-, h1⟩, h2⟩, h3⟩⟩, hk⟩ := h
  obtain ⟨kfp, hq, hpc, -⟩ := hF.call _ (beq_f h1)
  obtain ⟨v, hv⟩ := known_sound hF hk
  rw [beq_t h2] at hq
  rw [beq_t h3, ← Nat.add_assoc] at hpc
  rw [beq_t ho]
  exact deref_holds hq (inK_ofK _) hv (by rw [derefSource_pc]; exact frame_read hpc)

/-- **A non-jump instruction a rule accepts holds**, at its absolute pc. -/
theorem instrOk_sound (hF : InForce L fp D P B) {pc t r1 r2 : ℕ} {ins : OffsetInstruction}
    (h : instrOk D P pc B t r1 r2 ins = true) (hc : Canon ins) :
    Guest.Holds L (D.entry + pc) (addressOfIndex fp) ins := by
  cases ins with
  | set o k0 k1 => exact set_sound hF h hc
  | xor a b d => exact xor_sound hF h
  | mul a b d => exact mul_sound hF h
  | deref o1 o2 o3 mode =>
    cases mode with
    | cell => exact derefCell_sound hF h
    | fp => exact derefFp_sound hF h
    | pc => exact derefPc_sound hF h
  | keccak => exact keccak_sound hF h hc
  | jump => simp [instrOk] at h

/-- The rules check the operands a number or a packed list compares. -/
theorem instrOk_canon {pc t r1 r2 : ℕ} {ins : OffsetInstruction} (h : instrOk D P pc B t r1 r2 ins = true) :
    Canon ins := by
  cases ins with
  | set o k0 k1 =>
    simp only [instrOk, Bool.and_eq_true, Nat.blt_eq] at h
    exact h.2
  | keccak m0 m1 m2 m3 tail b8 cap out inOdd outOdd oC =>
    simp only [instrOk, natSeq_eq, Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩, -⟩ := h
    simp only [Canon, keccakIns_eq, List.mem_cons, List.mem_nil_iff, or_false]
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega
  | _ => trivial

/-- **A lane that passes is sound**: its block is `B`, and its instruction is justified by its tag
on any memory where the facts of `B` are in force. -/
theorem laneOk_sound (hF : InForce L fp D P B) {pc jn lane : ℕ} {ins : OffsetInstruction}
    (h : laneOk D P pc jn B lane ins = true) :
    bits lane 0 16 = B ∧ TagJust L fp (bits lane 16 6) (D.entry + pc) ins := by
  unfold laneOk at h
  simp only [natSeq_eq, Bool.and_eq_true] at h
  obtain ⟨hB, h⟩ := h
  refine ⟨beq_t hB, ?_⟩
  generalize bits lane 16 6 = t at h
  cases ins with
  | jump oc od of =>
    intro ht0
    cases h0 : Nat.beq t 0
    · rw [h0, Bool.cond_false] at h
      cases h41 : Nat.beq t 41
      · rw [h41, Bool.cond_false] at h
        cases h42 : Nat.beq t 42
        · rw [h42, Bool.cond_false] at h; simp [instrOk] at h
        · rw [h42, Bool.cond_true] at h
          simp only [jumpOk, Bool.and_eq_true] at h
          exact ⟨cellK_sound hF h.1.1, cellK_sound hF h.1.2, fun h' ↦ absurd (beq_t h42) h'⟩
      · rw [h41, Bool.cond_true] at h
        simp only [jumpOk, Bool.and_eq_true] at h
        exact ⟨cellK_sound hF h.1.1, cellK_sound hF h.1.2, fun _ ↦ cellK_sound hF h.2⟩
    · exact absurd (beq_t h0) ht0
  | _ =>
    intro ht0
    cases h0 : Nat.beq t 0
    · rw [h0, Bool.cond_false] at h
      cases h41 : Nat.beq t 41
      · rw [h41, Bool.cond_false] at h
        cases h42 : Nat.beq t 42
        · rw [h42, Bool.cond_false] at h; exact ⟨instrOk_canon h, instrOk_sound hF h (instrOk_canon h)⟩
        · rw [h42, Bool.cond_true] at h; simp [jumpOk] at h
      · rw [h41, Bool.cond_true] at h; simp [jumpOk] at h
    · exact absurd (beq_t h0) ht0

end Instr

end

end LeanVM.Guest.B2C.Cplc

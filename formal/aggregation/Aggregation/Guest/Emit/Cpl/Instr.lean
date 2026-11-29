/-
  Aggregation.Guest.Emit.Cpl.Instr

  An emitted instruction against the compiled one it matches: its immediates' words, what it
  checks of the memory, its opcode, and the counted step it runs.
-/

module

public import Aggregation.Guest.Emit.CplK
public import Aggregation.Guest.Emit.Cpl.Out
public import Aggregation.Guest.B2C.Count
public import Aggregation.Guest.B2C.Defs
public import Aggregation.Guest.CheckSound

/-!
# Emitted instructions

The context `X` gives every symbolic immediate a word (`immVal`); a `SET` immediate that
`immOk` accepts is that word (`immOk_sound`), given the context's powers of `g` (`X.pows.Ok`).

`EHolds X L p fp e`: what the emitted instruction `e`, at offset `p` of the function, checks of
the memory at frame `fp`, on the cells it names (a `XOR` or `MUL` as emitted, a `SET` its
immediate's word, a slot read through the tables' base). The compiled instruction it matches
then holds (`holds_of_instrOk`): `XOR`'s cells in any order, `MUL`'s operands in either order.
`C6.f` reads counts by opcode; an instruction's opcode is its match's (`opOne_eq`).

`lockstep_get`: the code matches the emitted list offset by offset, so with the code fetched
(`Fetches`) an emitted instruction that holds runs one counted step (`runC_emitted`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Emit.CplK

@[expose] public section

/-! ## Immediates -/

/-- The word of a symbolic immediate in context `X`. -/
noncomputable def immVal (X : Ctx) : Imm → E
  | .lit a b => OffsetInstruction.immediateWord a b
  | .gp e => ofK (addressOfIndex e)
  | .pc t => ofK (addressOfIndex (X.entry + t))
  | .entry f => match entryOf X f with
    | some e => ofK (addressOfIndex e)
    | none => 0
  | .halt => ofK (addressOfIndex X.halt)

theorem imm_ofBits {k : ℕ} {a : K} (h : K.ofBits k = a) : OffsetInstruction.immediateWord k 0 = ofK a := by
  rw [OffsetInstruction.immediateWord, h, ofK_eq_ofLimbs]
  rfl

theorem gpOk_sound {X : Ctx} (hP : X.pows.Ok) {k0 e : ℕ} (h : gpOk X k0 e = true) :
    OffsetInstruction.immediateWord k0 0 = ofK (addressOfIndex e) := by
  unfold gpOk at h
  cases hk : Nat.beq k0 1
  · rw [hk, Bool.cond_false] at h
    split at h
    · rename_i e' he
      have := Nat.eq_of_beq_eq_true h
      subst this
      exact imm_ofBits (PowTree.find_ok hP he)
    · exact absurd h Bool.false_ne_true
  · rw [hk, Bool.cond_true] at h
    rw [Nat.eq_of_beq_eq_true hk, Nat.eq_of_beq_eq_true h]
    exact imm_ofBits (by simp [K.ofBits_one, Parameters.addressOfIndex])

/-- **An accepted immediate is its symbolic form's word.** -/
theorem immOk_sound {X : Ctx} (hP : X.pows.Ok) {k0 k1 : ℕ} {k : Imm} (h : immOk X k0 k1 k = true) :
    OffsetInstruction.immediateWord k0 k1 = immVal X k := by
  cases k with
  | lit a b =>
      simp only [immOk, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]; rfl
  | gp e =>
      simp only [immOk, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1]; exact gpOk_sound hP h.2
  | pc t =>
      simp only [immOk, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1]; exact gpOk_sound hP h.2
  | entry f =>
      simp only [immOk, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rw [Nat.eq_of_beq_eq_true h1]
      simp only [immVal]
      split at h2
      · rename_i e he; rw [he]; exact gpOk_sound hP h2
      · exact absurd h2 Bool.false_ne_true
  | halt =>
      simp only [immOk, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1]; exact gpOk_sound hP h.2

namespace CplK

/-! ## Counts by opcode -/

/-- One instruction's count. -/
def C6.one : EInstr → C6
  | .xor .. => { xor := 1 }
  | .mul .. => { mul := 1 }
  | .set .. => { set := 1 }
  | .deref .. => { deref := 1 }
  | .slot .. => { deref := 1 }
  | .jump .. => { jump := 1 }
  | .keccak .. => { keccak := 1 }
  | .fail _ => {}

/-- Counts by opcode. -/
def C6.f (c : C6) : Opcode → ℕ
  | .xor => c.xor
  | .mulNative => c.mul
  | .setConstant => c.set
  | .deref => c.deref
  | .jump => c.jump
  | .keccak => c.keccak

theorem C6.add_f (a b : C6) (op : Opcode) : (C6.add a b).f op = a.f op + b.f op := by
  cases op <;> rfl

theorem C6.zero_f (op : Opcode) : ({} : C6).f op = 0 := by
  cases op <;> rfl

theorem C6.inc_f (i : EInstr) (c : C6) (op : Opcode) : (C6.inc i c).f op = (C6.one i).f op + c.f op := by
  obtain ⟨a, b, d, e, f, g⟩ := c
  cases i <;> cases op <;> simp [C6.inc, C6.one, C6.f] <;> omega

theorem C6.le_max_left (a b : C6) (op : Opcode) : a.f op ≤ (C6.max a b).f op := by
  cases op <;> exact Nat.le_max_left _ _

theorem C6.le_max_right (a b : C6) (op : Opcode) : b.f op ≤ (C6.max a b).f op := by
  cases op <;> exact Nat.le_max_right _ _

theorem C6.le_sound {a : C6} {l : List ℕ} (h : C6.le a l = true) (op : Opcode) : a.f op ≤ l.getD (opIdx op) 0 := by
  simp only [C6.le, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  cases op
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end CplK

/-! ## What an emitted instruction checks -/

section

variable {κ : ℕ} (X : Ctx) (L : MemoryImage κ)

/-- **What emitted instruction `e`, at offset `p`, checks of the memory at frame `fp`.** -/
def EHolds (p : ℕ) (fp : K) : EInstr → Prop
  | .xor a b c => ∃ vA vB, L.read (fp * addressOfIndex a) = some vA ∧ L.read (fp * addressOfIndex b) = some vB ∧
      L.read (fp * addressOfIndex c) = some (vA + vB)
  | .mul a b c => ∃ vA vB, L.read (fp * addressOfIndex a) = some vA ∧ L.read (fp * addressOfIndex b) = some vB ∧
      L.read (fp * addressOfIndex c) = some (vA * vB)
  | .set o k => L.read (fp * addressOfIndex o) = some (immVal X k)
  | .deref o1 o2 o3 m => Holds L (X.entry + p) fp (.deref o1 o2 o3 m)
  | .slot x first d => Holds L (X.entry + p) fp (.deref x (X.tblBase + first) d .cell)
  | .jump .. => False
  | .keccak m0 m1 m2 m3 t b8 cap out iO oO oc => Holds L (X.entry + p) fp (.keccak m0 m1 m2 m3 t b8 cap out iO oO oc)
  | .fail _ => False

variable {X L}

theorem xor_perm {a b c x y z : ℕ} (h : perm3 a b c x y z = true) {fp : K} {vA vB : E}
    (hx : L.read (fp * addressOfIndex x) = some vA) (hy : L.read (fp * addressOfIndex y) = some vB)
    (hz : L.read (fp * addressOfIndex z) = some (vA + vB)) :
    ∃ wA wB, L.read (fp * addressOfIndex a) = some wA ∧ L.read (fp * addressOfIndex b) = some wB ∧
      L.read (fp * addressOfIndex c) = some (wA + wB) := by
  simp only [perm3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact ⟨_, _, hx, hy, hz⟩
  · exact ⟨_, _, hy, hx, by rw [hz, add_comm]⟩
  · exact ⟨_, _, hx, hz, by rw [hy, char2]⟩
  · exact ⟨_, _, hz, hx, by rw [hy, add_comm vA vB, add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩
  · exact ⟨_, _, hy, hz, by rw [hx, add_comm vA vB, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
  · exact ⟨_, _, hz, hy, by rw [hx, add_comm (vA + vB), add_comm vA, char2]⟩

theorem modeEq_eq {m m' : DerefMode} (h : modeEq m m' = true) : m = m' := by
  cases m <;> cases m' <;> first | rfl | exact absurd h Bool.false_ne_true

theorem outEq_eq {m m' : KeccakOutputCells} (h : outEq m m' = true) : m = m' := by
  cases m <;> cases m' <;> first | rfl | exact absurd h Bool.false_ne_true

/-- **The compiled instruction an emitted one matches holds when the emitted one does.** -/
theorem holds_of_instrOk (hP : X.pows.Ok) {ins : OffsetInstruction} {e : EInstr} (h : instrOk X ins e = true)
    {p : ℕ} {fp : K} (he : EHolds X L p fp e) : Holds L (X.entry + p) fp ins := by
  cases ins <;> cases e <;> simp only [instrOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h <;>
    try exact absurd h Bool.false_ne_true
  · obtain ⟨vA, vB, hx, hy, hz⟩ := he
    exact xor_perm h hx hy hz
  · obtain ⟨vA, vB, hx, hy, hz⟩ := he
    obtain ⟨hc, (⟨ha, hb⟩ | ⟨ha, hb⟩)⟩ := h
    · rw [Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb]
      exact ⟨vA, vB, hx, hy, hz⟩
    · rw [Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true ha, Nat.eq_of_beq_eq_true hb]
      exact ⟨vB, vA, hy, hx, by rw [hz, mul_comm]⟩
  · obtain ⟨ho, hk⟩ := h
    show L.read _ = _
    rw [Nat.eq_of_beq_eq_true ho, immOk_sound hP hk]
    exact he
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, hm⟩ := h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, modeEq_eq hm]
    exact he
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, hm⟩ := h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, modeEq_eq hm]
    exact he
  · exact he.elim
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4,
      Nat.eq_of_beq_eq_true h5, Nat.eq_of_beq_eq_true h6, Nat.eq_of_beq_eq_true h7, Nat.eq_of_beq_eq_true h8,
      h9, h10, outEq_eq h11]
    exact he

/-- A matching pair's opcode. -/
theorem opOne_eq {ins : OffsetInstruction} {e : EInstr} (h : instrOk X ins e = true) :
    (fun op ↦ if op = ins.toLeanIsaInstruction.opcode then 1 else 0) = (C6.one e).f := by
  funext op
  cases ins <;> cases e <;> simp only [instrOk] at h <;> (try exact absurd h Bool.false_ne_true) <;>
    cases op <;> rfl

/-- A matching pair's jump flag. -/
theorem isJump_eq {ins : OffsetInstruction} {e : EInstr} (h : instrOk X ins e = true)
    (hj : ∀ a b c, e ≠ .jump a b c) : ins.isJump = false := by
  cases ins <;> cases e <;> simp only [instrOk] at h <;> (try exact absurd h Bool.false_ne_true) <;>
    first | rfl | exact absurd rfl (hj _ _ _)

/-- A jump matches only itself. -/
theorem jump_eq {ins : OffsetInstruction} {a b c : ℕ} (h : instrOk X ins (.jump a b c) = true) :
    ins = .jump a b c := by
  cases ins <;> simp only [instrOk, Bool.and_eq_true] at h <;> try exact absurd h Bool.false_ne_true
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3]

/-! ## The code in lockstep -/

/-- **The code at each offset of the emitted list** matches it. -/
theorem lockstep_get : ∀ {code : List OffsetInstruction} {E : List EInstr}, lockstep X code E = true →
    ∀ {i : ℕ} {e : EInstr}, E[i]? = some e → ∃ ins, code[i]? = some ins ∧ instrOk X ins e = true
  | [], [], _, _, _, h => by simp at h
  | _ :: _, [], h, _, _, _ => by simp [lockstep] at h
  | [], _ :: _, h, _, _, _ => by simp [lockstep] at h
  | ins :: is, e' :: es, h, i, e, he => by
      simp only [lockstep, Bool.and_eq_true] at h
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he
          exact ⟨ins, rfl, h.1⟩
      | succ i =>
          simp only [List.getElem?_cons_succ] at he ⊢
          exact lockstep_get h.2 he

/-- No failure is emitted where the code matches. -/
theorem noFail_of_lockstep {code : List OffsetInstruction} {E : List EInstr} (h : lockstep X code E = true)
    (w : ℕ) : EInstr.fail w ∉ E := by
  intro hw
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hw
  obtain ⟨ins, -, hok⟩ := lockstep_get h (List.getElem?_eq_some_iff.mpr ⟨hi, he⟩)
  cases ins <;> simp [instrOk] at hok

/-! ## A counted step -/

/-- **An emitted non-jump that holds runs one counted step** of the code it matches. -/
theorem runC_emitted (hP : X.pows.Ok) {prog : LeanIsaProgram} {code : List OffsetInstruction} {E : List EInstr}
    (hl : lockstep X code E = true) (hf : Fetches prog X.entry code) {p : ℕ} {e : EInstr} (he : E[p]? = some e)
    (hj : ∀ a b c, e ≠ .jump a b c) {fp : K} (hh : EHolds X L p fp e) :
    RunC prog L ⟨addressOfIndex (X.entry + p), fp⟩ ⟨addressOfIndex (X.entry + p + 1), fp⟩ (C6.one e).f := by
  obtain ⟨ins, hc, hok⟩ := lockstep_get hl he
  obtain ⟨hfe, hlt⟩ := hf p ins hc
  rw [← opOne_eq hok]
  exact runC_fallThrough hfe hlt (isJump_eq hok hj) (holds_of_instrOk hP hok hh)

/-- **An emitted jump goes where it goes**, counting one `JUMP`. -/
theorem runC_emittedJump {prog : LeanIsaProgram} {code : List OffsetInstruction} {E : List EInstr}
    (hl : lockstep X code E = true) (hf : Fetches prog X.entry code) {p oc od of : ℕ}
    (he : E[p]? = some (.jump oc od of)) {fp : K} {r : Registers K} (hh : JumpsTo L (X.entry + p) fp oc od of r) :
    RunC prog L ⟨addressOfIndex (X.entry + p), fp⟩ r (C6.one (.jump oc od of)).f := by
  obtain ⟨ins, hc, hok⟩ := lockstep_get hl he
  rw [jump_eq hok] at hc hok
  obtain ⟨hfe, hlt⟩ := hf p _ hc
  rw [← opOne_eq hok]
  exact runC_jump hfe hlt hh

end

end
end LeanVM.Guest.Emit

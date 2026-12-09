/-
  LeanVM.Guest.Emit.Cpl.Seg

  The run of the emitted code, segment by segment: the scope's cells hold their words, and the
  emitter's steps run as counted segments.
-/

module

public import LeanVM.Guest.Emit.Cpl.Instr
public import LeanVM.Guest.B2C.CountT
import LeanVM.Parameters.Field
import Mathlib.Tactic.NormNum

/-!
# Segments of the run

The run of an instance of the function at frame `fp` (registers `reg X fp p` at offset `p`) is
followed along the emitter's states. What the scope claims of the frame holds (`ScOk`): the self
frame pointer cell holds `fp`, every filed `SET` its word (so the cells named `1` and `0` hold
them, `holds_sound`), every frame address its address and its base `fp`.

`Seg X L fp P st st' k D`: from a state whose scope holds, `P` at its offsets, the code runs from
`st`'s offset to `st'`'s, its states satisfying `P`, its `KECCAK` steps meeting the demands `D`,
counting the instructions emitted between them (`spanC`) and `k` more, and the scope at `st'`
holds. Segments compose along growing states (`Seg.trans`); a `put` of an instruction that holds
is one (`seg_put`), a passed test is none (`seg_need`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Emit.CplK

@[expose] public section

/-! ## Words of the frame -/

theorem gmul (fp o : ℕ) : addressOfIndex fp * addressOfIndex o = addressOfIndex (fp + o) := by
  simp [Parameters.addressOfIndex, pow_add]

theorem inK_ofK (a : K) : IsInK (ofK a) := (isInK_iff _).mpr ⟨a, rfl⟩

theorem imm_one : OffsetInstruction.immediateWord 1 0 = 1 :=
  (imm_ofBits (by simp [K.ofBits_one])).trans ofK_one

theorem imm_zero : OffsetInstruction.immediateWord 0 0 = 0 :=
  (imm_ofBits ((K.ofBits_eq_zero_iff (by norm_num)).mpr rfl)).trans ofK_zero

theorem Imm.beq_eq : ∀ {a b : Imm}, Imm.beq a b = true → a = b
  | .lit _ _, .lit _ _, h => by
      simp only [Imm.beq, Bool.and_eq_true] at h
      rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2]
  | .gp _, .gp _, h => by rw [Nat.eq_of_beq_eq_true h]
  | .pc _, .pc _, h => by rw [Nat.eq_of_beq_eq_true h]
  | .entry _, .entry _, h => by rw [eq_of_beq h]
  | .halt, .halt, _ => rfl
  | .lit _ _, .gp _, h | .lit _ _, .pc _, h | .lit _ _, .entry _, h | .lit _ _, .halt, h
  | .gp _, .lit _ _, h | .gp _, .pc _, h | .gp _, .entry _, h | .gp _, .halt, h
  | .pc _, .lit _ _, h | .pc _, .gp _, h | .pc _, .entry _, h | .pc _, .halt, h
  | .entry _, .lit _ _, h | .entry _, .gp _, h | .entry _, .pc _, h | .entry _, .halt, h
  | .halt, .lit _ _, h | .halt, .gp _, h | .halt, .pc _, h | .halt, .entry _, h => by simp [Imm.beq] at h

section

variable {κ : ℕ} (X : Ctx) (L : MemoryImage κ) (fp : ℕ)

/-- **What the scope claims of the frame at `fp` holds.** -/
structure ScOk (sc : Scope) : Prop where
  self : has sc.fp = true → L.read (addressOfIndex (fp + sc.fp)) = some (ofK (addressOfIndex fp))
  av : ∀ c o k, getF sc.avail c = some (.set o k) → L.read (addressOfIndex (fp + o)) = some (immVal X k)
  addr : ∀ c b e w, getF sc.fa c = some (b, e, w) →
    L.read (addressOfIndex (fp + c)) = some (ofK (addressOfIndex (fp + e))) ∧ has b = true ∧
      L.read (addressOfIndex (fp + b)) = some (ofK (addressOfIndex fp))

/-- The registers at offset `p` of the function, frame `fp`. -/
def reg (p : ℕ) : Registers K := ⟨addressOfIndex (X.entry + p), addressOfIndex fp⟩

/-- **`P` holds at the offsets from `st`'s to `st'`'s.** -/
def OwnP (P : Registers K → Prop) (st st' : St) : Prop := ∀ p, st.pc ≤ p → p < st'.pc → P (reg X fp p)

/-- **A segment of the run**: from `st`'s offset to `st'`'s, `st`'s scope holding and `P` at the
offsets between them (`OwnP`), counting what was emitted between them and `k`, its states satisfying
`P`, its `KECCAK` steps meeting the demands `D`, `st'`'s scope holding. -/
def Seg (P : Registers K → Prop) (st st' : St) (k : Opcode → ℕ) (D : List (Registers K → Prop) := []) : Prop :=
  ScOk X L fp st.sc → OwnP X fp P st st' → RunT guestProgram L P D (reg X fp st.pc) (reg X fp st'.pc)
    (fun op ↦ spanC st st' op + k op) ∧ ScOk X L fp st'.sc

variable {X L fp} {P : Registers K → Prop}

theorem OwnP.left {a b c : St} (h : OwnP X fp P a c) (g : Grows b c) : OwnP X fp P a b := by
  obtain ⟨l, -, hl⟩ := g
  exact fun p h1 h2 ↦ h p h1 (by omega)

theorem OwnP.right {a b c : St} (h : OwnP X fp P a c) (g : Grows a b) : OwnP X fp P b c := by
  obtain ⟨l, -, hl⟩ := g
  exact fun p h1 h2 ↦ h p (by omega) h2

theorem OwnP.congr {a b a' b' : St} (h : OwnP X fp P a b) (ha : a'.pc = a.pc) (hb : b'.pc = b.pc) :
    OwnP X fp P a' b' :=
  fun p h1 h2 ↦ h p (ha ▸ h1) (hb ▸ h2)

theorem availSet_sound {sc : Scope} (hs : ScOk X L fp sc) {o : ℕ} {k : Imm} (h : availSet sc o k = true) :
    L.read (addressOfIndex (fp + o)) = some (immVal X k) := by
  unfold availSet at h
  split at h
  · rename_i o' k' he
    simp only [Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Imm.beq_eq h.2]
    exact hs.av o o' k' he
  · exact absurd h Bool.false_ne_true

/-- **A cell the scope names as holding `k0`** holds it. -/
theorem holds_sound {sc : Scope} (hs : ScOk X L fp sc) {c k0 : ℕ} (h : holds sc c k0 = true) :
    L.read (addressOfIndex (fp + c)) = some (OffsetInstruction.immediateWord k0 0) := by
  simp only [holds, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h | ⟨h1, h⟩
  · exact availSet_sound hs h
  · rw [availSet_sound hs h, Nat.eq_of_beq_eq_true h1, imm_one]
    simp [immVal, Parameters.addressOfIndex]

/-- A cell the scope names as holding `g^e` holds it. -/
theorem holdsGp_sound (hP : X.pows.Ok) {sc : Scope} (hs : ScOk X L fp sc) {c e : ℕ} (h : holdsGp X sc c e = true) :
    L.read (addressOfIndex (fp + c)) = some (ofK (addressOfIndex e)) := by
  unfold holdsGp at h
  split at h
  · rename_i o e' he
    simp only [Bool.and_eq_true] at h
    rw [← Nat.eq_of_beq_eq_true h.1, hs.av c o _ he, Nat.eq_of_beq_eq_true h.2]; rfl
  · rename_i o k0 k1 he
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [← Nat.eq_of_beq_eq_true h1, hs.av c o _ he]
    simp only [immVal]
    rw [Nat.eq_of_beq_eq_true h2, gpOk_sound hP h3]
  · exact absurd h Bool.false_ne_true

/-- **The frame pointer cell** holds `fp` (`main`'s, `fp = 0`, a cell holding `1`). -/
theorem fpOk_sound {sc : Scope} (hs : ScOk X L fp sc) (hm : X.main = true → fp = 0) {c : ℕ} (h : fpOk X sc c = true) :
    L.read (addressOfIndex (fp + c)) = some (ofK (addressOfIndex fp)) := by
  simp only [fpOk, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with h' | ⟨hmain, h'⟩
  · rw [Nat.eq_of_beq_eq_true h']; exact hs.self (by rw [← Nat.eq_of_beq_eq_true h']; exact h.1)
  · rw [holds_sound hs h', imm_one, hm hmain]
    simp [Parameters.addressOfIndex]

/-! ## Segments -/

theorem Seg.trans {a b c : St} {k₁ k₂ : Opcode → ℕ} {D₁ D₂ : List (Registers K → Prop)} (g₁ : Grows a b)
    (g₂ : Grows b c) (h₁ : Seg X L fp P a b k₁ D₁) (h₂ : Seg X L fp P b c k₂ D₂) :
    Seg X L fp P a c (fun op ↦ k₁ op + k₂ op) (D₁ ++ D₂) := by
  intro hs ho
  obtain ⟨r₁, s₁⟩ := h₁ hs (ho.left g₂)
  obtain ⟨r₂, s₂⟩ := h₂ s₁ (ho.right g₁)
  refine ⟨?_, s₂⟩
  have := r₁.trans r₂
  convert this using 1
  funext op
  simp only [Pi.add_apply, spanC_trans g₁ g₂ op]
  omega

theorem Seg.refl (st : St) : Seg X L fp P st st 0 := by
  intro hs _
  refine ⟨?_, hs⟩
  convert RunT.refl (prog := guestProgram) (L := L) (P := P) (reg X fp st.pc) using 1
  funext op
  simp [spanC_refl]

theorem Seg.keeps {a b : St} (h : Keeps a b) (hsc : ScOk X L fp a.sc → ScOk X L fp b.sc) : Seg X L fp P a b 0 := by
  intro hs _
  refine ⟨?_, hsc hs⟩
  rw [show b.pc = a.pc from h.1]
  convert RunT.refl (prog := guestProgram) (L := L) (P := P) (reg X fp a.pc) using 1
  funext op
  simp [spanC_keeps h]

theorem Seg.mono {a b : St} {k k' : Opcode → ℕ} {D : List (Registers K → Prop)} (h : Seg X L fp P a b k D)
    (hk : k = k') : Seg X L fp P a b k' D := hk ▸ h

theorem Seg.congrD {a b : St} {k : Opcode → ℕ} {D D' : List (Registers K → Prop)} (h : Seg X L fp P a b k D)
    (e : D = D') : Seg X L fp P a b k D' := e ▸ h

theorem seg_trans0 {a b c : St} (g₁ : Grows a b) (g₂ : Grows b c) (h₁ : Seg X L fp P a b 0) (h₂ : Seg X L fp P b c 0) :
    Seg X L fp P a c 0 :=
  (Seg.trans g₁ g₂ h₁ h₂).mono (by funext op; rfl)

theorem freshW_sc (c : ℕ) (st : St) : (freshW c st).sc = st.sc := by
  unfold freshW; cases has c <;> cases bit st.may c <;> rfl

theorem freshL_sc : ∀ (cs : List ℕ) (st : St), (freshL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (freshL_sc cs (freshW c st)).trans (freshW_sc c st)

theorem rdC_sc (c : ℕ) (st : St) : (rdC c st).sc = st.sc := by
  unfold rdC; cases bit st.must c <;> rfl

theorem rdL_sc : ∀ (cs : List ℕ) (st : St), (rdL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (rdL_sc cs (rdC c st)).trans (rdC_sc c st)

theorem wDeref_sc (c : ℕ) (st : St) : (wDeref c st).sc = st.sc := by
  unfold wDeref; cases bit st.must c <;> cases bit st.may c <;> rfl

theorem wDerefL_sc : ∀ (cs : List ℕ) (st : St), (wDerefL cs st).sc = st.sc
  | [], _ => rfl
  | c :: cs, st => (wDerefL_sc cs (wDeref c st)).trans (wDeref_sc c st)

theorem kTok_sc (f : LeanVM.Semantics.KeccakFlags) (t : ℕ) (st : St) : (kTok f t st).sc = st.sc := by
  unfold kTok
  cases f.linked
  · rfl
  · exact rdC_sc _ _

theorem eff_sc (e : EInstr) (st : St) : (eff e st).sc = st.sc := by
  cases e with
  | xor a b c | mul a b c =>
      simp only [eff, wArith]; split <;> first | rfl | exact freshW_sc _ _
  | set o k =>
      simp only [eff, wSet]; cases bit st.must o <;> cases bit st.may o <;> cases availSet st.sc o k <;> rfl
  | deref o1 o2 o3 m =>
      cases m
      · exact (wDeref_sc _ _).trans (rdC_sc _ _)
      · exact rdC_sc _ _
      · exact rdC_sc _ _
  | slot x f d => exact (freshW_sc _ _).trans (rdC_sc _ _)
  | jump oc od of => exact ((rdC_sc _ _).trans (rdC_sc _ _)).trans (rdC_sc _ _)
  | keccak m0 m1 m2 m3 m4 m5 r b8 t out imm f =>
      exact ((wDerefL_sc _ _).trans (kTok_sc _ _ _)).trans (rdL_sc _ _)
  | fail _ => rfl

theorem put_sc (e : EInstr) (st : St) :
    (put e st).sc.fp = st.sc.fp ∧ (put e st).sc.avail = st.sc.avail ∧ (put e st).sc.fa = st.sc.fa := by
  have h := eff_sc e st
  rw [put_eq]
  unfold fileLoad
  split <;> (dsimp only [Emit.push]; exact ⟨congrArg Scope.fp h, congrArg Scope.avail h, congrArg Scope.fa h⟩)

theorem ScOk.put {st : St} (e : EInstr) (h : ScOk X L fp st.sc) : ScOk X L fp (put e st).sc := by
  obtain ⟨h1, h2, h3⟩ := put_sc e st
  exact ⟨by rw [h1]; exact h.self, by rw [h2]; exact h.av, by rw [h3]; exact h.addr⟩

/-- Same frame pointer cell, filed instructions and frame addresses. -/
theorem ScOk.congr {sc sc' : Scope} (h : ScOk X L fp sc) (h1 : sc'.fp = sc.fp) (h2 : sc'.avail = sc.avail)
    (h3 : sc'.fa = sc.fa) : ScOk X L fp sc' :=
  ⟨by rw [h1]; exact h.self, by rw [h2]; exact h.av, by rw [h3]; exact h.addr⟩

end

/-! ## Primitive segments -/

theorem getF_setF_or {α : Type} {a b : α} {d n m : ℕ} {t : Trie α} (h : getF (setF a d t n) m = some b) :
    (m = n ∧ b = a) ∨ getF t m = some b := by
  rw [getF_eq, setF_eq] at h
  rcases Trie.get_set h with h' | h'
  · exact Or.inl h'
  · exact Or.inr (by rwa [getF_eq])

/-- The code matches the emitted list `E`, fetched at the entry; the powers are powers. -/
structure CodeOk (X : Ctx) (E : List EInstr) (code : List OffsetInstruction) : Prop where
  lock : lockstep X code E = true
  fetch : Fetches guestProgram X.entry code
  pows : X.pows.Ok

section

variable {κ : ℕ} {X : Ctx} {L : MemoryImage κ} {fp : ℕ} {E : List EInstr} {code : List OffsetInstruction}
  {P : Registers K → Prop} {D : List (Registers K → Prop)}

/-- An emitted non-jump that holds at `st`'s offset, a `KECCAK` demanding its state. -/
theorem seg_putD (hc : CodeOk X E code) {e : EInstr} {st : St} (hs : Sfx E (put e st))
    (hj : ∀ a b c, e ≠ .jump a b c) (he : ScOk X L fp st.sc → EHolds X L st.pc (addressOfIndex fp) e)
    (hD : NotK e ∧ D = [] ∨ (∃ m0 m1 m2 m3 m4 m5 r b8 t o imm f, e = .keccak m0 m1 m2 m3 m4 m5 r b8 t o imm f) ∧
      D = [(· = reg X fp st.pc)]) :
    Seg X L fp P st (put e st) 0 D := by
  intro hsc ho
  obtain ⟨hE, -⟩ := Sfx.of_put hs
  refine ⟨?_, hsc.put e⟩
  have r := runT_emitted (L := L) hc.pows hc.lock hc.fetch hE hj (he hsc) (ho st.pc le_rfl (by rw [put_pc]; omega))
    (D := D) (hD.imp_right fun h ↦ ⟨h.1, (· = reg X fp st.pc), h.2, rfl⟩)
  unfold reg
  rw [put_pc, ← Nat.add_assoc]
  convert r using 1
  funext op
  rw [spanC_put, Pi.zero_apply, Nat.add_zero]

/-- **An emitted non-jump non-`KECCAK` that holds** is a segment. -/
theorem seg_put (hc : CodeOk X E code) {e : EInstr} {st : St} (hs : Sfx E (put e st))
    (hj : ∀ a b c, e ≠ .jump a b c) (he : ScOk X L fp st.sc → EHolds X L st.pc (addressOfIndex fp) e)
    (hk : NotK e := by trivial) : Seg X L fp P st (put e st) 0 :=
  seg_putD hc hs hj he (.inl ⟨hk, rfl⟩)

theorem seg_push (hc : CodeOk X E code) {e : EInstr} {st : St} (hs : Sfx E (Emit.push e st))
    (hj : ∀ a b c, e ≠ .jump a b c) (he : ScOk X L fp st.sc → EHolds X L st.pc (addressOfIndex fp) e)
    (hk : NotK e := by trivial) : Seg X L fp P st (Emit.push e st) 0 := by
  intro hsc ho
  obtain ⟨hE, -⟩ := Sfx.of_push hs
  refine ⟨?_, hsc⟩
  have r := runT_emitted (L := L) hc.pows hc.lock hc.fetch hE hj (he hsc)
    (ho st.pc le_rfl (by show st.pc < st.pc + 1; omega)) (D := []) (.inl ⟨hk, rfl⟩)
  unfold reg
  rw [show (Emit.push e st).pc = st.pc + 1 from rfl, ← Nat.add_assoc]
  convert r using 1
  funext op
  rw [spanC_push, Pi.zero_apply, Nat.add_zero]

/-- A test passed is the empty segment. -/
theorem seg_need {b : Bool} {why : ℕ} {st fin : St} (hg : Grows (need b why st) fin) (hn : NoFail fin) :
    Seg X L fp P st (need b why st) 0 := by
  rw [need_eq hg hn]; exact Seg.refl st

/-- Filing an instruction under `c`. -/
theorem ScOk.setAvail {st : St} {c : ℕ} {i : EInstr} (h : ScOk X L fp st.sc)
    (hi : ∀ o k, i = .set o k → L.read (addressOfIndex (fp + o)) = some (immVal X k)) :
    ScOk X L fp (Emit.setAvail c i st).sc := by
  refine ⟨h.self, fun c' o k hc ↦ ?_, h.addr⟩
  have hc' : getF (setF i indexDepth st.sc.avail c) c' = some (EInstr.set o k) := hc
  rcases getF_setF_or hc' with ⟨-, hi'⟩ | hc
  · exact hi o k hi'.symm
  · exact h.av c' o k hc

theorem seg_setAvail {a b : St} {k : Opcode → ℕ} {c : ℕ} {i : EInstr} (h : Seg X L fp P a b k D)
    (hi : ScOk X L fp b.sc → ∀ o k, i = .set o k → L.read (addressOfIndex (fp + o)) = some (immVal X k)) :
    Seg X L fp P a (Emit.setAvail c i b) k D := by
  intro hs ho
  obtain ⟨r, s⟩ := h hs ho
  exact ⟨r, s.setAvail (hi s)⟩

/-- A segment stays one when its last state files an instruction (a `SET` only if its cell holds the
value it sets), or files nothing. -/
theorem seg_fileUnless {a b : St} {k : Opcode → ℕ} (u : Bool) {c : ℕ} {i : EInstr} (h : Seg X L fp P a b k D)
    (hi : ScOk X L fp b.sc → ∀ o k, i = .set o k → L.read (addressOfIndex (fp + o)) = some (immVal X k)) :
    Seg X L fp P a (Emit.fileUnless u c i b) k D := by
  cases u
  · exact seg_setAvail h hi
  · exact h

/-- Filing a bound: the run and the scope's `SET`s and addresses unchanged. -/
theorem seg_fileBnd {a b : St} {k : Opcode → ℕ} {c n : ℕ} (h : Seg X L fp P a b k D) :
    Seg X L fp P a (fileBnd c n b) k D := by
  intro hs ho
  obtain ⟨r, s⟩ := h hs ho
  exact ⟨r, ⟨s.self, s.av, s.addr⟩⟩

theorem seg_fileRange {a b : St} {k : Opcode → ℕ} {x c : ℕ} (h : Seg X L fp P a b k D) :
    Seg X L fp P a (fileRange X x c b) k D := by
  unfold fileRange
  split
  · cases Nat.blt _ (2 ^ 32)
    · exact h
    · exact seg_fileBnd h
  · exact h

theorem seg_filePost {a : St} {k : Opcode → ℕ} (r : ℕ) (cs : List ℕ) :
    ∀ (ps : List (ℕ × ℕ)) {b : St}, Seg X L fp P a b k D → Seg X L fp P a (filePost r cs ps b) k D
  | [], _, h => h
  | p :: ps, b, h => by
    rw [filePost_cons]
    refine seg_filePost r cs ps ?_
    cases Nat.ble r p.1 && Nat.blt (p.1 - r) cs.length
    · exact h
    · exact seg_fileBnd h

theorem seg_copyBnd {a b : St} {k : Opcode → ℕ} {d s : ℕ} (h : Seg X L fp P a b k D) :
    Seg X L fp P a (copyBnd d s b) k D := by
  unfold copyBnd
  split
  · exact seg_fileBnd h
  · exact h

end

end
end LeanVM.Guest.Emit

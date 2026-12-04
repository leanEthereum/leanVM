/-
  Guest.Emit.Complete.Seg

  The run of the emitted code, segment by segment: the scope's cells hold their words, and the
  emitter's steps run as counted segments.
-/

module

public import Guest.Emit.Complete.Instr

/-!
# Segments of the run

Along a run `fin` whose output has no failure (`NoFail`), every state `st` that grows to `fin`
passed its tests (`need_true`) and reads the emitted code `E` off its output (`Sfx`).

The run of an instance of the function at frame `fp` (registers `reg X fp p` at offset `p`) is
followed along the emitter's states. What the scope claims of the frame holds (`ScOk`): the self
frame pointer cell holds `fp`, every filed `SET` its word (so the cells named `1` and `0` hold
them, `holds_sound`), every frame address its address and its base `fp`.

`Seg X L fp st st' k`: from a state whose scope holds, the code runs from `st`'s offset to `st'`'s,
counting the instructions emitted between them (`spanC`) and `k` more, and the scope at `st'`
holds. Segments compose along growing states (`Seg.trans`); a `put` of an instruction that holds
is one (`seg_put`), a passed test is none (`seg_need`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
  Common.Parameters
open LeanVM.Guest.BytecodeLevel LeanVM.Guest.Emit.CplK

@[expose] public section

/-! ## The output's offsets -/

theorem keeps_freshW (c : ℕ) (st : St) : Keeps st (freshW c st) := by
  unfold freshW; cases has c <;> cases bit st.may c <;> exact ⟨rfl, rfl⟩

theorem keeps_freshL : ∀ (cs : List ℕ) (st : St), Keeps st (freshL cs st)
  | [], _ => Keeps.refl _
  | c :: cs, st => (keeps_freshW c st).trans (keeps_freshL cs _)

theorem keeps_rdC (c : ℕ) (st : St) : Keeps st (rdC c st) := by
  unfold rdC; cases bit st.must c <;> exact ⟨rfl, rfl⟩

theorem keeps_rdL : ∀ (cs : List ℕ) (st : St), Keeps st (rdL cs st)
  | [], _ => Keeps.refl _
  | c :: cs, st => (keeps_rdC c st).trans (keeps_rdL cs _)

theorem keeps_wDeref (o : ℕ) (st : St) : Keeps st (wDeref o st) := by
  unfold wDeref
  cases bit st.must o <;> cases bit st.may o <;> exact ⟨rfl, rfl⟩

theorem keeps_wDerefL : ∀ (cs : List ℕ) (st : St), Keeps st (wDerefL cs st)
  | [], _ => Keeps.refl _
  | c :: cs, st => (keeps_wDeref c st).trans (keeps_wDerefL cs _)

theorem keeps_eff (i : EInstr) (st : St) : Keeps st (eff i st) := by
  cases i with
  | xor a b c | mul a b c =>
      simp only [eff, wArith]; split <;> first | exact Keeps.refl _ | exact keeps_freshW _ _
  | set o k =>
      simp only [eff, wSet]
      cases bit st.must o <;> cases bit st.may o <;> cases availSet st.sc o k <;> exact ⟨rfl, rfl⟩
  | deref o1 o2 o3 m =>
      cases m
      · exact (keeps_rdC _ _).trans (keeps_wDeref _ _)
      · exact keeps_rdC _ _
      · exact keeps_rdC _ _
  | slot x f d => exact (keeps_rdC _ _).trans (keeps_freshW _ _)
  | jump oc od of => exact ((keeps_rdC _ _).trans (keeps_rdC _ _)).trans (keeps_rdC _ _)
  | keccak m0 m1 m2 m3 t b8 cap out iO oO oc => exact (keeps_rdL _ _).trans (keeps_wDerefL _ _)
  | fail _ => exact Keeps.refl _

theorem keeps_fileLoad (i : EInstr) (st : St) : Keeps st (fileLoad i st) := by
  unfold fileLoad; split <;> exact ⟨rfl, rfl⟩

theorem put_eq (i : EInstr) (st : St) : put i st = fileLoad i (push i (eff i st)) := rfl

theorem put_pc (i : EInstr) (st : St) : (put i st).pc = st.pc + 1 := by
  rw [put_eq, (keeps_fileLoad _ _).1]; exact congrArg Nat.succ (keeps_eff i st).1

theorem put_out (i : EInstr) (st : St) : (put i st).out = i :: st.out := by
  rw [put_eq, (keeps_fileLoad _ _).2]; exact congrArg (i :: ·) (keeps_eff i st).2

/-! ## The emitted code past a state -/

/-- `E` holds what the emitter appended past `st`, from offset `st.pc` on: `st`'s output is the
reverse of `E`'s first `st.pc` instructions. -/
def Sfx (E : List EInstr) (st : St) : Prop := st.out.length = st.pc ∧ ∃ m, E = st.out.reverse ++ m

theorem Sfx.of_grows {E : List EInstr} {st st' : St} (h : Grows st st') (hs : Sfx E st') : Sfx E st := by
  obtain ⟨l, hl, hp⟩ := h
  obtain ⟨hlen, m, rfl⟩ := hs
  refine ⟨?_, l.reverse ++ m, ?_⟩
  · rw [hl, hp, List.length_append] at hlen; omega
  · rw [hl, List.reverse_append, List.append_assoc]

theorem Sfx.of_push {E : List EInstr} {i : EInstr} {st : St} (hs : Sfx E (Emit.push i st)) :
    E[st.pc]? = some i ∧ Sfx E st := by
  obtain ⟨hlen, m, hE⟩ := hs
  have hl : st.out.length = st.pc := by
    simp only [Emit.push, List.length_cons] at hlen; omega
  refine ⟨?_, hl, i :: m, ?_⟩
  · rw [hE]; simp only [Emit.push, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [List.getElem?_append_right (by rw [List.length_reverse, hl]), List.length_reverse, hl]; simp
  · rw [hE]; simp [Emit.push]

theorem Sfx.of_put {E : List EInstr} {i : EInstr} {st : St} (hs : Sfx E (put i st)) :
    E[st.pc]? = some i ∧ Sfx E st := by
  have hk := keeps_eff i st
  have h' : Sfx E (Emit.push i (eff i st)) :=
    ⟨by rw [← (keeps_fileLoad i _).2, ← (keeps_fileLoad i _).1]; exact hs.1,
      by rw [← (keeps_fileLoad i _).2]; exact hs.2⟩
  obtain ⟨he, hs'⟩ := Sfx.of_push h'
  rw [hk.1] at he
  exact ⟨he, ⟨by rw [← hk.2, ← hk.1]; exact hs'.1, by rw [← hk.2]; exact hs'.2⟩⟩

/-- No instruction of `st`'s output is a failure. -/
def NoFail (st : St) : Prop := ∀ w, EInstr.fail w ∉ st.out

theorem NoFail.of_grows {st st' : St} (h : Grows st st') (hn : NoFail st') : NoFail st := by
  obtain ⟨l, hl, -⟩ := h
  intro w hw
  exact hn w (by rw [hl]; exact List.mem_append_right _ hw)

/-- A test the run passes held. -/
theorem need_true {b : Bool} {why : ℕ} {st st' : St} (h : Grows (need b why st) st') (hn : NoFail st') :
    b = true := by
  cases b
  · exact absurd (List.mem_cons_self) (hn.of_grows h why)
  · rfl

theorem need_eq {b : Bool} {why : ℕ} {st st' : St} (h : Grows (need b why st) st') (hn : NoFail st') :
    need b why st = st := by
  rw [need_true h hn]; rfl

theorem push_fail_false {w : ℕ} {st fin : St} (hg : Grows (Emit.push (.fail w) st) fin) (hn : NoFail fin) : False :=
  hn.of_grows hg w List.mem_cons_self

/-! ## Counts of a span -/

theorem outCnt_zero (l : List EInstr) (c : C6) : outCnt l 0 c = c := by cases l <;> rfl

theorem outCnt_cons (i : EInstr) (l : List EInstr) (n : ℕ) (c : C6) :
    outCnt (i :: l) (n + 1) c = outCnt l n (C6.inc i c) := rfl

theorem outCnt_f : ∀ (l : List EInstr) (n : ℕ) (c : C6) (op : Opcode),
    (outCnt l n c).f op = c.f op + (outCnt l n {}).f op
  | l, 0, c, op => by rw [outCnt_zero, outCnt_zero, C6.zero_f, Nat.add_zero]
  | [], n + 1, c, op => by
      show c.f op = c.f op + ({} : C6).f op
      rw [C6.zero_f, Nat.add_zero]
  | i :: l, n + 1, c, op => by
      rw [outCnt_cons, outCnt_cons, outCnt_f l n (C6.inc i c), outCnt_f l n (C6.inc i {}), C6.inc_f, C6.inc_f,
        C6.zero_f]
      omega

theorem outCnt_append : ∀ (l m : List EInstr) (n : ℕ) (c : C6) (op : Opcode),
    (outCnt (l ++ m) (l.length + n) c).f op = (outCnt l l.length c).f op + (outCnt m n {}).f op
  | [], m, n, c, op => by
      simp only [List.length_nil, Nat.zero_add, List.nil_append]; rw [outCnt_zero, outCnt_f]
  | i :: l, m, n, c, op => by
      rw [List.cons_append, List.length_cons, show l.length + 1 + n = (l.length + n) + 1 by omega, outCnt_cons,
        outCnt_cons]
      exact outCnt_append l m n _ op

/-- The instructions of opcode `op` emitted from `st` to `st'`. -/
def spanC (st st' : St) (op : Opcode) : ℕ := (spanAdd st st' {}).f op

theorem spanAdd_f (st st' : St) (c : C6) (op : Opcode) : (spanAdd st st' c).f op = c.f op + spanC st st' op :=
  outCnt_f _ _ _ _

theorem spanC_trans {a b c : St} (h₁ : Grows a b) (h₂ : Grows b c) (op : Opcode) :
    spanC a c op = spanC a b op + spanC b c op := by
  obtain ⟨l₁, o1, p1⟩ := h₁
  obtain ⟨l₂, o2, p2⟩ := h₂
  unfold spanC spanAdd
  simp only [Nat.sub_eq]
  rw [p2, p1, o2, o1, show a.pc + l₁.length + l₂.length - a.pc = l₂.length + l₁.length by omega,
    show a.pc + l₁.length - a.pc = l₁.length + 0 by omega,
    show a.pc + l₁.length + l₂.length - (a.pc + l₁.length) = l₂.length + 0 by omega,
    outCnt_append l₂ (l₁ ++ a.out), outCnt_append l₂, outCnt_append l₁, outCnt_zero, outCnt_zero]
  have := outCnt_append l₁ a.out 0 {} op
  rw [Nat.add_zero, outCnt_zero] at this
  rw [this, C6.zero_f]
  omega

theorem spanC_refl (st : St) (op : Opcode) : spanC st st op = 0 := by
  unfold spanC spanAdd; simp only [Nat.sub_eq]; rw [Nat.sub_self, outCnt_zero, C6.zero_f]

theorem spanC_keeps {a b : St} (h : Keeps a b) (op : Opcode) : spanC a b op = 0 := by
  unfold spanC spanAdd; simp only [Nat.sub_eq]; rw [h.1, Nat.sub_self, outCnt_zero, C6.zero_f]

theorem spanC_put (e : EInstr) (st : St) (op : Opcode) : spanC st (put e st) op = (C6.one e).f op := by
  unfold spanC spanAdd
  simp only [Nat.sub_eq]
  rw [put_pc, put_out, show st.pc + 1 - st.pc = 0 + 1 by omega, outCnt_cons, outCnt_zero, C6.inc_f, C6.zero_f,
    Nat.add_zero]

theorem spanC_push (e : EInstr) (st : St) (op : Opcode) : spanC st (Emit.push e st) op = (C6.one e).f op := by
  unfold spanC spanAdd
  simp only [Nat.sub_eq]
  rw [show (Emit.push e st).pc - st.pc = 0 + 1 by simp [Emit.push], show (Emit.push e st).out = e :: st.out from rfl,
    outCnt_cons, outCnt_zero, C6.inc_f, C6.zero_f, Nat.add_zero]

/-! ## Words of the frame -/

theorem gmul (fp o : ℕ) : addressOfIndex fp * addressOfIndex o = addressOfIndex (fp + o) := by
  simp [Common.Parameters.addressOfIndex, pow_add]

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

/-- **A segment of the run**: from `st`'s offset to `st'`'s, `st`'s scope holding, counting what
was emitted between them and `k`, `st'`'s scope holding. -/
def Seg (st st' : St) (k : Opcode → ℕ) : Prop :=
  ScOk X L fp st.sc → RunC guestProgram L (reg X fp st.pc) (reg X fp st'.pc) (fun op ↦ spanC st st' op + k op) ∧
    ScOk X L fp st'.sc

variable {X L fp}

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
    simp [immVal, Common.Parameters.addressOfIndex]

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
    simp [Common.Parameters.addressOfIndex]

/-! ## Segments -/

theorem Seg.trans {a b c : St} {k₁ k₂ : Opcode → ℕ} (g₁ : Grows a b) (g₂ : Grows b c) (h₁ : Seg X L fp a b k₁)
    (h₂ : Seg X L fp b c k₂) : Seg X L fp a c (fun op ↦ k₁ op + k₂ op) := by
  intro hs
  obtain ⟨r₁, s₁⟩ := h₁ hs
  obtain ⟨r₂, s₂⟩ := h₂ s₁
  refine ⟨?_, s₂⟩
  have := r₁.trans r₂
  convert this using 1
  funext op
  simp only [Pi.add_apply, spanC_trans g₁ g₂ op]
  omega

theorem Seg.refl (st : St) : Seg X L fp st st 0 := by
  intro hs
  refine ⟨?_, hs⟩
  convert RunC.refl (prog := guestProgram) (L := L) (reg X fp st.pc) using 1
  funext op
  simp [spanC_refl]

theorem Seg.keeps {a b : St} (h : Keeps a b) (hsc : ScOk X L fp a.sc → ScOk X L fp b.sc) : Seg X L fp a b 0 := by
  intro hs
  refine ⟨?_, hsc hs⟩
  rw [show b.pc = a.pc from h.1]
  convert RunC.refl (prog := guestProgram) (L := L) (reg X fp a.pc) using 1
  funext op
  simp [spanC_keeps h]

theorem Seg.mono {a b : St} {k k' : Opcode → ℕ} (h : Seg X L fp a b k) (hk : k = k') : Seg X L fp a b k' := hk ▸ h

theorem seg_trans0 {a b c : St} (g₁ : Grows a b) (g₂ : Grows b c) (h₁ : Seg X L fp a b 0) (h₂ : Seg X L fp b c 0) :
    Seg X L fp a c 0 :=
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
  | keccak m0 m1 m2 m3 t b8 cap out iO oO oc => exact (wDerefL_sc _ _).trans (rdL_sc _ _)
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

/-- **An emitted non-jump that holds** is a segment. -/
theorem seg_put (hc : CodeOk X E code) {e : EInstr} {st : St} (hs : Sfx E (put e st))
    (hj : ∀ a b c, e ≠ .jump a b c) (he : ScOk X L fp st.sc → EHolds X L st.pc (addressOfIndex fp) e) :
    Seg X L fp st (put e st) 0 := by
  intro hsc
  obtain ⟨hE, -⟩ := Sfx.of_put hs
  refine ⟨?_, hsc.put e⟩
  have r := runC_emitted (L := L) hc.pows hc.lock hc.fetch hE hj (he hsc)
  unfold reg
  rw [put_pc, ← Nat.add_assoc]
  convert r using 1
  funext op
  rw [spanC_put, Pi.zero_apply, Nat.add_zero]

theorem seg_push (hc : CodeOk X E code) {e : EInstr} {st : St} (hs : Sfx E (Emit.push e st))
    (hj : ∀ a b c, e ≠ .jump a b c) (he : ScOk X L fp st.sc → EHolds X L st.pc (addressOfIndex fp) e) :
    Seg X L fp st (Emit.push e st) 0 := by
  intro hsc
  obtain ⟨hE, -⟩ := Sfx.of_push hs
  refine ⟨?_, hsc⟩
  have r := runC_emitted (L := L) hc.pows hc.lock hc.fetch hE hj (he hsc)
  unfold reg
  rw [show (Emit.push e st).pc = st.pc + 1 from rfl, ← Nat.add_assoc]
  convert r using 1
  funext op
  rw [spanC_push, Pi.zero_apply, Nat.add_zero]

/-- A test passed is the empty segment. -/
theorem seg_need {b : Bool} {why : ℕ} {st fin : St} (hg : Grows (need b why st) fin) (hn : NoFail fin) :
    Seg X L fp st (need b why st) 0 := by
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

theorem seg_setAvail {a b : St} {k : Opcode → ℕ} {c : ℕ} {i : EInstr} (h : Seg X L fp a b k)
    (hi : ScOk X L fp b.sc → ∀ o k, i = .set o k → L.read (addressOfIndex (fp + o)) = some (immVal X k)) :
    Seg X L fp a (Emit.setAvail c i b) k := by
  intro hs
  obtain ⟨r, s⟩ := h hs
  exact ⟨r, s.setAvail (hi s)⟩

/-- A segment stays one when its last state files an instruction (a `SET` only if its cell holds the
value it sets), or files nothing. -/
theorem seg_fileUnless {a b : St} {k : Opcode → ℕ} (u : Bool) {c : ℕ} {i : EInstr} (h : Seg X L fp a b k)
    (hi : ScOk X L fp b.sc → ∀ o k, i = .set o k → L.read (addressOfIndex (fp + o)) = some (immVal X k)) :
    Seg X L fp a (Emit.fileUnless u c i b) k := by
  cases u
  · exact seg_setAvail h hi
  · exact h

/-- Filing a bound: the run and the scope's `SET`s and addresses unchanged. -/
theorem seg_fileBnd {a b : St} {k : Opcode → ℕ} {c n : ℕ} (h : Seg X L fp a b k) : Seg X L fp a (fileBnd c n b) k := by
  intro hs
  obtain ⟨r, s⟩ := h hs
  exact ⟨r, ⟨s.self, s.av, s.addr⟩⟩

theorem seg_fileRange {a b : St} {k : Opcode → ℕ} {x c : ℕ} (h : Seg X L fp a b k) :
    Seg X L fp a (fileRange X x c b) k := by
  unfold fileRange
  split
  · cases Nat.blt _ (2 ^ 32)
    · exact h
    · exact seg_fileBnd h
  · exact h

theorem seg_filePost {a : St} {k : Opcode → ℕ} (r : ℕ) (cs : List ℕ) :
    ∀ (ps : List (ℕ × ℕ)) {b : St}, Seg X L fp a b k → Seg X L fp a (filePost r cs ps b) k
  | [], _, h => h
  | p :: ps, b, h => by
    rw [filePost_cons]
    refine seg_filePost r cs ps ?_
    cases Nat.ble r p.1 && Nat.blt (p.1 - r) cs.length
    · exact h
    · exact seg_fileBnd h

theorem seg_copyBnd {a b : St} {k : Opcode → ℕ} {d s : ℕ} (h : Seg X L fp a b k) : Seg X L fp a (copyBnd d s b) k := by
  unfold copyBnd
  split
  · exact seg_fileBnd h
  · exact h

end

end
end LeanVM.Guest.Emit

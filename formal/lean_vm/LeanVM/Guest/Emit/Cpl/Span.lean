/-
  LeanVM.Guest.Emit.Cpl.Span

  The emitted instructions' counts by opcode, and the emitter's output along its steps: the
  offsets it keeps or grows, the code it reads off its output, the counts of a span.
-/

module

public import LeanVM.Guest.Emit.CplK
public import LeanVM.Guest.Emit.Cpl.Out

/-!
# Spans of the output

`OpCounts.one` counts an emitted instruction, `OpCounts.f` reads counts by opcode. Along a run `fin` whose
output has no failure (`NoFail`), every state `st` that grows to `fin` passed its tests
(`need_true`) and reads the emitted code `E` off its output (`Sfx`). `spanC st st'` counts the
instructions emitted between two states, additive along growing states (`spanC_trans`).
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.B2C LeanVM.Guest.Emit.CplK

@[expose] public section

namespace CplK

/-! ## Counts by opcode -/

/-- One instruction's count. -/
def OpCounts.one : EInstr → OpCounts
  | .xor .. => { xor := 1 }
  | .mul .. => { mul := 1 }
  | .set .. => { set := 1 }
  | .deref .. => { deref := 1 }
  | .slot .. => { deref := 1 }
  | .jump .. => { jump := 1 }
  | .keccak .. => { keccak := 1 }
  | .fail _ => {}

/-- Counts by opcode. -/
def OpCounts.f (c : OpCounts) : Opcode → ℕ
  | .xor => c.xor
  | .mulNative => c.mul
  | .setConstant => c.set
  | .deref => c.deref
  | .jump => c.jump
  | .keccak => c.keccak

theorem OpCounts.zero_f (op : Opcode) : ({} : OpCounts).f op = 0 := by
  cases op <;> rfl

theorem OpCounts.inc_f (i : EInstr) (c : OpCounts) (op : Opcode) :
    (OpCounts.inc i c).f op = (OpCounts.one i).f op + c.f op := by
  obtain ⟨a, b, d, e, f, g⟩ := c
  cases i <;> cases op <;> simp [OpCounts.inc, OpCounts.one, OpCounts.f] <;> omega

theorem OpCounts.le_max_left (a b : OpCounts) (op : Opcode) : a.f op ≤ (OpCounts.max a b).f op := by
  cases op <;> exact Nat.le_max_left _ _

theorem OpCounts.le_max_right (a b : OpCounts) (op : Opcode) : b.f op ≤ (OpCounts.max a b).f op := by
  cases op <;> exact Nat.le_max_right _ _

theorem OpCounts.le_sound {a : OpCounts} {l : List ℕ} (h : OpCounts.le a l = true) (op : Opcode) :
    a.f op ≤ l.getD (opIdx op) 0 := by
  simp only [OpCounts.le, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  cases op
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

end CplK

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

theorem keeps_kTok (f : LeanVM.Semantics.KeccakFlags) (t : ℕ) (st : St) : Keeps st (kTok f t st) := by
  unfold kTok
  cases f.linked
  · exact Keeps.refl _
  · exact keeps_rdC _ _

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
  | keccak m0 m1 m2 m3 m4 m5 r b8 t out imm f =>
      exact ((keeps_rdL _ _).trans (keeps_kTok _ _ _)).trans (keeps_wDerefL _ _)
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

theorem Sfx.of_grows {E : List EInstr} {st st' : St} (h : Grows st st') (hs : Sfx E st') :
    Sfx E st := by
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
theorem need_true {b : Bool} {why : ℕ} {st st' : St} (h : Grows (need b why st) st')
    (hn : NoFail st') : b = true := by
  cases b
  · exact absurd (List.mem_cons_self) (hn.of_grows h why)
  · rfl

theorem need_eq {b : Bool} {why : ℕ} {st st' : St} (h : Grows (need b why st) st')
    (hn : NoFail st') : need b why st = st := by
  rw [need_true h hn]; rfl

theorem push_fail_false {w : ℕ} {st fin : St} (hg : Grows (Emit.push (.fail w) st) fin)
    (hn : NoFail fin) : False :=
  hn.of_grows hg w List.mem_cons_self

/-! ## Counts of a span -/

theorem outCnt_zero (l : List EInstr) (c : OpCounts) : outCnt l 0 c = c := by cases l <;> rfl

theorem outCnt_cons (i : EInstr) (l : List EInstr) (n : ℕ) (c : OpCounts) :
    outCnt (i :: l) (n + 1) c = outCnt l n (OpCounts.inc i c) := rfl

theorem outCnt_f : ∀ (l : List EInstr) (n : ℕ) (c : OpCounts) (op : Opcode),
    (outCnt l n c).f op = c.f op + (outCnt l n {}).f op
  | l, 0, c, op => by rw [outCnt_zero, outCnt_zero, OpCounts.zero_f, Nat.add_zero]
  | [], n + 1, c, op => by
      show c.f op = c.f op + ({} : OpCounts).f op
      rw [OpCounts.zero_f, Nat.add_zero]
  | i :: l, n + 1, c, op => by
      rw [outCnt_cons, outCnt_cons, outCnt_f l n (OpCounts.inc i c), outCnt_f l n (OpCounts.inc i {}), OpCounts.inc_f,
        OpCounts.inc_f, OpCounts.zero_f]
      omega

theorem outCnt_append : ∀ (l m : List EInstr) (n : ℕ) (c : OpCounts) (op : Opcode),
    (outCnt (l ++ m) (l.length + n) c).f op = (outCnt l l.length c).f op + (outCnt m n {}).f op
  | [], m, n, c, op => by
      simp only [List.length_nil, Nat.zero_add, List.nil_append]; rw [outCnt_zero, outCnt_f]
  | i :: l, m, n, c, op => by
      rw [List.cons_append, List.length_cons, show l.length + 1 + n = (l.length + n) + 1 by omega,
        outCnt_cons, outCnt_cons]
      exact outCnt_append l m n _ op

/-- The instructions of opcode `op` emitted from `st` to `st'`. -/
def spanC (st st' : St) (op : Opcode) : ℕ := (spanAdd st st' {}).f op

theorem spanAdd_f (st st' : St) (c : OpCounts) (op : Opcode) :
    (spanAdd st st' c).f op = c.f op + spanC st st' op :=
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
  rw [this, OpCounts.zero_f]
  omega

theorem spanC_refl (st : St) (op : Opcode) : spanC st st op = 0 := by
  unfold spanC spanAdd; simp only [Nat.sub_eq]; rw [Nat.sub_self, outCnt_zero, OpCounts.zero_f]

theorem spanC_keeps {a b : St} (h : Keeps a b) (op : Opcode) : spanC a b op = 0 := by
  unfold spanC spanAdd; simp only [Nat.sub_eq]; rw [h.1, Nat.sub_self, outCnt_zero, OpCounts.zero_f]

theorem spanC_put (e : EInstr) (st : St) (op : Opcode) :
    spanC st (put e st) op = (OpCounts.one e).f op := by
  unfold spanC spanAdd
  simp only [Nat.sub_eq]
  rw [put_pc, put_out, show st.pc + 1 - st.pc = 0 + 1 by omega, outCnt_cons, outCnt_zero, OpCounts.inc_f,
    OpCounts.zero_f, Nat.add_zero]

theorem spanC_push (e : EInstr) (st : St) (op : Opcode) :
    spanC st (Emit.push e st) op = (OpCounts.one e).f op := by
  unfold spanC spanAdd
  simp only [Nat.sub_eq]
  rw [show (Emit.push e st).pc - st.pc = 0 + 1 by simp [Emit.push],
    show (Emit.push e st).out = e :: st.out from rfl, outCnt_cons, outCnt_zero, OpCounts.inc_f, OpCounts.zero_f,
    Nat.add_zero]

end
end LeanVM.Guest.Emit

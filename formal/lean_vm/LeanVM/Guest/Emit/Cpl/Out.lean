/-
  LeanVM.Guest.Emit.Cpl.Out

  The emitter's output along the kernel's walk: each step appends to it, its offset counts it,
  the freshness bookkeeping's violations and written cells only grow on a path.
-/

module

public import LeanVM.Guest.Emit.EmitK
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Basic

/-!
# The emitter's output

Every step of the emitter appends to its output (`Grows`): the offset `pc` grows by what it
appends. On one path it also meets at least the violations it met and writes at least the cells
it wrote (`Adv`); a branch restarts from its branch point's cells (`fork`, `Weak`), a join takes
the union. `adv_walkL`: a block's walk (`EmitK.lean`) advances its state.
-/

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Exec LeanVM.Guest.Check

@[expose] public section

/-! ## Bits -/

theorem bit_eq (w c : ℕ) : bit w c = w.testBit c := by
  unfold bit
  rw [Nat.testBit, show Nat.land (Nat.shiftRight w c) 1 = (w >>> c) &&& 1 from rfl, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (w >>> c) with h | h
  · simp [h]; rfl
  · simp [h]

theorem bit_lor (a b c : ℕ) : bit (Nat.lor a b) c = (bit a c || bit b c) := by
  simp only [bit_eq]; exact Nat.testBit_lor a b c

theorem bit_setb_self (w c : ℕ) : bit (setb w c) c = true := by
  unfold setb; rw [bit_lor]; simp [bit_eq, Nat.testBit_shiftLeft]

theorem bit_setb (w c d : ℕ) (h : bit w d = true) : bit (setb w c) d = true := by
  unfold setb; rw [bit_lor, h]; rfl

theorem bit_setb_or (w c d : ℕ) (h : bit (setb w c) d = true) : d = c ∨ bit w d = true := by
  unfold setb at h
  rw [bit_lor, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inr h
  · left
    rw [bit_eq, show Nat.shiftLeft 1 c = 2 ^ c from (Nat.shiftLeft_eq 1 c).trans (Nat.one_mul _), Nat.testBit_two_pow] at h
    exact (of_decide_eq_true h).symm

/-! ## Growth -/

/-- `st'` appends to `st`'s output, its offset counting what it appends. -/
def Grows (st st' : St) : Prop := ∃ l : List EInstr, st'.out = l ++ st.out ∧ st'.pc = st.pc + l.length

/-- `st'` has `st`'s output and offset. -/
def Keeps (st st' : St) : Prop := st'.pc = st.pc ∧ st'.out = st.out

theorem Grows.refl (st : St) : Grows st st := ⟨[], rfl, rfl⟩

theorem Grows.trans {a b c : St} (h₁ : Grows a b) (h₂ : Grows b c) : Grows a c := by
  obtain ⟨l₁, h1, p1⟩ := h₁
  obtain ⟨l₂, h2, p2⟩ := h₂
  exact ⟨l₂ ++ l₁, by rw [h2, h1, List.append_assoc], by rw [p2, p1, List.length_append]; omega⟩

theorem Keeps.grows {a b : St} (h : Keeps a b) : Grows a b := ⟨[], by rw [h.2]; rfl, by rw [h.1]; rfl⟩

theorem Keeps.refl (st : St) : Keeps st st := ⟨rfl, rfl⟩

theorem Keeps.trans {a b c : St} (h₁ : Keeps a b) (h₂ : Keeps b c) : Keeps a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem Grows.congr {a b c : St} (h : Grows a b) (hp : c.pc = b.pc) (ho : c.out = b.out) : Grows a c := by
  obtain ⟨l, h1, h2⟩ := h
  exact ⟨l, ho.trans h1, hp.trans h2⟩

theorem Grows.pc_le {a b : St} (h : Grows a b) : a.pc ≤ b.pc := by
  obtain ⟨l, -, h⟩ := h; omega

/-! ## Advance -/

/-- `st'`'s table obligations extend `st`'s. -/
def TblLe (st st' : St) : Prop := ∃ l, st'.tbl = l ++ st.tbl

/-- `st'` is past `st` on one path: it grows `st`'s output, met at least its violations, and wrote
at least its cells. -/
structure Adv (st st' : St) : Prop where
  gr : Grows st st'
  bad : st.bad ≤ st'.bad
  may : ∀ c, bit st.may c = true → bit st'.may c = true
  tbl : TblLe st st'

theorem TblLe.refl (st : St) : TblLe st st := ⟨[], rfl⟩

theorem TblLe.trans {a b c : St} (h₁ : TblLe a b) (h₂ : TblLe b c) : TblLe a c := by
  obtain ⟨l₁, h1⟩ := h₁
  obtain ⟨l₂, h2⟩ := h₂
  exact ⟨l₂ ++ l₁, by rw [h2, h1, List.append_assoc]⟩

theorem TblLe.mem {a b : St} (h : TblLe a b) {x : ℕ × Imm} (hx : x ∈ a.tbl) : x ∈ b.tbl := by
  obtain ⟨l, h⟩ := h; rw [h]; exact List.mem_append_right _ hx

theorem Adv.refl (st : St) : Adv st st := ⟨Grows.refl st, le_refl _, fun _ h ↦ h, TblLe.refl st⟩

theorem Adv.trans {a b c : St} (h₁ : Adv a b) (h₂ : Adv b c) : Adv a c :=
  ⟨h₁.gr.trans h₂.gr, h₁.bad.trans h₂.bad, fun x h ↦ h₂.may x (h₁.may x h), h₁.tbl.trans h₂.tbl⟩

theorem Adv.congr {a b c : St} (h : Adv a b) (hp : c.pc = b.pc) (ho : c.out = b.out) (hb : c.bad = b.bad)
    (hm : c.may = b.may) (ht : c.tbl = b.tbl) : Adv a c :=
  ⟨Grows.congr h.gr hp ho, hb ▸ h.bad, fun x hx ↦ hm ▸ h.may x hx, by rw [TblLe, ht]; exact h.tbl⟩

/-- Same output, violations, cells and table obligations. -/
theorem adv_same {a b : St} (hp : b.pc = a.pc) (ho : b.out = a.out) (hb : b.bad = a.bad) (hm : b.may = a.may)
    (ht : b.tbl = a.tbl) : Adv a b := (Adv.refl a).congr hp ho hb hm ht

theorem adv_push (i : EInstr) (st : St) : Adv st (push i st) := ⟨⟨[i], rfl, rfl⟩, le_refl _, fun _ h ↦ h, TblLe.refl _⟩

theorem adv_need (b : Bool) (why : ℕ) (st : St) : Adv st (need b why st) := by
  cases b
  · exact adv_push _ _
  · exact Adv.refl _

theorem adv_bad1 (st : St) : Adv st (bad1 st) := ⟨Keeps.grows ⟨rfl, rfl⟩, Nat.le_succ _, fun _ h ↦ h, TblLe.refl _⟩

theorem adv_wrt (c : ℕ) (st : St) : Adv st (wrt c st) :=
  ⟨Keeps.grows ⟨rfl, rfl⟩, le_refl _, fun _ h ↦ bit_setb _ _ _ h, TblLe.refl _⟩

theorem adv_freshW (c : ℕ) (st : St) : Adv st (freshW c st) := by
  unfold freshW
  cases has c <;> cases bit st.may c
  all_goals first | exact Adv.refl _ | exact adv_bad1 _ | exact adv_wrt _ _

theorem adv_freshL : ∀ (cs : List ℕ) (st : St), Adv st (freshL cs st)
  | [], _ => Adv.refl _
  | c :: cs, st => (adv_freshW c st).trans (adv_freshL cs _)

theorem adv_rdC (c : ℕ) (st : St) : Adv st (rdC c st) := by
  unfold rdC; cases bit st.must c
  · exact adv_bad1 _
  · exact Adv.refl _

theorem adv_rdL : ∀ (cs : List ℕ) (st : St), Adv st (rdL cs st)
  | [], _ => Adv.refl _
  | c :: cs, st => (adv_rdC c st).trans (adv_rdL cs _)

theorem adv_wArith (a b c : ℕ) (st : St) : Adv st (wArith a b c st) := by
  unfold wArith
  split <;> first | exact Adv.refl _ | exact adv_freshW _ _ | exact adv_bad1 _

theorem adv_wSet (o : ℕ) (k : Imm) (st : St) : Adv st (wSet o k st) := by
  unfold wSet
  cases bit st.must o <;> cases bit st.may o <;> cases availSet st.sc o k
  all_goals first | exact Adv.refl _ | exact adv_bad1 _ | exact adv_wrt _ _

theorem adv_wDeref (o : ℕ) (st : St) : Adv st (wDeref o st) := by
  unfold wDeref
  cases bit st.must o <;> cases bit st.may o
  all_goals first | exact Adv.refl _ | exact adv_bad1 _ | exact adv_wrt _ _

theorem adv_wDerefL : ∀ (cs : List ℕ) (st : St), Adv st (wDerefL cs st)
  | [], _ => Adv.refl _
  | c :: cs, st => (adv_wDeref c st).trans (adv_wDerefL cs _)

theorem adv_kTok (f : LeanVM.Semantics.KeccakFlags) (t : ℕ) (st : St) : Adv st (kTok f t st) := by
  unfold kTok
  cases f.linked
  · exact Adv.refl _
  · exact adv_rdC _ _

theorem adv_eff (i : EInstr) (st : St) : Adv st (eff i st) := by
  cases i with
  | xor a b c => exact adv_wArith a b c st
  | mul a b c => exact adv_wArith a b c st
  | set o k => exact adv_wSet o k st
  | deref o1 o2 o3 m =>
      cases m
      · exact (adv_rdC _ _).trans (adv_wDeref _ _)
      · exact adv_rdC _ _
      · exact adv_rdC _ _
  | slot x f d => exact (adv_rdC _ _).trans (adv_freshW _ _)
  | jump oc od of => exact ((adv_rdC _ _).trans (adv_rdC _ _)).trans (adv_rdC _ _)
  | keccak m0 m1 m2 m3 m4 m5 r b8 t out imm f => exact ((adv_rdL _ _).trans (adv_kTok _ _ _)).trans (adv_wDerefL _ _)
  | fail _ => exact Adv.refl _

theorem adv_fileLoad (i : EInstr) (st : St) : Adv st (fileLoad i st) := by
  unfold fileLoad; split
  · exact adv_same rfl rfl rfl rfl rfl
  · exact Adv.refl _

theorem adv_put (i : EInstr) (st : St) : Adv st (put i st) :=
  ((adv_eff i st).trans (adv_push i _)).trans (adv_fileLoad i _)

theorem adv_setAvail (c : ℕ) (i : EInstr) (st : St) : Adv st (setAvail c i st) := adv_same rfl rfl rfl rfl rfl

theorem adv_fileUnless (u : Bool) (c : ℕ) (i : EInstr) (st : St) : Adv st (fileUnless u c i st) := by
  cases u
  · exact adv_setAvail c i st
  · exact Adv.refl st

theorem adv_fileBnd (c n : ℕ) (st : St) : Adv st (fileBnd c n st) := adv_same rfl rfl rfl rfl rfl

theorem adv_fileRange (X : Ctx) (x k : ℕ) (st : St) : Adv st (fileRange X x k st) := by
  unfold fileRange
  split
  · cases Nat.blt _ (2 ^ 32)
    · exact Adv.refl _
    · exact adv_fileBnd _ _ _
  · exact Adv.refl _

theorem adv_copyBnd (d s : ℕ) (st : St) : Adv st (copyBnd d s st) := by
  unfold copyBnd
  split
  · exact adv_fileBnd _ _ _
  · exact Adv.refl _

theorem adv_filePost (r : ℕ) (cs : List ℕ) : ∀ (ps : List (ℕ × ℕ)) (st : St), Adv st (filePost r cs ps st)
  | [], st => Adv.refl st
  | p :: ps, st => by
    rw [filePost_cons]
    refine Adv.trans ?_ (adv_filePost r cs ps _)
    cases Nat.ble r p.1 && Nat.blt (p.1 - r) cs.length
    · exact Adv.refl _
    · exact adv_fileBnd _ _ _

theorem grows_put (i : EInstr) (st : St) : Grows st (put i st) := (adv_put i st).gr
theorem grows_push (i : EInstr) (st : St) : Grows st (push i st) := (adv_push i st).gr
theorem grows_need (b : Bool) (why : ℕ) (st : St) : Grows st (need b why st) := (adv_need b why st).gr
theorem keeps_setAvail (c : ℕ) (i : EInstr) (st : St) : Keeps st (setAvail c i st) := ⟨rfl, rfl⟩
/-- Filing an instruction, or not, keeps the output and the offset. -/
theorem keeps_fileUnless (u : Bool) (c : ℕ) (i : EInstr) (st : St) : Keeps st (fileUnless u c i st) := by
  cases u <;> exact ⟨rfl, rfl⟩
theorem keeps_fileRange (X : Ctx) (x k : ℕ) (st : St) : Keeps st (fileRange X x k st) := by
  unfold fileRange
  split
  · cases Nat.blt _ (2 ^ 32) <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem keeps_copyBnd (d s : ℕ) (st : St) : Keeps st (copyBnd d s st) := by
  unfold copyBnd
  split <;> exact ⟨rfl, rfl⟩

theorem adv_withSc {a b : St} (sc : Scope) (h : Adv a b) : Adv a { b with sc := sc } := h.congr rfl rfl rfl rfl rfl

theorem adv_setConst (u : Bool) (c k0 k1 : ℕ) (st : St) : Adv st (setConst u c k0 k1 st) :=
  (adv_put _ _).trans (adv_fileUnless _ _ _ _)

theorem adv_emitFa (X : Ctx) (src k p : ℕ) (st : St) : Adv st (emitFa X src k p st) := by
  unfold emitFa
  split
  · exact adv_withSc _ (((adv_need _ _ _).trans (adv_put _ _)).trans (adv_setAvail _ _ _))
  · exact adv_push _ _

theorem adv_plumb1 (X : Ctx) (p : Plumb) (st : St) : Adv st (plumb1 X p st) := by
  cases p with
  | const c k0 k1 => exact adv_setConst false c k0 k1 st
  | gp c e => exact (adv_put _ _).trans (adv_setAvail _ _ _)
  | selfFp q o =>
      exact adv_withSc _ (((adv_freshW q st).trans (adv_put (.deref q 0 0 .fp) _)).trans
        (adv_put (.deref q 0 o .cell) _))
  | fa src k p => exact adv_emitFa X src k p st

theorem adv_plumbs (X : Ctx) : ∀ (ps : List Plumb) (st : St), Adv st (plumbs X ps st)
  | [], _ => Adv.refl _
  | p :: ps, st => (adv_plumb1 X p st).trans (adv_plumbs X ps _)

theorem adv_plumbsS (X : Ctx) (ps : List Plumb) (st : St) : Adv st (plumbsS X ps st) :=
  (adv_plumbs X ps st).trans (adv_need _ _ _)

theorem adv_pop (st : St) : Adv st (pop st).2 := by
  unfold pop; split
  · exact Adv.refl _
  · exact adv_same rfl rfl rfl rfl rfl

theorem pop_snd {st st0 : St} {s : Site} (h : pop st = (s, st0)) :
    st0.pc = st.pc ∧ st0.out = st.out ∧ st0.sc = st.sc ∧ st0.may = st.may ∧ st0.tbl = st.tbl := by
  unfold pop at h; split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem adv_pop' {st st0 : St} {s : Site} (h : pop st = (s, st0)) : Adv st st0 := by
  have := adv_pop st; rw [h] at this; exact this

theorem adv_emitKeccak (msgs : List ℕ) (tok : ℕ) (outs : List ℕ) (imm : ℕ) (f : LeanVM.Semantics.KeccakFlags)
    (st : St) : Adv st (emitKeccak msgs tok outs imm f st) := by
  unfold emitKeccak
  split
  · simp only [Bool.cond_eq_ite]
    split
    · exact adv_put _ _
    · exact adv_push _ _
  · exact adv_push _ _

theorem adv_fileFa (p fpc r0 : ℕ) (st : St) : Adv st (fileFa p fpc r0 st) := by
  unfold fileFa; split
  · exact adv_need _ _ _
  · exact adv_same rfl rfl rfl rfl rfl

theorem adv_putArith (u : Bool) (d : ℕ) (i : EInstr) (st : St) : Adv st (putArith u d i st) := by
  unfold putArith; simp only [Bool.cond_eq_ite]; split
  · exact adv_put _ _
  · exact (adv_put _ _).trans (adv_fileUnless _ _ _ _)

theorem adv_open1 (st : St) : Adv st (open1 st) := adv_same rfl rfl rfl rfl rfl
theorem adv_nest (o st : St) : Adv st (nest o st) := adv_same rfl rfl rfl rfl rfl

theorem entriesObl_eq (first : ℕ) : ∀ (fs : List FnId) (t : List (ℕ × Imm)), ∃ l, entriesObl first fs t = l ++ t
  | [], t => ⟨[], rfl⟩
  | f :: fs, t => by
      obtain ⟨l, h⟩ := entriesObl_eq (Nat.succ first) fs ((first, .entry f) :: t)
      exact ⟨l ++ [(first, .entry f)], by rw [show entriesObl first (f :: fs) t = entriesObl (Nat.succ first) fs
        ((first, .entry f) :: t) from rfl, h]; simp⟩

/-- Close an `Adv` goal along the emitter's steps, from the last. -/
macro "adv" : tactic => `(tactic| repeat' first
  | exact Adv.refl _
  | refine Adv.trans ?_ (adv_put _ _)
  | refine Adv.trans ?_ (adv_push _ _)
  | refine Adv.trans ?_ (adv_need _ _ _)
  | refine Adv.trans ?_ (adv_setAvail _ _ _)
  | refine Adv.trans ?_ (adv_fileRange _ _ _ _)
  | refine Adv.trans ?_ (adv_copyBnd _ _ _)
  | refine Adv.trans ?_ (adv_freshW _ _)
  | refine Adv.trans ?_ (adv_freshL _ _)
  | refine Adv.trans ?_ (adv_setConst _ _ _ _ _)
  | refine Adv.trans ?_ (adv_plumbs _ _ _)
  | refine Adv.trans ?_ (adv_fileFa _ _ _ _)
  | refine Adv.trans ?_ (adv_putArith _ _ _ _)
  | refine Adv.trans ?_ (adv_emitKeccak _ _ _ _ _ _)
  | exact adv_same rfl rfl rfl rfl rfl)

theorem adv_destWK (cl : Core.V → ℕ) (d : Core.Dest) (st : St) : Adv st (destWK cl d st) := by
  cases d <;> simp only [destWK] <;> adv

theorem adv_hintWK (cl : Core.V → ℕ) (h : Core.Hint) (st : St) : Adv st (hintWK cl h st) := by
  cases h <;> simp only [hintWK] <;> first | exact adv_destWK _ _ _ | adv

theorem adv_emitAtomK (X : Ctx) (cl : Core.V → ℕ) (s : Site) (a : Core.Atom) (st : St) :
    Adv st (emitAtomK X cl s a st) := by
  cases a <;> simp only [emitAtomK, atConst, atAdd, atMul, atCopy, atLoad, atAssertEq, atAssertNe, atRangeCheck,
    atAssertInK, atKeccak, atFrameAddr, atHint, atTouch, Bool.cond_eq_ite]
  all_goals first
    | exact adv_hintWK _ _ _
    | (split <;> adv)
    | adv
  all_goals (repeat' split)
  all_goals first
    | exact adv_fileFa _ _ _ _
    | adv

theorem adv_derefsFrom (nfp : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : St), Adv st (derefsFrom nfp o cs st)
  | _, [], _ => Adv.refl _
  | o, _ :: cs, _ => (adv_put _ _).trans (adv_derefsFrom nfp (o + 1) cs _)

theorem adv_storesNext (nfp fs : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : St), Adv st (storesNext nfp fs o cs st)
  | _, [], _ => Adv.refl _
  | o, c :: cs, st => by
    simp only [storesNext, Bool.cond_eq_ite]
    split
    · exact adv_storesNext nfp fs (o + 1) cs _
    · exact (adv_put _ _).trans (adv_storesNext nfp fs (o + 1) cs _)

theorem adv_retCopies (one : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : St), Adv st (retCopies one o cs st)
  | _, [], _ => Adv.refl _
  | o, c :: cs, st => by
    simp only [retCopies, Bool.cond_eq_ite]
    split
    · exact adv_retCopies one (o + 1) cs _
    · exact ((adv_need _ _ _).trans (adv_put _ _)).trans (adv_retCopies one (o + 1) cs _)

/-- A call's steps around its callee frame pointer's fresh write. -/
theorem emitCall_fresh (form : ℕ) (f : FnId) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) :
    ∃ Y, Adv st Y ∧ Adv (freshW nfp Y) (emitCall form f nfp en oc args rets st) := by
  refine ⟨put (.set en (.entry f)) (need (has oc) 51 st), (adv_need _ _ _).trans (adv_put _ _), ?_⟩
  simp only [emitCall, Bool.cond_eq_ite]
  refine Adv.trans ?_ (adv_derefsFrom _ _ _ _)
  refine Adv.trans ?_ (adv_put _ _)
  split
  · refine Adv.trans ?_ (adv_put _ _)
    refine Adv.trans ?_ (adv_put _ _)
    split
    · exact (adv_derefsFrom _ _ _ _).trans (adv_put _ _)
    · exact adv_derefsFrom _ _ _ _
  · refine Adv.trans ?_ (adv_put _ _)
    refine Adv.trans ?_ (adv_put _ _)
    split
    · exact (adv_derefsFrom _ _ _ _).trans (adv_put _ _)
    · exact adv_derefsFrom _ _ _ _

theorem adv_emitCall (form : ℕ) (f : FnId) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) :
    Adv st (emitCall form f nfp en oc args rets st) := by
  obtain ⟨Y, h1, h2⟩ := emitCall_fresh form f nfp en oc args rets st
  exact (h1.trans (adv_freshW _ _)).trans h2

theorem adv_emitTail (X : Ctx) (fs : ℕ) (f : FnId) (mid : List Plumb) (scale nfp en fpc oc : ℕ) (args : List ℕ)
    (st : St) : Adv st (emitTail X fs f mid scale nfp en fpc oc args st) := by
  simp only [emitTail, Bool.cond_eq_ite]
  refine Adv.trans ?_ (adv_put _ _)
  refine Adv.trans ?_ (adv_put _ _)
  refine Adv.trans ?_ (adv_put _ _)
  split
  · refine Adv.trans ?_ (adv_storesNext _ _ _ _ _)
    adv
  · refine Adv.trans ?_ (adv_put _ _)
    refine Adv.trans ?_ (adv_storesNext _ _ _ _ _)
    adv

theorem adv_withTblE {a b : St} (first : ℕ) (fs : List FnId) (h : Adv a b) :
    Adv a { b with tbl := entriesObl first fs b.tbl } := by
  obtain ⟨l, hl⟩ := entriesObl_eq first fs b.tbl
  exact ⟨h.gr, h.bad, h.may, h.tbl.trans ⟨l, hl⟩⟩

/-- A dispatch's steps around its callee frame pointer's and target cell's fresh writes. -/
theorem emitDispatch_fresh (xc : ℕ) (fs : List FnId) (first nfp jn en one tJ : ℕ) (args rets : List ℕ) (st : St) :
    ∃ Y Z, Adv st Y ∧ Adv (freshW nfp Y) Z ∧
      Adv (freshW en Z) (emitDispatch xc fs first nfp jn en one tJ args rets st) := by
  refine ⟨need (holds st.sc one 1) 70 st,
    rdC xc (put (.deref nfp 0 jn .cell) (put (.set jn (.pc tJ)) (put (.deref nfp 1 0 .fp)
      (derefsFrom nfp 2 args (freshW nfp (need (holds st.sc one 1) 70 st)))))), adv_need _ _ _, ?_, ?_⟩
  · refine Adv.trans ?_ (adv_rdC _ _)
    refine Adv.trans ?_ (adv_put _ _)
    refine Adv.trans ?_ (adv_put _ _)
    refine Adv.trans ?_ (adv_put _ _)
    exact adv_derefsFrom _ _ _ _
  · simp only [emitDispatch]
    refine Adv.trans ?_ (adv_derefsFrom _ _ _ _)
    apply adv_withTblE
    refine Adv.trans ?_ (adv_need _ _ _)
    refine Adv.trans ?_ (adv_put _ _)
    exact (adv_push _ _).trans (adv_fileLoad _ _)

theorem adv_emitDispatch (xc : ℕ) (fs : List FnId) (first nfp jn en one tJ : ℕ) (args rets : List ℕ) (st : St) :
    Adv st (emitDispatch xc fs first nfp jn en one tJ args rets st) := by
  obtain ⟨Y, Z, h1, h2, h3⟩ := emitDispatch_fresh xc fs first nfp jn en one tJ args rets st
  exact (((h1.trans (adv_freshW _ _)).trans h2).trans (adv_freshW _ _)).trans h3

/-! ## Branches -/

/-- `st'` grows `st`'s output and met at least its violations (across a fork). -/
structure Weak (st st' : St) : Prop where
  gr : Grows st st'
  bad : st.bad ≤ st'.bad
  tbl : TblLe st st'

theorem Adv.weak {a b : St} (h : Adv a b) : Weak a b := ⟨h.gr, h.bad, h.tbl⟩

theorem Weak.trans {a b c : St} (h₁ : Weak a b) (h₂ : Weak b c) : Weak a c :=
  ⟨h₁.gr.trans h₂.gr, h₁.bad.trans h₂.bad, h₁.tbl.trans h₂.tbl⟩

theorem weak_fork (sc0 : Scope) (ent st : St) : Weak st (fork sc0 ent st) := ⟨Keeps.grows ⟨rfl, rfl⟩, le_refl _, TblLe.refl _⟩

/-- The cells written on `ent`'s path are written at `st`. -/
def MayLe (ent st : St) : Prop := ∀ c, bit ent.may c = true → bit st.may c = true

theorem MayLe.refl (st : St) : MayLe st st := fun _ h ↦ h

theorem MayLe.trans {a b c : St} (h₁ : MayLe a b) (h₂ : MayLe b c) : MayLe a c := fun x h ↦ h₂ x (h₁ x h)

/-- A join after a path `a` past `st`, the code going on from `b` past `a`. -/
theorem adv_join2 {st a b : St} (sc0 : Scope) (hA : Adv st a) (hw : Weak a b) : Adv st (join2 sc0 a b) :=
  ⟨(hA.gr.trans hw.gr).trans (Keeps.grows ⟨rfl, rfl⟩), hA.bad.trans hw.bad,
    fun c h ↦ by simp only [join2, bit_lor, hA.may c h, Bool.true_or], hA.tbl.trans hw.tbl⟩

theorem mayLe_join2_left (sc0 : Scope) (a b : St) : MayLe a (join2 sc0 a b) :=
  fun c h ↦ by simp only [join2, bit_lor, h, Bool.true_or]

theorem mayLe_join2_right (sc0 : Scope) (a b : St) : MayLe b (join2 sc0 a b) :=
  fun c h ↦ by simp only [join2, bit_lor, h, Bool.or_true]

theorem adv_chainOk (s : Core.Stmt) (st : St) : Adv st (chainOk s st) := by
  unfold chainOk; split
  · exact adv_need _ _ _
  · exact Adv.trans (b := { st with tail := false }) (adv_same rfl rfl rfl rfl rfl) (adv_need _ _ _)
  · exact adv_need _ _ _

theorem adv_lNil (st : St) : Adv st (lNil st) := (adv_need _ _ _).trans (adv_need _ _ _)

/-! ## The walk -/

section Walk

variable (X : Ctx) (cl : Core.V → ℕ) (fs np : ℕ)

theorem adv_sAtom (a : Core.Atom) (st : St) : Adv st (sAtom X cl fs np a st) :=
  (adv_pop st).trans ((adv_plumbs _ _ _).trans (adv_emitAtomK _ _ _ _ _))

theorem adv_sCall (f : FnId) (args rets : List Core.V) (st : St) : Adv st (sCall X cl fs np f args rets st) := by
  unfold sCall
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  split
  · exact h1.trans (((adv_need _ _ _).trans (adv_emitCall _ _ _ _ _ _ _ _)).trans (adv_filePost _ _ _ _))
  · exact h1.trans (adv_push _ _)

theorem adv_sCallIf (c : Core.V) (f : FnId) (args : List Core.V) (st : St) :
    Adv st (sCallIf X cl fs np c f args st) := by
  unfold sCallIf
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  split
  · simp only [Bool.cond_eq_ite]
    split
    · exact (h1.trans ((adv_need _ _ _).trans (adv_emitCall _ _ _ _ _ _ _ _))).congr rfl rfl rfl rfl rfl
    · exact h1.trans ((adv_need _ _ _).trans (adv_emitCall _ _ _ _ _ _ _ _))
  · exact (h1.trans ((adv_need _ _ _).trans (adv_emitTail _ _ _ _ _ _ _ _ _ _ _))).congr rfl rfl rfl rfl rfl
  · exact h1.trans (adv_push _ _)

theorem adv_sDispatch (x : Core.V) (fs' : List FnId) (args rets : List Core.V) (st : St) :
    Adv st (sDispatch X cl fs np x fs' args rets st) := by
  unfold sDispatch
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  split
  · exact h1.trans ((adv_need _ _ _).trans (adv_emitDispatch _ _ _ _ _ _ _ _ _ _ _))
  · exact h1.trans (adv_push _ _)

theorem adv_sRet (vs : List Core.V) (st : St) : Adv st (sRet X cl fs np vs st) := by
  unfold sRet
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  have h1 : Adv st (need (fasOk (plumbsS X s.pre st0) ((plumbsS X s.pre st0).fas ++ (plumbsS X s.pre st0).fasOut))
      49 (plumbsS X s.pre st0)) := (h0.trans (adv_plumbsS _ _ _)).trans (adv_need _ _ _)
  generalize need (fasOk (plumbsS X s.pre st0) ((plumbsS X s.pre st0).fas ++ (plumbsS X s.pre st0).fasOut))
      49 (plumbsS X s.pre st0) = st1 at h1 ⊢
  split
  · exact h1.trans (((adv_need _ _ _).trans (adv_put _ _)).trans (adv_put _ _))
  · exact h1.trans (adv_push _ _)
  · exact h1.trans (((((adv_need _ _ _).trans (adv_retCopies _ _ _ _)).trans (adv_plumbs _ _ _)).trans
      (adv_need _ _ _)).trans (adv_put _ _))

theorem adv_sIte (c : Core.V) (z n : List Core.Stmt) (rz rn : St → St) (hz : ∀ st, Adv st (rz st))
    (hn : ∀ st, Adv st (rn st)) (st : St) : Adv st (sIte X cl fs np c z n rz rn st) := by
  unfold sIte
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only <;>
    try exact h1.trans (adv_push _ _)
  have h2 := ((h1.trans (adv_need (fpOk X st1.sc fp) 30 _)).trans (adv_put (.set bd (.pc tB)) _)).trans
    (adv_put (.jump (cl c) bd fp) _)
  generalize put (.jump (cl c) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) = st2 at h2 ⊢
  have hA := ((adv_open1 st2).trans (hz _)).trans (adv_nest st2 _)
  generalize nest st2 (rz (open1 st2)) = sA at hA ⊢
  rcases n with _ | ⟨n0, n⟩
  · exact adv_join2 _ h2 (hA.trans (adv_need _ _ _)).weak
  · rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;>
      dsimp only [List.isEmpty] <;> try exact h2.trans (hA.trans (adv_push _ _))
    have hA' := (hA.trans (adv_need (holds st1.sc one 1) 35 _)).trans
      ((adv_put (.set ed (.pc tJ)) _).trans (adv_put (.jump one ed fp) _))
    refine adv_join2 _ (h2.trans hA') ?_
    refine Weak.trans ?_ (adv_need _ _ _).weak
    refine Weak.trans ?_ (adv_nest _ _).weak
    refine Weak.trans ?_ (hn _).weak
    refine Weak.trans ?_ (adv_open1 _).weak
    exact (adv_need _ _ _).weak.trans (weak_fork _ _ _)

theorem adv_matchHead {x : Core.V} {arms : List (List Core.Stmt)} {s : Site} {st1 st2 : St} {jn fp one tJ : ℕ}
    (h : matchHead X cl x arms s st1 = some (jn, fp, one, tJ, st2)) : Adv st1 st2 := by
  unfold matchHead at h
  cases hb : Nat.beq (Nat.land s.form 2) 2 <;> simp only [hb, Bool.cond_true, Bool.cond_false] at h
  · split at h
    · cases h
      exact (((adv_need _ _ _).trans (adv_need _ _ _)).trans (adv_put _ _)).trans ((adv_put _ _).trans (adv_put _ _))
    · cases h
  · split at h
    · cases h
      adv
    · cases h

theorem adv_sMatch (x : Core.V) (arms : List (List Core.Stmt)) (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → ℕ → St → St)
    (ha : ∀ first jn one fpc nx sc0 ent j st, MayLe ent st →
      Weak st (ra first jn one fpc nx sc0 ent j st) ∧ MayLe ent (ra first jn one fpc nx sc0 ent j st)) (st : St) :
    Adv st (sMatch X cl fs np x arms ra st) := by
  unfold sMatch
  rcases hp : pop st with ⟨s, st0⟩
  have h0 := adv_pop' hp
  dsimp only
  have h1 : Adv st (plumbsS X s.pre st0) := h0.trans (adv_plumbsS _ _ _)
  generalize plumbsS X s.pre st0 = st1 at h1 ⊢
  split
  · rename_i jn fp one tJ st2 heq
    have h2 := h1.trans (adv_matchHead X cl heq)
    have key : ∀ nx, Adv st (ra s.tbl jn one fp nx st1.sc st2 0 st2) := fun nx ↦ by
      obtain ⟨hw, hm⟩ := ha s.tbl jn one fp nx st1.sc st2 0 st2 (MayLe.refl _)
      exact ⟨h2.gr.trans hw.gr, h2.bad.trans hw.bad, fun c hc ↦ hm c (h2.may c hc), h2.tbl.trans hw.tbl⟩
    split
    · refine Adv.trans ?_ (adv_need _ _ _)
      exact (key []).congr rfl rfl rfl rfl rfl
    · exact (key _).congr rfl rfl rfl rfl rfl
    · exact h2.trans (adv_push _ _)
  · exact h1.trans (adv_push _ _)

/-- The arms' join of the written cells (`aCons`). -/
def joinMM (sJ sR : St) : St := { sR with may := Nat.lor sJ.may sR.may, must := Nat.land sJ.must sR.must }

theorem adv_aCons (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ) (a : List Core.Stmt)
    (as : List (List Core.Stmt)) (ra : St → St) (ras : ℕ → St → St) (hr : ∀ st, Adv st (ra st))
    (hs : ∀ st, MayLe ent st → Weak st (ras (j + 1) st) ∧ MayLe ent (ras (j + 1) st)) (st : St) :
    Weak st (aCons X cl fs np first jn one fpc nx sc0 ent j a as ra ras st) ∧
      MayLe ent (aCons X cl fs np first jn one fpc nx sc0 ent j a as ra ras st) := by
  unfold aCons
  generalize hF : ({ fork sc0 ent st with tbl := (Nat.add first j, .pc st.pc) :: st.tbl } : St) = sF
  have h0 : Weak st sF := hF ▸ ⟨Keeps.grows ⟨rfl, rfl⟩, le_refl _, ⟨[_], rfl⟩⟩
  have hm0 : MayLe ent sF := hF ▸ fun _ h ↦ h
  dsimp only
  have hA := ((adv_open1 sF).trans (hr _)).trans (adv_nest sF _)
  generalize nest sF (ra (open1 sF)) = sA at hA ⊢
  have hJ : ∀ sJ, Adv sA sJ → Weak st sJ ∧ MayLe ent sJ := fun sJ h ↦
    ⟨(h0.trans hA.weak).trans h.weak, fun c hc ↦ h.may c (hA.may c (hm0 c hc))⟩
  have key : ∀ sJ, Adv sA sJ → Weak st (joinMM sJ (ras (Nat.succ j) sJ)) ∧
      MayLe ent (joinMM sJ (ras (Nat.succ j) sJ)) := fun sJ h ↦ by
    obtain ⟨hw, hm⟩ := hJ sJ h
    obtain ⟨hw', hm'⟩ := hs sJ hm
    exact ⟨⟨hw.gr.trans hw'.gr, hw.bad.trans hw'.bad, hw.tbl.trans hw'.tbl⟩, fun c hc ↦ by simp only [joinMM, bit_lor, hm' c hc, Bool.or_true]⟩
  rcases as with _ | ⟨a', as'⟩ <;> rcases nx with _ | ⟨e0, _ | ⟨xn, _ | ⟨nf, nx'⟩⟩⟩ <;>
    dsimp only [List.isEmpty, Bool.cond_true, Bool.cond_false]
  all_goals first
    | exact hJ _ (Adv.refl _)
    | exact hJ _ ((adv_put _ _).trans (adv_put _ _))
    | exact key _ (adv_put _ _)
    | exact key _ ((adv_put _ _).trans (adv_put _ _))

mutual
theorem adv_walkL : ∀ (ss : List Core.Stmt) (st : St), Adv st (walkL X cl fs np ss st)
  | [], st => adv_lNil st
  | s :: ss, st => by
      show Adv st (walkL X cl fs np ss (walkS X cl fs np s (chainOk s (forceS st))))
      rw [forceS_eq]
      exact ((adv_chainOk s st).trans (adv_walkS s _)).trans (adv_walkL ss _)

theorem adv_walkS : ∀ (s : Core.Stmt) (st : St), Adv st (walkS X cl fs np s st)
  | .atom a, st => adv_sAtom X cl fs np a st
  | .ite c z n, st => adv_sIte X cl fs np c z n _ _ (adv_walkL z) (adv_walkL n) st
  | .match_ x arms, st => adv_sMatch X cl fs np x arms (walkA X cl fs np arms)
      (fun first jn one fpc nx sc0 ent j st h ↦ adv_walkA arms first jn one fpc nx sc0 ent j st h) st
  | .call f args rets, st => adv_sCall X cl fs np f args rets st
  | .callIf c f args, st => adv_sCallIf X cl fs np c f args st
  | .dispatch x fs' args rets, st => adv_sDispatch X cl fs np x fs' args rets st
  | .ret vs, st => adv_sRet X cl fs np vs st

theorem adv_walkA : ∀ (as : List (List Core.Stmt)) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (j : ℕ)
    (st : St), MayLe ent st → Weak st (walkA X cl fs np as first jn one fpc nx sc0 ent j st) ∧
      MayLe ent (walkA X cl fs np as first jn one fpc nx sc0 ent j st)
  | [], _, _, _, _, _, _, _, _, st, h => ⟨(Adv.refl st).weak, h⟩
  | a :: as, first, jn, one, fpc, nx, sc0, ent, j, st, _ =>
      adv_aCons X cl fs np first jn one fpc nx sc0 ent j a as _ _ (adv_walkL a)
        (fun st h ↦ adv_walkA as first jn one fpc nx sc0 ent (j + 1) st h) st
end

end Walk

end
end LeanVM.Guest.Emit

/-
  LeanVM.Guest.Emit.ShareKSound

  The sharing companion's soundness: on every returning path, one word per cell.
-/

module

public import LeanVM.Guest.Emit.ShareK
import LeanVM.Guest.Emit.FaDefer
public import LeanVM.Guest.Emit.Cpl.Seg
public import LeanVM.Guest.B2C.ShareWSound
public import LeanVM.Guest.B2C.ShareFacts
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two

/-!
# One word per cell, from the emitter's walk

Along a path, `Ψ` gives the words of the cells claimed so far (`Cl`), and the walk's pair (the emitter's
state, the companion) says what holds of them (`Inv`): a value named on every path holds its cell's
word; a claimed cell is in `pend`; a fixed cell holds its constant; every instruction the emitter's
scope files holds of the words of its cells (`AOk`: a `SET` of a literal holds that constant, an `XOR` a
sum, a `MUL` not of a frame address a product), and every core load the companion files holds (`LkOk`).

Naming a value keeps `Inv` (`nm_spec`): in an unclaimed cell it claims the cell with its own word;
in a claimed one its justification gives the cell's word. The emitter files an instruction only
for an atom whose values the statement names (`astep_emitAtomK`) or for plumbing into a fixed cell
of the same constant (`astep_plumbs`, the site checked by `chk`). A join keeps what its path's
block has, and its scope and loads are the branch point's. So every value a returning path names
holds its cell's word (`pathOk_blk`, `path_of_walkK`).

The walk meets every statement on some branch, so every value it names passes `vk` (`VnK`: a hit
passed it when first named on its path) and every atom's temporaries and run are listed
(`statW_blk`, `stat_of_walkK`). Both inductions need the emitter's final state to have no failure
(`NoFail`): a failed site skips its blocks.
-/

namespace LeanVM.Guest.Emit.ShareK

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Exec LeanVM.Guest.Check
open LeanVM.Guest.Memory LeanVM.Guest.B2C

@[expose] public section

/-! ## The invariant -/

section Inv

variable (q : SQ) (cl : Core.V → ℕ) (rd : Core.Reader) (σ : Core.Val)

/-- What an instruction the scope files under cell `c` says of the claimed cells `Cl` and their
words `Ψ`, once its cells are frame cells: a `SET` of a literal its constant, an `XOR` a sum, a
`MUL` a product unless `c` is a frame address (`emitFa`'s product is of words the walk never names). -/
def EntryOk (Ψ : ℕ → E) (Cl : ℕ → Prop) (fa : Trie (ℕ × ℕ × Bool)) (c : ℕ) : EInstr → Prop
  | .set o (.lit a b) => 2 ≤ o → Cl o ∧ Ψ o = OffsetInstruction.immediateWord a b
  | .xor x y z => 2 ≤ x → 2 ≤ y → 2 ≤ z → Cl x ∧ Cl y ∧ Cl z ∧ Ψ z = Ψ x + Ψ y
  | .mul x y z => getF fa c = none → 2 ≤ x → 2 ≤ y → 2 ≤ z → Cl x ∧ Cl y ∧ Cl z ∧ Ψ z = Ψ x * Ψ y
  | _ => True

/-- **The scope's instructions hold** of the words. -/
def AOk (Ψ : ℕ → E) (Cl : ℕ → Prop) (sc : Scope) : Prop :=
  ∀ c e, getF sc.avail c = some e → EntryOk Ψ Cl sc.fa c e

/-- **The companion's loads hold** of the words: `(p, off)` filed under `d`, both cells claimed. -/
def LkOk (Ψ : ℕ → E) (Cl : ℕ → Prop) (lk : Trie (List (ℕ × ℕ))) : Prop :=
  ∀ d l, getF lk d = some l → ∀ e ∈ l, Cl d ∧ Cl e.1 ∧ LoadHolds rd (Ψ e.1) e.2 (Ψ d)

/-- **What the walk's pair says on a path**, `Cl` the cells claimed so far and `Ψ` their words. -/
structure Inv (p : St × SC) (Ψ : ℕ → E) (Cl : ℕ → Prop) : Prop where
  vn : ∀ i, ShareW.bitT p.2.vn i = true → 2 ≤ cl (V.n i) → Cl (cl (V.n i)) ∧ σ (V.n i) = Ψ (cl (V.n i))
  pend : ∀ c, Cl c → ShareW.bitT p.2.pend c = true
  stat : ∀ c a b, getF q.stat c = some (a, b) → Cl c ∧ Ψ c = OffsetInstruction.immediateWord a b
  av : AOk Ψ Cl p.1.sc
  lk : LkOk rd Ψ Cl p.2.lk

/-- Values `vs` hold their cells' words, the cells claimed. -/
def Seen (Ψ : ℕ → E) (Cl : ℕ → Prop) (vs : List V) : Prop :=
  ∀ v ∈ vs, 2 ≤ cl v → Cl (cl v) ∧ σ v = Ψ (cl v)

end Inv

section Ext

variable {q : SQ} {cl : Core.V → ℕ} {rd : Core.Reader} {σ : Core.Val} {Ψ Ψ' : ℕ → E} {Cl Cl' : ℕ → Prop}

open ShareW (Ext)

theorem EntryOk.ext {fa : Trie (ℕ × ℕ × Bool)} {c : ℕ} {e : EInstr} (h : EntryOk Ψ Cl fa c e)
    (x : Ext Ψ Cl Ψ' Cl') : EntryOk Ψ' Cl' fa c e := by
  cases e with
  | set o k =>
    cases k with
    | lit a b => exact fun h2 ↦ ⟨x.1 _ (h h2).1, (x.2 _ (h h2).1).trans (h h2).2⟩
    | _ => trivial
  | xor a b d =>
    intro ha hb hd
    obtain ⟨h1, h2, h3, h4⟩ := h ha hb hd
    exact ⟨x.1 _ h1, x.1 _ h2, x.1 _ h3, by rw [x.2 _ h1, x.2 _ h2, x.2 _ h3, h4]⟩
  | mul a b d =>
    intro hf ha hb hd
    obtain ⟨h1, h2, h3, h4⟩ := h hf ha hb hd
    exact ⟨x.1 _ h1, x.1 _ h2, x.1 _ h3, by rw [x.2 _ h1, x.2 _ h2, x.2 _ h3, h4]⟩
  | _ => trivial

theorem AOk.ext {sc : Scope} (h : AOk Ψ Cl sc) (x : Ext Ψ Cl Ψ' Cl') : AOk Ψ' Cl' sc :=
  fun c e he ↦ (h c e he).ext x

theorem LkOk.ext {lk : Trie (List (ℕ × ℕ))} (h : LkOk rd Ψ Cl lk) (x : Ext Ψ Cl Ψ' Cl') : LkOk rd Ψ' Cl' lk :=
  fun d l hl e he ↦ by
    obtain ⟨h1, h2, h3⟩ := h d l hl e he
    exact ⟨x.1 _ h1, x.1 _ h2, by rw [x.2 _ h1, x.2 _ h2]; exact h3⟩

theorem Seen.ext {vs : List V} (h : Seen cl σ Ψ Cl vs) (x : Ext Ψ Cl Ψ' Cl') : Seen cl σ Ψ' Cl' vs :=
  fun v hv h2 ↦ ⟨x.1 _ (h v hv h2).1, by rw [x.2 _ (h v hv h2).1]; exact (h v hv h2).2⟩

/-- **The invariant past an extension**, for a pair whose values named are among `p`'s, whose
claimed cells are in `pend`, whose loads are `p`'s and whose scope holds. -/
theorem Inv.ext {p p' : St × SC} (hI : Inv q cl rd σ p Ψ Cl) (x : Ext Ψ Cl Ψ' Cl')
    (hvn : ∀ i, ShareW.bitT p'.2.vn i = true → ShareW.bitT p.2.vn i = true)
    (hpend : ∀ c, Cl' c → ShareW.bitT p'.2.pend c = true) (hlk : p'.2.lk = p.2.lk) (hav : AOk Ψ Cl p'.1.sc) :
    Inv q cl rd σ p' Ψ' Cl' where
  vn i hi h2 := by
    obtain ⟨h1, h3⟩ := hI.vn i (hvn i hi) h2
    exact ⟨x.1 _ h1, by rw [x.2 _ h1]; exact h3⟩
  pend := hpend
  stat c a b h := by
    obtain ⟨h1, h2⟩ := hI.stat c a b h
    exact ⟨x.1 _ h1, by rw [x.2 _ h1]; exact h2⟩
  av := hav.ext x
  lk := by rw [hlk]; exact hI.lk.ext x

end Ext

/-! ## Naming a value -/

section Name

variable {q : SQ} {cl : Core.V → ℕ} {rd : Core.Reader} {σ : Core.Val}

open ShareW (Ext Ext.refl bitT setT bitT_setT)

/-- `nm`'s cases: a hit (its static fact checked), a cell below `2`, a claimed cell (justified), an
unclaimed one (claimed). -/
theorem nm_eq (u : V) (j : ℕ → Bool) (c : SC) : nm q cl u j c =
    if bitT c.vn u.idx = true then (if ShareW.vnOk u = true then c else ⟨c.vn, c.pend, c.lk, false, c.top⟩)
    else if cl u < 2 then ⟨setT c.vn u.idx, c.pend, c.lk, vk q u (cl u) && c.ok, c.top⟩
    else if bitT c.pend (cl u) = true then ⟨setT c.vn u.idx, c.pend, c.lk, vk q u (cl u) && (j (cl u) && c.ok), c.top⟩
    else ⟨setT c.vn u.idx, setT c.pend (cl u), c.lk, vk q u (cl u) && c.ok, c.top⟩ := by
  obtain ⟨vn, pend, lk, ok, top⟩ := c
  have hb : Nat.blt (cl u) 2 = decide (cl u < 2) := by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  have br : ∀ b d : Bool, Bool.rec (motive := fun _ ↦ Bool) false d b = (b && d) := fun b d ↦ by cases b <;> rfl
  unfold nm nmMiss andOk
  dsimp only
  rw [hb]
  cases bitT vn u.idx <;> cases ShareW.vnOk u <;> by_cases h0 : cl u < 2 <;> cases bitT pend (cl u) <;>
    simp [h0, br]

/-- What naming `u` gives: an extension where the invariant holds, `u` named and plain, the
verdict before passing, the values named before kept, the loads and the scope unchanged. -/
def NameOk (q : SQ) (cl : Core.V → ℕ) (rd : Core.Reader) (σ : Core.Val) (st : St) (c c' : SC) (Ψ : ℕ → E)
    (Cl : ℕ → Prop) (us : List V) : Prop :=
  ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Inv q cl rd σ (st, c') Ψ' Cl' ∧ c.ok = true ∧
    (∀ u ∈ us, bitT c'.vn u.idx = true ∧ u = V.n u.idx) ∧ (∀ i, bitT c.vn i = true → bitT c'.vn i = true) ∧
    c'.lk = c.lk

theorem NameOk.seen {st : St} {c c' : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} {us : List V}
    (h : NameOk q cl rd σ st c c' Ψ Cl us) :
    ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Inv q cl rd σ (st, c') Ψ' Cl' ∧ Seen cl σ Ψ' Cl' us := by
  obtain ⟨Ψ', Cl', x, I, -, n, -, -⟩ := h
  refine ⟨Ψ', Cl', x, I, fun v hv h2 ↦ ?_⟩
  obtain ⟨hb, hn⟩ := n v hv
  rw [hn] at h2 ⊢
  exact I.vn _ hb h2

/-- **One value named**: a hit, or first named on the path and then in a cell below `2`, claimed
fresh, or justified (`hj`: the justification gives the cell's word). -/
theorem nm_spec {u : V} {j : ℕ → Bool} {st : St} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop}
    (hI : Inv q cl rd σ (st, c) Ψ Cl) (hok : (nm q cl u j c).ok = true)
    (hj : 2 ≤ cl u → bitT c.pend (cl u) = true → j (cl u) = true → Cl (cl u) ∧ σ u = Ψ (cl u)) :
    NameOk q cl rd σ st c (nm q cl u j c) Ψ Cl [u] := by
  have hself : bitT (setT c.vn u.idx) u.idx = true := by rw [bitT_setT]; simp
  have hmono : ∀ i, bitT c.vn i = true → bitT (setT c.vn u.idx) i = true := fun i hi ↦ by
    rw [bitT_setT, hi]; rfl
  have hu_of : vk q u (cl u) = true → u = V.n u.idx := fun h ↦ by
    simp only [vk] at h
    cases hv : ShareW.vnOk u
    · rw [hv] at h; cases h
    · exact ShareW.vn_of_ok hv
  /- `u` named with its cell's word -/
  have named : ∀ pend' : ℕ, (∀ x, Cl x → bitT pend' x = true) → u = V.n u.idx →
      (2 ≤ cl u → Cl (cl u) ∧ σ u = Ψ (cl u)) → c.ok = true → ∀ ok top,
      NameOk q cl rd σ st c ⟨setT c.vn u.idx, pend', c.lk, ok, top⟩ Ψ Cl [u] := by
    intro pend' hp hu hw hc ok top
    refine ⟨Ψ, Cl, Ext.refl, ⟨fun i hi h2 ↦ ?_, hp, hI.stat, hI.av, hI.lk⟩, hc,
      fun u' hu' ↦ by rw [List.mem_singleton.mp hu']; exact ⟨hself, hu⟩, hmono, rfl⟩
    rw [bitT_setT, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · exact hI.vn i hi h2
    · obtain rfl := of_decide_eq_true hi
      rw [← hu] at h2 ⊢; exact hw h2
  rw [nm_eq] at hok ⊢
  by_cases hk : bitT c.vn u.idx = true
  · /- named on every path before -/
    simp only [hk, ↓reduceIte] at hok ⊢
    by_cases hv : ShareW.vnOk u = true
    · simp only [hv, ↓reduceIte] at hok ⊢
      exact ⟨Ψ, Cl, Ext.refl, hI, hok, fun u' hu' ↦ by
        rw [List.mem_singleton.mp hu']; exact ⟨hk, ShareW.vn_of_ok hv⟩, fun _ h ↦ h, rfl⟩
    · simp only [hv] at hok; cases hok
  simp only [hk, Bool.false_eq_true, ↓reduceIte] at hok ⊢
  by_cases h0 : cl u < 2
  · /- a cell below `2` -/
    simp only [h0, ↓reduceIte, Bool.and_eq_true] at hok ⊢
    exact named _ hI.pend (hu_of hok.1) (fun h2 ↦ absurd h2 (by omega)) hok.2 _ _
  simp only [h0, ↓reduceIte] at hok ⊢
  by_cases hp : bitT c.pend (cl u) = true
  · /- a claimed cell: justified -/
    simp only [hp, ↓reduceIte, Bool.and_eq_true] at hok ⊢
    exact named _ hI.pend (hu_of hok.1) (fun h2 ↦ hj h2 hp hok.2.1) hok.2.2 _ _
  /- an unclaimed cell: claimed with `u`'s word -/
  simp only [hp, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok ⊢
  have hu := hu_of hok.1
  have hnc : ¬ Cl (cl u) := fun h ↦ hp (hI.pend _ h)
  let Ψ' : ℕ → E := fun x ↦ if x = cl u then σ u else Ψ x
  let Cl' : ℕ → Prop := fun x ↦ Cl x ∨ x = cl u
  have x : Ext Ψ Cl Ψ' Cl' := ⟨fun _ h ↦ .inl h, fun y hy ↦ by
    have : y ≠ cl u := fun e ↦ hnc (e ▸ hy)
    simp only [Ψ', this, ↓reduceIte]⟩
  refine ⟨Ψ', Cl', x, ⟨fun i hi h2 ↦ ?_, fun y hy ↦ ?_, fun y a b hy ↦ ?_, hI.av.ext x, hI.lk.ext x⟩, hok.2,
    fun u' hu' ↦ by rw [List.mem_singleton.mp hu']; exact ⟨hself, hu⟩, hmono, rfl⟩
  · rw [bitT_setT, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · obtain ⟨h3, h4⟩ := hI.vn i hi h2
      exact ⟨.inl h3, by rw [x.2 _ h3]; exact h4⟩
    · obtain rfl := of_decide_eq_true hi
      rw [← hu]
      exact ⟨.inr rfl, by simp only [Ψ', ↓reduceIte]⟩
  · rw [bitT_setT, Bool.or_eq_true]
    rcases hy with hy | rfl
    · exact .inl (hI.pend _ hy)
    · exact .inr (decide_eq_true rfl)
  · obtain ⟨h3, h4⟩ := hI.stat y a b hy
    exact ⟨.inl h3, by rw [x.2 _ h3]; exact h4⟩

end Name

/-! ## The emitter's scope -/

section Scope

variable {Ψ : ℕ → E} {Cl : ℕ → Prop}

/-- A store into a trie loses no key: a key read as none after it read as none before. -/
theorem getF_setF_none {α : Type} {t : Trie α} {a : α} {d n m : ℕ} (h : getF (setF a d t n) m = none) :
    getF t m = none := by
  by_cases hm : m = n
  · subst hm
    rcases EmitFacts.getF_setF_self_or (t := t) (a := a) (d := d) (n := m) with h' | h'
    · rw [h'] at h; cases h
    · rwa [h'] at h
  · rwa [EmitFacts.getF_setF_ne hm] at h

theorem EntryOk.fa {fa fa' : Trie (ℕ × ℕ × Bool)} {c : ℕ} {e : EInstr} (h : EntryOk Ψ Cl fa c e)
    (hf : getF fa' c = none → getF fa c = none) : EntryOk Ψ Cl fa' c e := by
  cases e with
  | mul a b d => exact fun hn ↦ h (hf hn)
  | set o k => cases k <;> exact h
  | _ => exact h

/-- **The scope's instructions keep holding** from state `a` to state `b`. -/
def AStep (Ψ : ℕ → E) (Cl : ℕ → Prop) (a b : St) : Prop := AOk Ψ Cl a.sc → AOk Ψ Cl b.sc

theorem AStep.refl (a : St) : AStep Ψ Cl a a := id

theorem AStep.trans {a b c : St} (h₁ : AStep Ψ Cl a b) (h₂ : AStep Ψ Cl b c) : AStep Ψ Cl a c :=
  fun h ↦ h₂ (h₁ h)

/-- The same instructions filed, and at least the frame addresses. -/
theorem AStep.keep {a b : St} (h1 : b.sc.avail = a.sc.avail)
    (h2 : ∀ c, getF b.sc.fa c = none → getF a.sc.fa c = none) : AStep Ψ Cl a b := fun hA c e he ↦ by
  rw [h1] at he
  exact (hA c e he).fa (h2 c)

theorem AStep.of_sc {a b : St} (h : b.sc = a.sc) : AStep Ψ Cl a b :=
  AStep.keep (by rw [h]) fun _ hc ↦ by rwa [h] at hc

theorem astep_put (i : EInstr) (st : St) : AStep Ψ Cl st (put i st) := by
  have h : (push i (eff i st)).sc = st.sc := EmitFacts.eff_sc i st
  have e : (put i st).sc.avail = st.sc.avail ∧ (put i st).sc.fa = st.sc.fa := by
    cases i with
    | deref o1 o2 o3 m =>
      cases m <;> exact ⟨(congrArg Scope.avail h : (push _ (eff _ st)).sc.avail = _),
        (congrArg Scope.fa h : (push _ (eff _ st)).sc.fa = _)⟩
    | _ => exact ⟨congrArg Scope.avail h, congrArg Scope.fa h⟩
  exact AStep.keep e.1 fun c hc ↦ by rwa [e.2] at hc

theorem astep_push (i : EInstr) (st : St) : AStep Ψ Cl st (push i st) := AStep.of_sc rfl

theorem astep_need (b : Bool) (w : ℕ) (st : St) : AStep Ψ Cl st (need b w st) :=
  AStep.of_sc (by cases b <;> rfl)

theorem astep_freshW (c : ℕ) (st : St) : AStep Ψ Cl st (freshW c st) := AStep.of_sc (EmitFacts.keeps_sc_freshW c st)

theorem astep_freshL (cs : List ℕ) (st : St) : AStep Ψ Cl st (freshL cs st) :=
  AStep.of_sc (EmitFacts.keeps_sc_freshL cs st)

theorem astep_fileBnd (c n : ℕ) (st : St) : AStep Ψ Cl st (fileBnd c n st) := AStep.keep rfl fun _ h ↦ h

theorem astep_copyBnd (d s : ℕ) (st : St) : AStep Ψ Cl st (copyBnd d s st) := by
  unfold copyBnd; split
  · exact astep_fileBnd _ _ _
  · exact AStep.refl _

theorem astep_fileRange (X : Ctx) (x k : ℕ) (st : St) : AStep Ψ Cl st (fileRange X x k st) := by
  unfold fileRange; split
  · cases Nat.blt _ (2 ^ 32)
    · exact AStep.refl _
    · exact astep_fileBnd _ _ _
  · exact AStep.refl _

theorem astep_fileFa (p fpc r0 : ℕ) (st : St) : AStep Ψ Cl st (fileFa p fpc r0 st) := by
  unfold fileFa; split
  · exact astep_need _ _ _
  · exact AStep.keep rfl fun _ h ↦ getF_setF_none (a := (fpc, r0, false)) (d := indexDepth) (n := p) h

theorem astep_hintWK (cl : Core.V → ℕ) (h : Core.Hint) (st : St) : AStep Ψ Cl st (hintWK cl h st) := by
  cases h with
  | witness _ d => cases d <;> first | exact astep_freshL _ _ | exact AStep.refl _
  | bits _ _ _ d => cases d <;> first | exact astep_freshL _ _ | exact AStep.refl _
  | bitsExp _ _ d => cases d <;> first | exact astep_freshL _ _ | exact AStep.refl _
  | digitsExp _ _ _ _ _ _ d => cases d <;> first | exact astep_freshL _ _ | exact AStep.refl _
  | windowsExp _ _ _ _ d => cases d <;> first | exact astep_freshL _ _ | exact AStep.refl _
  | limbs _ ds => exact astep_freshL _ _
  | _ => exact astep_freshW _ _

theorem astep_cond {a x y : St} (b : Bool) (h1 : AStep Ψ Cl a x) (h2 : AStep Ψ Cl a y) :
    AStep Ψ Cl a (bif b then x else y) := by
  cases b
  · exact h2
  · exact h1

theorem astep_filePost (r : ℕ) (cs : List ℕ) : ∀ (ps : List (ℕ × ℕ)) (st : St), AStep Ψ Cl st (filePost r cs ps st)
  | [], _ => AStep.refl _
  | p :: ps, st => by
    rw [filePost_cons]
    exact (astep_cond _ (astep_fileBnd _ _ st) (AStep.refl st)).trans (astep_filePost r cs ps _)

theorem astep_emitKeccak (ins outs : List ℕ) (mo : ℕ → Option KeccakMode) (st : St) :
    AStep Ψ Cl st (emitKeccak ins outs mo st) := by
  unfold emitKeccak
  split
  · refine astep_cond _ ?_ (astep_push _ _)
    split
    · exact astep_put _ _
    · exact astep_push _ _
  · exact astep_push _ _

/-- **Filing an instruction that holds** keeps the scope's holding. -/
theorem astep_setAvail {c : ℕ} {i : EInstr} (he : ∀ fa, EntryOk Ψ Cl fa c i) (st : St) :
    AStep Ψ Cl st (setAvail c i st) := fun hA c' e h ↦ by
  have h' : getF (setF i indexDepth st.sc.avail c) c' = some e := h
  rcases EmitFacts.getF_setF_cases h' with ⟨rfl, rfl⟩ | h
  · exact he _
  · exact hA c' e h

theorem astep_fileUnless (u : Bool) {c : ℕ} {i : EInstr} (he : ∀ fa, EntryOk Ψ Cl fa c i) (st : St) :
    AStep Ψ Cl st (fileUnless u c i st) := by
  cases u
  · exact astep_setAvail he st
  · exact AStep.refl st

/-- A step of the emitter that keeps the scope's holding, by its kind. -/
macro "astep" : tactic => `(tactic| first
  | exact AStep.refl _
  | refine AStep.trans ?_ (astep_put _ _)
  | refine AStep.trans ?_ (astep_push _ _)
  | refine AStep.trans ?_ (astep_need _ _ _)
  | refine AStep.trans ?_ (astep_freshW _ _)
  | refine AStep.trans ?_ (astep_fileBnd _ _ _)
  | refine AStep.trans ?_ (astep_copyBnd _ _ _)
  | refine AStep.trans ?_ (astep_fileRange _ _ _ _)
  | refine AStep.trans ?_ (astep_fileFa _ _ _ _)
  | refine AStep.trans ?_ (astep_hintWK _ _ _)
  | refine AStep.trans ?_ (astep_emitKeccak _ _ _ _))

theorem astep_derefsFrom (nfp : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : St), AStep Ψ Cl st (derefsFrom nfp o cs st)
  | _, [], _ => AStep.refl _
  | o, _ :: cs, st => (astep_put _ st).trans (astep_derefsFrom nfp (Nat.succ o) cs _)

theorem astep_storesNext (nfp fs : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : St), AStep Ψ Cl st (storesNext nfp fs o cs st)
  | _, [], _ => AStep.refl _
  | o, a :: as, st => by
      refine AStep.trans ?_ (astep_storesNext nfp fs (Nat.succ o) as _)
      cases Nat.beq a (Nat.add fs o)
      · exact astep_put _ _
      · exact AStep.refl _

theorem astep_retCopies (one : ℕ) : ∀ (o : ℕ) (cs : List ℕ) (st : St), AStep Ψ Cl st (retCopies one o cs st)
  | _, [], _ => AStep.refl _
  | o, c :: cs, st => by
      refine AStep.trans ?_ (astep_retCopies one (Nat.succ o) cs _)
      cases Nat.beq c o
      · exact (astep_need _ _ _).trans (astep_put _ _)
      · exact AStep.refl _

theorem astep_emitCall (form : ℕ) (f : FnId) (nfp en oc : ℕ) (args rets : List ℕ) (st : St) :
    AStep Ψ Cl st (emitCall form f nfp en oc args rets st) := by
  unfold emitCall
  refine AStep.trans ?_ (astep_derefsFrom _ _ _ _)
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans (b := (fun st ↦ bif Nat.beq (Nat.land form 1) 1 then
    put (.deref nfp (Nat.add 2 args.length) nfp .cell) st else st) (derefsFrom nfp 2 args (freshW nfp
      (put (.set en (.entry f)) (need (has oc) 51 st))))) ?_ ?_
  · refine AStep.trans (b := derefsFrom nfp 2 args (freshW nfp (put (.set en (.entry f)) (need (has oc) 51 st))))
      ?_ ?_
    · exact (((astep_need _ _ _).trans (astep_put _ _)).trans (astep_freshW _ _)).trans (astep_derefsFrom _ _ _ _)
    · dsimp only; cases Nat.beq (Nat.land form 1) 1
      · exact AStep.refl _
      · exact astep_put _ _
  · dsimp only; cases Nat.beq (Nat.land form 2) 2
    · exact (astep_put _ _).trans (astep_put _ _)
    · exact (astep_put _ _).trans (astep_put _ _)

theorem astep_emitDispatch (xc : ℕ) (fs : List FnId) (first nfp jn en one tJ : ℕ) (args rets : List ℕ) (st : St) :
    AStep Ψ Cl st (emitDispatch xc fs first nfp jn en one tJ args rets st) := by
  unfold emitDispatch
  refine AStep.trans ?_ (astep_derefsFrom _ _ _ _)
  refine AStep.trans ?_ (AStep.of_sc rfl)
  refine AStep.trans ?_ (astep_need _ _ _)
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans ?_ (astep_derefsFrom _ _ _ _)
  exact (astep_need _ _ _).trans (astep_freshW _ _)

/-- **A pooled constant into a fixed cell of that constant**, as `siteOk` checks it: its `SET`
holds of the words. -/
def PlOk (Ψ : ℕ → E) (Cl : ℕ → Prop) : Plumb → Prop
  | .const c k0 k1 => 2 ≤ c → Cl c ∧ Ψ c = OffsetInstruction.immediateWord k0 k1
  | _ => True

/-- `emitFa`'s product is filed under a frame address, which no `EntryOk` reads. -/
theorem astep_emitFa (X : Ctx) (src k p : ℕ) (st : St) : AStep Ψ Cl st (emitFa X src k p st) := by
  cases hf : getF st.sc.fa p with
  | none => rw [EmitFacts.emitFa_none hf]; exact astep_push _ _
  | some x =>
    obtain ⟨base, e, w⟩ := x
    rw [EmitFacts.emitFa_some hf]
    intro hA
    have h1 := (astep_put (Ψ := Ψ) (Cl := Cl) (.mul src k p) _) (astep_need (Ψ := Ψ) (Cl := Cl) (EmitFacts.faCond X st src k base e) 19 st hA)
    generalize hS : put (.mul src k p) (need (EmitFacts.faCond X st src k base e) 19 st) = S at h1
    have hSf : S.sc.fa = st.sc.fa := by
      rw [← hS]
      show (eff (.mul src k p) _).sc.fa = _
      rw [EmitFacts.eff_sc]; cases EmitFacts.faCond X st src k base e <;> rfl
    intro c i hc
    have hc' : getF (setF (EInstr.mul src k p) indexDepth S.sc.avail p) c = some i := hc
    rcases EmitFacts.getF_setF_cases hc' with ⟨rfl, rfl⟩ | hc'
    · intro hn
      exfalso
      rcases EmitFacts.getF_setF_self_or (t := S.sc.fa) (a := (base, e, true)) (d := indexDepth) (n := c) with h | h
      · rw [show getF (setF (base, e, true) indexDepth S.sc.fa c) c = none from hn] at h; cases h
      · rw [show getF (setF (base, e, true) indexDepth S.sc.fa c) c = none from hn, hSf, hf] at h; cases h
    · exact (h1 c i hc').fa fun hn ↦ getF_setF_none (a := (base, e, true)) (d := indexDepth) (n := p) hn

theorem astep_plumb1 (X : Ctx) {p : Plumb} (hp : PlOk Ψ Cl p) (st : St) : AStep Ψ Cl st (plumb1 X p st) := by
  cases p with
  | const c k0 k1 =>
    exact (astep_put _ _).trans (astep_setAvail (i := .set c (.lit k0 k1)) (fun _ h2 ↦ hp h2) _)
  | gp c e => exact (astep_put _ _).trans (astep_setAvail (c := c) (i := .set c (.gp e)) (fun _ ↦ trivial) _)
  | selfFp q o =>
    refine AStep.trans (b := put (.deref q 0 o .cell) (put (.deref q 0 0 .fp) (freshW q st))) ?_
      (AStep.keep rfl fun _ h ↦ h)
    exact ((astep_freshW _ _).trans (astep_put _ _)).trans (astep_put _ _)
  | fa src k p => exact astep_emitFa X src k p st

theorem astep_plumbs (X : Ctx) : ∀ (ps : List Plumb), (∀ p ∈ ps, PlOk Ψ Cl p) → ∀ st, AStep Ψ Cl st (plumbs X ps st)
  | [], _, _ => AStep.refl _
  | p :: ps, h, st => (astep_plumb1 X (h p List.mem_cons_self) st).trans
      (astep_plumbs X ps (fun p' hp ↦ h p' (List.mem_cons_of_mem _ hp)) _)

theorem astep_plumbsS (X : Ctx) {ps : List Plumb} (h : ∀ p ∈ ps, PlOk Ψ Cl p) (st : St) :
    AStep Ψ Cl st (plumbsS X ps st) := (astep_plumbs X ps h st).trans (astep_need _ _ _)

theorem astep_emitTail (X : Ctx) (fs : ℕ) (f : FnId) {mid : List Plumb} (hm : ∀ p ∈ mid, PlOk Ψ Cl p)
    (scale nfp en fpc oc : ℕ) (args : List ℕ) (st : St) :
    AStep Ψ Cl st (emitTail X fs f mid scale nfp en fpc oc args st) := by
  unfold emitTail
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans ?_ (astep_put _ _)
  refine AStep.trans (b := storesNext nfp fs 2 args (put (.set en (.entry f)) (plumbs X mid (put (.mul fpc scale nfp)
    (put (.set scale (.gp fs)) (need (fpOk X st.sc fpc && has oc) 60 st)))))) ?_ ?_
  · exact (((((astep_need _ _ _).trans (astep_put _ _)).trans (astep_put _ _)).trans (astep_plumbs X mid hm _)).trans
      (astep_put _ _)).trans (astep_storesNext _ _ _ _ _)
  · dsimp only; cases Nat.beq nfp (Nat.add fs (Nat.add 2 args.length))
    · exact astep_put _ _
    · exact AStep.refl _

end Scope

/-! ## An atom's instructions -/

section Atom

variable {cl : Core.V → ℕ} {rd : Core.Reader} {σ : Core.Val} {Ψ : ℕ → E} {Cl : ℕ → Prop}

/-- An `XOR` over three cells in any order gives the sum in the order a statement names them. -/
theorem perm3_sum {x y z p q r : ℕ} (h : perm3 x y z p q r = true) (he : Ψ z = Ψ x + Ψ y) :
    Ψ r = Ψ p + Ψ q := by
  simp only [perm3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩
  · exact he
  · rw [he, add_comm]
  · rw [he, char2]
  · rw [he, add_comm (Ψ x), char2]
  · rw [he, add_comm, char2]
  · rw [he, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem imm_one : OffsetInstruction.immediateWord 1 0 = 1 := by rw [imm_of_ofBits K.ofBits_one, ofK_one]

/-- **An atom's instructions hold** once its values hold their cells' words: the emitter files a
`SET` of a constant, a sum, a product or an assertion's `1` only of the atom's own values. -/
theorem astep_emitAtomK (X : Ctx) (s : Site) {a : Core.Atom} (hS : Seen cl σ Ψ Cl (atomUses a))
    (ha : a.Holds rd σ) (st : St) : AStep Ψ Cl st (emitAtomK X cl s a st) := by
  have w : ∀ v ∈ atomUses a, 2 ≤ cl v → Cl (cl v) ∧ Ψ (cl v) = σ v := fun v hv h2 ↦
    ⟨(hS v hv h2).1, (hS v hv h2).2.symm⟩
  cases a with
  | const d x =>
    show AStep Ψ Cl st (atConst X cl s d x st)
    refine astep_cond _ (astep_need _ _ _) ((astep_put _ _).trans
      (astep_fileUnless _ (i := .set (cl d) (.lit (limbNat x 0) (limbNat x 1)))
        (fun _ h2 ↦ ?_) _))
    obtain ⟨h1, h3⟩ := w d List.mem_cons_self h2
    exact ⟨h1, h3.trans ((ha : σ d = x).trans (eq_imm_of_limbs rfl rfl))⟩
  | add d x y =>
    show AStep Ψ Cl st (atAdd X cl s d x y st)
    refine astep_cond _ (astep_need _ _ _) ?_
    refine astep_cond _ (astep_put _ _) ((astep_put _ _).trans
      (astep_fileUnless _ (i := .xor (cl x) (cl y) (cl d)) (fun _ hx hy hd ↦ ?_) _))
    obtain ⟨cd, ed⟩ := w d (by simp [atomUses]) hd
    obtain ⟨cx, ex⟩ := w x (by simp [atomUses]) hx
    obtain ⟨cy, ey⟩ := w y (by simp [atomUses]) hy
    exact ⟨cx, cy, cd, by rw [ed, ex, ey]; exact ha⟩
  | mul d x y =>
    show AStep Ψ Cl st (atMul X cl s d x y st)
    refine astep_cond _ (astep_need _ _ _) ?_
    refine astep_cond _ (astep_put _ _) ((astep_put _ _).trans
      (astep_fileUnless _ (i := .mul (cl x) (cl y) (cl d)) (fun _ _ hx hy hd ↦ ?_) _))
    obtain ⟨cd, ed⟩ := w d (by simp [atomUses]) hd
    obtain ⟨cx, ex⟩ := w x (by simp [atomUses]) hx
    obtain ⟨cy, ey⟩ := w y (by simp [atomUses]) hy
    exact ⟨cx, cy, cd, by rw [ed, ex, ey]; exact ha⟩
  | copy d s' =>
    show AStep Ψ Cl st (atCopy X cl s d s' st)
    exact astep_cond _ (AStep.refl _) ((((astep_need _ _ _).trans (astep_put _ _))).trans (astep_copyBnd _ _ _))
  | load d p off =>
    show AStep Ψ Cl st (atLoad X cl s d p off st)
    refine astep_cond _ (astep_need _ _ _) (astep_cond _ ?_ (astep_put _ _))
    split
    · exact astep_put _ _
    · exact astep_push _ _
  | assertEq x y =>
    exact (astep_need _ _ _).trans (astep_put _ _)
  | assertNe x i p =>
    show AStep Ψ Cl st (atAssertNe X cl s x i p st)
    refine AStep.trans ?_ (astep_setAvail (i := .set (cl p) (.lit 1 0)) (fun _ h2 ↦ ?_) _)
    · exact astep_cond _ ((astep_put _ _).trans (astep_put _ _)) ((astep_put _ _).trans (astep_push _ _))
    · obtain ⟨h1, h3⟩ := w p (by simp [atomUses]) h2
      exact ⟨h1, h3.trans (ha.2.trans imm_one.symm)⟩
  | rangeCheck x y t1 t2 k =>
    show AStep Ψ Cl st (atRangeCheck X cl s x y t1 t2 k st)
    refine AStep.trans ?_ (astep_fileRange _ _ _ _)
    refine AStep.trans ?_
      (astep_setAvail (i := .mul (cl y) (cl x) (cl k)) (fun _ _ hy hx hk ↦ ?_) _)
    · exact ((astep_put _ _).trans (astep_put _ _)).trans (astep_put _ _)
    · obtain ⟨ck, ek⟩ := w k (by simp [atomUses]) hk
      obtain ⟨cx, ex⟩ := w x (by simp [atomUses]) hx
      obtain ⟨cy, ey⟩ := w y (by simp [atomUses]) hy
      exact ⟨cy, cx, ck, by rw [ek, ex, ey, ha.2.1, mul_comm]⟩
  | assertInK x y => exact (astep_need _ _ _).trans (astep_put _ _)
  | keccak ins outs iO oO => exact astep_emitKeccak _ _ _ _
  | keccakMode ins outs mode => exact astep_emitKeccak _ _ _ _
  | frameAddr p run =>
    show AStep Ψ Cl st (atFrameAddr X cl s p run st)
    unfold atFrameAddr
    split
    · exact astep_cond _ (astep_fileFa _ _ _ _) (astep_push _ _)
    · exact astep_push _ _
  | hint h => exact astep_hintWK _ _ _
  | touch t p => exact astep_put _ _

end Atom

/-! ## A statement's values named -/

section Names

variable {q : SQ} {cl : Core.V → ℕ} {rd : Core.Reader} {σ : Core.Val}

open ShareW (Ext Ext.refl bitT setT bitT_setT)

theorem vk_plain {u : V} {c : ℕ} (h : vk q u c = true) : u = V.n u.idx := by
  simp only [vk] at h
  cases hv : ShareW.vnOk u
  · rw [hv] at h; cases h
  · exact ShareW.vn_of_ok hv

/-- A name that passes: the verdict before passed, the value plain. -/
theorem nm_ok {u : V} {j : ℕ → Bool} {c : SC} (h : (nm q cl u j c).ok = true) : c.ok = true ∧ u = V.n u.idx := by
  rw [nm_eq] at h
  by_cases hk : bitT c.vn u.idx = true
  · simp only [hk, ↓reduceIte] at h
    by_cases hv : ShareW.vnOk u = true
    · simp only [hv, ↓reduceIte] at h; exact ⟨h, ShareW.vn_of_ok hv⟩
    · simp only [hv] at h; cases h
  · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h <;> simp only [Bool.and_eq_true] at h
    · exact ⟨h.2, vk_plain h.1⟩
    · exact ⟨h.2.2, vk_plain h.1⟩
    · exact ⟨h.2, vk_plain h.1⟩

theorem nm_mono {u : V} {j : ℕ → Bool} {c : SC} (i : ℕ) (h : bitT c.vn i = true) : bitT (nm q cl u j c).vn i = true := by
  rw [nm_eq]
  split_ifs <;> first | exact h | (rw [bitT_setT, h]; rfl)

theorem nm_lk {u : V} {j : ℕ → Bool} {c : SC} : (nm q cl u j c).lk = c.lk := by
  rw [nm_eq]; split_ifs <;> rfl

theorem nmL_ok : ∀ {us : List V} {c : SC}, (nmL q cl us c).ok = true → c.ok = true
  | [], _, h => h
  | _ :: _, _, h => (nm_ok (nmL_ok h)).1

theorem andOk_ok {b : Bool} {c : SC} (h : (andOk b c).ok = true) : c.ok = true ∧ b = true := by
  simpa [andOk] using h

theorem NameOk.nil {st : St} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} (hI : Inv q cl rd σ (st, c) Ψ Cl)
    (hok : c.ok = true) : NameOk q cl rd σ st c c Ψ Cl [] :=
  ⟨Ψ, Cl, Ext.refl, hI, hok, fun _ h ↦ (nomatch h), fun _ h ↦ h, rfl⟩

theorem NameOk.trans {st : St} {c c1 c2 : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} {us vs : List V}
    (h1 : NameOk q cl rd σ st c c1 Ψ Cl us)
    (h2 : ∀ Ψ1 Cl1, Ext Ψ Cl Ψ1 Cl1 → Inv q cl rd σ (st, c1) Ψ1 Cl1 → NameOk q cl rd σ st c1 c2 Ψ1 Cl1 vs) :
    NameOk q cl rd σ st c c2 Ψ Cl (us ++ vs) := by
  obtain ⟨Ψ1, Cl1, x1, I1, ok1, n1, m1, l1⟩ := h1
  obtain ⟨Ψ2, Cl2, x2, I2, -, n2, m2, l2⟩ := h2 Ψ1 Cl1 x1 I1
  refine ⟨Ψ2, Cl2, x1.trans x2, I2, ok1, fun u hu ↦ ?_, fun i h ↦ m2 i (m1 i h), l2.trans l1⟩
  rcases List.mem_append.mp hu with hu | hu
  · exact ⟨m2 _ (n1 u hu).1, (n1 u hu).2⟩
  · exact n2 u hu

/-- One more value named, with no justification. -/
theorem NameOk.nm_no {st : St} {c c1 : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} {us : List V} {u : V}
    (h1 : NameOk q cl rd σ st c c1 Ψ Cl us) (hok : (nm q cl u no c1).ok = true) :
    NameOk q cl rd σ st c (nm q cl u no c1) Ψ Cl (us ++ [u]) :=
  h1.trans fun _ _ _ I ↦ nm_spec I hok fun _ _ h ↦ absurd h (by simp [no])

/-- More values named, with no justification. -/
theorem NameOk.nmL {st : St} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} :
    ∀ {vs us : List V} {c1 : SC}, NameOk q cl rd σ st c c1 Ψ Cl us → (nmL q cl vs c1).ok = true →
      NameOk q cl rd σ st c (nmL q cl vs c1) Ψ Cl (us ++ vs)
  | [], us, _, h1, _ => by rw [List.append_nil]; exact h1
  | v :: vs, us, c1, h1, hok => by
      have e : us ++ v :: vs = (us ++ [v]) ++ vs := by simp
      rw [e]
      exact NameOk.nmL (h1.nm_no (nmL_ok hok)) hok

theorem NameOk.andOk {st : St} {c c1 : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} {us : List V} {b : Bool}
    (h1 : NameOk q cl rd σ st c c1 Ψ Cl us) : NameOk q cl rd σ st c (andOk b c1) Ψ Cl us := by
  obtain ⟨Ψ1, Cl1, x1, I1, ok1, n1, m1, l1⟩ := h1
  exact ⟨Ψ1, Cl1, x1, ⟨I1.vn, I1.pend, I1.stat, I1.av, I1.lk⟩, ok1, n1, m1, l1⟩

theorem statC_spec {c k0 k1 : ℕ} (h : statC q c k0 k1 = true) : getF q.stat c = some (k0, k1) := by
  unfold statC at h
  split at h
  · rename_i a b he
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rw [he, h.1, h.2]
  · cases h

theorem availSet_spec {sc : Scope} {o a b : ℕ} (h : availSet sc o (.lit a b) = true) :
    getF sc.avail o = some (.set o (.lit a b)) := by
  unfold availSet at h
  split at h
  · rename_i o' k' he
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    rw [he, ← h.1, EmitFacts.Imm.beq_eq h.2]
  · cases h

theorem availXor_spec {sc : Scope} {d a b : ℕ} (h : availXor sc d a b = true) :
    ∃ x y z, getF sc.avail d = some (.xor x y z) ∧ perm3 x y z a b d = true := by
  unfold availXor at h
  split at h
  · rename_i x y z he; exact ⟨x, y, z, he, h⟩
  · cases h

theorem availMul_spec {sc : Scope} {d a b : ℕ} (h : availMul sc d a b = true) :
    ∃ x y, getF sc.avail d = some (.mul x y d) ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
  unfold availMul at h
  split at h
  · rename_i x y z he
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h
    obtain ⟨rfl, h⟩ := h
    exact ⟨x, y, he, h⟩
  · cases h

theorem perm3_all {x y z p r t : ℕ} (h : perm3 x y z p r t = true) (P : ℕ → Prop) :
    (P x ∧ P y ∧ P z) ↔ (P p ∧ P r ∧ P t) := by
  simp only [perm3, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ((((⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) |
    ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩) | ⟨⟨rfl, rfl⟩, rfl⟩ <;> tauto

theorem load_unique {p d d' : E} {off : ℕ} (h : LoadHolds rd p off d) (h' : LoadHolds rd p off d') : d = d' :=
  Option.some.inj (h.2.symm.trans h'.2)

/-- A value `w` named on every path in a cell from `2`, plain: its cell claimed, its word. -/
theorem Inv.inV {st : St} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} {w : V} (hI : Inv q cl rd σ (st, c) Ψ Cl)
    (h : inV cl c w = true) (hw : w = V.n w.idx) : 2 ≤ cl w ∧ Cl (cl w) ∧ σ w = Ψ (cl w) := by
  change (bitT c.vn w.idx && Nat.ble 2 (cl w)) = true at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rw [hw] at h ⊢
  exact ⟨h.2, hI.vn _ h.1 h.2⟩

theorem sc_need (b : Bool) (w : ℕ) (st : St) : (need b w st).sc = st.sc := by cases b <;> rfl

theorem fileLd_ok (s : Site) (d p : V) (off : ℕ) (c : SC) : (fileLd q cl s d p off c).ok = c.ok := by
  unfold fileLd
  cases bitN q.lkc (cl d) <;> cases Nat.beq s.form 1 <;> cases (Nat.ble 2 (cl d) && Nat.ble 2 (cl p)) <;> rfl

/-- **A core load filed** holds of the words, its cells claimed. -/
theorem fileLd_inv {st : St} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} (s : Site) {d p : V} {off : ℕ}
    (hI : Inv q cl rd σ (st, c) Ψ Cl) (hd : 2 ≤ cl d → Cl (cl d) ∧ σ d = Ψ (cl d))
    (hp : 2 ≤ cl p → Cl (cl p) ∧ σ p = Ψ (cl p)) (ha : LoadHolds rd (σ p) off (σ d)) :
    Inv q cl rd σ (st, fileLd q cl s d p off c) Ψ Cl := by
  have keep : ∀ c' : SC, c'.vn = c.vn → c'.pend = c.pend → LkOk rd Ψ Cl c'.lk → Inv q cl rd σ (st, c') Ψ Cl :=
    fun c' h1 h2 h3 ↦ ⟨fun i hi ↦ hI.vn i (h1 ▸ hi), fun x hx ↦ h2 ▸ hI.pend x hx, hI.stat, hI.av, h3⟩
  unfold fileLd
  cases bitN q.lkc (cl d)
  · exact hI
  cases Nat.beq s.form 1
  swap
  · exact hI
  cases h2 : (Nat.ble 2 (cl d) && Nat.ble 2 (cl p))
  · exact hI
  refine keep _ rfl rfl fun x l hl e he ↦ ?_
  simp only [Bool.and_eq_true, Nat.ble_eq] at h2
  have hl' : getF (lkAdd c.lk (cl d) (cl p) off) x = some l := hl
  unfold lkAdd at hl'
  cases hk : ShareW.keyable (cl d)
  · rw [hk, Bool.cond_false] at hl'; exact hI.lk x l hl' e he
  rw [hk, Bool.cond_true] at hl'
  rcases EmitFacts.getF_setF_cases hl' with ⟨rfl, rfl⟩ | hl'
  · rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨c1, e1⟩ := hd h2.1
      obtain ⟨c2, e2⟩ := hp h2.2
      exact ⟨c1, c2, by rw [← e1, ← e2]; exact ha⟩
    · cases hg : getF c.lk (cl d) with
      | none => rw [hg] at he; cases he
      | some l0 => rw [hg] at he; exact hI.lk _ l0 hg e he
  · exact hI.lk x l hl' e he

theorem lkHas_spec {lk : Trie (List (ℕ × ℕ))} {d p off : ℕ} (h : lkHas lk d p off = true) :
    ∃ l, getF lk d = some l ∧ (p, off) ∈ l := by
  unfold lkHas at h
  split at h
  · rename_i l hl
    obtain ⟨e, he, h⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨l, hl, by rw [← h.1, ← h.2]; exact he⟩
  · cases h

/-- **An atom's values named**: each holds its cell's word, the justifications sound (the scope's
instructions, the fixed cells, the companion's loads, a copy's other value), a load filed. -/
theorem atomS_spec (X : Ctx) {s : Site} {st1 : St} {a : Core.Atom} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop}
    (hI : Inv q cl rd σ (st1, c) Ψ Cl) (ha : a.Holds rd σ)
    (hok : (atomS q cl s (emitAtomK X cl s a st1) a c).ok = true) :
    ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Inv q cl rd σ (st1, atomS q cl s (emitAtomK X cl s a st1) a c) Ψ' Cl' ∧
      c.ok = true ∧ Seen cl σ Ψ' Cl' (atomUses a) := by
  have fin : ∀ {c' : SC} {us : List V}, NameOk q cl rd σ st1 c c' Ψ Cl us → (∀ v ∈ atomUses a, v ∈ us) →
      ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Inv q cl rd σ (st1, c') Ψ' Cl' ∧ c.ok = true ∧ Seen cl σ Ψ' Cl' (atomUses a) :=
    fun h hu ↦ by
      have ok : c.ok = true := by obtain ⟨_, _, _, _, ok, _⟩ := h; exact ok
      obtain ⟨Ψ', Cl', x, I, S⟩ := h.seen
      exact ⟨Ψ', Cl', x, I, ok, fun v hv ↦ S v (hu v hv)⟩
  /- a form-1 `const`, `add` or `mul` emits nothing: the scope is the plumbing's -/
  have hf1 : ∀ b w, (need b w st1).sc = st1.sc := fun b w ↦ sc_need b w st1
  cases a with
  | const d x =>
    simp only [atomS] at hok ⊢
    refine fin (nm_spec hI hok fun h2 _ hj ↦ ?_) (by simp [atomUses])
    have hx : σ d = OffsetInstruction.immediateWord (limbNat x 0) (limbNat x 1) :=
      (ha : σ d = x).trans (eq_imm_of_limbs rfl rfl)
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hj
    rcases hj with hj | ⟨hf, hj⟩
    · obtain ⟨h1, h3⟩ := hI.stat _ _ _ (statC_spec hj)
      exact ⟨h1, hx.trans h3.symm⟩
    · have e : (emitAtomK X cl s (.const d x) st1).sc = st1.sc := by
        show (atConst X cl s d x st1).sc = _
        unfold atConst; rw [Nat.beq_eq.mpr (Nat.eq_of_beq_eq_true hf)]; exact hf1 _ _
      rw [e] at hj
      obtain ⟨h1, h3⟩ := hI.av _ _ (availSet_spec hj) h2
      exact ⟨h1, hx.trans h3.symm⟩
  | add d x y =>
    simp only [atomS] at hok ⊢
    obtain ⟨o2, hy⟩ := nm_ok hok
    obtain ⟨o1, hx⟩ := nm_ok o2
    refine fin (((nm_spec hI o1 ?_).nm_no o2).nm_no hok) (by simp [atomUses])
    intro h2 _ hj
    simp only [Bool.and_eq_true] at hj
    obtain ⟨⟨⟨hf, ix⟩, iy⟩, hxr⟩ := hj
    obtain ⟨x2, -, ex⟩ := hI.inV ix hx
    obtain ⟨y2, -, ey⟩ := hI.inV iy hy
    have e : (emitAtomK X cl s (.add d x y) st1).sc = st1.sc := by
      show (atAdd X cl s d x y st1).sc = _
      unfold atAdd; rw [hf]; exact hf1 _ _
    rw [e] at hxr
    obtain ⟨x', y', z', he, hp3⟩ := availXor_spec hxr
    have hall := (perm3_all hp3 (fun c ↦ 2 ≤ c)).mpr ⟨x2, y2, h2⟩
    obtain ⟨c1, c2, c3, hsum⟩ := hI.av _ _ he hall.1 hall.2.1 hall.2.2
    refine ⟨((perm3_all hp3 Cl).mp ⟨c1, c2, c3⟩).2.2, ?_⟩
    rw [perm3_sum hp3 hsum, ← ex, ← ey]; exact ha
  | mul d x y =>
    simp only [atomS] at hok ⊢
    obtain ⟨o2, hy⟩ := nm_ok hok
    obtain ⟨o1, hx⟩ := nm_ok o2
    refine fin (((nm_spec hI o1 ?_).nm_no o2).nm_no hok) (by simp [atomUses])
    intro h2 _ hj
    simp only [Bool.and_eq_true] at hj
    obtain ⟨⟨⟨⟨hf, ix⟩, iy⟩, hm⟩, hfa⟩ := hj
    obtain ⟨x2, -, ex⟩ := hI.inV ix hx
    obtain ⟨y2, -, ey⟩ := hI.inV iy hy
    have e : (emitAtomK X cl s (.mul d x y) st1).sc = st1.sc := by
      show (atMul X cl s d x y st1).sc = _
      unfold atMul; rw [hf]; exact hf1 _ _
    rw [e] at hm hfa
    have hfa' : getF st1.sc.fa (cl d) = none := by
      revert hfa; cases getF st1.sc.fa (cl d) <;> simp
    obtain ⟨x', y', he, hxy⟩ := availMul_spec hm
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, -, c3, hp⟩ := hI.av _ _ he hfa' x2 y2 h2
      exact ⟨c3, by rw [hp, ← ex, ← ey]; exact ha⟩
    · obtain ⟨-, -, c3, hp⟩ := hI.av _ _ he hfa' y2 x2 h2
      exact ⟨c3, by rw [hp, ← ex, ← ey, mul_comm]; exact ha⟩
  | copy d s' =>
    simp only [atomS] at hok ⊢
    obtain ⟨o1, hs⟩ := nm_ok hok
    obtain ⟨-, hd⟩ := nm_ok o1
    refine fin ((nm_spec hI o1 ?_).trans fun Ψ1 Cl1 _ I1 ↦ nm_spec I1 hok ?_) (by simp [atomUses])
    · intro h2 _ hj
      simp only [Bool.and_eq_true, Nat.beq_eq] at hj
      obtain ⟨he, hb⟩ := hj
      have := hI.vn s'.idx hb (by rw [← hs, he]; exact h2)
      rw [← hs, he] at this
      exact ⟨this.1, (ha : σ d = σ s').trans this.2⟩
    · intro h2 _ hj
      simp only [Bool.and_eq_true, Nat.beq_eq] at hj
      obtain ⟨he, hb⟩ := hj
      have := I1.vn d.idx (nm_mono d.idx hb) (by rw [← hd, he]; exact h2)
      rw [← hd, he] at this
      exact ⟨this.1, (ha : σ d = σ s').symm.trans this.2⟩
  | load d p off =>
    simp only [atomS] at hok ⊢
    rw [fileLd_ok] at hok
    obtain ⟨o1, hp⟩ := nm_ok hok
    obtain ⟨o0, -⟩ := nm_ok o1
    have N := (nm_spec hI o1 (by
      intro h2 _ hj
      simp only [Bool.and_eq_true] at hj
      obtain ⟨⟨-, ip⟩, hl⟩ := hj
      obtain ⟨-, -, ep⟩ := hI.inV ip hp
      obtain ⟨l, hl, hm⟩ := lkHas_spec hl
      obtain ⟨c1, -, h3⟩ := hI.lk _ l hl _ hm
      have ha' : LoadHolds rd (Ψ (cl p)) off (σ d) := by rw [← ep]; exact ha
      exact ⟨c1, load_unique ha' h3⟩)).nm_no hok
    obtain ⟨Ψ', Cl', x, I, S⟩ := N.seen
    exact ⟨Ψ', Cl', x, fileLd_inv s I (S d (by simp)) (S p (by simp)) ha, o0,
      fun v hv ↦ S v (by simpa [atomUses] using hv)⟩
  | assertEq x y =>
    simp only [atomS] at hok ⊢
    exact fin (((NameOk.nil hI (nm_ok (nm_ok hok).1).1).nm_no (nm_ok hok).1).nm_no hok) (by simp [atomUses])
  | assertNe x i p =>
    simp only [atomS] at hok ⊢
    have o2 := (nm_ok hok).1
    have o1 := (nm_ok o2).1
    exact fin ((((NameOk.nil hI (nm_ok o1).1).nm_no o1).nm_no o2).nm_no hok) (by simp [atomUses])
  | rangeCheck x y t1 t2 k =>
    simp only [atomS] at hok ⊢
    have o3 := (andOk_ok hok).1
    have o2 := (nm_ok o3).1
    have o1 := (nm_ok o2).1
    exact fin ((((NameOk.nil hI (nm_ok o1).1).nm_no o1).nm_no o2).nm_no o3).andOk (by simp [atomUses])
  | assertInK x y =>
    simp only [atomS] at hok ⊢
    exact fin (((NameOk.nil hI (nm_ok (nm_ok hok).1).1).nm_no (nm_ok hok).1).nm_no hok) (by simp [atomUses])
  | keccak ins outs iO oO =>
    simp only [atomS] at hok ⊢
    exact fin (((NameOk.nil hI (nmL_ok (nmL_ok hok))).nmL (nmL_ok hok)).nmL hok) (by simp [atomUses])
  | keccakMode ins outs mode =>
    simp only [atomS] at hok ⊢
    exact fin (((NameOk.nil hI (nmL_ok (nmL_ok hok))).nmL (nmL_ok hok)).nmL hok) (by simp [atomUses])
  | frameAddr p run =>
    simp only [atomS] at hok ⊢
    have o1 := (andOk_ok hok).1
    exact fin ((NameOk.nil hI (nmL_ok o1)).nmL o1).andOk (by simp [atomUses])
  | hint h =>
    simp only [atomS] at hok ⊢
    exact fin ((NameOk.nil hI (nmL_ok hok)).nmL hok) fun v hv ↦ by
      simpa using ShareW.hint_sub hv
  | touch t p =>
    simp only [atomS] at hok ⊢
    have o1 := (andOk_ok hok).1
    exact fin ((NameOk.nil hI (nm_ok o1).1).nm_no o1).andOk (by simp [atomUses])

end Names

/-! ## The verdict along the walk -/

section Mono

variable {q : SQ} {cl : Core.V → ℕ}

theorem chk_ok {s : Site} {c : SC} (h : (chk q s c).ok = true) : siteOk q s = true ∧ chk q s c = c := by
  unfold chk at h ⊢
  cases hs : siteOk q s
  · rw [hs] at h; simp [andOk] at h
  · exact ⟨rfl, rfl⟩

theorem atomS_ok {s : Site} {st' : St} {a : Core.Atom} {c : SC} (h : (atomS q cl s st' a c).ok = true) :
    c.ok = true := by
  cases a <;> simp only [atomS] at h
  case load => rw [fileLd_ok] at h; exact (nm_ok (nm_ok h).1).1
  all_goals first
    | exact (nm_ok h).1
    | exact (nm_ok (nm_ok h).1).1
    | exact (nm_ok (nm_ok (nm_ok h).1).1).1
    | exact (nm_ok (nm_ok (nm_ok (andOk_ok h).1).1).1).1
    | exact nmL_ok (nmL_ok h)
    | exact nmL_ok (andOk_ok h).1
    | exact nmL_ok h
    | exact (nm_ok (andOk_ok h).1).1

theorem stmtS_ok {s : Site} {st' : St} {t : Core.Stmt} {c : SC} (h : (stmtS q cl s st' t c).ok = true) :
    c.ok = true := by
  cases t with
  | atom a => exact atomS_ok h
  | call _ args rets => exact nmL_ok (nmL_ok h)
  | callIf cv _ args => exact (nm_ok (nmL_ok h)).1
  | dispatch x _ args rets => exact (nm_ok (nmL_ok (nmL_ok h))).1
  | ret vs => exact nmL_ok h
  | _ => simp [stmtS, andOk] at h

/-- The companion's hooks at a statement: its site checked, its values named. -/
theorem hooks_stmt (t : Core.Stmt) (st st' : St) (c : SC) :
    (hooks q cl).stmt t st st' c = stmtS q cl (pop st).1 st' t (chk q (pop st).1 c) := rfl

theorem stmt_ok {t : Core.Stmt} {st st' : St} {c : SC} (h : ((hooks q cl).stmt t st st' c).ok = true) :
    c.ok = true := by
  rw [hooks_stmt] at h
  have := chk_ok (stmtS_ok h)
  rw [this.2] at h
  exact stmtS_ok h

variable (X : Ctx) (fs np : ℕ)

/-- A walk whose verdict at its end passes passed at its start. -/
def OkW (r : St × SC → St × SC) : Prop := ∀ p, (r p).2.ok = true → p.2.ok = true

/-- An arms' walk whose verdict at its end passes passed at its start. -/
def OkA (ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → SC → ℕ → St × SC → St × SC) : Prop :=
  ∀ first jn one fpc nx sc0 ent c0 j p, (ra first jn one fpc nx sc0 ent c0 j p).2.ok = true → p.2.ok = true

theorem okW_sIteH (cv : Core.V) (z n : List Core.Stmt) {rz rn : St × SC → St × SC} (hz : OkW rz) (hn : OkW rn) :
    OkW (sIteH (hooks q cl) X cl fs np cv z n rz rn) := by
  intro p
  have hin : ∀ st st2 : St, ((hooks q cl).iteIn cv st st2 p.2).ok = true → p.2.ok = true := fun st st2 h ↦ by
    have h1 := (nm_ok h).1
    exact (chk_ok h1).2 ▸ h1
  unfold sIteH
  rcases pop p.1 with ⟨s, st0⟩
  dsimp only
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only
  all_goals try exact id
  cases n.isEmpty
  · simp only [Bool.cond_false]
    rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only
    all_goals first
      | exact fun h ↦ by have h1 := hz _ h; exact hin p.1 p.1 h1
      | exact fun h ↦ by have h1 := hn _ h; have h2 := hz _ h1; exact hin p.1 p.1 h2
  · exact fun h ↦ by have h1 := hz _ h; exact hin p.1 p.1 h1

theorem okW_sMatchH (x : Core.V) (arms : List (List Core.Stmt))
    {ra : ℕ → ℕ → ℕ → ℕ → List ℕ → Scope → St → SC → ℕ → St × SC → St × SC} (ha : OkA ra) :
    OkW (sMatchH (hooks q cl) X cl fs np x arms ra) := by
  intro p
  have hin : ∀ st st2 : St, ((hooks q cl).matchIn x st st2 p.2).ok = true → p.2.ok = true := fun st st2 h ↦ by
    have h1 := (nm_ok (show (nm q cl x no (chk q (pop st).1 p.2)).ok = true from h)).1
    exact (chk_ok h1).2 ▸ h1
  unfold sMatchH
  rcases pop p.1 with ⟨s, st0⟩
  dsimp only
  rcases matchHead X cl x arms s (plumbsS X s.pre st0) with _ | ⟨jn, fp, one, tJ, st2⟩
  · exact id
  · dsimp only
    cases Nat.beq (Nat.land s.form 1) 1 with
    | false => exact fun h ↦ by have h1 := ha _ _ _ _ _ _ _ _ _ _ h; exact hin p.1 p.1 h1
    | true =>
      rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> dsimp only
      all_goals first | exact id | exact fun h ↦ by have h1 := ha _ _ _ _ _ _ _ _ _ _ h; exact hin p.1 p.1 h1

theorem okW_aConsH (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St) (c0 : SC) (j : ℕ)
    (a : List Core.Stmt) (as : List (List Core.Stmt)) {ra : St × SC → St × SC} {ras : ℕ → St × SC → St × SC}
    (hr : OkW ra) (hs : ∀ j, OkW (ras j)) :
    OkW (aConsH (hooks q cl) X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras) := by
  intro p
  unfold aConsH
  dsimp only
  cases as.isEmpty
  · simp only [Bool.cond_false]; exact fun h ↦ by have h1 := hs _ _ h; have h2 := hr _ h1; exact h2
  · simp only [Bool.cond_true]; exact fun h ↦ by have h2 := hr _ h; exact h2

mutual
theorem okW_walkLH : ∀ ss : List Core.Stmt, OkW (walkLH (hooks q cl) X cl fs np ss)
  | [], _, h => h
  | s :: ss, p, h => by
      have h1 := okW_walkSH s _ (okW_walkLH ss _ h)
      exact h1

theorem okW_walkSH : ∀ s : Core.Stmt, OkW (walkSH (hooks q cl) X cl fs np s)
  | .atom _, _, h => stmt_ok h
  | .ite c z n, p, h => okW_sIteH X fs np c z n (okW_walkLH z) (okW_walkLH n) p h
  | .match_ x arms, p, h => okW_sMatchH X fs np x arms (okW_walkAH arms) p h
  | .call _ _ _, _, h => stmt_ok h
  | .callIf _ _ _, _, h => stmt_ok h
  | .dispatch _ _ _ _, _, h => stmt_ok h
  | .ret _, _, h => stmt_ok h

theorem okW_walkAH : ∀ as : List (List Core.Stmt), OkA (walkAH (hooks q cl) X cl fs np as)
  | [], _, _, _, _, _, _, _, _, _, _, h => h
  | a :: as, first, jn, one, fpc, nx, sc0, ent, c0, j, p, h =>
      okW_aConsH X fs np first jn one fpc nx sc0 ent c0 j a as (okW_walkLH a)
        (fun j ↦ okW_walkAH as first jn one fpc nx sc0 ent c0 j) p h
end

end Mono

/-! ## The walk on a path -/

section Path

variable {q : SQ} {cl : Core.V → ℕ} {rd : Core.Reader} {σ : Core.Val}

open ShareW (Ext Ext.refl bitT bitT_land bitT_lor)

theorem pop_sc (st : St) : (pop st).2.sc = st.sc := by unfold pop; split <;> rfl

theorem chainOk_sc (t : Core.Stmt) (st : St) : (chainOk t st).sc = st.sc := by
  unfold chainOk; split <;> exact sc_need _ _ _

theorem put_sc_set (o : ℕ) (k : Imm) (st : St) : (put (.set o k) st).sc = st.sc := EmitFacts.eff_sc _ _
theorem put_sc_jump (a b c : ℕ) (st : St) : (put (.jump a b c) st).sc = st.sc := EmitFacts.eff_sc _ _

theorem Inv.astep {st st' : St} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} (hI : Inv q cl rd σ (st, c) Ψ Cl)
    (h : AStep Ψ Cl st st') : Inv q cl rd σ (st', c) Ψ Cl := ⟨hI.vn, hI.pend, hI.stat, h hI.av, hI.lk⟩

theorem Inv.sc {st st' : St} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} (hI : Inv q cl rd σ (st, c) Ψ Cl)
    (h : st'.sc = st.sc) : Inv q cl rd σ (st', c) Ψ Cl := hI.astep (AStep.of_sc h)

/-- **A join** has what its path's block `pA` has, its scope and loads the branch point's `p0`. -/
theorem Inv.join {p0 pA out : St × SC} {Ψ0 Ψ' : ℕ → E} {Cl0 Cl' : ℕ → Prop} (h0 : Inv q cl rd σ p0 Ψ0 Cl0)
    (x : Ext Ψ0 Cl0 Ψ' Cl') (hA : Inv q cl rd σ pA Ψ' Cl') (hsc : out.1.sc = p0.1.sc)
    (hvn : ∀ i, bitT out.2.vn i = true → bitT pA.2.vn i = true)
    (hpend : ∀ c, bitT pA.2.pend c = true → bitT out.2.pend c = true) (hlk : out.2.lk = p0.2.lk) :
    Inv q cl rd σ out Ψ' Cl' :=
  ⟨fun i hi h2 ↦ hA.vn i (hvn i hi) h2, fun c hc ↦ hpend c (hA.pend c hc), hA.stat,
    by rw [hsc]; exact h0.av.ext x, by rw [hlk]; exact h0.lk.ext x⟩

/-- `siteOk` tests each pooled constant of the site. -/
theorem siteOk_spec {s : Site} (h : siteOk q s = true) : ∀ p ∈ s.pre ++ s.mid, constOk q p = true := by
  have hc : ∀ ps : List Plumb, constsOk q ps = true → ∀ p ∈ ps, constOk q p = true := fun ps ↦ by
    induction ps with
    | nil => intro _ p hp; cases hp
    | cons p ps ih =>
      intro h' x hx
      have e : constsOk q (p :: ps) = Bool.rec false (constsOk q ps) (constOk q p) := rfl
      rw [e] at h'
      revert h'
      cases hm : constOk q p <;> intro h'
      · cases h'
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact hm
        · exact ih h' x hx
  unfold siteOk at h
  revert h
  cases hp : constsOk q s.pre <;> intro h
  · cases h
  · intro p hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hc _ hp p hm
    · exact hc _ h p hm

/-- A site that passes `siteOk`: its pooled constants' `SET`s hold. -/
theorem plOk_of {st : St} {c : SC} {Ψ : ℕ → E} {Cl : ℕ → Prop} (hI : Inv q cl rd σ (st, c) Ψ Cl) {s : Site}
    (hs : siteOk q s = true) : ∀ p ∈ s.pre ++ s.mid, PlOk Ψ Cl p := fun p hp ↦ by
  have := siteOk_spec hs p hp
  cases p with
  | const c k0 k1 => exact fun _ ↦ hI.stat _ _ _ (statC_spec this)
  | _ => trivial

theorem plOk_pre {Ψ : ℕ → E} {Cl : ℕ → Prop} {s : Site} (h : ∀ p ∈ s.pre ++ s.mid, PlOk Ψ Cl p) :
    ∀ p ∈ s.pre, PlOk Ψ Cl p := fun p hp ↦ h p (List.mem_append_left _ hp)

theorem plOk_mid {Ψ : ℕ → E} {Cl : ℕ → Prop} {s : Site} (h : ∀ p ∈ s.pre ++ s.mid, PlOk Ψ Cl p) :
    ∀ p ∈ s.mid, PlOk Ψ Cl p := fun p hp ↦ h p (List.mem_append_right _ hp)

variable {Ψ : ℕ → E} {Cl : ℕ → Prop} (X : Ctx) (fs np : ℕ)

theorem astep_sCall {st : St} (hpl : ∀ p ∈ (pop st).1.pre ++ (pop st).1.mid, PlOk Ψ Cl p) (f : FnId)
    (args rets : List V) : AStep Ψ Cl st (sCall X cl fs np f args rets st) := by
  unfold sCall
  have h0 : AStep Ψ Cl st (plumbsS X (pop st).1.pre (pop st).2) :=
    (AStep.of_sc (pop_sc st)).trans (astep_plumbsS X (plOk_pre hpl) _)
  revert h0
  rcases pop st with ⟨s, st0⟩
  dsimp only
  intro h0
  split
  · exact h0.trans (((astep_need _ _ _).trans (astep_emitCall _ _ _ _ _ _ _ _)).trans (astep_filePost _ _ _ _))
  · exact h0.trans (astep_push _ _)

theorem astep_sCallIf {st : St} (hpl : ∀ p ∈ (pop st).1.pre ++ (pop st).1.mid, PlOk Ψ Cl p) (c : V) (f : FnId)
    (args : List V) : AStep Ψ Cl st (sCallIf X cl fs np c f args st) := by
  unfold sCallIf
  have h0 : AStep Ψ Cl st (plumbsS X (pop st).1.pre (pop st).2) :=
    (AStep.of_sc (pop_sc st)).trans (astep_plumbsS X (plOk_pre hpl) _)
  have hm := plOk_mid hpl
  revert h0 hm
  rcases pop st with ⟨s, st0⟩
  dsimp only
  intro h0 hm
  split
  · refine astep_cond _ ?_ ?_
    · exact (h0.trans ((astep_need _ _ _).trans (astep_emitCall _ _ _ _ _ _ _ _))).trans (AStep.of_sc rfl)
    · exact h0.trans ((astep_need _ _ _).trans (astep_emitCall _ _ _ _ _ _ _ _))
  · exact (h0.trans ((astep_need _ _ _).trans (astep_emitTail X fs f hm _ _ _ _ _ _ _))).trans (AStep.of_sc rfl)
  · exact h0.trans (astep_push _ _)

theorem astep_sDispatch {st : St} (hpl : ∀ p ∈ (pop st).1.pre ++ (pop st).1.mid, PlOk Ψ Cl p) (x : V)
    (fs' : List FnId) (args rets : List V) : AStep Ψ Cl st (sDispatch X cl fs np x fs' args rets st) := by
  unfold sDispatch
  have h0 : AStep Ψ Cl st (plumbsS X (pop st).1.pre (pop st).2) :=
    (AStep.of_sc (pop_sc st)).trans (astep_plumbsS X (plOk_pre hpl) _)
  revert h0
  rcases pop st with ⟨s, st0⟩
  dsimp only
  intro h0
  split
  · exact h0.trans ((astep_need _ _ _).trans (astep_emitDispatch _ _ _ _ _ _ _ _ _ _ _))
  · exact h0.trans (astep_push _ _)

variable (q cl rd σ) (fin : St)

/-- **A walk `r` passes on the path `o`**: from a pair where the invariant holds, the walk passing
and its emitter state reaching `fin`, the path's values hold their cells' words, and the pair after
holds if the path falls through. -/
def PathOk (r : St × SC → St × SC) (o : Out) : Prop :=
  ∀ p Ψ Cl, (r p).2.ok = true → Grows (r p).1 fin → Inv q cl rd σ p Ψ Cl → (∀ e ∈ o.evs, e.Holds rd σ) →
    ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Seen cl σ Ψ' Cl' (o.evs.flatMap Ev.uses) ∧
      (∀ es vs, o = .ret es vs → Seen cl σ Ψ' Cl' vs) ∧ (∀ es, o = .fall es → Inv q cl rd σ (r p) Ψ' Cl')

variable {q cl rd σ fin}

theorem Inv.withAv {st st1 : St} {c : SC} (hI : Inv q cl rd σ (st1, c) Ψ Cl) (h : AOk Ψ Cl st.sc) :
    Inv q cl rd σ (st, c) Ψ Cl := ⟨hI.vn, hI.pend, hI.stat, h, hI.lk⟩

/-- **A statement that does not branch**: its site checked, its values named (`hn`), the scope
after it holding (`hf`). -/
theorem pathOk_lift {t : Core.Stmt} {f : St → St} {us : List V} {o : Out}
    (hf : ∀ es, o = .fall es → ∀ st Ψ Cl, (∀ p ∈ (pop st).1.pre ++ (pop st).1.mid, PlOk Ψ Cl p) →
      Seen cl σ Ψ Cl us → (∀ e ∈ o.evs, e.Holds rd σ) → AStep Ψ Cl st (f st))
    (hn : ∀ st c Ψ Cl, Inv q cl rd σ (st, c) Ψ Cl → (∀ p ∈ (pop st).1.pre ++ (pop st).1.mid, PlOk Ψ Cl p) →
      (∀ e ∈ o.evs, e.Holds rd σ) → (stmtS q cl (pop st).1 (f st) t c).ok = true →
      ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Inv q cl rd σ (st, stmtS q cl (pop st).1 (f st) t c) Ψ' Cl' ∧
        Seen cl σ Ψ' Cl' us)
    (hu : ∀ v ∈ o.evs.flatMap Ev.uses, v ∈ us) (hr : ∀ es vs, o = .ret es vs → ∀ v ∈ vs, v ∈ us) :
    PathOk q cl rd σ fin (liftH (hooks q cl) t f) o := by
  intro p Ψ Cl hok _ hI he
  have hok' : (stmtS q cl (pop p.1).1 (f p.1) t (chk q (pop p.1).1 p.2)).ok = true := hok
  obtain ⟨hs, e⟩ := chk_ok (stmtS_ok hok')
  rw [e] at hok'
  obtain ⟨Ψ', Cl', x, I, S⟩ := hn p.1 p.2 Ψ Cl hI (plOk_of hI hs) he hok'
  refine ⟨Ψ', Cl', x, fun v hv ↦ S v (hu v hv), fun es vs h v hv ↦ S v (hr es vs h v hv), fun es ho ↦ ?_⟩
  have hc : (liftH (hooks q cl) t f p) = (f p.1, stmtS q cl (pop p.1).1 (f p.1) t p.2) := by
    show (f p.1, stmtS q cl (pop p.1).1 (f p.1) t (chk q (pop p.1).1 p.2)) = _
    rw [e]
  rw [hc]
  exact I.astep (hf es ho p.1 Ψ' Cl' (plOk_of I hs) S he)

theorem pathOk_atom (a : Core.Atom) :
    PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np (.atom a)) (walk1 σ (.atom a)) := by
  have hA : (∀ e ∈ (walk1 σ (.atom a)).evs, e.Holds rd σ) → a.Holds rd σ := fun he ↦ he (.atom a) List.mem_cons_self
  refine pathOk_lift (us := atomUses a) (fun _ _ st Ψ Cl hpl S he ↦ ?_) (fun st c Ψ Cl hI hpl he hok ↦ ?_) ?_
    (fun _ _ h ↦ nomatch h)
  · unfold sAtom
    have h0 : AStep Ψ Cl st (plumbs X (pop st).1.pre (pop st).2) :=
      (AStep.of_sc (pop_sc st)).trans (astep_plumbs X _ (plOk_pre hpl) _)
    revert h0
    rcases pop st with ⟨s, st0⟩
    exact fun h0 ↦ h0.trans (astep_emitAtomK X s S (hA he) _)
  · have h0 : AStep Ψ Cl st (plumbs X (pop st).1.pre (pop st).2) :=
      (AStep.of_sc (pop_sc st)).trans (astep_plumbs X _ (plOk_pre hpl) _)
    have hs : sAtom X cl fs np a st = emitAtomK X cl (pop st).1 a (plumbs X (pop st).1.pre (pop st).2) := by
      unfold sAtom; rcases pop st with ⟨s, st0⟩; rfl
    have hok' : (atomS q cl (pop st).1 (emitAtomK X cl (pop st).1 a (plumbs X (pop st).1.pre (pop st).2)) a c).ok
        = true := by rw [← hs]; exact hok
    obtain ⟨Ψ', Cl', x, I, -, S⟩ := atomS_spec X (hI.astep h0) (hA he) hok'
    refine ⟨Ψ', Cl', x, ?_, S⟩
    show Inv q cl rd σ (st, atomS q cl (pop st).1 (sAtom X cl fs np a st) a c) Ψ' Cl'
    rw [hs]
    exact I.withAv (hI.av.ext x)
  · intro v hv
    simpa [walk1, Out.evs, Ev.uses] using hv

/-- Values named with no justification, from a pair where the invariant holds. -/
theorem nmL_seen {st : St} {c : SC} {us : List V} (hI : Inv q cl rd σ (st, c) Ψ Cl) (hok : (nmL q cl us c).ok = true) :
    ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Inv q cl rd σ (st, nmL q cl us c) Ψ' Cl' ∧ Seen cl σ Ψ' Cl' us := by
  have h := (NameOk.nil hI (nmL_ok hok)).nmL hok
  rw [List.nil_append] at h
  exact h.seen

theorem pathOk_call (f : FnId) (args rets : List V) :
    PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np (.call f args rets)) (walk1 σ (.call f args rets)) :=
  pathOk_lift (us := args ++ rets) (fun _ _ _ _ _ hpl _ _ ↦ astep_sCall X fs np hpl f args rets)
    (fun _ _ _ _ hI _ _ hok ↦ by
      obtain ⟨Ψ1, Cl1, x1, I1, S1⟩ := nmL_seen hI (nmL_ok hok)
      obtain ⟨Ψ2, Cl2, x2, I2, S2⟩ := nmL_seen I1 hok
      exact ⟨Ψ2, Cl2, x1.trans x2, I2, fun v hv ↦ by
        rcases List.mem_append.mp hv with hv | hv
        · exact (S1.ext x2) v hv
        · exact S2 v hv⟩)
    (fun v hv ↦ by simpa [walk1, Out.evs, Ev.uses] using hv) (fun _ _ h ↦ nomatch h)

theorem pathOk_callIf (c : V) (f : FnId) (args : List V) :
    PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np (.callIf c f args)) (walk1 σ (.callIf c f args)) :=
  pathOk_lift (us := c :: args) (fun _ _ _ _ _ hpl _ _ ↦ astep_sCallIf X fs np hpl c f args)
    (fun _ _ _ _ hI _ _ hok ↦ by
      have h := ((NameOk.nil hI (nm_ok (nmL_ok hok)).1).nm_no (nmL_ok hok)).nmL hok
      exact h.seen)
    (fun v hv ↦ by
      have hw : walk1 σ (.callIf c f args) = .fall [.inK c, if σ c = 0 then .skip f args else .call f args []] := rfl
      rw [hw] at hv
      by_cases hc : σ c = 0 <;> simp [hc, Out.evs, Ev.uses] at hv ⊢ <;> tauto)
    (fun _ _ h ↦ nomatch h)

theorem pathOk_dispatch (x : V) (fs' : List FnId) (args rets : List V) :
    PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np (.dispatch x fs' args rets))
      (walk1 σ (.dispatch x fs' args rets)) := by
  refine pathOk_lift (us := x :: (args ++ rets)) (fun _ _ _ _ _ hpl _ _ ↦ astep_sDispatch X fs np hpl x fs' args rets)
    (fun _ _ _ _ hI _ _ hok ↦ by
      have h := (((NameOk.nil hI (nm_ok (nmL_ok (nmL_ok hok))).1).nm_no (nmL_ok (nmL_ok hok))).nmL
        (nmL_ok hok)).nmL hok
      obtain ⟨Ψ', Cl', x', I, S⟩ := h.seen
      exact ⟨Ψ', Cl', x', I, fun v hv ↦ S v (by simpa using hv)⟩) (fun v hv ↦ ?_) ?_
  · rcases ShareW.pick_out (σ := σ) (x := x) (args := args) (rets := rets) fs' 0 with hp | ⟨f, hp⟩
    · rw [show walk1 σ (.dispatch x fs' args rets) = pick σ x args rets 0 fs' from rfl, hp] at hv
      simp [Out.evs] at hv
    · rw [show walk1 σ (.dispatch x fs' args rets) = pick σ x args rets 0 fs' from rfl, hp] at hv
      simp [Out.evs, Ev.uses] at hv ⊢; tauto
  · intro es vs h
    rcases ShareW.pick_out (σ := σ) (x := x) (args := args) (rets := rets) fs' 0 with hp | ⟨f, hp⟩ <;>
      rw [show walk1 σ (.dispatch x fs' args rets) = pick σ x args rets 0 fs' from rfl, hp] at h <;> cases h

theorem pathOk_ret (vs : List V) :
    PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np (.ret vs)) (walk1 σ (.ret vs)) :=
  pathOk_lift (us := vs) (fun _ h ↦ nomatch h) (fun _ _ _ _ hI _ _ hok ↦ nmL_seen hI hok)
    (fun v hv ↦ by simp [walk1, Out.evs] at hv) (fun _ _ h v hv ↦ by cases h; exact hv)

theorem grows_walkLH (ss : List Core.Stmt) (p : St × SC) : Grows p.1 (walkLH (hooks q cl) X cl fs np ss p).1 := by
  rw [walkLH_fst]; exact (adv_walkL X cl fs np ss p.1).gr

theorem pathOk_nil : PathOk q cl rd σ fin (walkLH (hooks q cl) X cl fs np []) (walk σ []) := by
  intro p Ψ Cl _ _ hI _
  refine ⟨Ψ, Cl, Ext.refl, fun _ h ↦ (by simp [walk, Out.evs] at h), fun _ _ h ↦ (by cases h), fun _ _ ↦ ?_⟩
  exact hI.sc ((sc_need _ _ _).trans (sc_need _ _ _))

/-- A block after a statement on the path. -/
theorem pathOk_cons {s : Core.Stmt} {ss : List Core.Stmt}
    (h1 : PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np s) (walk1 σ s))
    (h2 : PathOk q cl rd σ fin (walkLH (hooks q cl) X cl fs np ss) (walk σ ss)) :
    PathOk q cl rd σ fin (walkLH (hooks q cl) X cl fs np (s :: ss)) (walk σ (s :: ss)) := by
  intro p Ψ Cl hok hg hI he
  set p' : St × SC := (chainOk s p.1, p.2) with hp'
  have e : walkLH (hooks q cl) X cl fs np (s :: ss) p =
      walkLH (hooks q cl) X cl fs np ss (walkSH (hooks q cl) X cl fs np s p') := by
    show walkLH (hooks q cl) X cl fs np ss (walkSH (hooks q cl) X cl fs np s
      (chainOk s (Emit.forceS p.1), p.2)) = _
    rw [Emit.forceS_eq]
  rw [e] at hok hg ⊢
  have hI' : Inv q cl rd σ p' Ψ Cl := hI.sc (chainOk_sc s p.1)
  have ok1 := okW_walkLH X fs np ss _ hok
  have g1 := (grows_walkLH X fs np ss _).trans hg
  rw [show walk σ (s :: ss) = (walk1 σ s).seq (walk σ ss) from rfl] at he ⊢
  rcases ho : walk1 σ s with e1 | ⟨e1, v1⟩ | _
  · rcases hw : walk σ ss with e2 | ⟨e2, v2⟩ | _
    · rw [ho, hw] at he
      simp only [Out.seq, Out.pre, Out.evs, List.mem_append] at he
      obtain ⟨Ψ1, Cl1, x1, S1, -, I1⟩ := h1 p' Ψ Cl ok1 g1 hI' (by rw [ho]; exact fun e h ↦ he e (.inl h))
      obtain ⟨Ψ2, Cl2, x2, S2, -, I2⟩ := h2 _ Ψ1 Cl1 hok hg (I1 e1 ho) (by rw [hw]; exact fun e h ↦ he e (.inr h))
      rw [ho] at S1; rw [hw] at S2 I2
      refine ⟨Ψ2, Cl2, x1.trans x2, fun v hv ↦ ?_, fun _ _ h ↦ (by cases h), fun _ _ ↦ I2 e2 rfl⟩
      simp only [Out.seq, Out.pre, Out.evs, List.flatMap_append, List.mem_append] at hv
      rcases hv with hv | hv
      · exact S1.ext x2 v hv
      · exact S2 v hv
    · rw [ho, hw] at he
      simp only [Out.seq, Out.pre, Out.evs, List.mem_append] at he
      obtain ⟨Ψ1, Cl1, x1, S1, -, I1⟩ := h1 p' Ψ Cl ok1 g1 hI' (by rw [ho]; exact fun e h ↦ he e (.inl h))
      obtain ⟨Ψ2, Cl2, x2, S2, R2, -⟩ := h2 _ Ψ1 Cl1 hok hg (I1 e1 ho) (by rw [hw]; exact fun e h ↦ he e (.inr h))
      rw [ho] at S1; rw [hw] at S2 R2
      refine ⟨Ψ2, Cl2, x1.trans x2, fun v hv ↦ ?_, fun es vs h ↦ ?_, fun _ h ↦ nomatch h⟩
      · simp only [Out.seq, Out.pre, Out.evs, List.flatMap_append, List.mem_append] at hv
        rcases hv with hv | hv
        · exact S1.ext x2 v hv
        · exact S2 v hv
      · simp only [Out.seq, Out.pre, Out.ret.injEq] at h
        rw [← h.2]; exact R2 e2 v2 rfl
    · exact ⟨Ψ, Cl, Ext.refl, fun _ h ↦ by simp [Out.seq, Out.pre, Out.evs] at h, fun _ _ h ↦ by
        simp [Out.seq, Out.pre] at h, fun _ h ↦ by simp [Out.seq, Out.pre] at h⟩
  · rw [ho] at he
    obtain ⟨Ψ1, Cl1, x1, S1, R1, -⟩ := h1 p' Ψ Cl ok1 g1 hI' (by rw [ho]; exact he)
    rw [ho] at S1 R1
    exact ⟨Ψ1, Cl1, x1, S1, fun es vs h ↦ by cases h; exact R1 _ _ rfl, fun _ h ↦ nomatch h⟩
  · exact ⟨Ψ, Cl, Ext.refl, fun _ h ↦ by simp [Out.seq, Out.evs] at h, fun _ _ h ↦ (by cases h),
      fun _ h ↦ nomatch h⟩

/-- The block a branch's path takes, after its condition named: what it gives, joined. -/
theorem pre_inK {r : St × SC → St × SC} {o : Out} {pB out : St × SC} {Ψ Ψ1 : ℕ → E} {Cl Cl1 : ℕ → Prop}
    {cv : V} (hr : PathOk q cl rd σ fin r o) (x1 : Ext Ψ Cl Ψ1 Cl1) (hI1 : Inv q cl rd σ pB Ψ1 Cl1)
    (hS : Seen cl σ Ψ1 Cl1 [cv]) (hok : (r pB).2.ok = true) (hg : Grows (r pB).1 fin)
    (hev : ∀ e ∈ (o.pre [.inK cv]).evs, e.Holds rd σ)
    (hj : ∀ Ψ' Cl', Ext Ψ1 Cl1 Ψ' Cl' → Inv q cl rd σ (r pB) Ψ' Cl' → Inv q cl rd σ out Ψ' Cl') :
    ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Seen cl σ Ψ' Cl' ((o.pre [.inK cv]).evs.flatMap Ev.uses) ∧
      (∀ es vs, o.pre [.inK cv] = .ret es vs → Seen cl σ Ψ' Cl' vs) ∧
      (∀ es, o.pre [.inK cv] = .fall es → Inv q cl rd σ out Ψ' Cl') := by
  rcases o with e2 | ⟨e2, v2⟩ | _
  · obtain ⟨Ψ2, Cl2, x2, S2, -, I2⟩ := hr pB Ψ1 Cl1 hok hg hI1 fun e hm ↦ hev e (List.mem_cons_of_mem _ hm)
    refine ⟨Ψ2, Cl2, x1.trans x2, fun v hv ↦ ?_, fun _ _ h ↦ (by cases h), fun _ _ ↦ hj _ _ x2 (I2 e2 rfl)⟩
    rcases ShareW.uses_inK hv with rfl | hv
    · exact (hS.ext x2) v List.mem_cons_self
    · exact S2 v hv
  · obtain ⟨Ψ2, Cl2, x2, S2, R2, -⟩ := hr pB Ψ1 Cl1 hok hg hI1 fun e hm ↦ hev e (List.mem_cons_of_mem _ hm)
    refine ⟨Ψ2, Cl2, x1.trans x2, fun v hv ↦ ?_, fun es vs h ↦ ?_, fun _ h ↦ nomatch h⟩
    · rcases ShareW.uses_inK hv with rfl | hv
      · exact (hS.ext x2) v List.mem_cons_self
      · exact S2 v hv
    · simp only [Out.pre, Out.ret.injEq] at h
      rw [← h.2]; exact R2 e2 v2 rfl
  · exact ⟨Ψ, Cl, Ext.refl, fun _ h ↦ by simp [Out.pre, Out.evs] at h, fun _ _ h ↦ (by cases h),
      fun _ h ↦ nomatch h⟩

theorem pathOk_id : PathOk q cl rd σ fin (fun p ↦ p) (.fall []) :=
  fun _ Ψ Cl _ _ hI _ ↦ ⟨Ψ, Cl, Ext.refl, fun _ h ↦ (by simp [Out.evs] at h), fun _ _ h ↦ (by cases h), fun _ _ ↦ hI⟩

/-- **A branch**: its site checked, its condition named, then the block the path takes, joined at
the branch point's scope and loads. -/
theorem pathOk_ite (hnf : NoFail fin) (cv : V) (z n : List Core.Stmt)
    (hz : PathOk q cl rd σ fin (walkLH (hooks q cl) X cl fs np z) (walk σ z))
    (hn : PathOk q cl rd σ fin (walkLH (hooks q cl) X cl fs np n) (walk σ n)) :
    PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np (.ite cv z n)) (walk1 σ (.ite cv z n)) := by
  intro p Ψ Cl
  have hw : walk1 σ (.ite cv z n) = (if σ cv = 0 then walk σ z else walk σ n).pre [.inK cv] := rfl
  rw [hw]
  have hzok := okW_walkLH (q := q) (cl := cl) X fs np z
  have hnok := okW_walkLH (q := q) (cl := cl) X fs np n
  have e : walkSH (hooks q cl) X cl fs np (.ite cv z n) p = sIteH (hooks q cl) X cl fs np cv z n
      (walkLH (hooks q cl) X cl fs np z) (walkLH (hooks q cl) X cl fs np n) p := rfl
  rw [e]
  /- the header: its site checked, its plumbing's scope holding, `cv` named -/
  have head : ∀ st2 : St, st2.sc = (plumbsS X (pop p.1).1.pre (pop p.1).2).sc →
      ((hooks q cl).iteIn cv p.1 st2 p.2).ok = true → Inv q cl rd σ p Ψ Cl →
      ∃ Ψ1 Cl1, Ext Ψ Cl Ψ1 Cl1 ∧ Inv q cl rd σ (open1 st2, (hooks q cl).iteIn cv p.1 st2 p.2) Ψ1 Cl1 ∧
        Seen cl σ Ψ1 Cl1 [cv] := fun st2 h2 hok hI ↦ by
    have hok' : (nm q cl cv no (chk q (pop p.1).1 p.2)).ok = true := hok
    obtain ⟨hs, ec⟩ := chk_ok (nm_ok hok').1
    have I1 : Inv q cl rd σ (open1 st2, p.2) Ψ Cl :=
      ((hI.sc (pop_sc p.1)).astep (astep_plumbsS X (plOk_pre (plOk_of hI hs)) _)).sc h2
    rw [ec] at hok'
    have N := nm_spec I1 hok' fun _ _ h ↦ absurd h (by simp [no])
    obtain ⟨Ψ1, Cl1, x1, IH, S1⟩ := N.seen
    refine ⟨Ψ1, Cl1, x1, ?_, S1⟩
    show Inv q cl rd σ (open1 st2, nm q cl cv no (chk q (pop p.1).1 p.2)) Ψ1 Cl1
    rw [ec]; exact IH
  unfold sIteH
  generalize hpp : pop p.1 = pp at head
  rcases pp with ⟨s, st0⟩
  dsimp only at head ⊢
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only
  all_goals try exact fun _ hg ↦ absurd (push_fail_false hg hnf) id
  have hst2 : ∀ st1 : St, (put (.jump (cl cv) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1))).sc =
      st1.sc := fun st1 ↦ (put_sc_jump _ _ _ _).trans ((put_sc_set _ _ _).trans (sc_need _ _ _))
  have land_r : ∀ a b i, bitT (Nat.land a b) i = true → bitT b i = true := fun a b i h ↦ by
    rw [bitT_land, Bool.and_eq_true] at h; exact h.2
  have land_l : ∀ a b i, bitT (Nat.land a b) i = true → bitT a i = true := fun a b i h ↦ by
    rw [bitT_land, Bool.and_eq_true] at h; exact h.1
  have lor_r : ∀ a b i, bitT b i = true → bitT (Nat.lor a b) i = true := fun a b i h ↦ by
    rw [bitT_lor, h, Bool.or_true]
  have lor_l : ∀ a b i, bitT a i = true → bitT (Nat.lor a b) i = true := fun a b i h ↦ by
    rw [bitT_lor, h, Bool.true_or]
  rcases n with _ | ⟨n0, n'⟩
  · /- no nonzero block: the join is at `tB` -/
    simp only [List.isEmpty_nil, Bool.cond_true]
    intro hok hg hI he
    have oA := hok
    have oH := hzok _ oA
    obtain ⟨Ψ1, Cl1, x1, IH, S1⟩ := head _ (hst2 _) oH hI
    have gA := (adv_nest _ _).gr.trans ((grows_need _ _ _).trans ((Keeps.grows ⟨rfl, rfl⟩).trans hg))
    by_cases hc : σ cv = 0
    · simp only [hc, ↓reduceIte] at he ⊢
      exact pre_inK hz x1 IH S1 oA gA he fun Ψ' Cl' x hA ↦ Inv.join IH x hA (hst2 (plumbsS X s.pre st0)).symm
        (fun i h ↦ land_r _ _ i h) (fun c h ↦ lor_r _ _ c h) rfl
    · simp only [hc, ↓reduceIte] at he ⊢
      exact pre_inK pathOk_id x1 IH S1 oH ((grows_walkLH X fs np z _).trans gA) he fun Ψ' Cl' x hA ↦
        Inv.join IH x hA (hst2 (plumbsS X s.pre st0)).symm (fun i h ↦ land_l _ _ i h) (fun c h ↦ lor_l _ _ c h) rfl
  · simp only [List.isEmpty_cons, Bool.cond_false]
    rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only
    all_goals try exact fun _ hg ↦ absurd (push_fail_false hg hnf) id
    set st1 := plumbsS X s.pre st0 with hst1
    set st2 := put (.jump (cl cv) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) with hst2d
    set cH := (hooks q cl).iteIn cv p.1 st2 p.2 with hcH
    set qA := walkLH (hooks q cl) X cl fs np z (open1 st2, cH) with hqA
    set sA' := put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 (nest st2 qA.1)))
      with hsA'
    set sF := fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') with hsF
    set cE := (hooks q cl).iteElse (nest st2 qA.1) sA' cH qA.2 with hcE
    set qB := walkLH (hooks q cl) X cl fs np (n0 :: n') (open1 sF, cE) with hqB
    intro hok hg hI he
    have oB : qB.2.ok = true := hok
    have oA : qA.2.ok = true := hnok (open1 sF, cE) oB
    have oH : (open1 st2, cH).2.ok = true := hzok (open1 st2, cH) oA
    obtain ⟨Ψ1, Cl1, x1, IH, S1⟩ := head st2 (hst2 _) oH hI
    have gB : Grows qB.1 fin := (adv_nest _ _).gr.trans ((grows_need _ _ _).trans ((Keeps.grows ⟨rfl, rfl⟩).trans hg))
    have gF : Grows sF fin := (adv_open1 _).gr.trans ((grows_walkLH X fs np (n0 :: n') _).trans gB)
    have gA : Grows qA.1 fin := (adv_nest _ _).gr.trans ((grows_need _ _ _).trans ((grows_put _ _).trans
      ((grows_put _ _).trans ((grows_need _ _ _).trans ((Keeps.grows ⟨rfl, rfl⟩).trans gF)))))
    have IE : Inv q cl rd σ (open1 sF, cE) Ψ1 Cl1 :=
      Inv.join IH Ext.refl IH (hst2 st1).symm (fun _ h ↦ h) (fun _ h ↦ h) rfl
    by_cases hc : σ cv = 0
    · simp only [hc, ↓reduceIte] at he ⊢
      exact pre_inK hz x1 IH S1 oA gA he fun Ψ' Cl' x hA ↦ Inv.join IH x hA (hst2 (plumbsS X s.pre st0)).symm
        (fun i h ↦ land_l _ _ i h) (fun c h ↦ lor_l _ _ c h) rfl
    · simp only [hc, ↓reduceIte] at he ⊢
      exact pre_inK hn x1 IE S1 oB gB he fun Ψ' Cl' x hA ↦ Inv.join IH x hA (hst2 (plumbsS X s.pre st0)).symm
        (fun i h ↦ land_r _ _ i h) (fun c h ↦ lor_r _ _ c h) rfl

variable (q cl rd σ fin) in
/-- What a `match`'s running companion keeps on a path: its values named hold their cells' words,
its claimed cells are in `pend`. -/
def RunInv (c : SC) (Ψ : ℕ → E) (Cl : ℕ → Prop) : Prop :=
  (∀ i, bitT c.vn i = true → 2 ≤ cl (V.n i) → Cl (cl (V.n i)) ∧ σ (V.n i) = Ψ (cl (V.n i))) ∧
    ∀ x, Cl x → bitT c.pend x = true

variable (q cl rd σ fin) in
/-- **What a `match`'s arms' walk gives**, from the header's companion `c0` (its invariant holding at
the header's scope `sc0`) and a running companion `r`: the running companion after keeps what `r`
keeps, once an arm passed (`top` false); on the path's arm, the path's values hold their cells'
words and the running companion after keeps the arm's. -/
def ArmsOk (as : List (List Core.Stmt)) : Prop :=
  ∀ first jn one fpc nx sc0 ent c0 (xv : V) k st r Ψ0 Cl0,
    (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0 k (st, r)).2.ok = true →
    Grows (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0 k (st, r)).1 fin →
    (∀ st' : St, st'.sc = sc0 → Inv q cl rd σ (st', c0) Ψ0 Cl0) →
    (∀ Ψ' Cl', Ext Ψ0 Cl0 Ψ' Cl' → r.top = false → RunInv cl σ r Ψ' Cl' →
      RunInv cl σ (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0 k (st, r)).2 Ψ' Cl') ∧
    ((∀ e ∈ (walkArms σ xv k as).evs, e.Holds rd σ) → ∃ Ψ' Cl', Ext Ψ0 Cl0 Ψ' Cl' ∧
      Seen cl σ Ψ' Cl' ((walkArms σ xv k as).evs.flatMap Ev.uses) ∧
      (∀ es vs, walkArms σ xv k as = .ret es vs → Seen cl σ Ψ' Cl' vs) ∧
      (∀ es, walkArms σ xv k as = .fall es →
        RunInv cl σ (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0 k (st, r)).2 Ψ' Cl'))

theorem armsOk_nil : ArmsOk q cl rd σ X fs np fin [] := by
  intro first jn one fpc nx sc0 ent c0 xv k st r Ψ0 Cl0 _ _ _
  refine ⟨fun _ _ _ _ h ↦ h, fun _ ↦ ⟨Ψ0, Cl0, Ext.refl, fun _ h ↦ ?_, fun _ _ h ↦ (by cases h),
    fun _ h ↦ (by cases h)⟩⟩
  simp [walkArms, Out.evs] at h

/-- After an arm: the running companion keeps the arm's on the path, and keeps the running one's
after. -/
theorem runInv_armOut {sA sJ : St} {c0 r a : SC} {Ψ' : ℕ → E} {Cl' : ℕ → Prop} (ha : RunInv cl σ a Ψ' Cl') :
    RunInv cl σ ((hooks q cl).armOut sA sJ c0 r a) Ψ' Cl' := by
  refine ⟨fun i hi h2 ↦ ha.1 i ?_ h2, fun x hx ↦ ?_⟩
  · change bitT (bif r.top then a.vn else Nat.land r.vn a.vn) i = true at hi
    cases ht : r.top
    · rw [ht, Bool.cond_false, bitT_land, Bool.and_eq_true] at hi; exact hi.2
    · rwa [ht, Bool.cond_true] at hi
  · change bitT (Nat.lor r.pend a.pend) x = true
    rw [bitT_lor, ha.2 x hx, Bool.or_true]

theorem runInv_armOut' {sA sJ : St} {c0 r a : SC} {Ψ' : ℕ → E} {Cl' : ℕ → Prop} (hr : r.top = false)
    (h : RunInv cl σ r Ψ' Cl') : RunInv cl σ ((hooks q cl).armOut sA sJ c0 r a) Ψ' Cl' := by
  refine ⟨fun i hi h2 ↦ h.1 i ?_ h2, fun x hx ↦ ?_⟩
  · change bitT (bif r.top then a.vn else Nat.land r.vn a.vn) i = true at hi
    rw [hr, Bool.cond_false, bitT_land, Bool.and_eq_true] at hi; exact hi.1
  · change bitT (Nat.lor r.pend a.pend) x = true
    rw [bitT_lor, h.2 x hx, Bool.true_or]

variable (q cl rd σ fin) in
/-- What the arms after an arm give, as a function `ras` of the pair past its closing jump (the
next arms' walk, `ArmsOk` at its index). -/
def RestOk (ent : St) (sc0 : Scope) (c0 : SC) (xv : V) (k : ℕ) (as : List (List Core.Stmt))
    (ras : St × SC → St × SC) : Prop :=
  (∀ p, (ras p).2.ok = true → p.2.ok = true) ∧ (∀ p, MayLe ent p.1 → Grows p.1 (ras p).1) ∧
  ∀ st r Ψ0 Cl0, (ras (st, r)).2.ok = true → Grows (ras (st, r)).1 fin →
    (∀ st' : St, st'.sc = sc0 → Inv q cl rd σ (st', c0) Ψ0 Cl0) →
    (∀ Ψ' Cl', Ext Ψ0 Cl0 Ψ' Cl' → r.top = false → RunInv cl σ r Ψ' Cl' → RunInv cl σ (ras (st, r)).2 Ψ' Cl') ∧
    ((∀ e ∈ (walkArms σ xv k as).evs, e.Holds rd σ) → ∃ Ψ' Cl', Ext Ψ0 Cl0 Ψ' Cl' ∧
      Seen cl σ Ψ' Cl' ((walkArms σ xv k as).evs.flatMap Ev.uses) ∧
      (∀ es vs, walkArms σ xv k as = .ret es vs → Seen cl σ Ψ' Cl' vs) ∧
      (∀ es, walkArms σ xv k as = .fall es → RunInv cl σ (ras (st, r)).2 Ψ' Cl'))

/-- **An arm and the arms after it**, over the arm's walk `ra` and the next arms' `ras`, the state
`sJ` past the arm's closing jump given (`aConsH`'s cases). -/
theorem arms_step (ra ras : St × SC → St × SC) {a : List Core.Stmt} {as : List (List Core.Stmt)}
    {sc0 : Scope} {ent : St} {c0 : SC} {xv : V} {k : ℕ} {sF sJ : St} {r : SC} {Ψ0 : ℕ → E} {Cl0 : ℕ → Prop}
    {o1 : St} {o2 : SC} (ha : PathOk q cl rd σ fin ra (walk σ a))
    (hadv : ∀ p, Adv p.1 (ra p).1) (hsF : sF.sc = sc0) (hsFm : sF.may = ent.may)
    (hJ : Adv (nest sF (ra (open1 sF, (hooks q cl).armIn c0 r)).1) sJ)
    (hout : (as = [] ∧ o1 = sJ ∧ o2 = (hooks q cl).armOut (nest sF (ra (open1 sF, (hooks q cl).armIn c0 r)).1) sJ c0 r
        (ra (open1 sF, (hooks q cl).armIn c0 r)).2) ∨
      (RestOk q cl rd σ fin ent sc0 c0 xv (k + 1) as ras ∧
        o2 = (ras (sJ, (hooks q cl).armOut (nest sF (ra (open1 sF, (hooks q cl).armIn c0 r)).1) sJ c0 r
          (ra (open1 sF, (hooks q cl).armIn c0 r)).2)).2 ∧
        Grows (ras (sJ, (hooks q cl).armOut (nest sF (ra (open1 sF, (hooks q cl).armIn c0 r)).1) sJ c0 r
          (ra (open1 sF, (hooks q cl).armIn c0 r)).2)).1 o1))
    (hok : o2.ok = true) (hg : Grows o1 fin)
    (hh : ∀ st' : St, st'.sc = sc0 → Inv q cl rd σ (st', c0) Ψ0 Cl0) :
    (∀ Ψ' Cl', Ext Ψ0 Cl0 Ψ' Cl' → r.top = false → RunInv cl σ r Ψ' Cl' → RunInv cl σ o2 Ψ' Cl') ∧
    ((∀ e ∈ (walkArms σ xv k (a :: as)).evs, e.Holds rd σ) → ∃ Ψ' Cl', Ext Ψ0 Cl0 Ψ' Cl' ∧
      Seen cl σ Ψ' Cl' ((walkArms σ xv k (a :: as)).evs.flatMap Ev.uses) ∧
      (∀ es vs, walkArms σ xv k (a :: as) = .ret es vs → Seen cl σ Ψ' Cl' vs) ∧
      (∀ es, walkArms σ xv k (a :: as) = .fall es → RunInv cl σ o2 Ψ' Cl')) := by
  set qA := ra (open1 sF, (hooks q cl).armIn c0 r) with hqA
  set cO := (hooks q cl).armOut (nest sF qA.1) sJ c0 r qA.2 with hcO
  have gJ : Grows qA.1 sJ := (adv_nest sF qA.1).gr.trans hJ.gr
  have hm : MayLe ent sJ := fun c hc ↦ hJ.may c ((adv_nest sF qA.1).may c ((hadv _).may c ((adv_open1 sF).may c
    (by rw [hsFm]; exact hc))))
  have hwa : walkArms σ xv k (a :: as) = if σ xv = ofK (addressOfIndex k) then walk σ a else
    walkArms σ xv (k + 1) as := rfl
  have entry : Inv q cl rd σ (open1 sF, (hooks q cl).armIn c0 r) Ψ0 Cl0 := by
    have I := hh (open1 sF) hsF
    exact ⟨I.vn, I.pend, I.stat, I.av, I.lk⟩
  rcases hout with ⟨rfl, h1, h2⟩ | ⟨⟨rok, rg, has⟩, e2, gR'⟩
  · rw [h1] at hg; rw [h2] at hok ⊢
    have gA : Grows qA.1 fin := gJ.trans hg
    refine ⟨fun Ψ' Cl' _ hr h ↦ runInv_armOut' (q := q) (sA := nest sF qA.1) (sJ := sJ) hr h, fun he ↦ ?_⟩
    rw [hwa] at he ⊢
    by_cases hx : σ xv = ofK (addressOfIndex k)
    · simp only [hx, ↓reduceIte] at he ⊢
      obtain ⟨Ψ', Cl', x, S, R, I⟩ := ha _ Ψ0 Cl0 hok gA entry he
      exact ⟨Ψ', Cl', x, S, R, fun es hf ↦ runInv_armOut (q := q) ⟨(I es hf).vn, (I es hf).pend⟩⟩
    · simp only [hx, ↓reduceIte] at he ⊢
      exact ⟨Ψ0, Cl0, Ext.refl, fun _ h ↦ by simp [walkArms, Out.evs] at h, fun _ _ h ↦ (by cases h),
        fun _ h ↦ (by cases h)⟩
  · rw [e2] at hok ⊢
    have ok1 : cO.ok = true := rok (sJ, cO) hok
    have gR := gR'.trans hg
    have gA : Grows qA.1 fin := gJ.trans ((rg (sJ, cO) hm).trans gR)
    have IH := has sJ cO Ψ0 Cl0 hok gR hh
    refine ⟨fun Ψ' Cl' x hr h ↦ IH.1 Ψ' Cl' x rfl (runInv_armOut' hr h), fun he ↦ ?_⟩
    rw [hwa] at he ⊢
    by_cases hx : σ xv = ofK (addressOfIndex k)
    · simp only [hx, ↓reduceIte] at he ⊢
      obtain ⟨Ψ', Cl', x, S, R, I⟩ := ha _ Ψ0 Cl0 ok1 gA entry he
      exact ⟨Ψ', Cl', x, S, R, fun es hf ↦ IH.1 Ψ' Cl' x rfl (runInv_armOut (q := q) ⟨(I es hf).vn, (I es hf).pend⟩)⟩
    · simp only [hx, ↓reduceIte] at he ⊢
      exact IH.2 he

/-- The state an arm starts from (`aConsH`'s `sF`). -/
def armF (sc0 : Scope) (ent : St) (first j : ℕ) (st : St) : St :=
  { fork sc0 ent st with tbl := (Nat.add first j, .pc st.pc) :: st.tbl }

/-- **`aConsH`'s cases**, by the state `sJ` past the arm's closing jump: the last arm gives `sJ` and
the arm's companion; an arm before others, what the next arms give from there. -/
theorem aConsH_cases {C : Type} (H : Hooks C) (first jn one fpc : ℕ) (nx : List ℕ) (sc0 : Scope) (ent : St)
    (c0 : C) (j : ℕ) (a : List Core.Stmt) (as : List (List Core.Stmt)) (ra : St × C → St × C)
    (ras : ℕ → St × C → St × C) (st : St) (r : C) :
    ∃ sJ, Adv (nest (armF sc0 ent first j st) (ra (open1 (armF sc0 ent first j st), H.armIn c0 r)).1) sJ ∧
      ((as = [] ∧ aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras (st, r) =
          (sJ, H.armOut (nest (armF sc0 ent first j st) (ra (open1 (armF sc0 ent first j st), H.armIn c0 r)).1)
            sJ c0 r (ra (open1 (armF sc0 ent first j st), H.armIn c0 r)).2)) ∨
        (as ≠ [] ∧ (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras (st, r)).2 =
          (ras (Nat.succ j) (sJ, H.armOut (nest (armF sc0 ent first j st)
            (ra (open1 (armF sc0 ent first j st), H.armIn c0 r)).1) sJ c0 r
              (ra (open1 (armF sc0 ent first j st), H.armIn c0 r)).2)).2 ∧
          Keeps (ras (Nat.succ j) (sJ, H.armOut (nest (armF sc0 ent first j st)
            (ra (open1 (armF sc0 ent first j st), H.armIn c0 r)).1) sJ c0 r
              (ra (open1 (armF sc0 ent first j st), H.armIn c0 r)).2)).1
            (aConsH H X cl fs np first jn one fpc nx sc0 ent c0 j a as ra ras (st, r)).1)) := by
  rcases as with _ | ⟨a', as'⟩ <;> rcases nx with _ | ⟨e0, _ | ⟨xn, _ | ⟨nf, nx'⟩⟩⟩
  · exact ⟨_, Adv.refl _, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, Adv.refl _, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, Adv.refl _, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, (adv_put _ _).trans (adv_put _ _), .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, adv_put _ _, .inr ⟨List.cons_ne_nil _ _, rfl, rfl, rfl⟩⟩
  · exact ⟨_, adv_put _ _, .inr ⟨List.cons_ne_nil _ _, rfl, rfl, rfl⟩⟩
  · exact ⟨_, adv_put _ _, .inr ⟨List.cons_ne_nil _ _, rfl, rfl, rfl⟩⟩
  · exact ⟨_, (adv_put _ _).trans (adv_put _ _), .inr ⟨List.cons_ne_nil _ _, rfl, rfl, rfl⟩⟩

theorem armsOk_cons {a : List Core.Stmt} {as : List (List Core.Stmt)}
    (ha : PathOk q cl rd σ fin (walkLH (hooks q cl) X cl fs np a) (walk σ a)) (has : ArmsOk q cl rd σ X fs np fin as) :
    ArmsOk q cl rd σ X fs np fin (a :: as) := by
  intro first jn one fpc nx sc0 ent c0 xv k st r Ψ0 Cl0
  have e : walkAH (hooks q cl) X cl fs np (a :: as) first jn one fpc nx sc0 ent c0 k (st, r) =
      aConsH (hooks q cl) X cl fs np first jn one fpc nx sc0 ent c0 k a as (walkLH (hooks q cl) X cl fs np a)
        (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0) (st, r) := rfl
  rw [e]
  obtain ⟨sJ, hJ, hc⟩ := aConsH_cases X fs np (hooks q cl) first jn one fpc nx sc0 ent c0 k a as
    (walkLH (hooks q cl) X cl fs np a) (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0) st r
  generalize aConsH (hooks q cl) X cl fs np first jn one fpc nx sc0 ent c0 k a as (walkLH (hooks q cl) X cl fs np a)
    (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0) (st, r) = res at hc ⊢
  intro hok hg hh
  have hadv : ∀ p, Adv p.1 (walkLH (hooks q cl) X cl fs np a p).1 := fun p ↦ by
    rw [walkLH_fst]; exact adv_walkL X cl fs np a p.1
  refine arms_step (sF := armF sc0 ent first k st) (o1 := res.1) (o2 := res.2) (walkLH (hooks q cl) X cl fs np a)
    (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0 (Nat.succ k)) ha hadv rfl rfl hJ ?_ hok hg hh
  rcases hc with ⟨rfl, e1⟩ | ⟨-, e2, hk⟩
  · exact .inl ⟨rfl, by rw [e1], by rw [e1]⟩
  · refine .inr ⟨⟨fun p h ↦ okW_walkAH X fs np as first jn one fpc nx sc0 ent c0 (Nat.succ k) p h, fun p hm ↦ ?_,
      fun st r Ψ0 Cl0 hok hg hh ↦ has first jn one fpc nx sc0 ent c0 xv (Nat.succ k) st r Ψ0 Cl0 hok hg hh⟩, e2,
      hk.grows⟩
    rw [walkAH_fst]; exact (adv_walkA X cl fs np as first jn one fpc nx sc0 ent (Nat.succ k) p.1 hm).1.gr

/-- **A `match`**: its site checked, its selector named, then the arms from the header's companion;
the companion after keeps the path's arm's values and claims, the branch point's scope and loads. -/
theorem pathOk_match (hnf : NoFail fin) (x : V) (arms : List (List Core.Stmt))
    (harms : ArmsOk q cl rd σ X fs np fin arms) :
    PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np (.match_ x arms)) (walk1 σ (.match_ x arms)) := by
  intro p Ψ Cl
  rw [show walk1 σ (.match_ x arms) = walkArms σ x 0 arms from rfl]
  rw [show walkSH (hooks q cl) X cl fs np (.match_ x arms) p =
    sMatchH (hooks q cl) X cl fs np x arms (walkAH (hooks q cl) X cl fs np arms) p from rfl]
  /- the header: its site checked, its plumbing's scope holding, `x` named -/
  have head : ∀ st2 : St, ((hooks q cl).matchIn x p.1 st2 p.2).ok = true → Inv q cl rd σ p Ψ Cl →
      ∃ Ψ1 Cl1, Ext Ψ Cl Ψ1 Cl1 ∧ ∀ st' : St, st'.sc = (plumbsS X (pop p.1).1.pre (pop p.1).2).sc →
        Inv q cl rd σ (st', (hooks q cl).matchIn x p.1 st2 p.2) Ψ1 Cl1 := fun st2 hok hI ↦ by
    have hok' : (nm q cl x no (chk q (pop p.1).1 p.2)).ok = true := hok
    obtain ⟨hs, ec⟩ := chk_ok (nm_ok hok').1
    have I1 : Inv q cl rd σ (plumbsS X (pop p.1).1.pre (pop p.1).2, p.2) Ψ Cl :=
      (hI.sc (pop_sc p.1)).astep (astep_plumbsS X (plOk_pre (plOk_of hI hs)) _)
    rw [ec] at hok'
    obtain ⟨Ψ1, Cl1, x1, IH, -⟩ := (nm_spec I1 hok' fun _ _ h ↦ absurd h (by simp [no])).seen
    refine ⟨Ψ1, Cl1, x1, fun st' hsc ↦ ?_⟩
    have I' := IH.sc hsc
    show Inv q cl rd σ (st', ⟨(nm q cl x no (chk q (pop p.1).1 p.2)).vn, (nm q cl x no (chk q (pop p.1).1 p.2)).pend,
      (nm q cl x no (chk q (pop p.1).1 p.2)).lk, (nm q cl x no (chk q (pop p.1).1 p.2)).ok, true⟩) Ψ1 Cl1
    rw [ec]
    exact ⟨I'.vn, I'.pend, I'.stat, I'.av, I'.lk⟩
  have hlk : ∀ st2 : St, ((hooks q cl).matchIn x p.1 st2 p.2).lk = p.2.lk := fun st2 ↦ by
    show (nm q cl x no (chk q (pop p.1).1 p.2)).lk = p.2.lk
    rw [nm_lk]; unfold chk; cases siteOk q (pop p.1).1 <;> rfl
  unfold sMatchH
  generalize pop p.1 = pp at head
  rcases pp with ⟨s, st0⟩
  dsimp only at head ⊢
  rcases matchHead X cl x arms s (plumbsS X s.pre st0) with _ | ⟨jn, fp, one, tJ, st2⟩
  · exact fun _ hg ↦ absurd (push_fail_false hg hnf) id
  dsimp only
  /- the arms from the header's companion; the pair after at the branch point's scope -/
  have out : ∀ (nx : List ℕ) (o : St), o.sc = (plumbsS X s.pre st0).sc →
      Grows (walkAH (hooks q cl) X cl fs np arms s.tbl jn one fp nx (plumbsS X s.pre st0).sc st2
        ((hooks q cl).matchIn x p.1 st2 p.2) 0 (st2, (hooks q cl).matchIn x p.1 st2 p.2)).1 o →
      ((hooks q cl).matchOut p.2 (walkAH (hooks q cl) X cl fs np arms s.tbl jn one fp nx (plumbsS X s.pre st0).sc st2
        ((hooks q cl).matchIn x p.1 st2 p.2) 0 (st2, (hooks q cl).matchIn x p.1 st2 p.2)).2).ok = true →
      Grows o fin → Inv q cl rd σ p Ψ Cl → (∀ e ∈ (walkArms σ x 0 arms).evs, e.Holds rd σ) →
      ∃ Ψ' Cl', Ext Ψ Cl Ψ' Cl' ∧ Seen cl σ Ψ' Cl' ((walkArms σ x 0 arms).evs.flatMap Ev.uses) ∧
        (∀ es vs, walkArms σ x 0 arms = .ret es vs → Seen cl σ Ψ' Cl' vs) ∧
        (∀ es, walkArms σ x 0 arms = .fall es → Inv q cl rd σ (o, (hooks q cl).matchOut p.2
          (walkAH (hooks q cl) X cl fs np arms s.tbl jn one fp nx (plumbsS X s.pre st0).sc st2
            ((hooks q cl).matchIn x p.1 st2 p.2) 0 (st2, (hooks q cl).matchIn x p.1 st2 p.2)).2) Ψ' Cl') := by
    intro nx o hsc gE hok hg hI he
    have ok0 := okW_walkAH X fs np arms _ _ _ _ _ _ _ _ _ _ hok
    obtain ⟨Ψ1, Cl1, x1, hh⟩ := head st2 ok0 hI
    obtain ⟨Ψ', Cl', x2, S, R, F⟩ :=
      (harms s.tbl jn one fp nx _ st2 _ x 0 st2 _ Ψ1 Cl1 hok (gE.trans hg) hh).2 he
    have I0 := hh _ rfl
    refine ⟨Ψ', Cl', x1.trans x2, S, R, fun es hf ↦ ⟨(F es hf).1, (F es hf).2, fun c a b h ↦ ?_, ?_, ?_⟩⟩
    · obtain ⟨h1, h2⟩ := I0.stat c a b h
      exact ⟨x2.1 _ h1, (x2.2 _ h1).trans h2⟩
    · show AOk Ψ' Cl' o.sc
      rw [hsc]; exact I0.av.ext x2
    · show LkOk rd Ψ' Cl' p.2.lk
      rw [← hlk st2]; exact I0.lk.ext x2
  cases Nat.beq (Nat.land s.form 1) 1 with
  | false => exact out [] _ (sc_need _ _ _) ((Keeps.grows ⟨rfl, rfl⟩).trans (grows_need _ _ _))
  | true =>
    rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> dsimp only
    all_goals first
      | exact fun _ hg ↦ absurd (push_fail_false hg hnf) id
      | exact out _ _ rfl (Keeps.grows ⟨rfl, rfl⟩)

mutual
/-- **Every block passes on its path.** -/
theorem pathOk_blk (hnf : NoFail fin) :
    ∀ ss : List Core.Stmt, PathOk q cl rd σ fin (walkLH (hooks q cl) X cl fs np ss) (walk σ ss)
  | [] => pathOk_nil X fs np
  | s :: ss => pathOk_cons X fs np (pathOk_stmt hnf s) (pathOk_blk hnf ss)

theorem pathOk_stmt (hnf : NoFail fin) :
    ∀ s : Core.Stmt, PathOk q cl rd σ fin (walkSH (hooks q cl) X cl fs np s) (walk1 σ s)
  | .atom a => pathOk_atom X fs np a
  | .ite c z n => pathOk_ite X fs np hnf c z n (pathOk_blk hnf z) (pathOk_blk hnf n)
  | .match_ x arms => pathOk_match X fs np hnf x arms (pathOk_arms hnf arms)
  | .call f args rets => pathOk_call X fs np f args rets
  | .callIf c f args => pathOk_callIf X fs np c f args
  | .dispatch x fs' args rets => pathOk_dispatch X fs np x fs' args rets
  | .ret vs => pathOk_ret X fs np vs

theorem pathOk_arms (hnf : NoFail fin) : ∀ as : List (List Core.Stmt), ArmsOk q cl rd σ X fs np fin as
  | [] => armsOk_nil X fs np
  | a :: as => armsOk_cons X fs np (pathOk_blk hnf a) (pathOk_arms hnf as)
end

end Path

/-! ## Every value the walk meets -/

section Stat

variable {q : SQ} {cl : Core.V → ℕ} {fin : St}

open ShareW (bitT setT bitT_setT bitT_land)

variable (q cl) in
/-- **Every value named on every path passed `vk`** when the path first named it, so a hit passes
it too. -/
def VnK (c : SC) : Prop := ∀ i, bitT c.vn i = true → vk q (V.n i) (cl (V.n i)) = true

variable (q cl) in
/-- Naming `us` from `c` to `c'` keeps `VnK`, each of `us` passing `vk`. -/
def NmK (c c' : SC) (us : List V) : Prop := VnK q cl c → VnK q cl c' ∧ ∀ u ∈ us, vk q u (cl u) = true

variable (q cl) in
/-- What the walk checks of the values `vs`, the temporaries `ts` and the atoms `as` it meets,
whatever the path. -/
def StatK (vs ts : List V) (as : List Core.Atom) : Prop :=
  (∀ v ∈ vs, vk q v (cl v) = true) ∧ (∀ t ∈ ts, listedT q.F.tt t (q.F.cl t.idx) = true) ∧
    ∀ a ∈ as, ShareW.listedA q.F a = true

theorem StatK.append {vs ts vs' ts' : List V} {as as' : List Core.Atom} (h : StatK q cl vs ts as)
    (h' : StatK q cl vs' ts' as') : StatK q cl (vs ++ vs') (ts ++ ts') (as ++ as') := by
  refine ⟨fun v hv ↦ ?_, fun t ht ↦ ?_, fun a ha ↦ ?_⟩
  · rcases List.mem_append.mp hv with hv | hv
    · exact h.1 v hv
    · exact h'.1 v hv
  · rcases List.mem_append.mp ht with ht | ht
    · exact h.2.1 t ht
    · exact h'.2.1 t ht
  · rcases List.mem_append.mp ha with ha | ha
    · exact h.2.2 a ha
    · exact h'.2.2 a ha

theorem StatK.nil : StatK q cl [] [] [] := ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h), fun _ h ↦ nomatch h⟩

theorem StatK.of_vals {vs : List V} (h : ∀ v ∈ vs, vk q v (cl v) = true) : StatK q cl vs [] [] :=
  ⟨h, fun _ h ↦ (nomatch h), fun _ h ↦ nomatch h⟩

theorem NmK.nil {c : SC} : NmK q cl c c [] := fun hv ↦ ⟨hv, fun _ h ↦ nomatch h⟩

/-- One more value named. -/
theorem NmK.name {c c1 : SC} {us : List V} {u : V} {j : ℕ → Bool} (h : NmK q cl c c1 us)
    (hok : (nm q cl u j c1).ok = true) : NmK q cl c (nm q cl u j c1) (us ++ [u]) := fun hv ↦ by
  obtain ⟨hv1, hus⟩ := h hv
  have hu := (nm_ok hok).2
  have one : VnK q cl (nm q cl u j c1) ∧ vk q u (cl u) = true := by
    rw [nm_eq] at hok ⊢
    by_cases hk : bitT c1.vn u.idx = true
    · simp only [hk, ↓reduceIte] at hok ⊢
      by_cases hn : ShareW.vnOk u = true
      · simp only [hn, ↓reduceIte] at hok ⊢
        refine ⟨hv1, ?_⟩
        rw [hu]; exact hv1 _ hk
      · simp only [hn] at hok; cases hok
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hset : ∀ c' : SC, c'.vn = setT c1.vn u.idx → vk q u (cl u) = true → VnK q cl c' := fun c' e hk' i hi ↦ by
        rw [e, bitT_setT, Bool.or_eq_true] at hi
        rcases hi with hi | hi
        · exact hv1 i hi
        · obtain rfl := of_decide_eq_true hi; rw [← hu]; exact hk'
      split_ifs at hok ⊢ <;> simp only [Bool.and_eq_true] at hok <;> exact ⟨hset _ rfl hok.1, hok.1⟩
  refine ⟨one.1, fun v hv' ↦ ?_⟩
  rcases List.mem_append.mp hv' with hv' | hv'
  · exact hus v hv'
  · rw [List.mem_singleton.mp hv']; exact one.2

/-- More values named. -/
theorem NmK.names {c : SC} : ∀ {vs us : List V} {c1 : SC}, NmK q cl c c1 us → (nmL q cl vs c1).ok = true →
    NmK q cl c (nmL q cl vs c1) (us ++ vs)
  | [], us, _, h1, _ => by rw [List.append_nil]; exact h1
  | v :: vs, us, c1, h1, hok => by
      have e : us ++ v :: vs = (us ++ [v]) ++ vs := by simp
      rw [e]
      exact NmK.names (h1.name (nmL_ok hok)) hok

theorem NmK.and {c c1 : SC} {us : List V} {b : Bool} (h : NmK q cl c c1 us) : NmK q cl c (andOk b c1) us := h

theorem fileLd_vn (s : Site) (d p : V) (off : ℕ) (c : SC) : (fileLd q cl s d p off c).vn = c.vn := by
  unfold fileLd
  cases bitN q.lkc (cl d) <;> cases Nat.beq s.form 1 <;> cases (Nat.ble 2 (cl d) && Nat.ble 2 (cl p)) <;> rfl

theorem NmK.load {c c1 : SC} {us : List V} (s : Site) (d p : V) (off : ℕ) (h : NmK q cl c c1 us) :
    NmK q cl c (fileLd q cl s d p off c1) us := fun hv ↦ by
  obtain ⟨h1, h2⟩ := h hv
  exact ⟨fun i hi ↦ h1 i (by rwa [fileLd_vn] at hi), h2⟩

/-- **An atom's values pass `vk`**, its temporaries and run listed. -/
theorem atomS_stat {s : Site} {st' : St} {a : Core.Atom} {c : SC} (hok : (atomS q cl s st' a c).ok = true)
    (hv : VnK q cl c) : VnK q cl (atomS q cl s st' a c) ∧ StatK q cl (atomUses a) (atomTmps a) [a] := by
  have fin : ∀ {c' : SC} {us : List V}, NmK q cl c c' us → (∀ v ∈ atomUses a, v ∈ us) →
      ShareW.listedA q.F a = true → VnK q cl c' ∧ StatK q cl (atomUses a) (atomTmps a) [a] := fun h hu hl ↦ by
    obtain ⟨h1, h2⟩ := h hv
    refine ⟨h1, fun v hv ↦ h2 v (hu v hv), fun t ht ↦ ?_, fun a' ha' ↦ by rw [List.mem_singleton.mp ha']; exact hl⟩
    clear h h1 h2 hu hok
    cases a <;> simp only [atomTmps, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
      simp only [ShareW.listedA, Bool.and_eq_true] at hl
    · rcases ht with rfl | rfl
      · exact hl.1
      · exact hl.2
    · subst ht; exact hl
  cases a with
  | const d x =>
    simp only [atomS] at hok ⊢
    exact fin (NmK.nil.name hok) (by simp [atomUses]) rfl
  | add d x y =>
    simp only [atomS] at hok ⊢
    have o2 := (nm_ok hok).1
    exact fin (((NmK.nil.name (nm_ok o2).1).name o2).name hok) (by simp [atomUses]) rfl
  | mul d x y =>
    simp only [atomS] at hok ⊢
    have o2 := (nm_ok hok).1
    exact fin (((NmK.nil.name (nm_ok o2).1).name o2).name hok) (by simp [atomUses]) rfl
  | copy d s' =>
    simp only [atomS] at hok ⊢
    exact fin ((NmK.nil.name (nm_ok hok).1).name hok) (by simp [atomUses]) rfl
  | load d p off =>
    simp only [atomS] at hok ⊢
    rw [fileLd_ok] at hok
    exact fin (((NmK.nil.name (nm_ok hok).1).name hok).load s d p off) (by simp [atomUses]) rfl
  | assertEq x y =>
    simp only [atomS] at hok ⊢
    exact fin ((NmK.nil.name (nm_ok hok).1).name hok) (by simp [atomUses]) rfl
  | assertNe x i p =>
    simp only [atomS] at hok ⊢
    have o2 := (nm_ok hok).1
    exact fin (((NmK.nil.name (nm_ok o2).1).name o2).name hok) (by simp [atomUses]) rfl
  | rangeCheck x y t1 t2 k =>
    simp only [atomS] at hok ⊢
    have o3 := (andOk_ok hok).1
    have o2 := (nm_ok o3).1
    exact fin (((NmK.nil.name (nm_ok o2).1).name o2).name o3).and (by simp [atomUses]) (andOk_ok hok).2
  | assertInK x y =>
    simp only [atomS] at hok ⊢
    exact fin ((NmK.nil.name (nm_ok hok).1).name hok) (by simp [atomUses]) rfl
  | keccak ins outs iO oO =>
    simp only [atomS] at hok ⊢
    exact fin ((NmK.nil.names (nmL_ok hok)).names hok) (by simp [atomUses]) rfl
  | keccakMode ins outs mode =>
    simp only [atomS] at hok ⊢
    exact fin ((NmK.nil.names (nmL_ok hok)).names hok) (by simp [atomUses]) rfl
  | frameAddr p run =>
    simp only [atomS] at hok ⊢
    exact fin (NmK.nil.names (andOk_ok hok).1).and (by simp [atomUses]) (andOk_ok hok).2
  | hint h =>
    simp only [atomS] at hok ⊢
    exact fin (NmK.nil.names hok) (fun v hv ↦ by simpa using ShareW.hint_sub hv) rfl
  | touch t p =>
    simp only [atomS] at hok ⊢
    exact fin (NmK.nil.name (andOk_ok hok).1).and (by simp [atomUses]) (andOk_ok hok).2

/-- A statement that does not branch: its values pass `vk`. -/
theorem stmtS_stat {s : Site} {st' : St} {t : Core.Stmt} {c : SC} (hok : (stmtS q cl s st' t c).ok = true)
    (hv : VnK q cl c) : VnK q cl (stmtS q cl s st' t c) ∧ StatK q cl (Stmt.uses t) (Stmt.tmps t) (sAtoms t) := by
  have fin : ∀ {c' : SC} {us : List V}, NmK q cl c c' us → (∀ v ∈ Stmt.uses t, v ∈ us) → Stmt.tmps t = [] →
      sAtoms t = [] → VnK q cl c' ∧ StatK q cl (Stmt.uses t) (Stmt.tmps t) (sAtoms t) := fun h hu ht ha ↦ by
    obtain ⟨h1, h2⟩ := h hv
    rw [ht, ha]
    exact ⟨h1, StatK.of_vals fun v hv ↦ h2 v (hu v hv)⟩
  cases t with
  | atom a => exact atomS_stat hok hv
  | call _ args rets =>
    exact fin ((NmK.nil.names (nmL_ok hok)).names hok) (fun v hv ↦ by simpa [Stmt.uses] using hv) rfl rfl
  | callIf cv _ args =>
    exact fin ((NmK.nil.name (nmL_ok hok)).names hok) (fun v hv ↦ by simpa [Stmt.uses] using hv) rfl rfl
  | dispatch x _ args rets =>
    exact fin (((NmK.nil.name (nmL_ok (nmL_ok hok))).names (nmL_ok hok)).names hok)
      (fun v hv ↦ by simpa [Stmt.uses] using hv) rfl rfl
  | ret vs => exact fin (NmK.nil.names hok) (fun v hv ↦ by simpa [Stmt.uses] using hv) rfl rfl
  | _ => simp [stmtS, andOk] at hok

variable (q cl fin) in
/-- **A walk checks `vs`, `ts` and `as`**: from a companion where `VnK` holds, the walk passing and
its emitter state reaching `fin`. -/
def StatW (r : St × SC → St × SC) (vs ts : List V) (as : List Core.Atom) : Prop :=
  ∀ p, (r p).2.ok = true → Grows (r p).1 fin → VnK q cl p.2 → VnK q cl (r p).2 ∧ StatK q cl vs ts as

variable (X : Ctx) (fs np : ℕ)

theorem statW_lift (t : Core.Stmt) (f : St → St) :
    StatW q cl fin (liftH (hooks q cl) t f) (Stmt.uses t) (Stmt.tmps t) (sAtoms t) := fun p hok _ hv ↦ by
  have hok' : (stmtS q cl (pop p.1).1 (f p.1) t (chk q (pop p.1).1 p.2)).ok = true := hok
  obtain ⟨-, e⟩ := chk_ok (stmtS_ok hok')
  rw [e] at hok'
  show VnK q cl (stmtS q cl (pop p.1).1 (f p.1) t (chk q (pop p.1).1 p.2)) ∧ _
  rw [e]; exact stmtS_stat hok' hv

theorem statW_nil : StatW q cl fin (walkLH (hooks q cl) X cl fs np []) [] [] [] := fun _ _ _ hv ↦ ⟨hv, StatK.nil⟩

theorem statW_cons {s : Core.Stmt} {ss : List Core.Stmt}
    (h1 : StatW q cl fin (walkSH (hooks q cl) X cl fs np s) (Stmt.uses s) (Stmt.tmps s) (sAtoms s))
    (h2 : StatW q cl fin (walkLH (hooks q cl) X cl fs np ss) (Stmt.usesList ss) (Stmt.tmpsList ss) (lAtoms ss)) :
    StatW q cl fin (walkLH (hooks q cl) X cl fs np (s :: ss)) (Stmt.usesList (s :: ss)) (Stmt.tmpsList (s :: ss))
      (lAtoms (s :: ss)) := by
  intro p hok hg hv
  have e : walkLH (hooks q cl) X cl fs np (s :: ss) p =
      walkLH (hooks q cl) X cl fs np ss (walkSH (hooks q cl) X cl fs np s (chainOk s p.1, p.2)) := by
    show walkLH (hooks q cl) X cl fs np ss (walkSH (hooks q cl) X cl fs np s
      (chainOk s (Emit.forceS p.1), p.2)) = _
    rw [Emit.forceS_eq]
  rw [e] at hok hg ⊢
  obtain ⟨v1, S1⟩ := h1 _ (okW_walkLH X fs np ss _ hok) ((grows_walkLH X fs np ss _).trans hg) hv
  obtain ⟨v2, S2⟩ := h2 _ hok hg v1
  exact ⟨v2, S1.append S2⟩

/-- **A branch**: its condition passes `vk`, both blocks are walked. -/
theorem statW_ite (hnf : NoFail fin) (cv : V) (z n : List Core.Stmt)
    (hz : StatW q cl fin (walkLH (hooks q cl) X cl fs np z) (Stmt.usesList z) (Stmt.tmpsList z) (lAtoms z))
    (hn : StatW q cl fin (walkLH (hooks q cl) X cl fs np n) (Stmt.usesList n) (Stmt.tmpsList n) (lAtoms n)) :
    StatW q cl fin (walkSH (hooks q cl) X cl fs np (.ite cv z n)) (Stmt.uses (.ite cv z n)) (Stmt.tmps (.ite cv z n))
      (sAtoms (.ite cv z n)) := by
  intro p
  have hzok := okW_walkLH (q := q) (cl := cl) X fs np z
  have hnok := okW_walkLH (q := q) (cl := cl) X fs np n
  rw [show walkSH (hooks q cl) X cl fs np (.ite cv z n) p = sIteH (hooks q cl) X cl fs np cv z n
    (walkLH (hooks q cl) X cl fs np z) (walkLH (hooks q cl) X cl fs np n) p from rfl]
  have head : ∀ st2 : St, ((hooks q cl).iteIn cv p.1 st2 p.2).ok = true → VnK q cl p.2 →
      VnK q cl ((hooks q cl).iteIn cv p.1 st2 p.2) ∧ StatK q cl [cv] [] [] := fun st2 hok hv ↦ by
    have hok' : (nm q cl cv no (chk q (pop p.1).1 p.2)).ok = true := hok
    obtain ⟨-, ec⟩ := chk_ok (nm_ok hok').1
    rw [ec] at hok'
    obtain ⟨h1, h2⟩ := (NmK.nil.name hok') hv
    refine ⟨?_, StatK.of_vals h2⟩
    show VnK q cl (nm q cl cv no (chk q (pop p.1).1 p.2))
    rw [ec]; exact h1
  have land_r : ∀ a b i, bitT (Nat.land a b) i = true → bitT b i = true := fun a b i h ↦ by
    rw [bitT_land, Bool.and_eq_true] at h; exact h.2
  have hS : ∀ (Sz : StatK q cl (Stmt.usesList z) (Stmt.tmpsList z) (lAtoms z))
      (Sn : StatK q cl (Stmt.usesList n) (Stmt.tmpsList n) (lAtoms n)) (Sc : StatK q cl [cv] [] []),
      StatK q cl (Stmt.uses (.ite cv z n)) (Stmt.tmps (.ite cv z n)) (sAtoms (.ite cv z n)) :=
    fun Sz Sn Sc ↦ Sc.append (Sz.append Sn)
  unfold sIteH
  rcases pop p.1 with ⟨s, st0⟩
  dsimp only
  rcases s.cells with _ | ⟨bd, _ | ⟨fp, cs⟩⟩ <;> rcases s.tgts with _ | ⟨tB, ts⟩ <;> dsimp only
  all_goals try exact fun _ hg ↦ absurd (push_fail_false hg hnf) id
  rcases n with _ | ⟨n0, n'⟩
  · simp only [List.isEmpty_nil, Bool.cond_true]
    intro hok hg hv
    have oH := hzok _ hok
    obtain ⟨vH, Sc⟩ := head (put (.jump (cl cv) bd fp) (put (.set bd (.pc tB))
      (need (fpOk X (plumbsS X s.pre st0).sc fp) 30 (plumbsS X s.pre st0)))) oH hv
    have gA := (adv_nest _ _).gr.trans ((grows_need _ _ _).trans ((Keeps.grows ⟨rfl, rfl⟩).trans hg))
    obtain ⟨vA, Sz⟩ := hz _ hok gA vH
    exact ⟨fun i hi ↦ vA i (land_r _ _ i hi), hS Sz StatK.nil Sc⟩
  · simp only [List.isEmpty_cons, Bool.cond_false]
    rcases cs with _ | ⟨ed, _ | ⟨one, cs⟩⟩ <;> rcases ts with _ | ⟨tJ, ts⟩ <;> dsimp only
    all_goals try exact fun _ hg ↦ absurd (push_fail_false hg hnf) id
    set st1 := plumbsS X s.pre st0 with hst1
    set st2 := put (.jump (cl cv) bd fp) (put (.set bd (.pc tB)) (need (fpOk X st1.sc fp) 30 st1)) with hst2d
    set cH := (hooks q cl).iteIn cv p.1 st2 p.2 with hcH
    set qA := walkLH (hooks q cl) X cl fs np z (open1 st2, cH) with hqA
    set sA' := put (.jump one ed fp) (put (.set ed (.pc tJ)) (need (holds st1.sc one 1) 35 (nest st2 qA.1)))
      with hsA'
    set sF := fork st1.sc st2 (need (Nat.beq sA'.pc tB) 31 sA') with hsF
    set cE := (hooks q cl).iteElse (nest st2 qA.1) sA' cH qA.2 with hcE
    set qB := walkLH (hooks q cl) X cl fs np (n0 :: n') (open1 sF, cE) with hqB
    intro hok hg hv
    have oB : qB.2.ok = true := hok
    have oA : qA.2.ok = true := hnok (open1 sF, cE) oB
    obtain ⟨vH, Sc⟩ := head st2 (hzok (open1 st2, cH) oA) hv
    have gB : Grows qB.1 fin := (adv_nest _ _).gr.trans ((grows_need _ _ _).trans ((Keeps.grows ⟨rfl, rfl⟩).trans hg))
    have gF : Grows sF fin := (adv_open1 _).gr.trans ((grows_walkLH X fs np (n0 :: n') _).trans gB)
    have gA : Grows qA.1 fin := (adv_nest _ _).gr.trans ((grows_need _ _ _).trans ((grows_put _ _).trans
      ((grows_put _ _).trans ((grows_need _ _ _).trans ((Keeps.grows ⟨rfl, rfl⟩).trans gF)))))
    obtain ⟨-, Sz⟩ := hz _ oA gA vH
    obtain ⟨vB, Sn⟩ := hn _ oB gB vH
    exact ⟨fun i hi ↦ vB i (land_r _ _ i hi), hS Sz Sn Sc⟩

variable (q cl fin) in
/-- **What a `match`'s arms' walk checks**, from a header's companion and a running one where `VnK`
holds. -/
def ArmsK (as : List (List Core.Stmt)) : Prop :=
  ∀ first jn one fpc nx sc0 ent c0 k st r,
    (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0 k (st, r)).2.ok = true →
    Grows (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0 k (st, r)).1 fin →
    VnK q cl c0 → VnK q cl r →
    VnK q cl (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0 k (st, r)).2 ∧
      StatK q cl (Stmt.usesArms as) (Stmt.tmpsArms as) (aAtoms as)

theorem armsK_nil : ArmsK q cl fin X fs np [] := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr ↦ ⟨hr, StatK.nil⟩

theorem armsK_cons {a : List Core.Stmt} {as : List (List Core.Stmt)}
    (ha : StatW q cl fin (walkLH (hooks q cl) X cl fs np a) (Stmt.usesList a) (Stmt.tmpsList a) (lAtoms a))
    (has : ArmsK q cl fin X fs np as) : ArmsK q cl fin X fs np (a :: as) := by
  intro first jn one fpc nx sc0 ent c0 k st r
  have e : walkAH (hooks q cl) X cl fs np (a :: as) first jn one fpc nx sc0 ent c0 k (st, r) =
      aConsH (hooks q cl) X cl fs np first jn one fpc nx sc0 ent c0 k a as (walkLH (hooks q cl) X cl fs np a)
        (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0) (st, r) := rfl
  rw [e]
  obtain ⟨sJ, hJ, hc⟩ := aConsH_cases X fs np (hooks q cl) first jn one fpc nx sc0 ent c0 k a as
    (walkLH (hooks q cl) X cl fs np a) (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0) st r
  generalize aConsH (hooks q cl) X cl fs np first jn one fpc nx sc0 ent c0 k a as (walkLH (hooks q cl) X cl fs np a)
    (walkAH (hooks q cl) X cl fs np as first jn one fpc nx sc0 ent c0) (st, r) = res at hc ⊢
  intro hok hg h0 hr
  set sF := armF sc0 ent first k st with hsF
  set qA := walkLH (hooks q cl) X cl fs np a (open1 sF, (hooks q cl).armIn c0 r) with hqA
  set cO := (hooks q cl).armOut (nest sF qA.1) sJ c0 r qA.2 with hcO
  have vIn : VnK q cl ((hooks q cl).armIn c0 r) := h0
  have gJ : Grows qA.1 sJ := (adv_nest sF qA.1).gr.trans hJ.gr
  /- the running companion after an arm keeps only values the arm named -/
  have vOut : VnK q cl qA.2 → VnK q cl cO := fun hv i hi ↦ by
    refine hv i ?_
    change bitT (bif r.top then qA.2.vn else Nat.land r.vn qA.2.vn) i = true at hi
    cases ht : r.top
    · rw [ht, Bool.cond_false, bitT_land, Bool.and_eq_true] at hi; exact hi.2
    · rwa [ht, Bool.cond_true] at hi
  rcases hc with ⟨rfl, e1⟩ | ⟨-, e2, hk⟩
  · subst e1
    obtain ⟨vA, SA⟩ := ha _ hok (gJ.trans hg) vIn
    exact ⟨vOut vA, SA.append StatK.nil⟩
  · rw [e2] at hok ⊢
    have hadv : Adv (open1 sF) qA.1 := by rw [hqA, walkLH_fst]; exact adv_walkL X cl fs np a _
    have hm : MayLe ent sJ := fun c hc ↦ hJ.may c ((adv_nest sF qA.1).may c (hadv.may c ((adv_open1 sF).may c hc)))
    have gR := hk.grows.trans hg
    have okO : cO.ok = true := okW_walkAH X fs np as first jn one fpc nx sc0 ent c0 (Nat.succ k) (sJ, cO) hok
    have gS : Grows sJ fin := by
      rw [walkAH_fst] at gR
      exact (adv_walkA X cl fs np as first jn one fpc nx sc0 ent (Nat.succ k) sJ hm).1.gr.trans gR
    obtain ⟨vA, SA⟩ := ha _ okO (gJ.trans gS) vIn
    obtain ⟨vR, SR⟩ := has first jn one fpc nx sc0 ent c0 (Nat.succ k) sJ cO hok gR h0 (vOut vA)
    exact ⟨vR, SA.append SR⟩

/-- **A `match`**: its selector passes `vk`, every arm is walked. -/
theorem statW_match (hnf : NoFail fin) (x : V) (arms : List (List Core.Stmt)) (harms : ArmsK q cl fin X fs np arms) :
    StatW q cl fin (walkSH (hooks q cl) X cl fs np (.match_ x arms)) (Stmt.uses (.match_ x arms))
      (Stmt.tmps (.match_ x arms)) (sAtoms (.match_ x arms)) := by
  intro p
  rw [show walkSH (hooks q cl) X cl fs np (.match_ x arms) p =
    sMatchH (hooks q cl) X cl fs np x arms (walkAH (hooks q cl) X cl fs np arms) p from rfl]
  have head : ∀ st2 : St, ((hooks q cl).matchIn x p.1 st2 p.2).ok = true → VnK q cl p.2 →
      VnK q cl ((hooks q cl).matchIn x p.1 st2 p.2) ∧ StatK q cl [x] [] [] := fun st2 hok hv ↦ by
    have hok' : (nm q cl x no (chk q (pop p.1).1 p.2)).ok = true := hok
    obtain ⟨-, ec⟩ := chk_ok (nm_ok hok').1
    rw [ec] at hok'
    obtain ⟨h1, h2⟩ := (NmK.nil.name hok') hv
    refine ⟨?_, StatK.of_vals h2⟩
    show VnK q cl (nm q cl x no (chk q (pop p.1).1 p.2))
    rw [ec]; exact h1
  unfold sMatchH
  rcases pop p.1 with ⟨s, st0⟩
  dsimp only
  rcases matchHead X cl x arms s (plumbsS X s.pre st0) with _ | ⟨jn, fp, one, tJ, st2⟩
  · exact fun _ hg ↦ absurd (push_fail_false hg hnf) id
  dsimp only
  have out : ∀ (nx : List ℕ) (o : St),
      Grows (walkAH (hooks q cl) X cl fs np arms s.tbl jn one fp nx (plumbsS X s.pre st0).sc st2
        ((hooks q cl).matchIn x p.1 st2 p.2) 0 (st2, (hooks q cl).matchIn x p.1 st2 p.2)).1 o →
      ((hooks q cl).matchOut p.2 (walkAH (hooks q cl) X cl fs np arms s.tbl jn one fp nx (plumbsS X s.pre st0).sc st2
        ((hooks q cl).matchIn x p.1 st2 p.2) 0 (st2, (hooks q cl).matchIn x p.1 st2 p.2)).2).ok = true →
      Grows o fin → VnK q cl p.2 →
      VnK q cl ((hooks q cl).matchOut p.2 (walkAH (hooks q cl) X cl fs np arms s.tbl jn one fp nx
        (plumbsS X s.pre st0).sc st2 ((hooks q cl).matchIn x p.1 st2 p.2) 0
          (st2, (hooks q cl).matchIn x p.1 st2 p.2)).2) ∧
        StatK q cl (Stmt.uses (.match_ x arms)) (Stmt.tmps (.match_ x arms)) (sAtoms (.match_ x arms)) := by
    intro nx o gE hok hg hv
    obtain ⟨v0, Sx⟩ := head st2 (okW_walkAH X fs np arms _ _ _ _ _ _ _ _ _ _ hok) hv
    obtain ⟨vE, SE⟩ := harms s.tbl jn one fp nx _ st2 _ 0 st2 _ hok (gE.trans hg) v0 v0
    exact ⟨vE, Sx.append SE⟩
  cases Nat.beq (Nat.land s.form 1) 1 with
  | false => exact out [] _ ((Keeps.grows ⟨rfl, rfl⟩).trans (grows_need _ _ _))
  | true =>
    rcases s.chain with _ | ⟨a0, _ | ⟨xn, _ | ⟨nf, nx⟩⟩⟩ <;> dsimp only
    all_goals first
      | exact fun _ hg ↦ absurd (push_fail_false hg hnf) id
      | exact out _ _ (Keeps.grows ⟨rfl, rfl⟩)

mutual
/-- **Every block's walk checks every value and atom it meets.** -/
theorem statW_blk (hnf : NoFail fin) : ∀ ss : List Core.Stmt,
    StatW q cl fin (walkLH (hooks q cl) X cl fs np ss) (Stmt.usesList ss) (Stmt.tmpsList ss) (lAtoms ss)
  | [] => statW_nil X fs np
  | s :: ss => statW_cons X fs np (statW_stmt hnf s) (statW_blk hnf ss)

theorem statW_stmt (hnf : NoFail fin) : ∀ s : Core.Stmt,
    StatW q cl fin (walkSH (hooks q cl) X cl fs np s) (Stmt.uses s) (Stmt.tmps s) (sAtoms s)
  | .atom _ => statW_lift _ _
  | .ite c z n => statW_ite X fs np hnf c z n (statW_blk hnf z) (statW_blk hnf n)
  | .match_ x arms => statW_match X fs np hnf x arms (statW_arms hnf arms)
  | .call _ _ _ => statW_lift _ _
  | .callIf _ _ _ => statW_lift _ _
  | .dispatch _ _ _ _ => statW_lift _ _
  | .ret _ => statW_lift _ _

theorem statW_arms (hnf : NoFail fin) : ∀ as : List (List Core.Stmt), ArmsK q cl fin X fs np as
  | [] => armsK_nil X fs np
  | a :: as => armsK_cons X fs np (statW_blk hnf a) (statW_arms hnf as)
end

end Stat

/-! ## From the start -/

section Final

variable {q : SQ} {cl : Core.V → ℕ} {rd : Core.Reader} {σ : Core.Val} {fin : St} (X : Ctx) (fs np : ℕ)

/-- The companion before the parameters are named (`c0Of`'s). -/
def base (q : SQ) : SC := ⟨0, Nat.shiftLeft q.statK 64, .nil, true, false⟩

/-- **The sharing walk's conclusion on a returning path**, from a start where the invariant holds:
every value the path names, the parameters first, holds its cell's word, and the start's claimed
cells keep their words. -/
theorem path_of_walkK (hnf : NoFail fin) {cf : Core.Fn} {st0 : St} {Ψ0 : ℕ → E} {Cl0 : ℕ → Prop}
    (I0 : Inv q cl rd σ (st0, base q) Ψ0 Cl0)
    (hok : (walkLH (hooks q cl) X cl fs np cf.body (st0, c0Of q cl cf)).2.ok = true)
    (hg : Grows (walkLH (hooks q cl) X cl fs np cf.body (st0, c0Of q cl cf)).1 fin)
    {es : List Ev} {vs : List V} (hw : walk σ cf.body = .ret es vs) (he : ∀ e ∈ es, e.Holds rd σ) :
    ∃ Ψ : ℕ → E, (∀ v ∈ cf.params ++ es.flatMap Ev.uses ++ vs, 2 ≤ cl v → σ v = Ψ (cl v)) ∧
      ∀ c, Cl0 c → Ψ c = Ψ0 c := by
  have ok1 : (nmL q cl cf.params (base q)).ok = true := okW_walkLH X fs np cf.body _ hok
  obtain ⟨Ψ1, Cl1, x1, I1, S1⟩ := ((NameOk.nil I0 rfl).nmL ok1).seen
  obtain ⟨Ψ2, Cl2, x2, S2, R2, -⟩ := pathOk_blk X fs np hnf cf.body _ Ψ1 Cl1 hok hg I1 (by rw [hw]; exact he)
  rw [hw] at S2 R2
  refine ⟨Ψ2, fun v hv h2 ↦ ?_, fun c hc ↦ (x1.trans x2).2 c hc⟩
  simp only [List.mem_append] at hv
  rcases hv with (hv | hv) | hv
  · exact ((S1.ext x2) v (by simpa using hv) h2).2
  · exact (S2 v hv h2).2
  · exact (R2 es vs rfl v hv h2).2

/-- **The sharing walk checks every value and atom of the function**, the parameters first. -/
theorem stat_of_walkK (hnf : NoFail fin) {cf : Core.Fn} {st0 : St}
    (hok : (walkLH (hooks q cl) X cl fs np cf.body (st0, c0Of q cl cf)).2.ok = true)
    (hg : Grows (walkLH (hooks q cl) X cl fs np cf.body (st0, c0Of q cl cf)).1 fin) :
    StatK q cl (cf.params ++ Stmt.usesList cf.body) (Stmt.tmpsList cf.body) (lAtoms cf.body) := by
  have ok1 : (nmL q cl cf.params (base q)).ok = true := okW_walkLH X fs np cf.body _ hok
  have v0 : VnK q cl (base q) := fun i hi ↦ by
    rw [show (base q).vn = 0 from rfl, ShareW.bitT_zero] at hi; cases hi
  obtain ⟨v1, hp⟩ := (NmK.nil.names ok1) v0
  obtain ⟨-, S⟩ := statW_blk X fs np hnf cf.body (st0, c0Of q cl cf) hok hg v1
  exact (StatK.of_vals fun v hv ↦ hp v (by simpa using hv)).append S

end Final

end
end LeanVM.Guest.Emit.ShareK

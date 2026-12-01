/-
  Rv64mc.Proof.Layout.SpecExtendFormVals

  The values `Vec<Form>::spec_extend` (`SpecExtendFormF`) keeps in memory, apart from its runs: the clones done so
  far, each a `Spec.Layout.FormIn` of its source `Form` (`DoneF`), and the terms of the clone being built
  (`TermsF`), each a `Spec.Layout.TermIn` of its source term with its monomial's buffer above the terms' block. Both
  are kept by whatever keeps their headers and their regions (`doneF_keep`, `termsF_keep`); a new term is its
  monomial's clone and its coefficient's two words (`termIn_new`), a new `Form` its terms' block (`formIn_new`).

  ## Main definitions

  * `DoneF`, `TermsF`, `CloneAt`

  ## Main results

  * `doneF_keep`, `doneF_mono`, `doneF_succ`, `elems_of_doneF`
  * `termsF_keep`, `termsF_succ`, `termIn_new`, `formIn_new`
  * `formIn_parts`, `src_of`, `cloneAt_of`: the source's terms, and the monomial's clone
-/

import Rv64mc.Proof.Layout.AddScaledVals

namespace Rv64mc.Proof.Layout.SpecExtendFormVals

open RiscvZkvm.Rv64 Rv64mc.Spec.Layout
open Rv64mc.Proof.Layout.FormInKeep (KeepsIn formIn_keep)
open Rv64mc.Proof.Layout.AddScaledVals (add_add termIn_keep' termIn_mono termIn_mono_hi formIn_mono)
open LeanVM.Protocol.Verifier (Form)
open LeanVM.Parameters (E)

/-- **The `j` clones done**: the `Form` at `P + 24 (l + i)` is the source's `fs[i]`, in `[lo, H)`. -/
def DoneF (fs : List Form) (lo H P : Word) (l j : Nat) (M : MachineState) : Prop :=
  ∀ i (hi : i < fs.length), i < j → FormIn lo H M (P + BitVec.ofNat 64 (24 * (l + i))) fs[i]

/-- **The `t` terms cloned** into the block `T`: the term at `T + 40 s` is `f`'s term `s`, its monomial's buffer in
    `[lo, hi)`. -/
def TermsF (f : Form) (lo hi T : Word) (t : Nat) (M : MachineState) : Prop :=
  ∀ s (hs : s < f.terms.length), s < t → TermIn lo hi M (T + BitVec.ofNat 64 (40 * s)) f.terms[s]

/-- **A monomial's clone at `S`**: the vector of `mo`, its capacity its length, its buffer in `[lo, hi)`. -/
def CloneAt (M : MachineState) (S lo hi : Word) (mo : List Nat) : Prop :=
  ∃ qc, VecAt UsizesAt M S qc mo.length mo ∧
    (mo.length = 0 ∨ (lo.toNat ≤ qc.toNat ∧ qc.toNat + 8 * mo.length ≤ hi.toNat))

/-! ## The clones done -/

theorem doneF_keep {fs : List Form} {lo H P : Word} {l j : Nat} {M M' : MachineState} (h : DoneF fs lo H P l j M)
    (hP : P.toNat + 24 * (l + j) < 2 ^ 64)
    (hhdr : ∀ b : Word, P.toNat + 24 * l ≤ b.toNat → b.toNat < P.toNat + 24 * (l + j) → M'.getMem b = M.getMem b)
    (hk : KeepsIn M M' lo H) : DoneF fs lo H P l j M' := fun i hi hij => by
  refine formIn_keep (h i hi hij) (fun k hk3 => hhdr _ ?_ ?_) hk <;>
    rw [add_add, toNat_add_ofNat (by omega)] <;> omega

theorem doneF_mono {fs : List Form} {lo H H' P : Word} {l j : Nat} {M : MachineState} (h : DoneF fs lo H P l j M)
    (hH : H.toNat ≤ H'.toNat) : DoneF fs lo H' P l j M := fun i hi hij => formIn_mono (h i hi hij) hH

theorem doneF_succ {fs : List Form} {lo H P : Word} {l j : Nat} {M : MachineState} {f : Form}
    (h : DoneF fs lo H P l j M) (hf : fs[j]? = some f) (hF : FormIn lo H M (P + BitVec.ofNat 64 (24 * (l + j))) f) :
    DoneF fs lo H P l (j + 1) M := fun i hi hij => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h' | h'
  · exact h i hi h'
  · subst h'
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hf
    rw [hf]; exact hF

/-- **All clones done**: the `n` new `Form`s from `P + 24 l` are `fs`. -/
theorem elems_of_doneF {fs : List Form} {lo H P : Word} {l : Nat} {M : MachineState}
    (h : DoneF fs lo H P l fs.length M) (hP : P.toNat + 24 * (l + fs.length) < 2 ^ 64) :
    ElemsAt 24 (FormIn lo H) M (P + BitVec.ofNat 64 (24 * l)) fs := by
  refine ⟨by rw [toNat_add_ofNat (by omega)]; omega, fun k hk => ?_⟩
  rw [add_add, ← Nat.mul_add]
  exact h k hk hk

/-! ## The terms cloned -/

theorem termsF_keep {f : Form} {lo hi hi' T : Word} {t : Nat} {M M' : MachineState} (h : TermsF f lo hi T t M)
    (hT : T.toNat + 40 * t < 2 ^ 64)
    (hhdr : ∀ b : Word, T.toNat ≤ b.toNat → b.toNat < T.toNat + 40 * t → M'.getMem b = M.getMem b)
    (hk : KeepsIn M M' lo hi) (hh : hi.toNat ≤ hi'.toNat) : TermsF f lo hi' T t M' := fun s hs hst => by
  have hS := h s hs hst
  have eS : (T + BitVec.ofNat 64 (40 * s)).toNat = T.toNat + 40 * s := toNat_add_ofNat (by omega)
  refine termIn_mono_hi (termIn_keep' hS (fun o ho _ => hhdr _ ?_ ?_) fun k hk' => ?_) hh
  · rw [add_add, toNat_add_ofNat (by omega)]; omega
  · rw [add_add, toNat_add_ofNat (by omega)]; omega
  · obtain ⟨h1, h2⟩ := termIn_mono hS
    rcases h2 with h2 | ⟨h2, h3⟩
    · omega
    · exact hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)

theorem termsF_succ {f : Form} {lo hi T : Word} {t : Nat} {M : MachineState} {x : List Nat × E}
    (h : TermsF f lo hi T t M) (hx : f.terms[t]? = some x) (hX : TermIn lo hi M (T + BitVec.ofNat 64 (40 * t)) x) :
    TermsF f lo hi T (t + 1) M := fun s hs hst => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hst with h' | h'
  · exact h s hs h'
  · subst h'
    rw [List.getElem?_eq_getElem hs, Option.some.injEq] at hx
    rw [hx]; exact hX

/-- **A new term at `A`**: its header the clone's at `S`, its coefficient the limbs of `x.2`, the clone's buffer
    kept. -/
theorem termIn_new {M M' : MachineState} {A S lo hi : Word} {x : List Nat × E} (hC : CloneAt M S lo hi x.1)
    (hh : ∀ o, o < 3 → M'.getMem (A + BitVec.ofNat 64 (8 * o)) = M.getMem (S + BitVec.ofNat 64 (8 * o)))
    (h24 : M'.getMem (A + 24#64) = (Model.limbs x.2).1) (h32 : M'.getMem (A + 32#64) = (Model.limbs x.2).2)
    (hk : KeepsIn M M' lo hi) : TermIn lo hi M' A x := by
  obtain ⟨qc, hv, hr⟩ := hC
  have h0 := hh 0 (by omega)
  have h1 := hh 1 (by omega)
  have h2 := hh 2 (by omega)
  simp only [Nat.mul_zero, Nat.mul_one, show (8 * 2 : Nat) = 16 from rfl] at h0 h1 h2
  refine ⟨qc, x.1.length, ⟨?_, ?_, ?_, hv.len_le, hv.cap_lt, hv.elems.1, fun k hk' => ?_⟩, ?_, ?_⟩
  · unfold vecPtr; simp only [Layouts.Vec.ptr]; rw [h1]; exact hv.ptr_eq
  · unfold vecCap; simp only [Layouts.Vec.cap]; rw [h0]; exact hv.cap_eq
  · unfold vecLen; simp only [Layouts.Vec.len]; rw [h2]; exact hv.len_eq
  · simp only [List.length_map] at hk'
    have hb := hv.elems.1
    simp only [List.length_map] at hb
    rcases hr with hr | ⟨hr1, hr2⟩
    · omega
    · rw [hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
      exact hv.elems.2 k (by simpa using hk')
  · rcases hr with hr | hr
    · exact .inl hr
    · exact .inr hr
  · unfold EAt
    simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, Layouts.E.c1]
    rw [add_add, add_add]
    exact ⟨h24, h32⟩

theorem termIn_lo {lo lo' hi a : Word} {M : MachineState} {x : List Nat × E} (h : TermIn lo hi M a x)
    (hl : lo'.toNat ≤ lo.toNat) : TermIn lo' hi M a x := by
  obtain ⟨q, cap, hv, hb, he⟩ := h
  refine ⟨q, cap, hv, ?_, he⟩
  rcases hb with h | ⟨h1, h2⟩
  · exact .inl h
  · exact .inr ⟨by omega, h2⟩

/-- **A new `Form` at `A`**: its header `(c, Q, L)`, either empty or `L` terms in the block `Q` within `[lo, hi)`,
    each `f`'s term, their monomials' buffers above the block. -/
theorem formIn_new {M : MachineState} {A c Q L lo hi : Word} {f : Form}
    (h0 : M.getMem A = c) (h8 : M.getMem (A + 8#64) = Q) (h16 : M.getMem (A + 16#64) = L)
    (hlen : L.toNat = f.terms.length) (hL : L.toNat * 40 < 2 ^ 63)
    (hnew : c.toNat = 0 ∧ L.toNat = 0 ∨ c = L ∧ lo.toNat ≤ Q.toNat ∧ Q.toNat + 40 * L.toNat ≤ hi.toNat ∧
      TermsF f (Q + BitVec.ofNat 64 (40 * L.toNat)) hi Q L.toNat M) :
    FormIn lo hi M A f := by
  have hq : Q.toNat + 40 * L.toNat < 2 ^ 64 ∨ L.toNat = 0 := by
    rcases hnew with ⟨-, h⟩ | ⟨-, -, h, -⟩
    · exact .inr h
    · exact .inl (by have := hi.isLt; omega)
  have hQ : vecPtr M A = Q := by unfold vecPtr; simp only [Layouts.Vec.ptr]; exact h8
  have hLn : vecLen M A = BitVec.ofNat 64 f.terms.length := by
    unfold vecLen; simp only [Layouts.Vec.len]; rw [h16, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rcases hnew with ⟨hc, hL0⟩ | ⟨hc, h1, h2, hT⟩
  · have hnil : f.terms.length = 0 := by omega
    refine ⟨Q, 0, ⟨hQ, ?_, hLn, by omega, by omega, ⟨by rw [hnil]; have := Q.isLt; omega,
      fun k hk => absurd hk (by omega)⟩⟩,
      .inl rfl⟩
    unfold vecCap; simp only [Layouts.Vec.cap]
    rw [show A + BitVec.ofNat 64 0 = A from BitVec.add_zero _, h0]
    exact BitVec.eq_of_toNat_eq (by rw [hc]; rfl)
  · refine ⟨Q, L.toNat, ⟨hQ, ?_, hLn, by omega, by omega, ⟨by simp only [Layouts.VecUsizeE.byteSize]; omega,
      fun k hk => ?_⟩⟩, .inr ⟨h1, by simp only [Layouts.VecUsizeE.byteSize]; omega⟩⟩
    · unfold vecCap; simp only [Layouts.Vec.cap]
      rw [show A + BitVec.ofNat 64 0 = A from BitVec.add_zero _, h0, hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp only [Layouts.VecUsizeE.byteSize]
      exact termIn_lo (hT k hk (by omega)) (by rw [toNat_add_ofNat (by omega)]; omega)

/-! ## The source -/

/-- **A source `Form`'s parts**: its length, and each term `TermIn` at `P + 40 s`, its 40 bytes in `[lo, hi)`. -/
theorem formIn_parts {lo hi a : Word} {m : MachineState} {f : Form} (h : FormIn lo hi m a f) :
    (vecLen m a).toNat = f.terms.length ∧ f.terms.length < 2 ^ 63 ∧ ∀ s (hs : s < f.terms.length),
      TermIn lo hi m (vecPtr m a + BitVec.ofNat 64 (40 * s)) f.terms[s] ∧
      (vecPtr m a + BitVec.ofNat 64 (40 * s)).toNat = (vecPtr m a).toNat + 40 * s ∧
      lo.toNat ≤ (vecPtr m a).toNat + 40 * s ∧ (vecPtr m a).toNat + 40 * s + 40 ≤ hi.toNat := by
  obtain ⟨q, cap, hv, hb⟩ := h
  have hl := hv.len_le
  have hc := hv.cap_lt
  refine ⟨by rw [hv.len_eq, BitVec.toNat_ofNat]; omega, by omega, fun s hs => ?_⟩
  have he := hv.elems
  simp only [Layouts.VecUsizeE.byteSize] at he hb
  rw [hv.ptr_eq]
  rcases hb with hb | ⟨hb1, hb2⟩
  · omega
  · have := Nat.mul_le_mul_left 40 (show s + 1 ≤ cap by omega)
    exact ⟨he.2 s hs, toNat_add_ofNat (by omega), by omega, by omega⟩

/-- **A source term read in a memory agreeing on its region**: its monomial's words, length and coefficient, the
    monomial apart from `S`'s 24 bytes. -/
theorem src_of {m M : MachineState} {lo hi src S : Word} {x : List Nat × E} (hT : TermIn lo hi m src x)
    (h1 : lo.toNat ≤ src.toNat) (h2 : src.toNat + 40 ≤ hi.toNat) (hk : KeepsIn m M lo hi) (hS : hi.toNat ≤ S.toNat) :
    WordsAt M (M.getMem (src + 8#64)) (x.1.map (BitVec.ofNat 64)) ∧
      (M.getMem (src + 16#64)).toNat = (x.1.map (BitVec.ofNat 64)).length ∧
      ((x.1.map (BitVec.ofNat 64)).length = 0 ∨
        (M.getMem (src + 8#64)).toNat + 8 * (x.1.map (BitVec.ofNat 64)).length ≤ S.toNat ∨
        S.toNat + 24 ≤ (M.getMem (src + 8#64)).toNat) ∧
      M.getMem (src + 24#64) = (Model.limbs x.2).1 ∧ M.getMem (src + 32#64) = (Model.limbs x.2).2 ∧
      x.1.length < 2 ^ 63 := by
  obtain ⟨q, cap, hv, hb, he⟩ := hT
  have hhi := hi.isLt
  have k : ∀ o, o < 40 → M.getMem (src + BitVec.ofNat 64 o) = m.getMem (src + BitVec.ofNat 64 o) := fun o ho =>
    hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have e8 : M.getMem (src + 8#64) = q := (k 8 (by omega)).trans hv.ptr_eq
  have e16 : M.getMem (src + 16#64) = BitVec.ofNat 64 x.1.length := (k 16 (by omega)).trans hv.len_eq
  have hl := hv.len_le
  have hc := hv.cap_lt
  have hw := hv.elems
  unfold UsizesAt at hw
  have hreg : x.1.length = 0 ∨ (lo.toNat ≤ q.toNat ∧ q.toNat + 8 * x.1.length ≤ hi.toNat) := by
    rcases hb with hb | ⟨hb1, hb2⟩
    · left; omega
    · right; have := Nat.mul_le_mul_left 8 hl; exact ⟨hb1, by omega⟩
  unfold EAt at he
  simp only [Layouts.VecUsizeE.f1, Layouts.E.c0, Layouts.E.c1, add_add] at he
  rw [e8, e16, k 24 (by omega), k 32 (by omega)]
  simp only [List.length_map, BitVec.toNat_ofNat]
  refine ⟨⟨by have := hw.1; simpa using this, fun j hj => ?_⟩, by omega, ?_, he.1, he.2, by omega⟩
  · simp only [List.length_map] at hj
    have := hw.1
    simp only [List.length_map] at this
    rcases hreg with h | ⟨h3, h4⟩
    · omega
    · rw [hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)]
      exact hw.2 j (by simpa using hj)
  · rcases hreg with h | ⟨h3, h4⟩
    · exact .inl h
    · exact .inr (.inl (by omega))

/-- **The clone after `clone`**: its header's capacity and length the source's length, its words the source's, its
    buffer new unless empty. -/
theorem cloneAt_of {M' : MachineState} {S n lo hi : Word} {mo : List Nat}
    (hw : WordsAt M' (vecPtr M' S) (mo.map (BitVec.ofNat 64))) (hcap : vecCap M' S = n) (hlen : vecLen M' S = n)
    (hn : n.toNat = mo.length) (hlt : mo.length < 2 ^ 63)
    (hfr : n.toNat = 0 ∨ (lo.toNat ≤ (vecPtr M' S).toNat ∧ (vecPtr M' S).toNat + n.toNat * 8 ≤ hi.toNat)) :
    CloneAt M' S lo hi mo := by
  have en : n = BitVec.ofNat 64 mo.length := by rw [← hn, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨vecPtr M' S, ⟨rfl, by rw [hcap, en], by rw [hlen, en], le_rfl, hlt, hw⟩, ?_⟩
  rcases hfr with h | ⟨h1, h2⟩
  · exact .inl (by omega)
  · exact .inr ⟨h1, by omega⟩

end Rv64mc.Proof.Layout.SpecExtendFormVals

/-
  Rv64mcFaithful.ProofF.Layout.FormEval.Loop

  **`Form::evaluate`'s term loop** (labels 69 to 82, 61): the term's head (`head_step`: the accumulator and `k`
  stored, the term's monomial length and coefficient loaded, then the monomial loop or, for an empty monomial, the
  term's tail), and the induction over the terms (`term_loop`), from `Parts.lean`'s `mono_loop` and `tail_step`.
  The terms are read through `TermsAt`: each term's words at `ptrT + 40 k` in the entry's memory, readable (`Rd`),
  and its monomial at its pointer (`MonoAt`).

  ## Main definitions

  * `TermAt`, `TermsAt`

  ## Main results

  * `off40`, `head_step`, `term_loop`
-/

import Rv64mcFaithful.ProofF.Layout.FormEval.Parts
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.Layout.FormEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.Form.Evaluate (Link tmpl)
open Rv64mc.ProofF.Heap (toNat_neg)

/-- **Term `k` at `ptrT + 40 k`** in `m0`: its monomial's pointer `mptr` and length, its coefficient's limbs, each
word readable, the monomial's indices at `mptr`. -/
def TermAt (env : EnvH) (top : Word) (m0 : MachineState) (ptrT : Word) (k : ℕ) (t : List ℕ × E) (mptr : Word) :
    Prop :=
  m0.getMem (ptrT + BitVec.ofNat 64 (40 * k) + 8#64) = mptr ∧
    m0.getMem (ptrT + BitVec.ofNat 64 (40 * k) + 16#64) = BitVec.ofNat 64 t.1.length ∧ t.1.length < 2 ^ 64 ∧
    m0.getMem (ptrT + BitVec.ofNat 64 (40 * k) + 24#64) = (Model.limbs t.2).1 ∧
    m0.getMem (ptrT + BitVec.ofNat 64 (40 * k) + 32#64) = (Model.limbs t.2).2 ∧
    Rd env top (ptrT + BitVec.ofNat 64 (40 * k) + 8#64) ∧ Rd env top (ptrT + BitVec.ofNat 64 (40 * k) + 16#64) ∧
    Rd env top (ptrT + BitVec.ofNat 64 (40 * k) + 24#64) ∧ Rd env top (ptrT + BitVec.ofNat 64 (40 * k) + 32#64) ∧
    MonoAt env top m0 mptr t.1

/-- **Every term of `f`** at `ptrT`. -/
def TermsAt (env : EnvH) (top : Word) (m0 : MachineState) (ptrT : Word) (f : Form) : Prop :=
  ∀ k (h : k < f.terms.length), ∃ mptr, TermAt env top m0 ptrT k f.terms[k] mptr

/-- The code's `(k <<< 5) + (k <<< 3)`. -/
theorem off40 (k : ℕ) :
    BitVec.ofNat 64 k <<< 5 + BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (40 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- The head's three stores: the accumulator's limbs at `0x18`, `0x20`, `k` at `0x10`. -/
abbrev headMem (M : MachineState) (top : Word) (a : Model.Limbs) (k : Word) : MachineState :=
  ((M.setMem (top + 18446744073709551304#64) a.1).setMem (top + 18446744073709551312#64) a.2).setMem
    (top + 18446744073709551296#64) k

/-- **The head's stores keep what is read through `Fr` and set the loop state.** -/
theorem headMem_ok {env : EnvH} {f : Form} {cols : List E} {top : Word} {regs : Reg → Word} {ptrT : Word}
    {m0 M : MachineState} {k : ℕ} (hroom : env.stackLimit.toNat + 0x150 ≤ top.toNat)
    (hC : Consts top regs ptrT (BitVec.ofNat 64 f.terms.length) M) (hfr : Fr env top m0 M) :
    (∀ a, Rd env top a →
      (headMem M top (Model.limbs (accK f cols k)) (BitVec.ofNat 64 k)).getMem a = m0.getMem a) ∧
    Acc f cols top k (headMem M top (Model.limbs (accK f cols k)) (BitVec.ofNat 64 k)) ∧
    Consts top regs ptrT (BitVec.ofNat 64 f.terms.length)
      (headMem M top (Model.limbs (accK f cols k)) (BitVec.ofNat 64 k)) ∧
    Fr env top m0 (headMem M top (Model.limbs (accK f cols k)) (BitVec.ofNat 64 k)) := by
  obtain ⟨hf, hst, hcode⟩ := hfr
  have t1 : (top + 18446744073709551304#64).toNat = top.toNat - 312 := toNat_neg rfl (by omega)
  have t2 : (top + 18446744073709551312#64).toNat = top.toNat - 304 := toNat_neg rfl (by omega)
  have t3 : (top + 18446744073709551296#64).toNat = top.toNat - 320 := toNat_neg rfl (by omega)
  have n12 : top + 18446744073709551304#64 ≠ top + 18446744073709551312#64 := fun e => by simp at e
  have n13 : top + 18446744073709551304#64 ≠ top + 18446744073709551296#64 := fun e => by simp at e
  have n23 : top + 18446744073709551312#64 ≠ top + 18446744073709551296#64 := fun e => by simp at e
  refine ⟨fun a hr => ?_, ⟨?_, ?_, ?_⟩, ((hC.set (by decide)).set (by decide)).set (by decide), ?_, ?_, ?_⟩
  · have ne : ∀ c : Word, env.stackLimit.toNat ≤ (top + c).toNat → (top + c).toNat < top.toNat →
        a ≠ top + c :=
      fun c h1 h2 e => hr.2.2 (e ▸ ⟨h1, h2⟩)
    rw [MachineState.getMem_setMem_ne (ne _ (by rw [t3]; omega) (by rw [t3]; omega)),
      MachineState.getMem_setMem_ne (ne _ (by rw [t2]; omega) (by rw [t2]; omega)),
      MachineState.getMem_setMem_ne (ne _ (by rw [t1]; omega) (by rw [t1]; omega))]
    exact hf a hr.2.2
  · exact MachineState.getMem_setMem_eq
  · rw [MachineState.getMem_setMem_ne n13, MachineState.getMem_setMem_ne n12, MachineState.getMem_setMem_eq]
  · rw [MachineState.getMem_setMem_ne n23, MachineState.getMem_setMem_eq]
  · exact ((hf.setMem ⟨by rw [t1]; omega, by rw [t1]; omega⟩).setMem
      ⟨by rw [t2]; omega, by rw [t2]; omega⟩).setMem
      ⟨by rw [t3]; omega, by rw [t3]; omega⟩
  · exact EnvH.static_setMem_stack (EnvH.static_setMem_stack (EnvH.static_setMem_stack hst (by rw [t1]; omega))
      (by rw [t2]; omega)) (by rw [t3]; omega)
  · simp only [MachineState.code_setMem]; exact hcode

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {f : Form} {cols : List E} {regs : Reg → Word} {m0 : MachineState}

set_option rv_sym.heap true in
/-- **The term's head** (labels 69 to 81): the accumulator and `k` stored, term `k`'s monomial length and
coefficient loaded; an empty monomial goes to the term's tail (label 61), else the monomial loop (label 82). -/
theorem head_step (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top m0)
    (hroom : env.stackLimit.toNat + 0x150 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {ptrT : Word} {k : ℕ}
    (hTs : TermsAt env top m0 ptrT f) {r : Reg → Word} {M : MachineState}
    (hH : HT env f cols top regs ptrT m0 k r M)
    (hM : ∀ mptr (hk : k < f.terms.length), MonoAt env top m0 mptr f.terms[k].1 → f.terms[k].1.length < 2 ^ 64 →
      ∀ r' M', HM env f cols top regs ptrT mptr m0 k 0 hk r' M' → At p i Q ret top rest 164 r' M')
    (hX : ∀ (hk : k < f.terms.length) r' M', H61 env f cols top regs ptrT m0 k hk r' M' →
      At p i Q ret top rest 122 r' M') :
    At p i Q ret top rest 138 r M := by
  obtain ⟨h2, h14, h13, h11, hk, hg, hC, hfr, hst, hcode⟩ := hH
  obtain ⟨mptr, hm8, hm16, hml, hm24, hm32, rd8, rd16, rd24, rd32, hmo⟩ := hTs k hk
  have c17 : M.getMem (top + 18446744073709551280#64) = ptrT := hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ho := off40 k
  obtain ⟨hrd, hA, hC', hFr'⟩ := headMem_ok (cols := cols) (k := k) hroom hC ⟨hfr, hst, hcode⟩
  simp only [headMem] at hrd hA hC' hFr'
  have hR := And.intro h2 (And.intro h14 (And.intro h13 h11))
  unfold At
  rv_introT hR
  rv_symTH hp stop [164, 122]
  all_goals simp only [c17, ho]
  · exact rd16.1
  · exact rd16.2.1
  · exact rd24.1
  · exact rd24.2.1
  · exact rd32.1
  · exact rd32.2.1
  · -- an empty monomial: the term's tail
    simp only [c17, ho] at hc
    simp only [hrd _ rd16, hrd _ rd24, hrd _ rd32, hm16, hm24, hm32] at hc ⊢
    have hz : f.terms[k].1.length = 0 := by
      have := congrArg BitVec.toNat hc; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hml] at this; exact this
    have hnil : f.terms[k].1 = [] := List.eq_nil_of_length_eq_zero hz
    have htv : termValue (colF cols) f.terms[k] = f.terms[k].2 := by unfold termValue; rw [hnil]; rfl
    apply hX hk
    refine ⟨rfl, by rw [htv]; rfl, by rw [htv]; rfl, good_succ hk hg fun j hj => ?_, hA, hC', hFr'⟩
    rw [hnil] at hj; exact absurd hj (Nat.not_lt_zero _)
  · exact rd8.1
  · exact rd8.2.1
  · -- the monomial loop
    simp only [c17, ho] at hc
    simp only [hrd _ rd8, hrd _ rd16, hrd _ rd24, hrd _ rd32, hm8, hm16, hm24, hm32] at hc ⊢
    have hpos : 0 < f.terms[k].1.length := by
      rcases Nat.eq_zero_or_pos f.terms[k].1.length with h0 | h0
      · exact absurd (by rw [h0]) hc
      · exact h0
    apply hM mptr hk hmo hml
    exact ⟨rfl, by rw [show mptr + BitVec.ofNat 64 (8 * 0) = mptr by simp]; rfl, by rw [Nat.sub_zero]; rfl, hpos,
      by rw [tvJ_zero]; rfl, by rw [tvJ_zero]; rfl, hg, fun _ _ h => absurd h (Nat.not_lt_zero _), hA, hC', hFr'⟩


/-- **The term loop** (label 69): every term (`head_step`, `mono_loop`, `tail_step`), then the epilogue (label
812), by induction on the terms left. -/
theorem term_loop (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {needB : Nat}
    (hB : AbortsH env p L.panicBoundsCheck.idx needB) (hMB : MulBlock env p i)
    (hW : WindowsH env top m0) (hroom : env.stackLimit.toNat + 0x150 + needB ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    (hstop : ∀ (fr : Frame) (st : List Frame) (r' : Reg → Word) (m' : MachineState),
      r' .x10 = 2 ∧ FormFail f cols → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    {ptrT : Word} (hTs : TermsAt env top m0 ptrT f) (hn64 : f.terms.length < 2 ^ 64)
    (hcol : ColAt env top m0 (regs .x11) cols) (hlen : regs .x12 = BitVec.ofNat 64 cols.length)
    (hcl : cols.length < 2 ^ 28)
    (hX : ∀ r' M', HX env f cols top regs m0 r' M' → At p i Q ret top rest 1624 r' M') :
    ∀ (n k : ℕ) (r : Reg → Word) (M : MachineState), f.terms.length - k = n →
      HT env f cols top regs ptrT m0 k r M → At p i Q ret top rest 138 r M
  | 0, _, _, _, hn, hH => absurd hH.2.2.2.2.1 (by omega)
  | n + 1, k, r, M, hn, hH =>
    have tail : ∀ (hk : k < f.terms.length) r' M', H61 env f cols top regs ptrT m0 k hk r' M' →
        At p i Q ret top rest 122 r' M' := fun hk r' M' h61 =>
      tail_step hp hW (by omega) h16 hk hn64 h61
        (fun r3 M3 hT => term_loop hp hL hB hMB hW hroom h16 hstop hTs hn64 hcol hlen hcl hX n (k + 1) r3 M3
          (by omega) hT) hX
    head_step hp hW (by omega) h16 hTs hH
      (fun mptr hk hmo hml r' M' hHM => mono_loop hp hL hB hMB hW hroom h16 hstop hk hmo hml hcol hlen hcl
        (tail hk) _ 0 r' M' rfl hHM) tail

end Rv64mc.ProofF.Layout.FormEval

/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeC

  **The `Some f` round's sum loop** (labels 102 to 113): the tail's limbs XORed into `s1`, `s0`, to the cut `S114`
  (`sc_ok`, by induction on the elements left).

  ## Main definitions

  * `L108`: the loop's head after `j` elements; `S114`: the sum done

  ## Main results

  * `ns_regs`, `ns_buf`, `sc_enter`, `sc_body`, `sc_ok`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.SomeB

namespace Rv64mc.ProofF.Transcript.Sumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Sumcheck (Link tmpl)
open LeanVM.Parameters (E)

variable {X : Ctx} {need : Nat}

/-- **`Ns` at registers agreeing on the ones it names** (the memory unchanged). -/
theorem ns_regs (O : X.Ok need) {k : Nat} {f : E} {pt : List E} {c : E} {tk : Model.TState} {Q : Word}
    {tail : List E} {t2 : Model.TState} {bt : List Hole} {cap : Nat} {hd : Word} {r r' : Reg → Word}
    {M : MachineState} (h : Ns X k f pt c tk Q tail t2 bt cap hd r M) (h2 : r' .x2 = r .x2)
    (h18 : r' .x18 = r .x18) (h19 : r' .x19 = r .x19) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21)
    (h22 : r' .x22 = r .x22) (h23 : r' .x23 = r .x23) (h24 : r' .x24 = r .x24) (h25 : r' .x25 = r .x25)
    (h26 : r' .x26 = r .x26) (h27 : r' .x27 = r .x27) : Ns X k f pt c tk Q tail t2 bt cap hd r' M := by
  obtain ⟨⟨F, hE, hX, ⟨y18, y19, y20, y21, y22, y24, y27⟩, hrest⟩, hH, T, s78, s80, s70, hns2, s40, a8, alo, ahi,
    x26, x25, hTB⟩ := h
  exact ⟨⟨Fr.loc O F (FrameW.refl _ M) rfl (h2.trans F.2.2.1), hE, hX, ⟨h18.trans y18, h19.trans y19,
    h20.trans y20, h21.trans y21, h22.trans y22, h24.trans y24, h27.trans y27⟩, hrest⟩, hH, T, s78, s80, s70, hns2,
    s40, a8, alo, ahi, h26.trans x26, h25.trans x25, by rw [h23]; exact hTB⟩

/-- **The tail's buffer lies in the heap** once it holds an element. -/
theorem ns_buf {k : Nat} {f : E} {pt : List E} {c : E} {tk : Model.TState} {Q : Word} {tail : List E}
    {t2 : Model.TState} {bt : List Hole} {cap : Nat} {hd : Word} {r : Reg → Word} {M : MachineState}
    (h : Ns X k f pt c tk Q tail t2 bt cap hd r M) (hl : 0 < tail.length) :
    X.env.alloc.bottom ≤ (r .x23).toNat ∧ (r .x23).toNat + 16 * cap ≤ X.env.alloc.top ∧ (r .x23).toNat % 8 = 0 := by
  obtain ⟨-, ⟨g, hA, -, -, -⟩, -, -, -, -, -, -, -, -, -, -, -, ⟨hB, hlen, -⟩⟩ := h
  rcases hB with ⟨h0, -⟩ | ⟨-, b, rfl, ha, hs⟩
  · omega
  · have hg := hA.1
    obtain ⟨-, h8, -, hbk⟩ :=
      hg.2.2.1.block b (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
    rw [hg.1, hg.2.1] at hbk
    have := le_alignSize (16 * cap)
    simp only [Hole.stop] at hbk
    omega

/-- **The loop's head after `j` of the tail's elements** (label 108): the cursor at element `j`'s high limb in `a0`,
the end in `a1`, the low and high limbs' XOR so far in `s1`, `s0`. -/
def L108 (X : Ctx) (k n j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bt cap hd, Ns X k f pt c tk Q tail t2 bt cap hd r M ∧ tail.length = n ∧ j < n ∧
    r .x10 = r .x23 + BitVec.ofNat 64 (8 + 16 * j) ∧ r .x11 = r .x23 + BitVec.ofNat 64 (8 + 16 * tail.length) ∧
    r .x9 = (Model.limbs (Model.sumRust (tail.take j))).1 ∧ r .x8 = (Model.limbs (Model.sumRust (tail.take j))).2

/-- **The sum done** (label 114): `Σ tail`'s limbs in `s1`, `s0`. -/
def S114 (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ pt c tk Q f tail t2 bt cap hd, Ns X k f pt c tk Q tail t2 bt cap hd r M ∧
    r .x9 = (Model.limbs (Model.sumRust tail)).1 ∧ r .x8 = (Model.limbs (Model.sumRust tail)).2

set_option rv_sym.heap true in
/-- **The loop's entry** (labels 102 to 107): no element to `S114`, else `L108 0`. -/
theorem sc_enter {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) {k : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (hL0 : ∀ n R M, L108 X k n 0 R M → At X p i Q rest 216 R M) (hS : ∀ R M, S114 X k R M → At X p i Q rest 228 R M)
    {R : Reg → Word} {M : MachineState} (h : S102 X k R M) : At X p i Q rest 204 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd, hNs⟩ := h
  have F := hNs.1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, x25, hTB⟩ := id hNs
  have hlt : tail.length < 2 ^ 64 := by have := hTB.2.1; have := hTB.2.2.1; omega
  have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x25 = BitVec.ofNat 64 tail.length := ⟨F.2.2.1, x25⟩
  have K : Unit → Ns X k f pt c tk Qp tail t2 bt cap hd R M := fun _ => hNs
  clear hNs hTB
  unfold At
  rv_introT hRr
  rv_symTH hp stop [216, 228]
  · have h0 : tail = [] := List.eq_nil_of_length_eq_zero (by
      have := congrArg BitVec.toNat hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this)
    subst h0
    refine hS _ _ ⟨pt, c, tk, Qp, f, [], t2, bt, cap, hd,
      ns_regs O (K ()) (by simp only [Tactic.rf]; exact F.2.2.1.symm)
      rfl rfl rfl rfl rfl rfl rfl (by simp only [Tactic.rf]; exact x25.symm) rfl rfl, ?_, ?_⟩ <;>
      simp only [Tactic.rf, limbs_sum_nil]
  · have hl0 : tail.length ≠ 0 := fun e => hc (by rw [e])
    refine hL0 _ _ _ ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd, ns_regs O (K ())
      (by simp only [Tactic.rf]; exact F.2.2.1.symm) rfl rfl rfl rfl rfl rfl rfl
      (by simp only [Tactic.rf]; exact x25.symm) rfl rfl, rfl, Nat.pos_of_ne_zero hl0, rfl, ?_, ?_, ?_⟩
    · simp only [Tactic.rf]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    · simp only [Tactic.rf, List.take_zero, limbs_sum_nil]
    · simp only [Tactic.rf, List.take_zero, limbs_sum_nil]

set_option rv_sym.heap true in
/-- **One pass of the loop** (labels 108 to 113): element `j`'s limbs XORed in; to `L108 (j + 1)`, or past the last
element to `S114`. -/
theorem sc_body {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) {k j : Nat} {n : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (hL : ∀ R M, L108 X k n (j + 1) R M → At X p i Q rest 216 R M)
    (hS : ∀ R M, S114 X k R M → At X p i Q rest 228 R M)
    {R : Reg → Word} {M : MachineState} (h : L108 X k n j R M) : At X p i Q rest 216 R M := by
  obtain ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd, hNs, rfl, hj, x10, x11, x9, x8⟩ := h
  have F := hNs.1.1
  have hbuf := ns_buf hNs (by omega)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hTB⟩ := id hNs
  obtain ⟨-, hlen, hcap, hpc, hel⟩ := hTB
  have hRr : R .x2 = X.top + 0xfffffffffffffeb0#64 ∧ R .x10 = R .x23 + BitVec.ofNat 64 (8 + 16 * j) ∧
      R .x11 = R .x23 + BitVec.ofNat 64 (8 + 16 * tail.length) := ⟨F.2.2.1, x10, x11⟩
  have K : Unit → Ns X k f pt c tk Qp tail t2 bt cap hd R M := fun _ => hNs
  clear hNs
  have hwf := O.win.winFacts
  unfold WinFacts at hwf
  have hsp := O.sp_toNat
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts X.env O.win
  unfold At
  rv_introT hRr
  have hlt : X.env.alloc.top < 2 ^ 64 - 16 := by have := X.env.stackLimit.isLt; omega
  have hA8 : (R .x23 + BitVec.ofNat 64 (8 + 16 * j)).toNat = (R .x23).toNat + 16 * j + 8 := by
    rw [toNat_add_ofNat (by omega)]; omega
  have hA : (R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64).toNat = (R .x23).toNat + 16 * j := by
    rw [BitVec.toNat_add, hA8, show (18446744073709551608#64 : Word).toNat = 18446744073709551608 from rfl]; omega
  have hA16 : (R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 16#64).toNat = (R .x23).toNat + 16 * j + 24 := by
    rw [toNat_add_ofNat (by rw [hA8]; omega), hA8]
  have hlo : M.getMem (R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64) =
      (Model.limbs tail[j]).1 := by
    have e : R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 18446744073709551608#64 =
        R .x23 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c0 := by
      apply BitVec.eq_of_toNat_eq
      rw [hA]; simp only [GenF.Layouts.E.c0, BitVec.add_zero]; rw [toNat_add_ofNat (by omega)]
    rw [e]; exact (hel j hj).1
  have hhi : M.getMem (R .x23 + BitVec.ofNat 64 (8 + 16 * j)) = (Model.limbs tail[j]).2 := by
    have e : R .x23 + BitVec.ofNat 64 (8 + 16 * j) =
        R .x23 + BitVec.ofNat 64 (16 * j) + BitVec.ofNat 64 GenF.Layouts.E.c1 := by
      apply BitVec.eq_of_toNat_eq
      rw [hA8]; simp only [GenF.Layouts.E.c1]
      rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
    rw [e]; exact (hel j hj).2
  have hE : (R .x23 + BitVec.ofNat 64 (8 + 16 * j) + 16#64 = R .x23 + BitVec.ofNat 64 (8 + 16 * tail.length)) ↔
      j + 1 = tail.length := by
    constructor
    · intro e; have := congrArg BitVec.toNat e
      rw [hA16, toNat_add_ofNat (by omega)] at this; omega
    · intro e; apply BitVec.eq_of_toNat_eq; rw [hA16, toNat_add_ofNat (by omega)]; omega
  rv_symTH hp stop [216, 228]
  all_goals try (rw [inWindow_iff]; omega)
  all_goals try omega
  · have hj1 : j + 1 < tail.length := by have := hE.not.1 hc; omega
    refine hL _ _ ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd, ns_regs O (K ())
      (by simp only [Tactic.rf]; exact F.2.2.1.symm) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, hj1, ?_, rfl, ?_,
      ?_⟩
    · simp only [Tactic.rf]; apply BitVec.eq_of_toNat_eq; rw [hA16, toNat_add_ofNat (by omega)]; omega
    · simp only [Tactic.rf, hlo, x9, limbs_sum_succ tail hj]
    · simp only [Tactic.rf, hhi, x8, limbs_sum_succ tail hj]
  · have hj1 := hE.1 hc
    have ht : tail.take (j + 1) = tail := by rw [hj1, List.take_length]
    have hs := limbs_sum_succ tail hj
    rw [ht] at hs
    refine hS _ _ ⟨pt, c, tk, Qp, f, tail, t2, bt, cap, hd, ns_regs O (K ())
      (by simp only [Tactic.rf]; exact F.2.2.1.symm) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_⟩
    · simp only [Tactic.rf, hlo, x9, hs]
    · simp only [Tactic.rf, hhi, x8, hs]

/-- **The sum loop** (labels 102 to 113): from `S102` to `S114`. -/
theorem sc_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (O : X.Ok need) {k : Nat} {Q : State rvIsa → Prop} {rest : List Frame}
    (hS : ∀ R M, S114 X k R M → At X p i Q rest 228 R M)
    {R : Reg → Word} {M : MachineState} (h : S102 X k R M) : At X p i Q rest 204 R M := by
  have hL : ∀ d n j R M, n - j = d → L108 X k n j R M → At X p i Q rest 216 R M := by
    intro d
    induction d with
    | zero => intro n j R M hd h; obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hj, -⟩ := h; omega
    | succ d ih => intro n j R M hd h; exact sc_body hp O (fun R M => ih n (j + 1) R M (by omega)) hS h
  exact sc_enter hp O (fun n R M => hL n n 0 R M rfl) hS h

end Rv64mc.ProofF.Transcript.Sumcheck

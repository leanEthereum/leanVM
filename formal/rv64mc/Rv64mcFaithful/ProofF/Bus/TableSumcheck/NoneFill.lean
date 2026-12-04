/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.NoneFill

  **`table_sumcheck`'s `vec![None; n]`'s tags** (labels 55 to 64, 82 to 84, after its allocation): the tag `0` stored
  at each of the `n` options of the buffer `[q, q + 24 n)`, the last after the loop (labels 61 to 63); to the
  `sumcheck` call's setup (label 85).

  ## Main definitions

  * `BKs`, `Nones`, `NfD`

  ## Main results

  * `nf_step`, `nf_loop`, `nf_head`, `nf_all`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WCut
import Rv64mcFaithful.ProofF.Bytecode.Evaluate.Cuts

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At Rd ptr_succ)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {M1 : MachineState}

/-- **The memory kept since `M1`** outside the buffer `[q, q + sz)`: everything else; the static data, the code. -/
def BKs (env : EnvH) (q : Word) (sz : Nat) (M1 M : MachineState) : Prop :=
  (∀ a : Word, a.toNat < q.toNat ∨ q.toNat + sz ≤ a.toNat → M.getMem a = M1.getMem a) ∧ env.Static M ∧
    M.code = M1.code

/-- The first `j` options' tags `None`'s. -/
def Nones (M : MachineState) (q : Word) (j : Nat) : Prop :=
  ∀ j' < j, M.getMem (q + BitVec.ofNat 64 (24 * j')) = 0#64

/-- **The buffer's words**: in a window, 8-aligned, off the static data; the buffer below `2 ^ 64`. -/
structure NfD (env : EnvH) (q : Word) (n : Nat) : Prop where
  win : ∀ j, j < n → inWindow (q + BitVec.ofNat 64 (24 * j)) 8 = true
  st : ∀ a : Word, q.toNat ≤ a.toNat → a.toNat < q.toNat + 24 * n →
    a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat
  sz : q.toNat + 24 * n < 2 ^ 64
  al : q.toNat % 8 = 0

theorem BKs.store {env : EnvH} {q : Word} {sz : Nat} {M1 M : MachineState} (h : BKs env q sz M1 M) {a v : Word}
    (hin : q.toNat ≤ a.toNat ∧ a.toNat + 8 ≤ q.toNat + sz)
    (hs : a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat) : BKs env q sz M1 (M.setMem a v) := by
  refine ⟨fun b hb => ?_, EnvH.static_setMem h.2.1 hs, by simp only [MachineState.code_setMem]; exact h.2.2⟩
  rw [MachineState.getMem_setMem_ne]
  · exact h.1 b hb
  · rintro rfl; omega

/-- A tag stored, the first `j + 1` tags `None`'s. -/
theorem Nones.store {M : MachineState} {q : Word} {n j : Nat} (h : Nones M q j) (hj : j < n)
    (hsz : q.toNat + 24 * n < 2 ^ 64) : Nones (M.setMem (q + BitVec.ofNat 64 (24 * j)) 0#64) q (j + 1) := by
  intro j' hj'
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h' | rfl
  · rw [MachineState.getMem_setMem_ne]
    · exact h j' h'
    · intro e
      have := congrArg BitVec.toNat e
      rw [toNat_off (by omega), toNat_off (by omega)] at this; omega
  · exact MachineState.getMem_setMem_eq ..

set_option maxHeartbeats 60000 in -- one short executor stretch, two heap stores, the frame's cases
set_option rv_sym.heap true in
/-- **One tag** (labels 61 to 63): option `j`, not the last. -/
theorem nf_step (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1) {q : Word} {n : Nat} (hD : NfD env q n)
    {j : Nat} {r : Reg → Word} {M : MachineState}
    (h10 : r .x10 = q + BitVec.ofNat 64 (24 * j)) (h11 : r .x11 = q + BitVec.ofNat 64 (24 * (n - 1)))
    (hj : j + 1 < n) (hone : Nones M q j) (hbk : BKs env q (24 * n) M1 M)
    (hnx : ∀ r' M', r' .x10 = q + BitVec.ofNat 64 (24 * (j + 1)) → r' .x11 = r .x11 → j + 2 < n →
      (∀ x : Reg, x ≠ .x10 → r' x = r x) → Nones M' q (j + 1) → BKs env q (24 * n) M1 M' →
      At p i Q ret top rest 122 r' M')
    (hex : ∀ r' M', (∀ x : Reg, x ≠ .x10 → r' x = r x) → Nones M' q n → BKs env q (24 * n) M1 M' →
      At p i Q ret top rest 170 r' M') :
    At p i Q ret top rest 122 r M := by
  have hWM : WindowsH env top M := hW.after hbk.2.2
  have hT := hD.sz
  have o0 : (q + BitVec.ofNat 64 (24 * j)).toNat = q.toNat + 24 * j := toNat_off (by omega)
  have o1 : (q + BitVec.ofNat 64 (24 * (j + 1))).toNat = q.toNat + 24 * (j + 1) := toNat_off (by omega)
  have w0 := hD.win j (by omega)
  have w1 := hD.win (j + 1) hj
  have s0 := hD.st (q + BitVec.ofNat 64 (24 * j)) (by omega) (by omega)
  have s1 := hD.st (q + BitVec.ofNat 64 (24 * (j + 1))) (by omega) (by omega)
  have hal := hD.al
  have e1 : q + BitVec.ofNat 64 (24 * j) + 24#64 = q + BitVec.ofNat 64 (24 * (j + 1)) := ptr_succ q 24 j
  have hbk' := hbk.store (v := 0#64) ⟨by omega, by omega⟩ s0
  have hone' := hone.store (by omega : j < n) hT
  have hR := And.intro h10 h11
  unfold At
  rv_introT hR
  rv_symTH hp stop [122, 170]
  all_goals try first
    | exact w0
    | (rw [e1]; exact w1)
    | exact hWM.noCodeAt w0 (by decide)
    | (rw [e1]; exact (hWM.after (by simp only [MachineState.code_setMem])).noCodeAt w1 (by decide))
    | (rw [e1]; omega)
    | omega
  all_goals first
    | (have hj2 : j + 2 < n := by
        rcases Nat.lt_or_ge (j + 2) n with h | h
        · exact h
        · exfalso; apply hc; rw [e1, show j + 1 = n - 1 by omega]
       exact hnx _ _ (by rw [Tactic.rf_get_x10, e1]) (by rw [Tactic.rf_get_x11, h11]) hj2
         (by intro x hx; cases x <;> first | rfl | exact absurd rfl hx | exact h11.symm) hone' hbk')
    | (have hj2 : j + 1 = n - 1 := by
        rw [e1] at hc
        have := congrArg BitVec.toNat hc
        rw [o1, toNat_off (by omega)] at this; omega
       have hn' := hone'.store (by omega : j + 1 < n) hT
       rw [show j + 1 + 1 = n by omega] at hn'
       rw [e1]
       exact hex _ _ (by intro x hx; cases x <;> first | rfl | exact absurd rfl hx | exact h11.symm) hn'
         (hbk'.store ⟨by omega, by omega⟩ s1))

/-- **The tags' loop** (label 61): from option `j`, every tag but the last stored. -/
theorem nf_loop (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1) {q : Word} {n : Nat} (hD : NfD env q n)
    {r0 : Reg → Word}
    (hex : ∀ r' M', (∀ x : Reg, x ≠ .x10 → r' x = r0 x) → Nones M' q n → BKs env q (24 * n) M1 M' →
      At p i Q ret top rest 170 r' M') :
    ∀ j r M, j + 1 < n → (∀ x : Reg, x ≠ .x10 → r x = r0 x) → r .x10 = q + BitVec.ofNat 64 (24 * j) →
      r .x11 = q + BitVec.ofNat 64 (24 * (n - 1)) → Nones M q j → BKs env q (24 * n) M1 M →
      At p i Q ret top rest 122 r M := by
  suffices h : ∀ d j r M, n - j = d → j + 1 < n → (∀ x : Reg, x ≠ .x10 → r x = r0 x) →
      r .x10 = q + BitVec.ofNat 64 (24 * j) → r .x11 = q + BitVec.ofNat 64 (24 * (n - 1)) → Nones M q j →
      BKs env q (24 * n) M1 M → At p i Q ret top rest 122 r M from fun j r M => h _ j r M rfl
  intro d
  induction d with
  | zero => intro j r M hd hj; omega
  | succ d ih =>
    intro j r M hd hj hfr h10 h11 hone hbk
    refine nf_step hp hW hD h10 h11 hj hone hbk (fun r' M' e10 e11 hj2 efr hone' hbk' =>
      ih (j + 1) r' M' (by omega) (by omega) (fun x hx => (efr x hx).trans (hfr x hx)) e10 (e11.trans h11) hone'
        hbk') (fun r' M' efr hone' hbk' => hex r' M' (fun x hx => (efr x hx).trans (hfr x hx)) hone' hbk')

theorem BKs.refl {env : EnvH} {q : Word} {sz : Nat} {M : MachineState} (h : env.Static M) : BKs env q sz M M :=
  ⟨fun _ _ => rfl, h, rfl⟩

set_option maxHeartbeats 10000 in -- three register moves into the loop
/-- **The loop's bounds** (labels 58 to 60): for `n ≥ 2`, the last option's address in `a1`, the first in `a0`. -/
theorem nf_head (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1) (hs : env.Static M1) {q : Word} {n : Nat}
    (hD : NfD env q n) (hn : 2 ≤ n) {r : Reg → Word} (h9 : r .x9 = BitVec.ofNat 64 (24 * n)) (h26 : r .x26 = q)
    (hk : ∀ r' M', (∀ x : Reg, x ≠ .x10 → x ≠ .x11 → r' x = r x) → Nones M' q n → BKs env q (24 * n) M1 M' →
      At p i Q ret top rest 170 r' M') :
    At p i Q ret top rest 116 r M1 := by
  have hT := hD.sz
  have hR := And.intro h9 h26
  unfold At
  rv_introT hR
  have e11 : BitVec.ofNat 64 (24 * n) + q + 18446744073709551592#64 = q + BitVec.ofNat 64 (24 * (n - 1)) := by
    bv_omega
  have hq0 : q + BitVec.ofNat 64 (24 * 0) = q := by simp
  rv_symTH hp stop [122]
  refine nf_loop hp hW hD ?_ 0 _ _ (by omega) (fun _ _ => rfl) ?_ ?_ (fun _ h => absurd h (Nat.not_lt_zero _))
    (BKs.refl hs)
  · intro r' M' efr hn hb
    refine hk r' M' (fun x h1 h2 => (efr x h1).trans ?_) hn hb
    cases x <;> first | exact absurd rfl h1 | exact absurd rfl h2 | rfl | exact h9.symm | exact h26.symm
  · rw [Tactic.rf_get_x10, hq0]
  · rw [Tactic.rf_get_x11, e11]

set_option maxHeartbeats 20000 in -- one short executor stretch, three arms, the frame's cases
set_option rv_sym.heap true in
/-- **`vec![None; n]`'s tags** (labels 55 to 64, 82 to 84): `n` and `24 n` in `s2`, `s1`, the buffer in `s10`; to
the `sumcheck` call's setup (label 85), `n` in `a6`. -/
theorem nf_all (hp : p[i]? = some (tmpl L)) (hW : WindowsH env top M1) (hs : env.Static M1) {q : Word} {n : Nat}
    (hD : NfD env q n) {r : Reg → Word} (h18 : r .x18 = BitVec.ofNat 64 n) (h9 : r .x9 = BitVec.ofNat 64 (24 * n))
    (h26 : r .x26 = q)
    (hk : ∀ r' M', r' .x16 = BitVec.ofNat 64 n → (∀ x : Reg, x ≠ .x10 → x ≠ .x11 → x ≠ .x16 → r' x = r x) →
      Nones M' q n → BKs env q (24 * n) M1 M' → At p i Q ret top rest 170 r' M') :
    At p i Q ret top rest 110 r M1 := by
  have hT := hD.sz
  have hq0 : q + BitVec.ofNat 64 (24 * 0) = q := by simp
  have w0 : 0 < n → inWindow q 8 = true := fun h => hq0 ▸ hD.win 0 h
  have n0 : BitVec.ofNat 64 n = 0#64 → n = 0 := by intro a; bv_omega
  have n1 : ¬BitVec.ofNat 64 n = 0#64 → BitVec.ofNat 64 n < 2#64 → n = 1 := by intro a b; bv_omega
  have n2 : 2#64 ≤ BitVec.ofNat 64 n → 2 ≤ n := by intro a; bv_omega
  have hnil : Nones M1 q 0 := fun _ h => absurd h (Nat.not_lt_zero _)
  have hR := And.intro h18 (And.intro h9 h26)
  unfold At
  rv_introT hR
  rv_symTH hp stop [116, 170]
  all_goals try first
    | exact w0 (by have := n1 hc hc_1; omega)
    | exact hW.noCodeAt (w0 (by have := n1 hc hc_1; omega)) (by decide)
  all_goals first
    | (have hn := n0 hc
       refine hk _ _ ?_ (fun x h1 h2 h3 => ?_) (fun _ h => absurd h (by omega)) (BKs.refl hs)
       · rw [Tactic.rf_get_x16]
       · cases x
         all_goals first
           | exact absurd rfl h1
           | exact absurd rfl h2
           | exact absurd rfl h3
           | rfl
           | exact h9.symm
           | exact h18.symm
           | exact h26.symm)
    | (have hn := n1 hc hc_1
       have hone := hnil.store (j := 0) (by omega) hT
       rw [hq0, show 0 + 1 = n by omega] at hone
       refine hk _ _ ?_ (fun x h1 h2 h3 => ?_) hone
         ((BKs.refl hs).store ⟨le_refl _, by omega⟩ (hD.st q (le_refl _) (by omega)))
       · rw [Tactic.rf_get_x16]
       · cases x
         all_goals first
           | exact absurd rfl h1
           | exact absurd rfl h2
           | exact absurd rfl h3
           | rfl
           | exact h9.symm
           | exact h18.symm
           | exact h26.symm)
    | (refine nf_head hp hW hs hD (n2 hc) ?_ ?_ (fun r' M' efr hn hb => hk r' M' ?_ (fun x h1 h2 h3 =>
          (efr x h1 h2).trans ?_) hn hb)
       · rw [Tactic.rf_get_x9]
       · rw [Tactic.rf_get_x26]
       · rw [efr _ (by decide) (by decide), Tactic.rf_get_x16]
       · cases x
         all_goals first
           | exact absurd rfl h1
           | exact absurd rfl h2
           | exact absurd rfl h3
           | rfl
           | exact h9.symm
           | exact h18.symm
           | exact h26.symm)

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.nf_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nf_all

end Rv64mc.ProofF.Bus.TableSumcheck

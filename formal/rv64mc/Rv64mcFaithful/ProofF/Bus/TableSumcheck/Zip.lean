/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Zip

  **`table_sumcheck`'s terminal's entry and exit tests** (no call). After the rows (label 1167): the `checked` byte,
  unchecked to `Ok` (label 1413); else the zip's length `min(rows, forms, weights)`, `0` to the comparison (labels
  1398 to 1407, to 1408), else the terminal loop's state (labels 1180 to 1190, to 1235). The comparison (labels 1408
  to 1412): the terminal against the claim, to `Ok` (label 1413) or to `Err(TableSumcheckTerminal)` (labels 1439 to
  1445, the slot written).

  ## Main results

  * `zip_tail`, `zip_none`, `zip_zero`, `zip_head`, `ex_cmp`, `ex_err`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.WCut

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option maxHeartbeats 30000 in -- one short executor stretch, three frame stores
set_option rv_sym.heap true in
/-- **The terminal loop's state** (labels 1180 to 1190): the zip's length `z` in `a4`; the rows' pointer, the
`N_CONSTRAINTS` table and `z` spilled; the terminal, the cursor and the table index `0`. -/
theorem zip_tail (hp : p[i]? = some (tmpl L)) {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {z : Nat} {R : Word}
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h14 : r .x14 = BitVec.ofNat 64 z)
    (m1c8 : M.getMem (top + 18446744073709551496#64) = R)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x21 = r .x21 → r' .x16 = 0#64 → r' .x15 = 0#64 →
      r' .x10 = 0#64 → r' .x24 = 0#64 →
      At p i Q ret top rest 2470 r' (((M.setMem (top + 18446744073709551400#64) R).setMem
        (top + 18446744073709551408#64) (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo)).setMem
        (top + 18446744073709551392#64) (BitVec.ofNat 64 z))) :
    At p i Q ret top rest 2360 r M := by
  have hR := And.intro h2 h14
  unfold At
  rv_introT hR
  rv_symTH hp stop [2470]
  rw [m1c8]
  refine hk _ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rfl

set_option maxHeartbeats 6000 in -- two register moves
/-- **No terminal step** (labels 1406, 1407): the terminal `0`. -/
theorem zip_none (hp : p[i]? = some (tmpl L)) {M : MachineState} {r : Reg → Word}
    (hk : ∀ r', r' .x2 = r .x2 → r' .x21 = r .x21 → r' .x16 = 0#64 → r' .x15 = 0#64 →
      At p i Q ret top rest 2816 r' M) :
    At p i Q ret top rest 2812 r M := by
  unfold At
  rv_symTH hp stop [2816]
  refine hk _ ?_ ?_ ?_ ?_
  all_goals rfl

set_option maxHeartbeats 12000 in -- one test, two continuations
/-- **The zip's length tested** (label 1179): `z` in `a4`; to the comparison or the terminal loop's state. -/
theorem zip_zero (hp : p[i]? = some (tmpl L)) {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {z : Nat} (hz : z < 2 ^ 64)
    {R : Word} {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h14 : r .x14 = BitVec.ofNat 64 z)
    (m1c8 : M.getMem (top + 18446744073709551496#64) = R)
    (h0 : ∀ r', z = 0 → r' .x2 = r .x2 → r' .x21 = r .x21 → r' .x16 = 0#64 → r' .x15 = 0#64 →
      At p i Q ret top rest 2816 r' M)
    (hpos : ∀ r', 0 < z → r' .x2 = top + 18446744073709551040#64 → r' .x21 = r .x21 → r' .x16 = 0#64 →
      r' .x15 = 0#64 → r' .x10 = 0#64 → r' .x24 = 0#64 →
      At p i Q ret top rest 2470 r' (((M.setMem (top + 18446744073709551400#64) R).setMem
        (top + 18446744073709551408#64) (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo)).setMem
        (top + 18446744073709551392#64) (BitVec.ofNat 64 z))) :
    At p i Q ret top rest 2358 r M := by
  have hR := h14
  unfold At
  rv_introT hR
  rv_symTH hp stop [2360, 2812, 2816]
  · have h0' : z = 0 := by bv_omega
    exact zip_none hp (fun r' e2 e21 e16 e15 => h0 r' h0' e2 e21 e16 e15)
  · have hz' : 0 < z := by bv_omega
    exact zip_tail hp hW hroom h16 (by rw [Tactic.rf_get_x2, h2]) (by rw [Tactic.rf_get_x14]) m1c8
      (fun r' e2 e21 e16 e15 e10 e24 => hpos r' hz' e2 e21 e16 e15 e10 e24)

set_option maxHeartbeats 240000 in -- six arms, each with its bounds by bv_omega
set_option rv_sym.heap true in
/-- **The terminal's entry** (labels 1167 to 1178, 1398 to 1405): `m` rows, `F` bus forms, `T` weights; unchecked
to `Ok`, else the zip's length `min(m, F, T)` to the comparison (`0`) or the terminal loop's state. -/
theorem zip_head (hp : p[i]? = some (tmpl L)) {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {m F T : Nat} (hm : m < 2 ^ 64)
    (hF : F < 2 ^ 64) (hT : 16 * T < 2 ^ 64) {trp R : Word} {ck : Bool} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (h11 : r .x11 = BitVec.ofNat 64 m)
    (m258 : M.getMem (top + 24#64) = trp) (w258 : inWindow (top + 24#64) 8 = true)
    (hck : M.getByte (trp + 352#64) = Spec.Transcript.boolByte ck) (wck : inWindow (trp + 352#64) 1 = true)
    (m30 : M.getMem (top + 18446744073709551088#64) = BitVec.ofNat 64 (16 * T))
    (m0 : M.getMem (top + 18446744073709551040#64) = BitVec.ofNat 64 F)
    (m1c8 : M.getMem (top + 18446744073709551496#64) = R)
    (hunk : ∀ r', ck = false → r' .x2 = top + 18446744073709551040#64 → r' .x11 = r .x11 →
      r' .x21 = BitVec.ofNat 64 (16 * T) → At p i Q ret top rest 2826 r' M)
    (h0 : ∀ r', ck = true → min (min m F) T = 0 → r' .x2 = top + 18446744073709551040#64 →
      r' .x21 = BitVec.ofNat 64 (16 * T) → r' .x16 = 0#64 → r' .x15 = 0#64 → At p i Q ret top rest 2816 r' M)
    (hpos : ∀ r', ck = true → 0 < min (min m F) T → r' .x2 = top + 18446744073709551040#64 →
      r' .x21 = BitVec.ofNat 64 (16 * T) → r' .x16 = 0#64 → r' .x15 = 0#64 → r' .x10 = 0#64 → r' .x24 = 0#64 →
      At p i Q ret top rest 2470 r' (((M.setMem (top + 18446744073709551400#64) R).setMem
        (top + 18446744073709551408#64) (L.d_c48_401b839e.hi + L.d_c48_401b839e.lo)).setMem
        (top + 18446744073709551392#64) (BitVec.ofNat 64 (min (min m F) T)))) :
    At p i Q ret top rest 2334 r M := by
  have hT4 : ∀ a : Word, (a - a + BitVec.ofNat 64 (16 * T)) >>> 4 = BitVec.ofNat 64 T := by
    intro a; rw [BitVec.sub_self, BitVec.zero_add]; bv_omega
  have hb : ∀ c : Bool, BitVec.zeroExtend 64 (Spec.Transcript.boolByte c) = 0#64 ↔ c = false := by decide
  have hR := And.intro h2 h11
  unfold At
  rv_introT hR
  rv_symTH hp stop [2826, 2358, 2360, 2816, 2470]
  all_goals try first
    | exact w258
    | (rw [m258]; exact wck)
  all_goals (try rw [m258, hck] at hc); (try rw [m258, hck] at hc_1)
  all_goals (try rw [m0, m30, hT4] at hc); (try rw [m0, m30, hT4] at hc_3)
  all_goals (try rw [m0] at hc_2)
  all_goals (try rw [m30, hT4] at hc); (try rw [m30, hT4] at hc_3)
  all_goals first
    | (refine hunk _ ((hb ck).1 hc) ?_ ?_ ?_
       · rfl
       · exact h11.symm
       · exact m30)
    | (have ht : ck = true := by
        cases ck
        · exact absurd ((hb false).2 rfl) hc_1
        · rfl
       first
        | (refine h0 _ ht (by bv_omega) ?_ ?_ ?_ ?_
           · rfl
           · exact m30
           · rfl
           · rfl)
        | (have e : min (min m F) T = T := by bv_omega
           refine zip_tail hp hW hroom h16 (z := T) ?_ ?_ m1c8 fun r' e2 e21 e16 e15 e10 e24 => ?_
           · rfl
           · rw [Tactic.rf_get_x14, m30, hT4]
           · have := hpos r' ht (by bv_omega) e2 (e21.trans m30) e16 e15 e10 e24
             rwa [e] at this)
        | (have e : min (min m F) T = F := by bv_omega
           refine zip_zero hp hW hroom h16 hF (z := F) ?_ ?_ m1c8 (fun r' hz0 e2 e21 e16 e15 => ?_)
             fun r' hz e2 e21 e16 e15 e10 e24 => ?_
           · rfl
           · exact m0
           · exact h0 r' ht (by omega) e2 (e21.trans m30) e16 e15
           · have := hpos r' ht (by omega) e2 (e21.trans m30) e16 e15 e10 e24
             rwa [e] at this)
        | (have e : min (min m F) T = m := by bv_omega
           refine zip_zero hp hW hroom h16 hm (z := m) ?_ ?_ m1c8 (fun r' hz0 e2 e21 e16 e15 => ?_)
             fun r' hz e2 e21 e16 e15 e10 e24 => ?_
           · rfl
           · rfl
           · exact h0 r' ht (by omega) e2 (e21.trans m30) e16 e15
           · have := hpos r' ht (by omega) e2 (e21.trans m30) e16 e15 e10 e24
             rwa [e] at this))

set_option maxHeartbeats 25000 in -- two tests, three arms
/-- **The comparison** (labels 1408 to 1412): the terminal `t` in `(a6, a5)` against the claim `c` (the frame's
`0x10`, `0x08`); to `Ok` (label 1413) or to `Err(TableSumcheckTerminal)` (label 1439), the rows' count in `a3`. -/
theorem ex_cmp (hp : p[i]? = some (tmpl L)) {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {t c : Word × Word} {a178 : Word}
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h16' : r .x16 = t.1) (h15 : r .x15 = t.2)
    (m10 : M.getMem (top + 18446744073709551056#64) = c.1) (m8 : M.getMem (top + 18446744073709551048#64) = c.2)
    (m178 : M.getMem (top + 18446744073709551416#64) = a178)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x13 = a178 → r' .x21 = r .x21 →
      (t = c → At p i Q ret top rest 2826 r' M) ∧ (t ≠ c → At p i Q ret top rest 2878 r' M)) :
    At p i Q ret top rest 2816 r M := by
  have hR := And.intro h2 (And.intro h16' h15)
  unfold At
  rv_introT hR
  rv_symTH hp stop [2826, 2878]
  all_goals (try rw [m10] at hc); (try rw [m10] at hc_1); (try rw [m8] at hc)
  · refine (hk _ ?_ ?_ ?_).2 fun e => hc (by rw [e])
    · rfl
    · exact m178
    · rfl
  · refine (hk _ ?_ ?_ ?_).2 fun e => hc (by rw [e])
    · rfl
    · exact m178
    · rfl
  · refine (hk _ ?_ ?_ ?_).1 (Prod.ext hc_1 hc)
    · rfl
    · exact m178
    · rfl

set_option maxHeartbeats 32000 in -- two heap stores, the slot apart from the frame
set_option rv_sym.heap true in
/-- **`Err(TableSumcheckTerminal)`** (labels 1439 to 1445): the slot `sl` (the frame's `0x28`) `(-1, 14)`; the
rows' pointer in `s1`; to the drop with `a178` rows (label 1446) or, with none, to the frees (label 1480). -/
theorem ex_err (hp : p[i]? = some (tmpl L)) {M : MachineState} (hW : WindowsH env top M)
    (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat) (h16 : top.toNat % 16 = 0) {sl R a178 : Word}
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64) (h13 : r .x13 = a178)
    (m28 : M.getMem (top + 18446744073709551080#64) = sl) (w0 : inWindow sl 8 = true)
    (w8 : inWindow (sl + 8#64) 8 = true) (hal : sl.toNat % 8 = 0)
    (hnf : ∀ a : Word, a = sl ∨ a = sl + 8#64 → ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat))
    (m1c8 : M.getMem (top + 18446744073709551496#64) = R)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x9 = R → r' .x13 = a178 → r' .x21 = r .x21 →
      (a178 = 0#64 → At p i Q ret top rest 2960 r' ((M.setMem sl 18446744073709551615#64).setMem (sl + 8#64) 14#64)) ∧
      (a178 ≠ 0#64 → At p i Q ret top rest 2892 r' ((M.setMem sl 18446744073709551615#64).setMem (sl + 8#64) 14#64))) :
    At p i Q ret top rest 2878 r M := by
  have hfa : env.stackLimit.toNat ≤ (top + 18446744073709551496#64).toNat ∧
      (top + 18446744073709551496#64).toNat < top.toNat := by bv_omega
  have n0 : top + 18446744073709551496#64 ≠ sl := fun e => hnf sl (.inl rfl) (e ▸ hfa)
  have n8 : top + 18446744073709551496#64 ≠ sl + 8#64 := fun e => hnf _ (.inr rfl) (e ▸ hfa)
  subst m28
  have hR := And.intro h2 h13
  unfold At
  rv_introT hR
  rv_symTH hp stop [2960, 2892]
  all_goals (try exact w0); (try exact w8)
  · exact hW.noCodeAt w0 (by decide)
  · exact (hW.after (by simp only [MachineState.code_setMem])).noCodeAt w8 (by decide)
  · refine (hk _ ?_ ?_ ?_ ?_).1 hc
    · rfl
    · rw [Tactic.rf_get_x9]; exact m1c8
    · rfl
    · rfl
  · refine (hk _ ?_ ?_ ?_ ?_).2 hc
    · rfl
    · rw [Tactic.rf_get_x9]; exact m1c8
    · rfl
    · rfl

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.zip_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms zip_head

end Rv64mc.ProofF.Bus.TableSumcheck

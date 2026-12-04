/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Front

  **Closure 3's front** (labels 0 to 48 and 68 to 75): the saves (`cut_entry`), the limb's lanes `a` and `b` read
  from the environment (`lane(e).or(missing)`, `lane(o).or(missing)`) with `flag`, then the dispatch: the tail call
  where they are equal and present (`at98`), the summands where `a` is present and differs (`at152`), the third
  summand alone where only `b` is present (`at190`), the constant where both are absent (`at560`).

  ## Main results

  * `hdrH_word`, `toNat_ofNat_add`, `fin190`, `at94`, `at28`, `at0`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Sums
import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Tail
import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Const

namespace Rv64mc.ProofF.Layout.Closure3

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.StateDerived (Ent At Stops HA blk_img)
open Rv64mc.GenF.Verifier.Layout.FlushesKeccak.Closure3 (Link tmpl)

variable {V : Ent} {L : Link} {nC nP nS nD : Nat} {A : Args}

/-- **A word of a region the precondition places by `HdrH`**: its number, outside the stack, in a window. -/
theorem hdrH_word (hO : Ok V L nC nP nS nD A) {w : Word} {n : Nat} (h : HdrH V.live V.own V.top w.toNat n)
    {k : Nat} (hk : k + 8 ≤ n) : (w + BitVec.ofNat 64 k).toNat = w.toNat + k ∧
      ¬(V.env.stackLimit.toNat ≤ (w + BitVec.ofNat 64 k).toNat ∧ (w + BitVec.ofNat 64 k).toNat < V.top.toNat) ∧
      inWindow (w + BitVec.ofNat 64 k) 8 = true := by
  have hw := hO.win
  have hf := hO.fr
  have hn : w.toNat + n ≤ 0xc0000000 := by
    rcases h.2 with ⟨-, h3⟩ | ⟨c, hc, -, -, h3⟩
    · exact h3
    · have := hO.live_heap hc; simp only [Hole.stop] at h3 this; omega
  have e : (w + BitVec.ofNat 64 k).toNat = w.toNat + k := toNat_add_ofNat (by omega)
  refine ⟨e, ?_, ?_⟩
  · rw [e]
    rcases h.2 with ⟨h1, -⟩ | ⟨c, hc, -, h1, h3⟩
    · omega
    · have := hO.live_heap hc; simp only [Hole.stop] at h3 this; omega
  · rcases h.2 with ⟨h1, h3⟩ | ⟨c, hc, -, h1, h3⟩
    · exact hw.stackObj (by rw [e]; omega) (by rw [e]; omega)
    · have := hO.live_heap hc
      simp only [Hole.stop] at h3
      exact hw.heapObj (by rw [e]; omega) (by rw [e, hO.hae]; simp only [AllocEnv.image]; omega)

/-- `hdrH_word` at offset `0`. -/
theorem hdrH_word0 (hO : Ok V L nC nP nS nD A) {w : Word} {n : Nat} (h : HdrH V.live V.own V.top w.toNat n)
    (hk : 8 ≤ n) : ¬(V.env.stackLimit.toNat ≤ w.toNat ∧ w.toNat < V.top.toNat) ∧ inWindow w 8 = true := by
  have := hdrH_word hO h (k := 0) hk
  simp only [BitVec.add_zero] at this
  exact this.2

/-- A sum of two numbers below `2^64` as a word. -/
theorem toNat_ofNat_add {a b : Nat} (h : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := a) (by omega), Nat.mod_eq_of_lt (a := b) (by omega), Nat.mod_eq_of_lt h]

/-- A number below `2^64` as a word. -/
theorem toNat_ofNat_lt {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- **The third summand alone** where only `b` is present: no first two summands, then `at190`. -/
theorem fin190 (hO : Ok V L nC nP nS nD A) {r : Reg → Word} {M : MachineState} {g : LHeap}
    (hB : Cut V 0 [] r M g V.live) (h8 : r .x8 = V.R0 .x10) (h27 : r .x27 = 0xffffffffffffffff#64)
    (h26 : r .x26 = 0xffffffffffffffff#64) (ha : A.a = none) (hb : A.b = some (r .x9).toNat)
    (h19 : (r .x19).toNat = A.flag) : At V 190 r M := by
  have hab : A.a ≠ A.b := by rw [ha, hb]; simp
  have hbud : (if A.a.isSome then colP + prodP else 0) + (if A.b.isSome then prodP else 0) +
      charge3 ⟨[]⟩ 0 (A.a.map (colRust · 0)) (A.a.map (prodRust A.flag · 0)) (A.b.map (prodRust A.flag · 0)) ≤
      PK A := budget hab
  have hval : stepF (stepF (stepF ⟨[]⟩ (A.a.map (colRust · 0))) (A.a.map (prodRust A.flag · 0)))
      (A.b.map (prodRust A.flag · 0)) = A.val := val_sum hab
  rw [ha, hb] at hbud hval
  simp only [Option.map, Option.isSome, Bool.false_eq_true, ↓reduceIte] at hbud hval
  exact at190 hO (D := 0) (T1 := []) (T2 := []) (os1 := none) (os2 := none) hB ⟨h27, rfl⟩ ⟨h26, rfl⟩ h8 rfl
    h19 (by omega) hval

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **The lanes compared** (label 47) where `a` is present: the summands where `b` is absent or differs
(`at152`), else the tail call (`at98`). -/
theorem at94 (hO : Ok V L nC nP nS nD A) {r : Reg → Word} {M : MachineState} {g : LHeap}
    (hB : Cut V 0 [] r M g V.live) (h8 : r .x8 = V.R0 .x10) (ha : A.a = some (r .x18).toNat)
    (h19 : (r .x19).toNat = A.flag) (hbt : OptTag (r .x20) (r .x9) A.b) : At V 94 r M := by
  have hp := hO.hp
  have hR := And.intro hB.hsp h8
  unfold At
  rv_introT hR
  rv_symTH hp stop [98, 152]
  · have c0 : r .x20 = 0#64 := by assumption
    refine at152 hO (hB.regs (Tactic.rf_get_x2 ..)) (Tactic.rf_get_x8 ..) ha ?_ rfl h19 hbt
    cases h : A.b with
    | none => rw [ha]; simp
    | some y => rw [h] at hbt; exact absurd c0 hbt.1
  · have c1 : ¬r .x18 = r .x9 := by assumption
    refine at152 hO (hB.regs (Tactic.rf_get_x2 ..)) (Tactic.rf_get_x8 ..) ha ?_ rfl h19 hbt
    cases h : A.b with
    | none => rw [ha]; simp
    | some y =>
      rw [h] at hbt
      rw [ha]
      intro e
      exact c1 (BitVec.eq_of_toNat_eq ((Option.some.inj e).trans hbt.2.symm))
  · have c0 : ¬r .x20 = 0#64 := by assumption
    have c1 : r .x18 = r .x9 := by assumption
    cases h : A.b with
    | none => rw [h] at hbt; exact absurd hbt c0
    | some y =>
      rw [h] at hbt
      refine at98 hO (hB.regs (Tactic.rf_get_x2 ..)) (Tactic.rf_get_x8 ..) ha ?_ rfl
      rw [h, ha, ← hbt.2, c1]

set_option hygiene false in
/-- Literal branch conditions decided (with the case's `tq`, `pq`, `hlan`, `hflag` in scope). -/
local macro "lits3" : tactic => `(tactic| (
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc_1
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc_2
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc_3
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc_4
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc_5
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc_6
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc_7
  all_goals try simp (config := {decide := true}) only [tq, hlan, hflag] at hc_8
  all_goals try simp only [tq, hlan, hflag] at ⊢
  all_goals try simp only [pq] at ⊢))

set_option hygiene false in
/-- The dispatch's stops closed (with the case's facts in scope). -/
local macro "stops3" : tactic => `(tactic| (
  all_goals try first
    | exact at560 hO (hB.regs (Tactic.rf_get_x2 ..)) (Tactic.rf_get_x8 ..)
        ⟨by simp only [Args.a, hae, ham, Option.map, Option.or],
          by simp only [Args.b, hao, ham, Option.map, Option.or]⟩
    | exact fin190 hO (hB.regs (Tactic.rf_get_x2 ..)) (Tactic.rf_get_x8 ..) (Tactic.rf_get_x27 ..)
        (Tactic.rf_get_x26 ..) (by simp only [Args.a, hae, ham, Option.map, Option.or])
        (by
          rw [Tactic.rf_get_x9]; simp only [Args.b, hao, ham, Option.map, Option.or]
          first | rw [toNat_ofNat_add (hob _ hao)] | rw [toNat_ofNat_lt (hmb _ ham)])
        (by rw [Tactic.rf_get_x19]; exact hfl')
    | exact at94 hO (hB.regs (Tactic.rf_get_x2 ..)) (Tactic.rf_get_x8 ..)
        (by
          rw [Tactic.rf_get_x18]; simp only [Args.a, hae, ham, Option.map, Option.or]
          first | rw [toNat_ofNat_add (heb _ hae)] | rw [toNat_ofNat_lt (hmb _ ham)])
        (by rw [Tactic.rf_get_x19]; exact hfl')
        (by
          rw [Tactic.rf_get_x20, Tactic.rf_get_x9]; simp only [Args.b, hao, ham, Option.map, Option.or, OptTag]
          first
            | decide
            | exact ⟨by decide, toNat_ofNat_add (hob _ hao)⟩
            | exact ⟨by decide, toNat_ofNat_lt (hmb _ ham)⟩)))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
set_option maxHeartbeats 825000 in -- eight cases of the lanes, each one or two executor runs with the stops closed
/-- **After the saves** (label 14): the lanes and `flag` read, then the dispatch. -/
theorem at28 (hO : Ok V L nC nP nS nD A)
    {r : Reg → Word} {M : MachineState} {g : LHeap} (hB : Cut V 0 [] r M g V.live)
    (hM : ∀ a : Word, ¬(V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.top.toNat) → M.getMem a = V.m0.getMem a)
    (h10 : r .x10 = V.R0 .x10) (h11 : r .x11 = V.R0 .x11) (h12 : r .x12 = V.R0 .x12) (h13 : r .x13 = V.R0 .x13)
    (h14 : r .x14 = V.R0 .x14) (h15 : r .x15 = V.R0 .x15) : At V 28 r M := by
  have hp := hO.hp
  have hL := hO.hL
  have hf0 := hO.fr
  obtain ⟨-, -, hE, hOe, hOo, hfl, hmb, heb, hob⟩ := hO.pre
  rw [hO.hsp] at hE
  obtain ⟨hh0, hh1, hh2, hlan, hh3, hflag, hh4, hmiss⟩ := hE
  obtain ⟨-, o0, w0⟩ := hdrH_word hO hh0 (k := 0) (by decide)
  obtain ⟨-, o8, w8⟩ := hdrH_word hO hh0 (k := 8) (by decide)
  obtain ⟨-, o16, w16⟩ := hdrH_word hO hh0 (k := 16) (by decide)
  rw [BitVec.add_zero] at o0 w0
  obtain ⟨o1, w1⟩ := hdrH_word0 hO hh1 (by decide)
  obtain ⟨o2, w2⟩ := hdrH_word0 hO hh2 (by decide)
  obtain ⟨o3, w3⟩ := hdrH_word0 hO hh3 (by decide)
  obtain ⟨o4, w4⟩ := hdrH_word0 hO hh4 (by decide)
  obtain ⟨-, o48, w48⟩ := hdrH_word hO hh4 (k := 8) (by decide)
  have k0 := hM _ o0
  have k8 := hM _ o8
  have k16 := hM _ o16
  have k1 := hM _ o1
  have k2 := (hM _ o2).trans hlan
  have k3 := (hM _ o3).trans hflag
  have hfl' := toNat_ofNat_lt hfl
  rcases hae : A.e with _ | ev <;> rcases hao : A.o with _ | ov <;> rcases ham : A.missing with _ | mv <;>
    simp only [hae, hao, ham, OptRegH, OptMemH] at hOe hOo hmiss
  all_goals first | (rw [hOe.1] at h12; rw [hOe.2] at h13) | rw [hOe] at h12
  all_goals first | (rw [hOo.1] at h14; rw [hOo.2] at h15) | rw [hOo] at h14
  all_goals first
    | (obtain ⟨tq, pq⟩ := hmiss)
    | have tq := hmiss
  all_goals
    have hR := And.intro hB.hsp (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13 (And.intro h14 h15)))))
    unfold At
    rv_introT hR
    rv_symTH hp stop [98, 152, 190, 560]
  all_goals try with_reducible first
    | exact w0 | exact w8 | exact w16 | exact w1 | exact w2 | exact w3 | exact w4 | exact w48
  lits3
  stops3
  all_goals rv_symTH hp stop [98, 152, 190, 560]
  all_goals try with_reducible first
    | exact w0 | exact w8 | exact w16 | exact w1 | exact w2 | exact w3 | exact w4 | exact w48
  lits3
  stops3

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option rv_sym.heap true in
/-- **At the entry** (label 0): the saves (`cut_entry`), then `at28`. -/
theorem at0 (hO : Ok V L nC nP nS nD A) : At V 0 V.R0 V.m0 := by
  have hp := hO.hp
  have hf0 := hO.fr
  have hR := And.intro hO.hsp hO.hra
  unfold At
  rv_introT hR
  rv_symTH hp stop [28]
  all_goals try with_reducible
    exact hO.win.noCodeAt_of_code (by simp only [MachineState.code_setMem]) (wtopX hO (by decide) (by decide))
      (by decide)
  refine (cut_entry hO ?_).elim fun g ⟨hC, hM⟩ => at28 hO hC hM rfl rfl rfl rfl rfl rfl
  rfl

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.at28' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.at28

/--
info: 'Rv64mc.ProofF.Layout.Closure3.at0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.at0

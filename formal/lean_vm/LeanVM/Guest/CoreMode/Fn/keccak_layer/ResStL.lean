/-
  LeanVM.Guest.CoreMode.Fn.keccak_layer.ResStL

  `keccak_layer`'s cursor in the proof stream (`LayQ`), and the cursors its body moves through.
-/

module

import LeanVM.Guest.B1.KeccakGkr.LayerHolds
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.B1.KeccakGkr.LayerCLift1
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.CoreMode.Fam.RefDefs
public import LeanVM.Guest.B1.KeccakGkr.LayerT
import LeanVM.Guest.CoreMode.Fam.MonoChain
import LeanVM.Guest.EndExecW
import LeanVM.Guest.CoreMode.Fam.RefAll
import LeanVM.Guest.B1.KeccakGkr.LayerProof
import LeanVM.Guest.B1.KeccakGkr.LayerSecB
import LeanVM.Guest.B1.KeccakGkr.PackChain
import Clean.Circuit.Explicit
import Mathlib.Tactic.IntervalCases

/-!
# `keccak_layer`'s cursor

`LayQ J`: at an instance of `keccak_layer__L{first}`, its cursor is `stream·g^p`, its pack rounds
`y < 32` (`step_g = g^(y/8)`, `rem_g = g^(y % 8)`), and `p + 84 + 2y ≤ 8192`: room for its words.

* `pack_cur`, `rem_cur`: the two loops' records, by their iterations (`B1.VerifySub.pack8_step`,
  `packRem_step`), hold the cursor sixteen, then two words on per iteration;
* `layer_cur`: on `y`'s facts alone, a layer's body puts its last record's cursor (value
  `layOff first + 678`, `cursor@2`) `48 + 2y` words past its cursor and returns the cursor `84 + 2y`
  words past it;
* `LayQAll`: `LayQ` at every honest instance of every reference, which its caller `verify_keccak`'s
  cursor facts give.
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1
open LeanVM.Guest.B1.VerifySub
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **A layer's cursor in its stream**: `cursor = stream·g^p`, `y < 32` pack rounds, room for its
`84 + 2y` words. -/
def LayQ (J : Inst) : Prop :=
  ∀ f σ bufs kids, J.t = .node f σ bufs kids → ∀ first < 2, f = layerName first →
    ∃ p y, σ (.n (valf% «keccak_layer» "cursor@1")) = σ (.n (valf% «keccak_layer» "stream")) * gen ^ p ∧ y < 32 ∧ σ (.n (valf% «keccak_layer» "step_g")) = gen ^ (y / krStep) ∧
      σ (.n (valf% «keccak_layer» "rem_g")) = gen ^ (y % krStep) ∧ p + 84 + 2 * y ≤ 8192

/-- **`LayQ` at every honest instance**, of every reference that holds. -/
def LayQAll : Prop :=
  ∀ r : Ref, r.Ok → ∀ J ∈ honestInsts coreProgram B2C.fs B2C.H r.hdr r.T, LayQ J

/-- A layer's statements before its pack rounds' setup. -/
def layA (first : ℕ) : List Stmt :=
  headT first ⧺ prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first) ⧺ checkT (accL first) ⧺
    sqT first ⧺ rmfeBlockT (layOff first) ⧺
    hornerT (fun k ↦ ((prodTab first).getD k default).a) (layOff first + 416) (layOff first + 564)

/-- A layer's statements between its last record and its tail. -/
def layB (first : ℕ) : List Stmt :=
  localRoundsT (.n (layOff first + 678)) (.n (layOff first + 680)) (.n (layOff first + 679))
      (.n (layOff first + 677)) (zeroV first) (layOff first + 681) 11 ⧺
    tReadsT (layOff first) ⧺ eqfT (.n (layOff first + 680)) 6 5 25 (layOff first + 910) ⧺
    weightT first (layOff first)

/-- A layer's tail. -/
def layTail (first : ℕ) : List Stmt :=
  tailT (layOff first) (weightEnd first (layOff first)) (weightVal first (layOff first)) (zeroV first)

/-- The last statements of a layer's tail: the returned token and cursor, `g^36` past the last
record's. -/
def layEnd (first : ℕ) : List Stmt :=
  let W := weightEnd first (layOff first)
  [.atom (.const (.n (topV W + 306)) (word 68719476736 0)),
    .atom (.mul (.n (topV W + 307)) (.n (layOff first + 678)) (.n (topV W + 306))),
    .atom (.copy (.n (topV W + 308)) (.n (topV W + 307))),
    .ret [.n (topV W + 305), .n (topV W + 308)]]

/-- A layer's tail before `layEnd`. -/
def layTailPre (first : ℕ) : List Stmt := (layTail first).take ((layTail first).length - 4)

end

public section

variable {rd : Reader}

/-! ## Blocks without a return -/

/-- **The atoms and calls of a block without a return hold.** -/
theorem holdsList_mem {C : CallRel} {σ : Val} : ∀ {ss : List Stmt}, Stmt.noRetList ss = true →
    ∀ {next : Prop} {kret : List E → Prop}, Stmt.HoldsList C rd σ ss next kret →
      (∀ a, Stmt.atom a ∈ ss → a.Holds rd σ) ∧
        (∀ f args rets, Stmt.call f args rets ∈ ss → C f (args.map σ) (rets.map σ))
  | [], _, _, _, _ => ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ _ _ h ↦ absurd h List.not_mem_nil⟩
  | s :: ss, hn, next, kret, h => by
    simp only [Stmt.noRetList, Bool.and_eq_true] at hn
    simp only [Stmt.HoldsList] at h
    rw [holds_noRet s hn.1] at h
    obtain ⟨hs, hr⟩ := h
    obtain ⟨ia, ic⟩ := holdsList_mem hn.2 hr
    refine ⟨fun a ha ↦ ?_, fun f args rets hc ↦ ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hs.1
      · exact ia a ha
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hs.1
      · exact ic f args rets hc

/-! ## The loops' records -/

/-- **The eight-round loop's records**: record `j` holds the cursor `16 j` words on, `j ≤ n`. -/
theorem pack_cur {first : ℕ} (hf : first < 2) {sg rec pp pt tb cur : E} {n : ℕ} (hn : n < 32)
    (hsg : sg = gen ^ n) (hloop : 1 + sg ≠ 0 → coreProgram.Rel rd (packLoopName first) [1, sg, rec, pp, pt, tb] [])
    (h0 : LoadHolds rd rec krCap cur) :
    ∀ j ≤ n, LoadHolds rd (rec * gen ^ j) krCap (cur * gen ^ (16 * j)) := by
  have hlt : n < ordG := by unfold ordG; omega
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hne := gen_pow_ne_one (h := n) (by omega) hlt
    obtain ⟨fn, hfn, hb, hp⟩ := find_pack8 hf
    have hs := loop_sound (P := coreProgram) (f := packLoopName first) (ps := [sg, rec, pp, pt, tb])
      (N := sg) (m := n) (B := Pack8Step rd rec pp pt)
      (fun d x h' => pack8_step hfn hb hp d x sg rec pp pt tb h') hsg hlt
      0 (by rw [pow_zero]; exact hloop (by rw [hsg]; exact hne)) j (Nat.zero_le _) (by omega)
    obtain ⟨t, cur', cl, rs, ms, chs, cl', t', h0', -, -, -, -, -, h1'⟩ := hs
    have e : cur' = cur * gen ^ (16 * j) := loadHolds_unique h0'.2.1 (by simpa using ih (by omega))
    have h1 := h1'.2.1
    rw [loadHolds_rec_succ, e] at h1
    have e2 : cur * gen ^ (16 * (j + 1)) = cur * gen ^ (16 * j) * gen ^ 16 := by
      rw [mul_assoc, ← pow_add]; ring_nf
    rw [e2]
    exact h1

/-- **The remainder loop's records**: record `j` holds the cursor `2 j` words on, `j ≤ m`. -/
theorem rem_cur {first : ℕ} (hf : first < 2) {rg rec pp pt tb cur : E} {m : ℕ} (hm : m < 32)
    (hrg : rg = gen ^ m) (hrem : 1 + rg ≠ 0 → coreProgram.Rel rd (remLoopName first) [1, rg, rec, pp, tb, pt] [])
    (h0 : LoadHolds rd rec krCap cur) :
    ∀ j ≤ m, LoadHolds rd (rec * gen ^ j) krCap (cur * gen ^ (2 * j)) := by
  have hlt : m < ordG := by unfold ordG; omega
  intro j hj
  induction j with
  | zero => simpa using h0
  | succ j ih =>
    have hne := gen_pow_ne_one (h := m) (by omega) hlt
    obtain ⟨fn, hfn, hb, hp⟩ := find_packRem hf
    have hs := loop_sound (P := coreProgram) (f := remLoopName first) (ps := [rg, rec, pp, tb, pt])
      (N := rg) (m := m) (B := PackRemStep rd rec pp pt)
      (fun d x h' => packRem_step hfn hb hp d x rg rec pp tb pt h') hrg hlt
      0 (by rw [pow_zero]; exact hrem (by rw [hrg]; exact hne)) j (Nat.zero_le _) (by omega)
    obtain ⟨t, cur', cl, r, g1, g2, ch, d, t', h0', -, -, -, -, h1'⟩ := hs
    have e : cur' = cur * gen ^ (2 * j) := loadHolds_unique h0'.2.1 (by simpa using ih (by omega))
    have h1 := h1'.2.1
    rw [loadHolds_rec_succ, e] at h1
    have e2 : cur * gen ^ (2 * (j + 1)) = cur * gen ^ (2 * j) * gen ^ 2 := by
      rw [mul_assoc, ← pow_add]; ring_nf
    rw [e2]
    exact h1

/-! ## A layer's cursors -/

theorem layerT_split {first : ℕ} : layerT first = layA first ++ (packSetupT (layOff first) first ++
    (lastT (layOff first) ++ (layB first ++ layTail first))) := by
  simp only [layerT, layA, layB, layTail, List.append_assoc]

theorem layA_noRet {first : ℕ} (hf : first < 2) : Stmt.noRetList (layA first) = true := by
  interval_cases first <;> decide +kernel

theorem layB_noRet {first : ℕ} (hf : first < 2) : Stmt.noRetList (layB first) = true := by
  interval_cases first <;> decide +kernel

theorem layTailPre_noRet {first : ℕ} (hf : first < 2) : Stmt.noRetList (layTailPre first) = true := by
  interval_cases first <;> decide +kernel

theorem layTail_split {first : ℕ} (hf : first < 2) : layTail first = layTailPre first ++ layEnd first := by
  interval_cases first <;> exact (stmtsEqb_sound (by decide +kernel)).symm

/-- **A layer's cursors**, on `y`'s facts alone: the last record's cursor `48 + 2y` words on, the
returned cursor `84 + 2y`. -/
theorem layer_cur {first : ℕ} (hf : first < 2) {C : CallRel} (hC : CallRel.Le C (coreProgram.Rel rd))
    {σ : Val} {kret : List E → Prop} {y : ℕ} (hy : y < 32) (h9 : σ (.n (valf% «keccak_layer» "step_g")) = gen ^ (y / krStep))
    (h10 : σ (.n (valf% «keccak_layer» "rem_g")) = gen ^ (y % krStep)) {body : List Stmt} (hbd : body = layerT first)
    (h : Stmt.HoldsList C rd σ body False kret) :
    σ (.n (layOff first + 678)) = σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ (48 + 2 * y) ∧
      ∃ t, kret [t, σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ (84 + 2 * y)] := by
  rw [hbd, layerT_split, holdsList_append, holdsList_noRet _ (layA_noRet hf)] at h
  replace h := h.2
  rw [holdsList_append] at h
  obtain ⟨-, hrec0, -, hloopC, e664, -, hremC, h⟩ := packSetupT_holds h
  rw [holdsList_append] at h
  obtain ⟨e676, hlast, h⟩ := lastT_holds h
  rw [holdsList_append, holdsList_noRet _ (layB_noRet hf)] at h
  replace h := h.2
  rw [layTail_split hf, holdsList_append, holdsList_noRet _ (layTailPre_noRet hf)] at h
  replace h := h.2
  simp only [layEnd, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at h
  obtain ⟨c306, m307, c308, hk⟩ := h
  have hn : y / krStep < 32 := by simp only [krStep]; omega
  have hm : y % krStep < 32 := by simp only [krStep]; omega
  have hP := pack_cur hf hn h9 (fun hne ↦ hC _ _ _ (hloopC hne)) hrec0.2.1 _ le_rfl
  rw [← h9] at hP
  have hR := rem_cur hf hm h10 (fun hne ↦ hC _ _ _ (hremC hne)) hP _ le_rfl
  rw [← h10, ← e664, ← e676] at hR
  have e678 := loadHolds_unique hlast.2.1 hR
  have hy' : 16 * (y / krStep) + 2 * (y % krStep) = 2 * y := by simp only [krStep]; omega
  have hcur : σ (.n (layOff first + 678)) = σ (.n (valf% «keccak_layer» "cursor@1")) * gen ^ (48 + 2 * y) := by
    rw [e678, mul_assoc, mul_assoc, ← pow_add, ← pow_add, hy']
  rw [c308, m307, c306, word_2p36, hcur, mul_assoc, ← pow_add,
    show 48 + 2 * y + 36 = 84 + 2 * y by ring] at hk
  exact ⟨hcur, _, hk⟩

/-- **A layer's returned cursor**, from its relation: `84 + 2y` words past its cursor. -/
theorem layer_ret {first : ℕ} (hf : first < 2) {args rets : List E} {y : ℕ} (hy : y < 32)
    (h : coreProgram.Rel rd (layerName first) args rets) (h5 : args.getD 5 0 = gen ^ (y / krStep))
    (h6 : args.getD 6 0 = gen ^ (y % krStep)) :
    ∃ t, rets = [t, args.getD 3 0 * gen ^ (84 + 2 * y)] := by
  obtain ⟨fn, hfn, hb, hp⟩ := layer_fn hf
  obtain ⟨σ, hpar, hbody⟩ := (rel_iff_sem hfn args rets).mp h
  rw [hp] at hpar
  have hg : ∀ k < 12, args.getD k 0 = σ (.n k) := fun k hk ↦ by
    rw [← hpar]; interval_cases k <;> rfl
  rw [hg 5 (by decide)] at h5
  rw [hg 6 (by decide)] at h6
  obtain ⟨-, t, hk⟩ := layer_cur hf (fun _ _ _ h ↦ h) hy h5 h6 hb hbody
  exact ⟨t, by rw [hg 3 (by decide)]; exact hk.symm⟩

end

end LeanVM.Guest.EndExec

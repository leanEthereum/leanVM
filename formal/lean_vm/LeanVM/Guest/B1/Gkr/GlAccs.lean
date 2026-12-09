/-
  LeanVM.Guest.B1.Gkr.GlAccs

  The token accesses of a radix-four layer's tree: its slot read, its round records' chain, the next slot stored.
-/

module

public import LeanVM.Guest.B1.Gkr.GlKSData
public import LeanVM.Guest.B1.Gkr.GlsAccs
public import LeanVM.Guest.B1.Common.StaticAccs
import LeanVM.Guest.Bridge.Pair
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits

/-!
# A radix-four layer's token accesses

`gkr_layer__L{p}_L{o}` reads its slot's token, stores its first round record's, calls its loop, reads its last
record's and stores the next slot's; an iteration of its loop `gkr_layer__L{p}_L{o}_loop0` at the counter `g^y`
reads record `y` and stores record `y + 1` (`glAccChk`, its static accesses, checked by the kernel).

* `glLoop_accs`: the loop from `g^y` below `g^m` accesses the records' moves from `y` to `m`;
* `gl_accs`: layer `j` at the slot of binary layer `2j + 2 - sh` (`layers` at `L`), its first record `P` (the slot's
  word `5` is `g^(3P)`) accesses the moves from its slot through its records `P` to `P + j / 4` to the next slot.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.EndExec
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-! ## Static accesses -/

/-- A static access with its value forgotten. -/
def skel : SAcc → SAcc
  | .ld st _ p off => .ld st (.n 0) p off
  | .kid => .kid

theorem realize_skel (σ : Val) : ∀ (xs : List SAcc) (ks : List (List TokAcc)),
    realize σ (xs.map skel) ks = realize σ xs ks
  | [], _ => rfl
  | .ld st d p off :: xs, ks => by rw [List.map_cons, skel, realize, realize, realize_skel σ xs ks]
  | .kid :: xs, [] => by rw [List.map_cons, skel, realize, realize, realize_skel σ xs []]
  | .kid :: xs, k :: ks => by rw [List.map_cons, skel, realize, realize, realize_skel σ xs ks]

/-- **A layer member's static accesses**: its slot read, its first record stored, its loop, its last record read,
the next slot stored. -/
noncomputable def glAccChk (p o : ℕ) : Bool :=
  (glMemFn (p + 4 * o)).body.dropLast.all sFlat &&
    decide ((sItems (guestTk (glLayerName p o)) ((glMemFn (p + 4 * o)).params.filter (guestTk (glLayerName p o)))
      (glMemFn (p + 4 * o)).body.dropLast).map skel = [.ld false (.n 0) (.n 14) 0, .ld true (.n 0) (.n 36) 0, .kid,
        .ld false (.n 0) (.n (glVars p).lp) 0, .ld true (.n 0) (.n 14) 12])

/-- **A loop member's static accesses**: its record read, the next stored, its next iteration. -/
noncomputable def glLoopAccChk (p o : ℕ) : Bool :=
  (glLoopMemFn (p + 4 * o)).body.dropLast.all sFlat &&
    decide ((sItems (guestTk (glLoopName p o)) ((glLoopMemFn (p + 4 * o)).params.filter (guestTk (glLoopName p o)))
      (glLoopMemFn (p + 4 * o)).body.dropLast).map skel = [.ld false (.n 0) (.n 8) 0, .ld true (.n 0) (.n 8) 3, .kid])

theorem gl_acc_chk : ∀ p < 4, ∀ o < 2, glAccChk p o = true ∧ glLoopAccChk p o = true := by decide +kernel

theorem glFind {p o : ℕ} (hp : p < 4) (ho : o < 2) :
    coreProgram.find? (glLayerName p o) = some (glMemFn (p + 4 * o)) ∧
      coreProgram.find? (glLoopName p o) = some (glLoopMemFn (p + 4 * o)) := by
  have e1 : (p + 4 * o) % 4 = p := by omega
  have e2 : (p + 4 * o) / 4 = o := by omega
  have h1 := glMemFn_find (i := p + 4 * o) (by omega)
  have h2 := glLoopMemFn_find (i := p + 4 * o) (by omega)
  rw [e1, e2] at h1 h2
  exact ⟨h1, h2⟩

/-! ## The loop -/

/-- **An iteration of a layer's loop at the counter `g^y`**: it reads record `y`, stores record `y + 1` and calls
the next iteration, a phantom at the last. -/
theorem glLoop_accs_step {p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader} {m : ℕ} (hm : m < 2 ^ 30)
    {R q nq tabs : E} {d y : ℕ} {t : Memory.Tree} {rets : List E} (hyd : y + d + 1 = m)
    (hn : t.name = glLoopName p o) (hv : t.Valid coreProgram rd [gen ^ y, gen ^ m, R, q, nq, tabs] rets) :
    ∃ k0 : Memory.Tree, t.accs coreProgram guestTk =
        (false, recCell R (3 * y)) :: (true, recCell R (3 * (y + 1))) :: k0.accs coreProgram guestTk ∧
      (d = 0 → ∃ g σ', k0 = .phantom g σ') ∧
      (0 < d → k0.name = glLoopName p o ∧ k0.Valid coreProgram rd [gen ^ (y + 1), gen ^ m, R, q, nq, tabs] []) := by
  have hk := glLoopOk hp ho
  obtain ⟨hsf, hsk⟩ : (glLoopMemFn (p + 4 * o)).body.dropLast.all sFlat = true ∧ _ := by
    have := (gl_acc_chk p hp o ho).2
    simp only [glLoopAccChk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids => ?_
  simp only [Memory.Tree.name] at hn
  subst hn
  have hfind := (glFind hp ho).2
  obtain ⟨fn, hf, hpp, es, vs, hw, -, hes, hkv⟩ := hv
  rw [hfind, Option.some.injEq] at hf
  subst hf
  rw [hk.params] at hpp
  have hpp' : [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5)] = _ := hpp
  simp only [List.cons.injEq, and_true] at hpp'
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := hpp'
  have hdo : ∀ s ∈ (glLoopMemFn (p + 4 * o)).body.dropLast, DispOk σ s := fun s hs =>
    dispOk_of_noDisp (List.all_eq_true.mp hk.noDisp s hs)
  have hwf := walk_flat σ [] _ hk.flat hdo
  rw [← hk.body] at hwf
  have mA := fun a (ha : a ∈ glLoopAtoms) => hes (.atom a) (Bridge.spine_on_path _ hw a (hk.atoms a ha))
  have hes' := hw
  rw [hwf, Out.ret.injEq] at hes'
  obtain ⟨rfl, -⟩ := hes'
  have hcs : calls ((glLoopMemFn (p + 4 * o)).body.dropLast.flatMap (flEvs σ)) =
      [⟨glLoopName p o, [.n 258, .n 1, .n 2, .n 3, .n 4, .n 5], [], decide (σ (.n 256) ≠ 0)⟩] := by
    rw [(flat_parts σ _ hk.flat).2.2.2.1, filterMap_callSF hk.noDisp, hk.calls]
    rfl
  have m6 : σ (.n 6) = σ (.n 0) * σ (.n 0) := mA (.mul (.n 6) (.n 0) (.n 0)) (by simp [glLoopAtoms])
  have m7 : σ (.n 7) = σ (.n 6) * σ (.n 0) := mA (.mul (.n 7) (.n 6) (.n 0)) (by simp [glLoopAtoms])
  have m8 : σ (.n 8) = σ (.n 2) * σ (.n 7) := mA (.mul (.n 8) (.n 2) (.n 7)) (by simp [glLoopAtoms])
  have m254 : σ (.n 254) = word 2 0 := mA (.const (.n 254) (word 2 0)) (by simp [glLoopAtoms])
  have m255 : σ (.n 255) = σ (.n 0) * σ (.n 254) := mA (.mul (.n 255) (.n 0) (.n 254)) (by simp [glLoopAtoms])
  have m256 : σ (.n 256) = σ (.n 255) + σ (.n 1) := mA (.add (.n 256) (.n 255) (.n 1)) (by simp [glLoopAtoms])
  have m257 : σ (.n 257) = word 2 0 := mA (.const (.n 257) (word 2 0)) (by simp [glLoopAtoms])
  have m258 : σ (.n 258) = σ (.n 0) * σ (.n 257) := mA (.mul (.n 258) (.n 0) (.n 257)) (by simp [glLoopAtoms])
  have e8 : σ (.n 8) = R * gen ^ (3 * y) := by rw [m8, m7, m6, p2, p0, pow_mul]; ring
  have e256 : σ (.n 256) = gen ^ (y + 1) + gen ^ m := by rw [m256, m255, m254, word_gen, p0, p1, pow_succ]
  have e258 : σ (.n 258) = gen ^ (y + 1) := by rw [m258, m257, word_gen, p0, pow_succ]
  rw [hcs] at hkv
  obtain _ | ⟨k0, _ | ⟨k1, ks⟩⟩ := kids
  · exact hkv.elim
  · obtain ⟨hkn0, hkv0, -⟩ := hkv
    refine ⟨k0, ?_, fun hd => ?_, fun hd => ?_⟩
    · rw [accs_node hfind hw, evAccs_flat _ _ _ hsf, ← realize_skel, hsk, accsKids_cons, Tree.accsKids]
      simp only [realize, ldAddr, e8, recCell_gen_pow, Nat.add_zero, List.append_nil,
        show 3 * y + 3 = 3 * (y + 1) by ring]
    · have ht : σ (.n 256) = 0 := by rw [e256, show y + 1 = m by omega]; exact e_add_eq_zero_iff.mpr rfl
      simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv0
      exact hkv0.1
    · have ht : σ (.n 256) ≠ 0 := fun ht => by
        rw [e256] at ht
        have := gen_pow_inj (by omega) (by omega) (e_add_eq_zero_iff.mp ht)
        omega
      simp only [ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil, e258, p1,
        p2, p3, p4, p5] at hkv0
      exact ⟨hkn0, hkv0⟩
  · exact hkv.2.2.elim

/-- **A layer's loop from `g^y` below `g^m`**, `d + 1` iterations left: each reads its record and stores the
next. -/
theorem glLoop_accs {p o : ℕ} (hp : p < 4) (ho : o < 2) {rd : Reader} {m : ℕ} (hm : m < 2 ^ 30)
    {R q nq tabs : E} : ∀ (d y : ℕ) (t : Memory.Tree) {rets : List E}, y + d + 1 = m → t.name = glLoopName p o →
      t.Valid coreProgram rd [gen ^ y, gen ^ m, R, q, nq, tabs] rets →
      t.accs coreProgram guestTk = rndAccs (fun i => recCell R (3 * i)) y (d + 1)
  | 0, y, t, _, hyd, hn, hv => by
    obtain ⟨k0, e, h0, -⟩ := glLoop_accs_step hp ho hm (d := 0) hyd hn hv
    obtain ⟨g, σ', rfl⟩ := h0 rfl
    rw [e, accs_phantom]
    rfl
  | d + 1, y, t, _, hyd, hn, hv => by
    obtain ⟨k0, e, -, h1⟩ := glLoop_accs_step hp ho hm (d := d + 1) hyd hn hv
    obtain ⟨hk, hkv⟩ := h1 (by omega)
    rw [e, glLoop_accs hp ho hm d (y + 1) k0 (by omega) hk hkv, rndAccs_succ _ y (d + 1)]

/-! ## A layer -/

/-- **Layer `j`'s accesses** at the depth's parity `sh`: from its slot (`layers` at offset `6 (2j + 2 - sh)`)
through its round records `P + y`, `y ≤ j / 4` (`rounds` at offset `3 (P + y)`), to the next slot, the slot's
word `5` being `g^(3P)`. -/
theorem gl_accs {sh : ℕ} (hsh : sh < 2) {j : ℕ} (hj : j < 2 ^ 30) {rd : Reader}
    {layers rounds pts gmu tabs stream : E} {P : ℕ}
    (hpos : LoadHolds rd (layers * gen ^ (6 * (2 * j + 2 - sh))) 5 (gen ^ (3 * P)))
    {t : Memory.Tree} {rets : List E} (hn : t.name = glLayerName (j % 4) sh)
    (hv : t.Valid coreProgram rd [layers, rounds, pts, gen ^ (j / 4), gen ^ j, gen ^ (2 - sh), gmu, tabs, stream]
      rets) :
    t.accs coreProgram guestTk = stepAccs (recCell layers (6 * (2 * j + 2 - sh)))
      ((List.range (j / 4 + 1)).map (fun y => recCell rounds (3 * (P + y))) ++
        [recCell layers (6 * (2 * j + 2 - sh) + 12)]) := by
  have hp : j % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have hk := glOk hp hsh
  obtain ⟨hsf, hsk⟩ : (glMemFn (j % 4 + 4 * sh)).body.dropLast.all sFlat = true ∧ _ := by
    have := (gl_acc_chk (j % 4) hp sh hsh).1
    simp only [glAccChk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  cases t with
  | phantom => exact hv.elim
  | node f σ bufs kids => ?_
  simp only [Memory.Tree.name] at hn
  subst hn
  have hfind := (glFind hp hsh).1
  obtain ⟨fn, hf, hpp, es, vs, hw, -, hes, hkv⟩ := hv
  rw [hfind, Option.some.injEq] at hf
  subst hf
  rw [hk.params] at hpp
  have hpp' : [σ (.n 0), σ (.n 1), σ (.n 2), σ (.n 3), σ (.n 4), σ (.n 5), σ (.n 6), σ (.n 7), σ (.n 8)] = _ :=
    hpp
  simp only [List.cons.injEq, and_true] at hpp'
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpp'
  have hdo : ∀ s ∈ (glMemFn (j % 4 + 4 * sh)).body.dropLast, DispOk σ s := fun s hs =>
    dispOk_of_noDisp (List.all_eq_true.mp hk.noDisp s hs)
  have hwf := walk_flat σ [] _ hk.flat hdo
  rw [← hk.body] at hwf
  have m := fun a (ha : a ∈ glPre ++ (glVars (j % 4)).atoms (j % 4)) =>
    hes (.atom a) (Bridge.spine_on_path _ hw a (hk.atoms a ha))
  have hes' := hw
  rw [hwf, Out.ret.injEq] at hes'
  obtain ⟨rfl, -⟩ := hes'
  set w := glVars (j % 4) with hw'
  have hcs : calls ((glMemFn (j % 4 + 4 * sh)).body.dropLast.flatMap (flEvs σ)) =
      [⟨glLoopName (j % 4) sh, [.n w.a0, .n 3, .n 36, .n w.qr, .n w.nq, .n 7], [],
        decide (σ (.n w.cond) ≠ 0)⟩] := by
    rw [(flat_parts σ _ hk.flat).2.2.2.1, filterMap_callSF hk.noDisp, hk.calls]
    rfl
  have mL := fun a (ha : a ∈ glPre) => m a (List.mem_append_left _ ha)
  have mR := fun a (ha : a ∈ w.atoms (j % 4)) => m a (List.mem_append_right _ ha)
  have m9 : σ (.n 9) = σ (.n 4) * σ (.n 4) := mL (.mul (.n 9) (.n 4) (.n 4)) (by simp [glPre])
  have m10 : σ (.n 10) = σ (.n 9) * σ (.n 5) := mL (.mul (.n 10) (.n 9) (.n 5)) (by simp [glPre])
  have m11 : σ (.n 11) = σ (.n 10) * σ (.n 10) := mL (.mul (.n 11) (.n 10) (.n 10)) (by simp [glPre])
  have m12 : σ (.n 12) = σ (.n 11) * σ (.n 10) := mL (.mul (.n 12) (.n 11) (.n 10)) (by simp [glPre])
  have m13 : σ (.n 13) = σ (.n 12) * σ (.n 12) := mL (.mul (.n 13) (.n 12) (.n 12)) (by simp [glPre])
  have m14 : σ (.n 14) = σ (.n 0) * σ (.n 13) := mL (.mul (.n 14) (.n 0) (.n 13)) (by simp [glPre])
  have l26 : LoadHolds rd (σ (.n 14)) 5 (σ (.n 26)) := mL (.load (.n 26) (.n 14) 5) (by simp [glPre])
  have m36 : σ (.n 36) = σ (.n 1) * σ (.n 26) := mL (.mul (.n 36) (.n 1) (.n 26)) (by simp [glPre])
  have ma : σ (.n w.a) = σ (.n 3) * σ (.n 3) := mR (.mul (.n w.a) (.n 3) (.n 3)) (by simp [GlVars.atoms])
  have mb : σ (.n w.b) = σ (.n w.a) * σ (.n 3) := mR (.mul (.n w.b) (.n w.a) (.n 3)) (by simp [GlVars.atoms])
  have mlp : σ (.n w.lp) = σ (.n 36) * σ (.n w.b) := mR (.mul (.n w.lp) (.n 36) (.n w.b)) (by simp [GlVars.atoms])
  have mone : σ (.n w.one) = word 1 0 := mR (.const (.n w.one) (word 1 0)) (by simp [GlVars.atoms])
  have mcond : σ (.n w.cond) = σ (.n w.one) + σ (.n 3) :=
    mR (.add (.n w.cond) (.n w.one) (.n 3)) (by simp [GlVars.atoms])
  have ma0 : σ (.n w.a0) = word 1 0 := mR (.const (.n w.a0) (word 1 0)) (by simp [GlVars.atoms])
  set A := 2 * j + 2 - sh with hA
  have e10 : σ (.n 10) = gen ^ A := by
    rw [m10, m9, p4, p5, ← pow_add, ← pow_add, hA]
    congr 1
    omega
  have e14 : σ (.n 14) = layers * gen ^ (6 * A) := by
    rw [m14, m13, m12, m11, e10, p0, mul_comm 6 A, pow_mul]
    ring
  have e26 : σ (.n 26) = gen ^ (3 * P) := by
    rw [e14] at l26
    exact Option.some.inj (l26.2.symm.trans hpos.2)
  have e36 : σ (.n 36) = rounds * gen ^ (3 * P) := by rw [m36, p1, e26]
  have elp : σ (.n w.lp) = rounds * gen ^ (3 * (P + j / 4)) := by
    rw [mlp, mb, ma, p3, e36]
    ring
  have hm : j / 4 < 2 ^ 30 := by omega
  rw [hcs] at hkv
  obtain _ | ⟨k0, _ | ⟨k1, ks⟩⟩ := kids
  · exact hkv.elim
  · obtain ⟨hkn0, hkv0, -⟩ := hkv
    have hloop : k0.accs coreProgram guestTk =
        rndAccs (fun y => recCell rounds (3 * (P + y))) 0 (j / 4) := by
      have hr : (fun y => recCell rounds (3 * (P + y))) = fun i => recCell (σ (.n 36)) (3 * i) := by
        funext i
        rw [e36]
        show recCell rounds (3 * (P + i)) = (rounds * gen ^ (3 * P)).limb 0 * addressOfIndex (3 * i)
        rw [recCell_gen_pow, mul_add]
      rw [hr]
      by_cases ht : σ (.n w.cond) = 0
      · simp only [ht, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at hkv0
        obtain ⟨⟨g, σ', rfl⟩, -⟩ := hkv0
        have h0 : j / 4 = 0 := by
          rw [mcond, mone, word_one, p3] at ht
          have := gen_pow_inj (a := 0) (b := j / 4) (by omega) (by omega)
            (by rw [pow_zero]; exact e_add_eq_zero_iff.mp ht)
          omega
        rw [accs_phantom, h0]
        rfl
      · simp only [ht, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil, ma0,
          word_one, p3] at hkv0
        have h0 : j / 4 ≠ 0 := fun h0 => ht (by rw [mcond, mone, word_one, p3, h0, pow_zero]; exact e_add_self 1)
        rw [← pow_zero gen] at hkv0
        have := glLoop_accs hp hsh hm (j / 4 - 1) 0 k0 (by omega) hkn0 hkv0
        rwa [show j / 4 - 1 + 1 = j / 4 by omega] at this
    rw [stepAccs_recs, accs_node hfind hw, evAccs_flat _ _ _ hsf, ← realize_skel, hsk, accsKids_cons,
      Tree.accsKids]
    simp only [realize, ldAddr, e14, e36, elp, recCell_gen_pow, Nat.add_zero, hloop]
  · exact hkv.2.2.elim

end
end LeanVM.Guest.B1.Tables

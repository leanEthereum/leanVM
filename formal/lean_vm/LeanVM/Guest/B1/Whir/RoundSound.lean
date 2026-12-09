/-
  LeanVM.Guest.B1.Whir.RoundSound

  A fold round, inline in `open_stacked` (`osRoundCore`), gives `opening_round`'s meaning.
-/

module

public import LeanVM.Guest.B1.Whir.Round
public import LeanVM.Guest.B1.Whir.Template
public import LeanVM.Guest.B1.Bits.GrindT
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.B1.Common.Vc
public import LeanVM.Guest.B1.Whir.Flat
public import LeanVM.Guest.B1.Bits.MeaningP
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

/-!
# The inline fold round, soundly

`GcOk C rd σ`: every inline `grind_check` holding at `σ` passes its proof of work (`gcOk_of`,
where every deployed grind's expansion is sound). `osRoundCore_mean`: on a table's reader, the
round's statements at `σ`, its token naming `S`, the zero run's cells zero (`PadZ`), give
`MeaningOpeningRound rd S` on the words `[tok, cb·g^co, claim, tabs, fold_challenges·g^i,
round_coefs·g^(2i)]` and the token after `β`, the cursor five words on and the folded claim. A
permutation's atom is its words' `PermR` (`stmtOk_osKeccak`), its message the scalars' cells then
zeros (`osMsg_tag`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-- **Every inline `grind_check` holding at `σ` passes its proof of work.** -/
def GcOk (C : CallRel) (rd : Reader) (σ : Val) : Prop :=
  ∀ (b o : ℕ) (w tabs : V), b ∈ grindBitsDeployed → WinTabs rd (σ tabs) →
    AllOk C rd σ (gcInlineT b o w tabs) → ((σ w).limb 0).lane.toNat % 2 ^ b = 0

theorem renameList_isAtom (r : V → V) :
    ∀ (ss : List Stmt), ss.all Stmt.isAtom = true → (Stmt.renameList r ss).all Stmt.isAtom = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Stmt.renameList, List.all_cons, renameList_isAtom r ss h.2, Bool.and_true]
    cases s <;> simp_all [Stmt.rename, Stmt.isAtom]

theorem renameArms_isAtom (r : V → V) : ∀ (arms : List (List Stmt)),
    (arms.all fun a ↦ a.all Stmt.isAtom) = true →
      ((Stmt.renameArms r arms).all fun a ↦ a.all Stmt.isAtom) = true
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Stmt.renameArms, List.all_cons, renameList_isAtom r a h.1, renameArms_isAtom r as h.2,
      Bool.and_self]

theorem renameList_flat (r : V → V) :
    ∀ (ss : List Stmt), ss.all Stmt.flat = true → (Stmt.renameList r ss).all Stmt.flat = true
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [Stmt.renameList, List.all_cons, renameList_flat r ss h.2, Bool.and_true]
    cases s with
    | match_ x arms => exact renameArms_isAtom r arms h.1
    | _ => simp_all [Stmt.rename, Stmt.flat]

theorem gcPre_flat (b : ℕ) : (gcPre b).all Stmt.flat = true := by
  simp only [gcPre, gcHead, gcTailPre, List.all_append, List.all_cons, List.all_nil, Stmt.flat,
    Bool.and_true, Bool.true_and, List.all_eq_true, List.mem_flatten, List.mem_map, List.mem_range]
  rintro s ⟨l, ⟨i, -, rfl⟩, hs⟩
  simp only [gcIterAt, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem gcInlineT_flat (b o : ℕ) (w tabs : V) : (gcInlineT b o w tabs).all Stmt.flat = true :=
  renameList_flat _ _ (gcPre_flat b)

/-- **Inline grinds pass** on a reader where every deployed grind's expansion passes its proof
of work (`gcInline_sound` on a memory image of `2^κ ≥ 2^11` words). -/
theorem gcOk_of (hs : ∀ b ∈ grindBitsDeployed, ∀ (σ : Val) (o : ℕ) (w tabs : V),
    WinTabs rd (σ tabs) → Stmt.HoldsList C rd σ (gcInlineT b o w tabs) True (fun _ ↦ True) →
      ((σ w).limb 0).lane.toNat % 2 ^ b = 0) : GcOk C rd σ := by
  intro b o w tabs hb ht h
  exact hs b hb σ o w tabs ht ((holdsList_flat (C := C) (rd := rd) (σ := σ) _
    (gcInlineT_flat b o w tabs) True (fun _ ↦ True)).mpr ⟨h, trivial⟩)

/-- The zero run's cells, the head's constants: a permutation's zero message cells read them. -/
def PadZ (σ : Val) (c : OsCfg) : Prop := σ (.n (osZ c)) = 0 ∧ σ (.n (osZ c + 1)) = 0

/-- A permutation's message cells read through `σ`: the scalars' cells, then zeros. -/
theorem osMsg_map {xs : List ℕ} {z : ℕ} (hz : σ (.n z) = 0) (hz1 : σ (.n (z + 1)) = 0)
    (hl : xs.length ≤ 8) :
    (osMsg xs z).map (fun j ↦ σ (.n j)) =
      xs.map (fun j ↦ σ (.n j)) ++ List.replicate (9 - xs.length) 0 := by
  apply List.ext_getElem (by simp [osMsg]; omega)
  intro i h1 h2
  simp only [osMsg, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply]
  by_cases hi : i < xs.length
  · rw [List.getElem_append_left (by simpa using hi)]
    simp [hi]
  · rw [List.getElem_append_right (by simpa using hi)]
    simp only [hi, ↓reduceIte, List.getElem_replicate]
    split_ifs <;> assumption

theorem osMsg_length (xs : List ℕ) (z : ℕ) : (osMsg xs z).length = 9 := by simp [osMsg]

/-- **The sponge's `KECCAK` holds** exactly when its words are one permutation's. -/
theorem stmtOk_osKeccak {ins : List ℕ} {tok out : ℕ} (h9 : ins.length = 9) :
    StmtOk C rd σ (osKeccak ins tok out) ↔
      PermR rd (σ (.n tok)) (ins.map fun j ↦ σ (.n j)) (σ (.n out)) (σ (.n (out + 1)))
        (σ (.n (out + 2))) := by
  simp only [osKeccak, StmtOk, Atom.Holds, PermR, List.length_map, h9, osRun, List.range_succ,
    List.range_zero, List.map_cons, List.map_nil, List.map_map, Function.comp_def,
    List.nil_append, List.cons_append, List.length_cons, List.length_nil, Nat.add_zero, true_and,
    Nat.reduceAdd, Nat.le_refl]

/-- The message words of a permutation of the scalars `ps` (their cells read through `σ`). -/
theorem osMsg_tag {xs : List ℕ} {z : ℕ} (hz : σ (.n z) = 0) (hz1 : σ (.n (z + 1)) = 0)
    {ps : List (E × ℕ)} (hl : xs.length = 2 * ps.length) (hp : ps.length ≤ 4)
    (hx : xs.map (fun j ↦ σ (.n j)) = ps.flatMap fun p ↦ [p.1, word 0 p.2]) :
    (osMsg xs z).map (fun j ↦ σ (.n j)) = permMsgs ps := by
  rw [osMsg_map hz hz1 (by omega), hx, ← tagMsgs_eq ps hp, tagMsgs, hl]

/-- **A fold round inline gives `opening_round`'s meaning**, on a table's reader, from the token
naming `S`: its arguments the token, the cursor `cb·g^co`, the claim, the window table and the
slots of `α` and of `α, β`; its returns the token after `β`, the cursor five words on and the
folded claim. -/
theorem osRoundCore_mean (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) (hgc : GcOk C rd σ)
    (hwt : WinTabs rd (σ (.n osTabs))) (hz : PadZ σ c) {b cb co claim i tok : ℕ}
    {S : KeccakState} (ht : rd.TokenOf (σ (.n tok)) S)
    (hok : AllOk C rd σ (osRoundCore c b cb co claim i tok)) :
    MeaningOpeningRound rd S
      [σ (.n tok), σ (.n cb) * gen ^ co, σ (.n claim), σ (.n osTabs),
        σ (.n (osFch c)) * gen ^ i, σ (.n (osCoefs c)) * gen ^ (2 * i)]
      [σ (.n (osRoundC b + 2)), σ (.n cb) * gen ^ co * gen ^ 5, σ (.n (osRoundD b + 9))] := by
  obtain ⟨z0, z1⟩ := hz
  unfold osRoundCore at hok
  simp only [allOk_append] at hok
  obtain ⟨hrd, hka, hg, hkc⟩ := hok
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, List.flatten_cons, List.flatten_nil, List.append_nil, allOk_cons, allOk_nil,
    and_true, stmtOk_atom, holds_load, holds_copy, holds_const, osLd, osCp, osCst, Nat.mul_zero,
    Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc] at hrd
  obtain ⟨lu, cu, ku, lw, cw, kw, lc0, cc0, kc0, lc1, cc1, kc1⟩ := hrd
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_copy, holds_const,
    osLd, osCp, osCst] at hka
  obtain ⟨kA, ln, cn, kn, kB⟩ := hka
  simp only [allOk_cons, allOk_nil, and_true, stmtOk_atom, holds_load, holds_mul, holds_add,
    osLd, osMul, osAdd] at hkc
  obtain ⟨kC, sα, sα', sβ, m0, a1, a2, m3, a4, a5, m6, a7, m8, a9⟩ := hkc
  rw [stmtOk_osKeccak (osMsg_length _ _)] at kA kB kC
  set u0 := σ (.n b)
  set w := σ (.n (b + 3))
  set x0 := σ (.n (b + 6))
  set x1 := σ (.n (b + 9))
  set n2 := σ (.n (b + 15))
  set ps : List (E × ℕ) := [(u0, dsObserve), (w, dsObserve), (x0, dsObserve), (x1, dsObserve)]
  -- the four scalars' permutation
  rw [osMsg_tag z0 z1 (ps := ps) rfl (by simp [ps])
    (by simp [ps, cu, ku, cw, kw, cc0, kc0, cc1, kc1, word_dsObserve])] at kA
  obtain ⟨-, -, t1⟩ := kA.sound (s := ⟨S, ps⟩) hf hrows (by simp [ps]) ht
  -- the nonce's permutation
  rw [osMsg_tag z0 z1 (ps := [(n2, dsPowNonce)]) rfl (by simp)
    (by simp [cn, kn]; rfl)] at kB
  have hN : (⟨(⟨S, ps⟩ : Fs).perm, [(n2, dsPowNonce)]⟩ : Fs).perm =
      (rdS2 S [u0, w, x0, x1]).nonceState n2 := by
    rw [rdS2, absorbAll_four]
    simp [Fs.nonceState, Fs.absorb, rateScalars, ps]
  obtain ⟨a1', a2', t2⟩ := kB.sound (s := ⟨(⟨S, ps⟩ : Fs).perm, [(n2, dsPowNonce)]⟩) hf hrows
    (by simp) t1
  rw [hN] at a1' a2' t2
  have hb7 : foldGrind ≠ 0 := by decide
  have hfg : _root_.LeanVM.Parameters.Whir.foldGrindingBits = foldGrind := rfl
  obtain ⟨gok, hα, hs3⟩ := grindSqueeze_cells hb7 n2 _ _ a1' a2'
    (hgc foldGrind (b + 21) (.n (b + 19)) (.n osTabs) (by decide) hwt hg)
  -- the squeeze of `β`
  rw [osMsg_tag z0 z1 (ps := []) rfl (by simp) (by simp)] at kC
  obtain ⟨b1, t3, -⟩ := kC.squeeze (s := ⟨(rdS2 S [u0, w, x0, x1]).nonceState n2, []⟩) hf hrows
    (by simp) t2
  refine ⟨u0, w, x0, x1, n2, ?_, ?_⟩
  · intro k hk
    simp only [List.length_cons, List.length_nil] at hk
    rw [loadHolds_mul_gen_pow]
    interval_cases k
    · simpa using lu
    · simpa using lw
    · simpa using lc0
    · simpa using lc1
    · simpa using ln
  · simp only [rdG2, hfg, hα, hs3]
    refine ⟨hfg ▸ gok, ?_, ?_, ?_, σ (.n (osRoundC b + 2)), t3, ?_⟩
    · rw [loadHolds_mul_gen_pow, Nat.add_zero]; simpa using sα
    · rw [loadHolds_mul_gen_pow, Nat.add_zero]; simpa using sα'
    · rw [loadHolds_mul_gen_pow, ← b1]; simpa using sβ
    · rw [a9, a1, m0, m8, a7, a4, a2, m3, m6, a5, ← b1]
      simp only [roundClaim]

end
end LeanVM.Guest.B1.Whir

/-
  LeanVM.Guest.B1.KeccakGkr.PlainComplete5

  `keccak_plain_rounds__L5` is complete: on the honest valuation, with the rounds' words at the
  cursor, its body holds and returns the rounds' capacity, cursor and claim.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_plain_rounds__L5
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Fwd.Eval
public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.KeccakGkr.PlainRoundComplete
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `keccak_plain_rounds__L5`, completely

`plain5_complete`: from `MeaningPlainRounds 5` (the rounds' words at the cursor, the challenges
at `point`, the returns `plainRun`'s), the core relation holds: the honest valuation (`Fwd.ev`)
satisfies the body's equations (`plain5_chk`, its stores the challenges, `plain5_stores`),
each round holds by `plainRound_complete`, and its challenge and claim are `plainRun`'s
(`plain_core_sq0`, `plainRun_step`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section


theorem plain5_chk : Fwd.chk 9 (fn% «keccak_plain_rounds__L5»).body = some 148 := by decide +kernel

/-- The stores of `keccak_plain_rounds__L5`: the challenges at `point`. -/
abbrev plain5St : List Atom :=
  [.load (.n (val% «keccak_plain_rounds__L5» "nxt[0]@1")) (.n (val% «keccak_plain_rounds__L5» "point")) 0, .load (.n (val% «keccak_plain_rounds__L5» "nxt[0]@2")) (.n (val% «keccak_plain_rounds__L5» "point")) 1, .load (.n (val% «keccak_plain_rounds__L5» "nxt[0]@3")) (.n (val% «keccak_plain_rounds__L5» "point")) 2, .load (.n (val% «keccak_plain_rounds__L5» "nxt[0]@4")) (.n (val% «keccak_plain_rounds__L5» "point")) 3, .load (.n (val% «keccak_plain_rounds__L5» "nxt[0]@5")) (.n (val% «keccak_plain_rounds__L5» "point")) 4]

theorem plain5_stores : storesOf 9 (fn% «keccak_plain_rounds__L5»).body = plain5St := by
  decide +kernel

theorem five_of_length' {α : Type} {l : List α} (h : l.length = 5) :
    ∃ a b c d e, l = [a, b, c, d, e] := by
  match l, h with
  | [a, b, c, d, e], _ => exact ⟨a, b, c, d, e, rfl⟩

/-- **`keccak_plain_rounds__L5` is complete.** -/
theorem plain5_complete (rd : Reader) (args rets : List E) (hm : MeaningPlainRounds 5 rd args rets) :
    coreProgram.Rel rd fn_idx% «keccak_plain_rounds__L5» args rets := by
  match args, hm with
  | [f0, f1, f2, f3, f4, cur, value, point, tabs], hm =>
  obtain ⟨rounds, hlen, hreads, hrest⟩ := hm
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, ⟨a4, b4⟩, rfl⟩ := five_of_length' hlen
  obtain ⟨hpt, hret⟩ := hrest
  have rd' : ∀ k (hk : k < 10), LoadHolds rd cur k ([a0, b0, a1, b1, a2, b2, a3, b3, a4, b4][k]'(by
      simpa using hk)) := fun k hk ↦ hreads k (by simpa using hk)
  -- the honest valuation
  set l : List E := [f0, f1, f2, f3, f4, cur, value, point, tabs] with hl
  have g := (ev_spec rd (fun _ ↦ 0) (fn% «keccak_plain_rounds__L5»).body l plain5_chk).2.2
  have pp : ∀ i (hi : i < 9), Val.ofArgs (ev rd (fun _ ↦ 0) l (fn% «keccak_plain_rounds__L5»).body) (.n i) =
      l.getD i 0 := fun i hi ↦
    ev_params rd (fun _ ↦ 0) (l := l) plain5_chk (by simpa [hl] using hi)
  rw [show l.length = 9 from rfl, plain5_stores] at g
  generalize Val.ofArgs (ev rd (fun _ ↦ 0) l (fn% «keccak_plain_rounds__L5»).body) = σ at g pp
  rw [body5] at g
  have p5 : σ (.n (val% «keccak_plain_rounds__L5» "cursor")) = cur := pp 5 (by norm_num)
  have p6 : σ (.n (val% «keccak_plain_rounds__L5» "value@1")) = value := pp 6 (by norm_num)
  have p7 : σ (.n (val% «keccak_plain_rounds__L5» "point")) = point := pp 7 (by norm_num)
  have g0 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L5» "cursor")) (.n (val% «keccak_plain_rounds__L5» "point")) (.n (val% «keccak_plain_rounds__L5» "value@1"))
      (plainIns0 14 [.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 9) plainMid5 0 14 25, GoodS rd plain5St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain5T, List.mem_append]; tauto)
  have g1 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L5» "cursor")) (.n (val% «keccak_plain_rounds__L5» "point")) (.n (val% «keccak_plain_rounds__L5» "value@2"))
      (plainIns0 43 [.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 33) [] 1 43 49, GoodS rd plain5St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain5T, List.mem_append]; tauto)
  have g2 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L5» "cursor")) (.n (val% «keccak_plain_rounds__L5» "point")) (.n (val% «keccak_plain_rounds__L5» "value@3"))
      (plainIns0 67 [.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 57) [] 2 67 73, GoodS rd plain5St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain5T, List.mem_append]; tauto)
  have g3 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L5» "cursor")) (.n (val% «keccak_plain_rounds__L5» "point")) (.n (val% «keccak_plain_rounds__L5» "value@4"))
      (plainIns0 91 [.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 81) [] 3 91 97, GoodS rd plain5St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain5T, List.mem_append]; tauto)
  have g4 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L5» "cursor")) (.n (val% «keccak_plain_rounds__L5» "point")) (.n (val% «keccak_plain_rounds__L5» "value@5"))
      (plainIns0 115 [.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 105) [] 4 115 121, GoodS rd plain5St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain5T, List.mem_append]; tauto)
  have gp : ∀ s ∈ [Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "sp[0]")) (.n (val% «keccak_plain_rounds__L5» "fs0"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "sp[1]")) (.n (val% «keccak_plain_rounds__L5» "fs1"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "sp[2]")) (.n (val% «keccak_plain_rounds__L5» "fs2"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "sp[3]")) (.n (val% «keccak_plain_rounds__L5» "fs3"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "sp[4]")) (.n (val% «keccak_plain_rounds__L5» "fs4")))], GoodS rd plain5St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain5T, List.mem_append]; tauto)
  have gt : ∀ s ∈ [Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "s2#0")) (.n (val% «keccak_plain_rounds__L5» "nxt[8]@5"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "s2#0[1]")) (.n (val% «keccak_plain_rounds__L5» "nxt[9]@5"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "s2#0[2]")) (.n (val% «keccak_plain_rounds__L5» "nxt[10]@5"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "s2#0[3]")) (.n (val% «keccak_plain_rounds__L5» "nxt[11]@5"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L5» "s2#0[4]")) (.n (val% «keccak_plain_rounds__L5» "nxt[12]@5"))),
      .atom (.const (.n (val% «keccak_plain_rounds__L5» "s2#1")) (word 1024 0)),
      .atom (.mul (.n (val% «keccak_plain_rounds__L5» "s2#2")) (.n (val% «keccak_plain_rounds__L5» "cursor")) (.n (val% «keccak_plain_rounds__L5» "s2#1"))),
      .atom (.copy (.n (val% «keccak_plain_rounds__L5» "s2#0[5]")) (.n (val% «keccak_plain_rounds__L5» "s2#2"))),
      .atom (.copy (.n (val% «keccak_plain_rounds__L5» "s2#0[6]")) (.n (val% «keccak_plain_rounds__L5» "value@6"))),
      .ret [.n (val% «keccak_plain_rounds__L5» "s2#0"), .n (val% «keccak_plain_rounds__L5» "s2#0[1]"), .n (val% «keccak_plain_rounds__L5» "s2#0[2]"), .n (val% «keccak_plain_rounds__L5» "s2#0[3]"), .n (val% «keccak_plain_rounds__L5» "s2#0[4]"), .n (val% «keccak_plain_rounds__L5» "s2#0[5]"), .n (val% «keccak_plain_rounds__L5» "s2#0[6]")]], GoodS rd plain5St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain5T, List.mem_append]; tauto)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GoodS, Good] at gp gt
  obtain ⟨c0, c1, c2, c3, c4⟩ := gp
  obtain ⟨t0, t1, t2, t3, t4, t5, m6, t7, t8⟩ := gt
  simp only [Nat.reduceLT, and_self, ↓reduceIte] at m6
  -- the zero cells
  have z1 : σ (.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]")) = 0 := by
    have := g0 (.atom (.const (.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]")) (word 0 0))) (by
      unfold plainRoundT; simp [plainMid5])
    simpa [GoodS, Good, word_zero] using this
  have z2 : σ (.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]")) = 0 := by
    have := g0 (.atom (.const (.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]")) (word 0 0))) (by
      unfold plainRoundT; simp [plainMid5])
    simpa [GoodS, Good, word_zero] using this
  have z3 : σ (.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]")) = 0 := by
    have := g0 (.atom (.const (.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]")) (word 0 0))) (by
      unfold plainRoundT; simp [plainMid5])
    simpa [GoodS, Good, word_zero] using this
  have z4 : σ (.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")) = 0 := by
    have := g0 (.atom (.const (.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")) (word 0 0))) (by
      unfold plainRoundT; simp [plainMid5])
    simpa [GoodS, Good, word_zero] using this
  have hz : ([.n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L5» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] : List V).map σ = [0, 0, 0, 0] := by
    simp only [List.map_cons, List.map_nil, z1, z2, z3, z4]
  have hmid : ∀ s ∈ plainMid5, ∃ d c, s = .atom (.const d c) := by
    intro s hs
    simp only [plainMid5, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  have hnil : ∀ s ∈ ([] : List Stmt), ∃ d c, s = .atom (.const d c) :=
    fun s hs ↦ absurd hs (by simp)
  have hcap0 : (capV 9).map σ = [f0, f1, f2, f3, f4] := by
    simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd]
    rw [c0, c1, c2, c3, c4, pp 0 (by norm_num), pp 1 (by norm_num), pp 2 (by norm_num),
      pp 3 (by norm_num), pp 4 (by norm_num)]
    rfl
  -- the rounds
  have l00 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 0) a0 := by rw [p5]; exact rd' 0 (by norm_num)
  have l01 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 0 + 1) b0 := by rw [p5]; exact rd' 1 (by norm_num)
  have l10 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 1) a1 := by rw [p5]; exact rd' 2 (by norm_num)
  have l11 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 1 + 1) b1 := by rw [p5]; exact rd' 3 (by norm_num)
  have l20 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 2) a2 := by rw [p5]; exact rd' 4 (by norm_num)
  have l21 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 2 + 1) b2 := by rw [p5]; exact rd' 5 (by norm_num)
  have l30 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 3) a3 := by rw [p5]; exact rd' 6 (by norm_num)
  have l31 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 3 + 1) b3 := by rw [p5]; exact rd' 7 (by norm_num)
  have l40 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 4) a4 := by rw [p5]; exact rd' 8 (by norm_num)
  have l41 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "cursor"))) (2 * 4 + 1) b4 := by rw [p5]; exact rd' 9 (by norm_num)
  obtain ⟨ea0, eb0, r0, v0, h0⟩ := plainRound_complete (C := coreProgram.Rel rd) g0 (by decide)
    (by decide) hmid (by omega) l00 l01
  obtain ⟨ea1, eb1, r1, v1, h1⟩ := plainRound_complete (C := coreProgram.Rel rd) g1 (by decide)
    (by decide) hnil (by omega) l10 l11
  obtain ⟨ea2, eb2, r2, v2, h2⟩ := plainRound_complete (C := coreProgram.Rel rd) g2 (by decide)
    (by decide) hnil (by omega) l20 l21
  obtain ⟨ea3, eb3, r3, v3, h3⟩ := plainRound_complete (C := coreProgram.Rel rd) g3 (by decide)
    (by decide) hnil (by omega) l30 l31
  obtain ⟨ea4, eb4, r4, v4, h4⟩ := plainRound_complete (C := coreProgram.Rel rd) g4 (by decide)
    (by decide) hnil (by omega) l40 l41
  have q0 := plain_core_sq0 (cap := [f0, f1, f2, f3, f4]) r0 hz hcap0
  have q1 := plain_core_sq0 (cap := [σ (.n (val% «keccak_plain_rounds__L5» "nxt[8]@1")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[9]@1")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[10]@1")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[11]@1")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[12]@1"))]) r1 hz
    (by simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd])
  have q2 := plain_core_sq0 (cap := [σ (.n (val% «keccak_plain_rounds__L5» "nxt[8]@2")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[9]@2")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[10]@2")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[11]@2")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[12]@2"))]) r2 hz
    (by simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd])
  have q3 := plain_core_sq0 (cap := [σ (.n (val% «keccak_plain_rounds__L5» "nxt[8]@3")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[9]@3")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[10]@3")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[11]@3")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[12]@3"))]) r3 hz
    (by simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd])
  have q4 := plain_core_sq0 (cap := [σ (.n (val% «keccak_plain_rounds__L5» "nxt[8]@4")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[9]@4")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[10]@4")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[11]@4")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[12]@4"))]) r4 hz
    (by simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd])
  simp only [Nat.reduceAdd] at q0 q1 q2 q3 q4 v0 v1 v2 v3 v4
  rw [p6] at v0
  have hrunEq : plainRun [(a0, b0), (a1, b1), (a2, b2), (a3, b3), (a4, b4)] value ⟨[f0, f1, f2, f3, f4], []⟩ =
      ([σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@1")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@2")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@3")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@4")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@5"))], σ (.n (val% «keccak_plain_rounds__L5» "value@6")), ⟨[σ (.n (val% «keccak_plain_rounds__L5» "nxt[8]@5")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[9]@5")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[10]@5")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[11]@5")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[12]@5"))], []⟩) := by
    rw [← ea0, ← eb0, ← ea1, ← eb1, ← ea2, ← eb2, ← ea3, ← eb3, ← ea4, ← eb4,
      plainRun_step q0.1.symm q0.2.symm v0.symm,
      plainRun_step q1.1.symm q1.2.symm v1.symm,
      plainRun_step q2.1.symm q2.2.symm v2.symm,
      plainRun_step q3.1.symm q3.2.symm v3.symm,
      plainRun_step q4.1.symm q4.2.symm v4.symm]
    rfl
  rw [hrunEq] at hpt hret
  have st : ∀ k (hk : k < 5), LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L5» "point"))) k ([σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@1")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@2")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@3")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@4")), σ (.n (val% «keccak_plain_rounds__L5» "nxt[0]@5"))][k]'(by simpa using hk)) :=
    fun k hk ↦ by rw [p7]; exact hpt k (by simpa using hk)
  -- the relation
  refine (rel_iff_sem find_plain5 _ _).mpr ⟨σ, ?_, ?_⟩
  · show [σ (.n (val% «keccak_plain_rounds__L5» "fs0")), σ (.n (val% «keccak_plain_rounds__L5» "fs1")), σ (.n (val% «keccak_plain_rounds__L5» "fs2")), σ (.n (val% «keccak_plain_rounds__L5» "fs3")), σ (.n (val% «keccak_plain_rounds__L5» "fs4")), σ (.n (val% «keccak_plain_rounds__L5» "cursor")), σ (.n (val% «keccak_plain_rounds__L5» "value@1")), σ (.n (val% «keccak_plain_rounds__L5» "point")), σ (.n (val% «keccak_plain_rounds__L5» "tabs"))] = l
    rw [pp 0 (by norm_num), pp 1 (by norm_num), pp 2 (by norm_num), pp 3 (by norm_num),
      pp 4 (by norm_num), pp 5 (by norm_num), pp 6 (by norm_num), pp 7 (by norm_num),
      pp 8 (by norm_num)]
    rfl
  show Stmt.HoldsList _ rd σ (fn% «keccak_plain_rounds__L5»).body False (fun rs ↦ rs = rets)
  rw [body5]
  simp only [plain5T, holdsList_append, Stmt.HoldsList, Stmt.Holds]
  refine ⟨c0, c1, c2, c3, c4, h0 (st 0 (by norm_num)) (h1 (st 1 (by norm_num)) (h2 (st 2 (by norm_num)) (h3 (st 3 (by norm_num)) (h4 (st 4 (by norm_num)) ⟨t0, t1, t2, t3, t4, t5, m6, t7, t8, ?_⟩))))⟩
  rw [hret]
  simp only [List.map_cons, List.map_nil, t0, t1, t2, t3, t4, t7, m6, t5, t8, p5, word_1024,
    List.cons_append, List.nil_append]

end
end LeanVM.Guest.B1.VerifySub

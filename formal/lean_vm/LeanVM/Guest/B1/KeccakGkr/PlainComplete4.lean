/-
  LeanVM.Guest.B1.KeccakGkr.PlainComplete4

  `keccak_plain_rounds__L4` is complete: on the honest valuation, with the rounds' words at the
  cursor, its body holds and returns the rounds' capacity, cursor and claim.
-/

module

import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_plain_rounds__L4
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Fwd.Eval
public import LeanVM.Guest.B1.KeccakGkr.InterfaceP
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.KeccakGkr.PlainRoundComplete
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# `keccak_plain_rounds__L4`, completely

`plain4_complete`: from `MeaningPlainRounds 4` (the rounds' words at the cursor, the challenges
at `point`, the returns `plainRun`'s), the core relation holds: the honest valuation (`Fwd.ev`)
satisfies the body's equations (`plain4_chk`, its stores the challenges, `plain4_stores`),
each round holds by `plainRound_complete`, and its challenge and claim are `plainRun`'s
(`plain_core_sq0`, `plainRun_step`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Fwd

@[expose] public section


theorem plain4_chk : Fwd.chk 9 (fn% «keccak_plain_rounds__L4»).body = some 124 := by decide +kernel

/-- The stores of `keccak_plain_rounds__L4`: the challenges at `point`. -/
abbrev plain4St : List Atom :=
  [.load (.n (val% «keccak_plain_rounds__L4» "nxt[0]@1")) (.n (val% «keccak_plain_rounds__L4» "point")) 0, .load (.n (val% «keccak_plain_rounds__L4» "nxt[0]@2")) (.n (val% «keccak_plain_rounds__L4» "point")) 1, .load (.n (val% «keccak_plain_rounds__L4» "nxt[0]@3")) (.n (val% «keccak_plain_rounds__L4» "point")) 2, .load (.n (val% «keccak_plain_rounds__L4» "nxt[0]@4")) (.n (val% «keccak_plain_rounds__L4» "point")) 3]

theorem plain4_stores : storesOf 9 (fn% «keccak_plain_rounds__L4»).body = plain4St := by
  decide +kernel

theorem four_of_length {α : Type} {l : List α} (h : l.length = 4) :
    ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- **`keccak_plain_rounds__L4` is complete.** -/
theorem plain4_complete (rd : Reader) (args rets : List E) (hm : MeaningPlainRounds 4 rd args rets) :
    coreProgram.Rel rd fn_idx% «keccak_plain_rounds__L4» args rets := by
  match args, hm with
  | [f0, f1, f2, f3, f4, cur, value, point, tabs], hm =>
  obtain ⟨rounds, hlen, hreads, hrest⟩ := hm
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, ⟨a2, b2⟩, ⟨a3, b3⟩, rfl⟩ := four_of_length hlen
  obtain ⟨hpt, hret⟩ := hrest
  have rd' : ∀ k (hk : k < 8), LoadHolds rd cur k ([a0, b0, a1, b1, a2, b2, a3, b3][k]'(by
      simpa using hk)) := fun k hk ↦ hreads k (by simpa using hk)
  -- the honest valuation
  set l : List E := [f0, f1, f2, f3, f4, cur, value, point, tabs] with hl
  have g := (ev_spec rd (fun _ ↦ 0) (fn% «keccak_plain_rounds__L4»).body l plain4_chk).2.2
  have pp : ∀ i (hi : i < 9), Val.ofArgs (ev rd (fun _ ↦ 0) l (fn% «keccak_plain_rounds__L4»).body) (.n i) =
      l.getD i 0 := fun i hi ↦
    ev_params rd (fun _ ↦ 0) (l := l) plain4_chk (by simpa [hl] using hi)
  rw [show l.length = 9 from rfl, plain4_stores] at g
  generalize Val.ofArgs (ev rd (fun _ ↦ 0) l (fn% «keccak_plain_rounds__L4»).body) = σ at g pp
  rw [body4] at g
  have p5 : σ (.n (val% «keccak_plain_rounds__L4» "cursor")) = cur := pp 5 (by norm_num)
  have p6 : σ (.n (val% «keccak_plain_rounds__L4» "value@1")) = value := pp 6 (by norm_num)
  have p7 : σ (.n (val% «keccak_plain_rounds__L4» "point")) = point := pp 7 (by norm_num)
  have g0 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L4» "cursor")) (.n (val% «keccak_plain_rounds__L4» "point")) (.n (val% «keccak_plain_rounds__L4» "value@1"))
      (plainIns0 14 [.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 9) plainMid4 0 14 25, GoodS rd plain4St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain4T, List.mem_append]; tauto)
  have g1 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L4» "cursor")) (.n (val% «keccak_plain_rounds__L4» "point")) (.n (val% «keccak_plain_rounds__L4» "value@2"))
      (plainIns0 43 [.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 33) [] 1 43 49, GoodS rd plain4St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain4T, List.mem_append]; tauto)
  have g2 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L4» "cursor")) (.n (val% «keccak_plain_rounds__L4» "point")) (.n (val% «keccak_plain_rounds__L4» "value@3"))
      (plainIns0 67 [.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 57) [] 2 67 73, GoodS rd plain4St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain4T, List.mem_append]; tauto)
  have g3 : ∀ s ∈ plainRoundT (.n (val% «keccak_plain_rounds__L4» "cursor")) (.n (val% «keccak_plain_rounds__L4» "point")) (.n (val% «keccak_plain_rounds__L4» "value@4"))
      (plainIns0 91 [.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] 81) [] 3 91 97, GoodS rd plain4St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain4T, List.mem_append]; tauto)
  have gp : ∀ s ∈ [Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "sp[0]")) (.n (val% «keccak_plain_rounds__L4» "fs0"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "sp[1]")) (.n (val% «keccak_plain_rounds__L4» "fs1"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "sp[2]")) (.n (val% «keccak_plain_rounds__L4» "fs2"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "sp[3]")) (.n (val% «keccak_plain_rounds__L4» "fs3"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "sp[4]")) (.n (val% «keccak_plain_rounds__L4» "fs4")))], GoodS rd plain4St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain4T, List.mem_append]; tauto)
  have gt : ∀ s ∈ [Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "s2#0")) (.n (val% «keccak_plain_rounds__L4» "nxt[8]@4"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "s2#0[1]")) (.n (val% «keccak_plain_rounds__L4» "nxt[9]@4"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "s2#0[2]")) (.n (val% «keccak_plain_rounds__L4» "nxt[10]@4"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "s2#0[3]")) (.n (val% «keccak_plain_rounds__L4» "nxt[11]@4"))),
      Stmt.atom (.copy (.n (val% «keccak_plain_rounds__L4» "s2#0[4]")) (.n (val% «keccak_plain_rounds__L4» "nxt[12]@4"))),
      .atom (.const (.n (val% «keccak_plain_rounds__L4» "s2#1")) (word 256 0)),
      .atom (.mul (.n (val% «keccak_plain_rounds__L4» "s2#2")) (.n (val% «keccak_plain_rounds__L4» "cursor")) (.n (val% «keccak_plain_rounds__L4» "s2#1"))),
      .atom (.copy (.n (val% «keccak_plain_rounds__L4» "s2#0[5]")) (.n (val% «keccak_plain_rounds__L4» "s2#2"))),
      .atom (.copy (.n (val% «keccak_plain_rounds__L4» "s2#0[6]")) (.n (val% «keccak_plain_rounds__L4» "value@5"))),
      .ret [.n (val% «keccak_plain_rounds__L4» "s2#0"), .n (val% «keccak_plain_rounds__L4» "s2#0[1]"), .n (val% «keccak_plain_rounds__L4» "s2#0[2]"), .n (val% «keccak_plain_rounds__L4» "s2#0[3]"), .n (val% «keccak_plain_rounds__L4» "s2#0[4]"), .n (val% «keccak_plain_rounds__L4» "s2#0[5]"), .n (val% «keccak_plain_rounds__L4» "s2#0[6]")]], GoodS rd plain4St (fun _ ↦ 0) σ s :=
    fun s hs ↦ g s (by simp only [plain4T, List.mem_append]; tauto)
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true, GoodS, Good] at gp gt
  obtain ⟨c0, c1, c2, c3, c4⟩ := gp
  obtain ⟨t0, t1, t2, t3, t4, t5, m6, t7, t8⟩ := gt
  simp only [Nat.reduceLT, and_self, ↓reduceIte] at m6
  -- the zero cells
  have z1 : σ (.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]")) = 0 := by
    have := g0 (.atom (.const (.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]")) (word 0 0))) (by
      unfold plainRoundT; simp [plainMid4])
    simpa [GoodS, Good, word_zero] using this
  have z2 : σ (.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]")) = 0 := by
    have := g0 (.atom (.const (.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]")) (word 0 0))) (by
      unfold plainRoundT; simp [plainMid4])
    simpa [GoodS, Good, word_zero] using this
  have z3 : σ (.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]")) = 0 := by
    have := g0 (.atom (.const (.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]")) (word 0 0))) (by
      unfold plainRoundT; simp [plainMid4])
    simpa [GoodS, Good, word_zero] using this
  have z4 : σ (.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")) = 0 := by
    have := g0 (.atom (.const (.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")) (word 0 0))) (by
      unfold plainRoundT; simp [plainMid4])
    simpa [GoodS, Good, word_zero] using this
  have hz : ([.n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[1]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[2]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[3]"), .n (val% «keccak_plain_rounds__L4» "s1.u0.s3.i0:fs_grind_squeeze.s0.t.s0.i0:fs_perm.s3.t.s0#0[4]")] : List V).map σ = [0, 0, 0, 0] := by
    simp only [List.map_cons, List.map_nil, z1, z2, z3, z4]
  have hmid : ∀ s ∈ plainMid4, ∃ d c, s = .atom (.const d c) := by
    intro s hs
    simp only [plainMid4, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩
  have hnil : ∀ s ∈ ([] : List Stmt), ∃ d c, s = .atom (.const d c) :=
    fun s hs ↦ absurd hs (by simp)
  have hcap0 : (capV 9).map σ = [f0, f1, f2, f3, f4] := by
    simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd]
    rw [c0, c1, c2, c3, c4, pp 0 (by norm_num), pp 1 (by norm_num), pp 2 (by norm_num),
      pp 3 (by norm_num), pp 4 (by norm_num)]
    rfl
  -- the rounds
  have l00 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "cursor"))) (2 * 0) a0 := by rw [p5]; exact rd' 0 (by norm_num)
  have l01 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "cursor"))) (2 * 0 + 1) b0 := by rw [p5]; exact rd' 1 (by norm_num)
  have l10 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "cursor"))) (2 * 1) a1 := by rw [p5]; exact rd' 2 (by norm_num)
  have l11 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "cursor"))) (2 * 1 + 1) b1 := by rw [p5]; exact rd' 3 (by norm_num)
  have l20 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "cursor"))) (2 * 2) a2 := by rw [p5]; exact rd' 4 (by norm_num)
  have l21 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "cursor"))) (2 * 2 + 1) b2 := by rw [p5]; exact rd' 5 (by norm_num)
  have l30 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "cursor"))) (2 * 3) a3 := by rw [p5]; exact rd' 6 (by norm_num)
  have l31 : LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "cursor"))) (2 * 3 + 1) b3 := by rw [p5]; exact rd' 7 (by norm_num)
  obtain ⟨ea0, eb0, r0, v0, h0⟩ := plainRound_complete (C := coreProgram.Rel rd) g0 (by decide)
    (by decide) hmid (by omega) l00 l01
  obtain ⟨ea1, eb1, r1, v1, h1⟩ := plainRound_complete (C := coreProgram.Rel rd) g1 (by decide)
    (by decide) hnil (by omega) l10 l11
  obtain ⟨ea2, eb2, r2, v2, h2⟩ := plainRound_complete (C := coreProgram.Rel rd) g2 (by decide)
    (by decide) hnil (by omega) l20 l21
  obtain ⟨ea3, eb3, r3, v3, h3⟩ := plainRound_complete (C := coreProgram.Rel rd) g3 (by decide)
    (by decide) hnil (by omega) l30 l31
  have q0 := plain_core_sq0 (cap := [f0, f1, f2, f3, f4]) r0 hz hcap0
  have q1 := plain_core_sq0 (cap := [σ (.n (val% «keccak_plain_rounds__L4» "nxt[8]@1")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[9]@1")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[10]@1")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[11]@1")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[12]@1"))]) r1 hz
    (by simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd])
  have q2 := plain_core_sq0 (cap := [σ (.n (val% «keccak_plain_rounds__L4» "nxt[8]@2")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[9]@2")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[10]@2")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[11]@2")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[12]@2"))]) r2 hz
    (by simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd])
  have q3 := plain_core_sq0 (cap := [σ (.n (val% «keccak_plain_rounds__L4» "nxt[8]@3")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[9]@3")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[10]@3")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[11]@3")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[12]@3"))]) r3 hz
    (by simp only [capV, List.map_cons, List.map_nil, Nat.reduceAdd])
  simp only [Nat.reduceAdd] at q0 q1 q2 q3 v0 v1 v2 v3
  rw [p6] at v0
  have hrunEq : plainRun [(a0, b0), (a1, b1), (a2, b2), (a3, b3)] value ⟨[f0, f1, f2, f3, f4], []⟩ =
      ([σ (.n (val% «keccak_plain_rounds__L4» "nxt[0]@1")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[0]@2")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[0]@3")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[0]@4"))], σ (.n (val% «keccak_plain_rounds__L4» "value@5")), ⟨[σ (.n (val% «keccak_plain_rounds__L4» "nxt[8]@4")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[9]@4")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[10]@4")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[11]@4")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[12]@4"))], []⟩) := by
    rw [← ea0, ← eb0, ← ea1, ← eb1, ← ea2, ← eb2, ← ea3, ← eb3,
      plainRun_step q0.1.symm q0.2.symm v0.symm,
      plainRun_step q1.1.symm q1.2.symm v1.symm,
      plainRun_step q2.1.symm q2.2.symm v2.symm,
      plainRun_step q3.1.symm q3.2.symm v3.symm]
    rfl
  rw [hrunEq] at hpt hret
  have st : ∀ k (hk : k < 4), LoadHolds rd (σ (.n (val% «keccak_plain_rounds__L4» "point"))) k ([σ (.n (val% «keccak_plain_rounds__L4» "nxt[0]@1")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[0]@2")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[0]@3")), σ (.n (val% «keccak_plain_rounds__L4» "nxt[0]@4"))][k]'(by simpa using hk)) :=
    fun k hk ↦ by rw [p7]; exact hpt k (by simpa using hk)
  -- the relation
  refine (rel_iff_sem find_plain4 _ _).mpr ⟨σ, ?_, ?_⟩
  · show [σ (.n (val% «keccak_plain_rounds__L4» "fs0")), σ (.n (val% «keccak_plain_rounds__L4» "fs1")), σ (.n (val% «keccak_plain_rounds__L4» "fs2")), σ (.n (val% «keccak_plain_rounds__L4» "fs3")), σ (.n (val% «keccak_plain_rounds__L4» "fs4")), σ (.n (val% «keccak_plain_rounds__L4» "cursor")), σ (.n (val% «keccak_plain_rounds__L4» "value@1")), σ (.n (val% «keccak_plain_rounds__L4» "point")), σ (.n (val% «keccak_plain_rounds__L4» "tabs"))] = l
    rw [pp 0 (by norm_num), pp 1 (by norm_num), pp 2 (by norm_num), pp 3 (by norm_num),
      pp 4 (by norm_num), pp 5 (by norm_num), pp 6 (by norm_num), pp 7 (by norm_num),
      pp 8 (by norm_num)]
    rfl
  show Stmt.HoldsList _ rd σ (fn% «keccak_plain_rounds__L4»).body False (fun rs ↦ rs = rets)
  rw [body4]
  simp only [plain4T, holdsList_append, Stmt.HoldsList, Stmt.Holds]
  refine ⟨c0, c1, c2, c3, c4, h0 (st 0 (by norm_num)) (h1 (st 1 (by norm_num)) (h2 (st 2 (by norm_num)) (h3 (st 3 (by norm_num)) ⟨t0, t1, t2, t3, t4, t5, m6, t7, t8, ?_⟩)))⟩
  rw [hret]
  simp only [List.map_cons, List.map_nil, t0, t1, t2, t3, t4, t7, m6, t5, t8, p5, word_256,
    List.cons_append, List.nil_append]

end
end LeanVM.Guest.B1.VerifySub

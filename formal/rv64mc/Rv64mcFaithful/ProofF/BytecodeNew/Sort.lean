/-
  Rv64mcFaithful.ProofF.BytecodeNew.Sort

  **`group_by_word`'s sort loop** in `Bytecode::new` (labels 394 to 497, entered at 398): eight `counting_sort` passes
  on the bytes of the pairs' words, each followed by the caller's drop of the old copy.

  * `back_ok`: the loop's head (labels 394 to 397), from a pass's end (`Bk`) to the next pass's entry (`Hd`, the new
    copy of `16 m` bytes in `s6`) or, after the eighth, to the loop's exit (label 498, `Ex`).
  * `sort_ok`: by induction on the passes left, the run from pass `j` reaches the exit with the final copy holding
    `passes ps j (8 - j)` (the Model's `group_by_word` fold of `countingSortRust` from byte `j`) and the allocator in
    memory being `Heap.sortLoop (16 m) 2056 8 (8 - j)`'s result on the entry's hole list and copy, exactly
    (`countingSortT_sortLoop` per pass); it stops (`a0 = 2`) only where `sortLoop` is `none`.

  ## Main definitions

  * `Ex`, `passes`, `sortPeak`

  ## Main results

  * `sortRust_length`, `passes_succ`, `back_ok`, `sort_ok`
  * `sortLoop_room`, `sort_room`: no abort under `Room` (`sortPeak`)
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Pass
import Rv64mc.Heap.BlockMembers.Run

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.Proof.Bytecode.StartsB Rv64mc.Proof.Bytecode.CountingSortW
open Rv64mc.Spec.Transcript (ArrayAt)
open Rv64mc.Proof.Bytecode.CountingSortPairsW (PairAt)
open Rv64mc.GenF.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- **The sort loop's exit** (label 498): the eight passes done, the final copy `N` (in `s6` and `s7`) holding `ps`,
the allocator in memory with `N :: E` in use. -/
def Ex (env : EnvH) (sp : Word) (M0 : MachineState) (E : List Hole) (ps : List (Word × BitVec 16)) (N : Word)
    (l : HoleList) (u : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  R .x2 = sp ∧ R .x9 = BitVec.ofNat 64 env.alloc.heap ∧ R .x8 = BitVec.ofNat 64 env.alloc.heap + 8#64 ∧
    R .x18 = BitVec.ofNat 64 ps.length <<< 4 ∧ R .x19 = 2056#64 ∧ R .x21 = BitVec.ofNat 64 ps.length ∧
    R .x22 = N ∧ R .x23 = N ∧ AllocAt env.alloc M ⟨l, u⟩ (⟨N.toNat, 16 * ps.length⟩ :: E) ∧
    ArrayAt 16 PairAt M N ps ∧ FrameW (Wr env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code

theorem sortRust_length (ps : List (Word × BitVec 16)) (j : Nat) :
    (Model.countingSortRust ps 256 (Model.byteKey j)).length = ps.length :=
  (Model.countingSortRust_perm _ _ _ fun x _ => Model.byteKey_lt j x).length_eq

set_option rv_sym.heap true in
/-- **The loop's head** (labels 394 to 397): the next pass's entry, or the loop's exit after the eighth pass. -/
theorem back_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} {E : List Hole} {ps : List (Word × BitVec 16)} {j c : Nat} {h1 : LHeap} {N : Word}
    {l₄ : HoleList} (hj : j < 8) (hm : 0 < ps.length) (hmc : ps.length ≤ c) (hc32 : 16 * c < 2 ^ 32)
    (hnext : j + 1 < 8 → ∀ R M, Hd env sp M0 E (Model.countingSortRust ps 256 (Model.byteKey j)) (j + 1) ps.length
      ⟨l₄, h1.used + 16 * ps.length - 2056 - alignSize (16 * c)⟩ R M → R .x22 = N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩)
    (hexit : j + 1 = 8 → ∀ R M, Ex env sp M0 E (Model.countingSortRust ps 256 (Model.byteKey j)) N l₄
      (h1.used + 16 * ps.length - 2056 - alignSize (16 * c)) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 996, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Bk env sp M0 E ps j c N h1 l₄ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 788, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hp := F.hp
  have hL := F.hL
  obtain ⟨-, -, -, -, -, -, -, -, hA, hArr, hF, hSt, hcode⟩ := id hI
  have hlen := sortRust_length ps j
  have halS : alignSize (16 * ps.length) = 16 * ps.length :=
    alignSize_eq ⟨2 * ps.length, by omega⟩ (by simp only [minSize]; omega)
  have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := add_ofNat j 1
  rv_introT hI
  rv_symT hp stop [796, 996] with [hL]
  · have hj8 : j + 1 = 8 := by
      have := congrArg BitVec.toNat (hj1 ▸ hc)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      exact this
    refine hexit hj8 _ _ ⟨rfl, rfl, rfl, congrArg (BitVec.ofNat 64 · <<< 4) hlen.symm, rfl,
      congrArg (BitVec.ofNat 64) hlen.symm, rfl, rfl, by rw [hlen]; exact hA, hArr, hF, hSt, hcode⟩
  · have hj8 : j + 1 < 8 := by
      have h8 : j + 1 ≠ 8 := fun e => hc (by rw [hj1, e])
      omega
    refine hnext hj8 _ _ ⟨rfl, rfl, rfl, congrArg (BitVec.ofNat 64 · <<< 4) hlen.symm, rfl,
      congrArg (BitVec.ofNat 64) hlen.symm, hj1, rfl, by rw [halS]; exact hA, hArr, by rw [hlen]; omega,
      by rw [hlen], by omega, hj8, hF, hSt, hcode⟩ rfl

/-- Passes `j` to `j + k - 1` of `group_by_word`'s sort on the pairs, as the Model folds them. -/
def passes (ps : List (Word × BitVec 16)) (j k : Nat) : List (Word × BitVec 16) :=
  (List.range' j k).foldl (fun ps b => Model.countingSortRust ps 256 (Model.byteKey b)) ps

theorem passes_succ (ps : List (Word × BitVec 16)) (j k : Nat) :
    passes ps j (k + 1) = passes (Model.countingSortRust ps 256 (Model.byteKey j)) (j + 1) k := by
  simp [passes, List.range'_succ]

/-- **The sort loop** from pass `j` with `k = 8 - j` passes left (labels 394 to 497, entered at 398): the run reaches
the loop's exit (label 498) with the final copy holding `passes ps j k` and the heap `Heap.sortLoop`'s result, or
stops (`a0 = 2`) only where `sortLoop` is `none`. By induction on `k`, each step `pass_ok` then `back_ok`. -/
theorem sort_ok {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0) {E : List Hole} :
    ∀ (k j : Nat) (ps : List (Word × BitVec 16)) (c : Nat) (h : LHeap) (P : Word), j + k = 8 → 0 < k →
      (∀ fr st r' m', r' .x10 = 2 →
        sortLoop (16 * ps.length) 2056 8 k h.list ⟨P.toNat, alignSize (16 * c)⟩ = none →
        rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩) →
      (∀ (N : Word) l' pk u R M,
        sortLoop (16 * ps.length) 2056 8 k h.list ⟨P.toNat, alignSize (16 * c)⟩ =
          some (l', ⟨N.toNat, 16 * ps.length⟩, pk) →
        Ex env sp M0 E (passes ps j k) N l' u R M →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 996, ret, top⟩ :: rest, R, M⟩) →
      ∀ R M, Hd env sp M0 E ps j c h R M → R .x22 = P →
        rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩
  | 0, _, _, _, _, _, _, hk, _, _ => absurd hk (by omega)
  | k + 1, j, ps, c, h, P, hjk, _, hstop, hexit => by
    intro R M hI hPx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hm, hmc, hc32, hj, -⟩ := id hI
    have hlen := sortRust_length ps j
    have halS : alignSize (16 * ps.length) = 16 * ps.length :=
      alignSize_eq ⟨2 * ps.length, by omega⟩ (by simp only [minSize]; omega)
    have hxa : 16 * c ≤ alignSize (16 * c) := by
      unfold alignSize; exact (le_max_left _ _).trans (le_alignUp _ 8 (by omega))
    refine pass_ok F hw (P := P) (fun fr st r' m' h2 hn ha => hstop fr st r' m' h2
      (by rw [countingSortT_sortLoop, hn]; rfl) ha) ?_ R M hI hPx
    intro N l₃ pk l₄ R1 M1 hcs hd4 hBk
    have hstep : ∀ r, sortLoop (16 * ps.length) 2056 8 k l₄ ⟨N.toNat, 16 * ps.length⟩ = r →
        sortLoop (16 * ps.length) 2056 8 (k + 1) h.list ⟨P.toNat, alignSize (16 * c)⟩ =
          r.bind fun t => some (t.1, t.2.1, max pk t.2.2) := by
      intro r hr
      rw [countingSortT_sortLoop, hcs]
      simp only [Option.bind_eq_bind, Option.bind_some, hd4, hr, Option.pure_def]
    refine back_ok F hj hm hmc hc32 ?_ ?_ R1 M1 hBk
    · intro hj8 R2 M2 hI2 hN2
      have hsl : sortLoop (16 * (Model.countingSortRust ps 256 (Model.byteKey j)).length) 2056 8 k l₄
          ⟨N.toNat, alignSize (16 * ps.length)⟩ = sortLoop (16 * ps.length) 2056 8 k l₄ ⟨N.toNat, 16 * ps.length⟩ := by
        rw [hlen, halS]
      refine sort_ok F hw k (j + 1) _ ps.length _ N (by omega) (by omega) ?_ ?_ R2 M2 hI2 hN2
      · intro fr st r' m' h2 hn ha
        refine hstop fr st r' m' h2 ?_ ha
        rw [hstep _ (hsl.symm.trans hn)]; rfl
      · intro N' l' pk' u R3 M3 hs hE
        refine hexit N' l' (max pk pk') u R3 M3 ?_ (by rw [passes_succ]; exact hE)
        rw [hstep _ (hsl.symm.trans hs), hlen]; rfl
    · intro hj8 R2 M2 hE
      have hk : k = 0 := by omega
      subst hk
      refine hexit N l₄ (max pk l₄.hi) _ R2 M2 ?_ (by rw [passes_succ]; exact hE)
      rw [hstep _ rfl]; rfl

/-- The sort loop's peak above the entry top, `k` passes on copies of `S` bytes: `sortLoop_some_of_hi`'s room for
`S ≥ 2056`, `sortLoop_small_some`'s below. -/
def sortPeak (S k : Nat) : Nat := if 2056 ≤ S then 4 * S + 4200 else k * (2056 + S)

/-- **Under `Room` the sort loop's model never fails.** -/
theorem sortLoop_room {S k τ : Nat} {l : HoleList} {x : Hole} {E : List Hole} (hS : alignSize S = S)
    (hc : Canon l (x :: E)) (hτ : l.hi ≤ τ) (hroom : τ + sortPeak S k + minSize ≤ l.top) :
    ∃ r, sortLoop S 2056 8 k l x = some r := by
  unfold sortPeak at hroom
  split at hroom
  · rename_i h2
    exact Rv64mc.Heap.BlockMembers.sortLoop_some_of_hi ⟨1, rfl⟩ hS h2 hc hτ
      (le_trans (by rw [Nat.add_assoc]; exact Nat.le_add_right _ _) hroom)
  · exact Rv64mc.Heap.BlockMembers.sortLoop_small_some ⟨1, rfl⟩ hS k l x E τ hc hτ hroom

/-- **The sort loop with no abort**: `sort_ok` where the heap has room for the loop's peak above `τ`
(`Room env.alloc τ (sortPeak (16 m) k)`, the entry's top at most `τ`), so `sortLoop` succeeds and the run never
stops. -/
theorem sort_room {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needS needC needD : Nat} {sp : Word}
    (F : Fx env p i L needS needC needD sp) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {M0 : MachineState} (hw : WindowsH env sp M0) {E : List Hole} {k j : Nat} {ps : List (Word × BitVec 16)} {c : Nat}
    {h : LHeap} {P : Word} {τ : Nat} (hjk : j + k = 8) (hk : 0 < k) (hτ : h.list.hi ≤ τ)
    (hroom : Room env.alloc τ (sortPeak (16 * ps.length) k))
    (hexit : ∀ (N : Word) l' pk u R M,
      sortLoop (16 * ps.length) 2056 8 k h.list ⟨P.toNat, alignSize (16 * c)⟩ =
        some (l', ⟨N.toNat, 16 * ps.length⟩, pk) →
      Ex env sp M0 E (passes ps j k) N l' u R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 996, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Hd env sp M0 E ps j c h R M → R .x22 = P →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 796, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hPx
  have hA := hI.2.2.2.2.2.2.2.2.1
  have hm := hI.2.2.2.2.2.2.2.2.2.2.1
  rw [hPx] at hA
  have halS : alignSize (16 * ps.length) = 16 * ps.length :=
    alignSize_eq ⟨2 * ps.length, by omega⟩ (by simp only [minSize]; omega)
  obtain ⟨r, hr⟩ := sortLoop_room (k := k) halS hA.1.2.2.1 hτ (by unfold Room at hroom; rw [hA.1.2.1]; exact hroom)
  exact sort_ok F hw k j ps c h P hjk hk (fun _ _ _ _ _ hn _ => absurd (hr.symm.trans hn) (by simp)) hexit R M hI
    hPx

end Rv64mc.ProofF.BytecodeNew

/-- info: 'Rv64mc.ProofF.BytecodeNew.back_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.back_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.sort_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.sort_ok

/-- info: 'Rv64mc.ProofF.BytecodeNew.sort_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.BytecodeNew.sort_room

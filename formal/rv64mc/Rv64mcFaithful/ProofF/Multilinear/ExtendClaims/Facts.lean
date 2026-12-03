/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Facts

  **What the loop reads, from the entry's facts** (`Fx`): the iterator's three words, the claims' array and the
  layout (their windows; kept by any memory framed by the contract's write set since the entry), the placements'
  slots, `self`'s header.

  ## Main results

  * `readOk_al`, `win_sub`, `Fx.it`, `Fx.arr`, `Fx.claimWin`, `Fx.notW_arr`, `Fx.notW_blk`, `Fx.notW_lay`,
    `Fx.arr_at`, `Fx.lay_at`, `Fx.self`
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Cut

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP claimCost extendP ExtendClaimsPre HdrH)
open Rv64mc.ProofF.Multilinear.ExtendClaims.Lay (InBlocks)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

/-- **An aligned readable range is in a window**, and below the stack limit or at or above `sp`. -/
theorem readOk_al {env : EnvH} {sp a : Word} {n : Nat} (h : ReadOk env sp a n) (ha : a.toNat % 8 = 0) (hn : 0 < n)
    (hn8 : n % 8 = 0) : inWindow a n = true ∧ (a.toNat + n ≤ env.stackLimit.toNat ∨ sp.toNat ≤ a.toNat) := by
  rcases h with h | ⟨h1, h2⟩
  · omega
  · have e : BitVec.ofNat 64 (a.toNat / 8 * 8) = a := BitVec.eq_of_toNat_eq (by simp; omega)
    have e2 : (a.toNat + n + 7) / 8 * 8 = a.toNat + n := by omega
    rw [e, e2, show a.toNat + n - a.toNat / 8 * 8 = n by omega] at h1
    rw [e2, show a.toNat / 8 * 8 = a.toNat by omega] at h2
    exact ⟨h1, h2⟩

/-- **A sub-range of a window is in it.** -/
theorem win_sub {a b : Word} {n w : Nat} (h : inWindow a n = true) (h1 : a.toNat ≤ b.toNat)
    (h2 : b.toNat + w ≤ a.toNat + n) : inWindow b w = true := by
  rw [inWindow_iff] at h ⊢; omega

theorem win_end {a : Word} {n : Nat} (h : inWindow a n = true) : a.toNat + n ≤ 0xc0000000 := by
  rw [inWindow_iff] at h; omega

section Fx

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)} {claims : List ColumnClaim}
  {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole} {τ : Nat}

/-- **The iterator's three words**: aligned, in a window, outside the frame. -/
theorem Fx.it (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) :
    inWindow (R0 .x11) 8 = true ∧ inWindow (R0 .x11 + 8#64) 8 = true ∧ inWindow (R0 .x11 + 16#64) 8 = true ∧
      ((R0 .x11).toNat + 24 ≤ env.stackLimit.toNat ∨ top.toNat ≤ (R0 .x11).toNat) ∧
      (R0 .x11 + 8#64).toNat = (R0 .x11).toNat + 8 ∧ (R0 .x11 + 16#64).toNat = (R0 .x11).toNat + 16 := by
  obtain ⟨-, -, -, ha, hr, -⟩ := F.pre
  obtain ⟨hw, hs⟩ := readOk_al hr ha (by omega) (by omega)
  have he := win_end hw
  have e8 : (R0 .x11 + 8#64).toNat = (R0 .x11).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (R0 .x11 + 16#64).toNat = (R0 .x11).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  rw [F.h2] at hs
  exact ⟨win_sub hw le_rfl (by omega), win_sub hw (by omega) (by omega), win_sub hw (by omega) (by omega), hs, e8,
    e16⟩

/-- **The claims' array**: its end, its bound, and a nonempty one aligned, readable, kept, apart from `self`. -/
theorem Fx.arr (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) :
    m0.getMem (R0 .x11 + 8#64) = m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * claims.length) ∧
      (m0.getMem (R0 .x11)).toNat + 48 * claims.length < 2 ^ 64 ∧
      (claims = [] ∨ (m0.getMem (R0 .x11)).toNat % 8 = 0 ∧
        inWindow (m0.getMem (R0 .x11)) (48 * claims.length) = true ∧
        KeptH env live own top (m0.getMem (R0 .x11)) (48 * claims.length) ∧
        ((R0 .x10).toNat + 24 ≤ (m0.getMem (R0 .x11)).toNat ∨
          (m0.getMem (R0 .x11)).toNat + 48 * claims.length ≤ (R0 .x10).toNat)) := by
  obtain ⟨-, -, -, -, -, he, ⟨hb, -⟩, hne, -⟩ := F.pre
  refine ⟨he, hb, ?_⟩
  rcases hne with h | ⟨h8, hr, hk, hap⟩
  · exact .inl h
  · rcases claims with _ | ⟨c, cl⟩
    · exact .inl rfl
    obtain ⟨hw, -⟩ := readOk_al hr h8 (by simp [GenF.Layouts.ColumnClaim.byteSize]) (by
      simp [GenF.Layouts.ColumnClaim.byteSize]; omega)
    rw [F.h2] at hk
    exact .inr ⟨h8, hw, hk, hap⟩

/-- **A claim's word is in a window.** -/
theorem Fx.claimWin (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j o : Nat}
    (hj : j < claims.length) (ho : o + 8 ≤ 48) :
    inWindow (m0.getMem (R0 .x11) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) 8 = true := by
  obtain ⟨-, hb, hne⟩ := F.arr
  rcases hne with h | ⟨-, hw, -⟩
  · subst h; simp at hj
  have : 48 * j + 48 ≤ 48 * claims.length := by omega
  refine win_sub hw ?_ ?_ <;> rw [Lay.addN, toNat_add_ofNat (by omega)] <;> omega

/-- **The heap's facts at the entry**: its blocks in use, which `own` is among. -/
theorem Fx.blk (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {b : Hole} (hb : b ∈ live) :
    env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0 := by
  obtain ⟨g, hA, -, -⟩ := F.heap
  exact allocAt_block hA hb

/-- **A word of a block the claims or the layout own** is outside the contract's write set. -/
theorem Fx.notW_blk (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {b : Hole}
    (hb : b ∈ cbs.flatten ++ lbs) {y : Word} (h1 : b.addr ≤ y.toNat) (h2 : y.toNat < b.stop) :
    ¬ HeapW env live own XOut R0 m0 y := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hbs, -⟩ := F.pre
  obtain ⟨hl, ho, hap⟩ := hbs b hb
  obtain ⟨b1, b2, -⟩ := F.blk hl
  obtain ⟨f1, f2, f3, f4⟩ := Rv64mc.ProofF.Auto.allocFacts env F.win
  simp only [Hole.stop, GenF.Layouts.Vec.byteSize] at h2 hap
  rintro (h | h | h | ⟨-, -, h⟩)
  · omega
  · change (R0 .x10).toNat ≤ y.toNat ∧ y.toNat < (R0 .x10).toNat + 24 at h; omega
  · omega
  · exact h ⟨b, hl, ho, h1, by simp only [Hole.stop]; omega⟩

/-- **A word of the claims' array** is outside the contract's write set. -/
theorem Fx.notW_arr (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {y : Word}
    (h1 : (m0.getMem (R0 .x11)).toNat ≤ y.toNat) (h2 : y.toNat < (m0.getMem (R0 .x11)).toNat + 48 * claims.length) :
    ¬ HeapW env live own XOut R0 m0 y := by
  obtain ⟨-, -, hne⟩ := F.arr
  rcases hne with h | ⟨-, -, hk, hap⟩
  · subst h; simp at h2; omega
  intro hw
  refine hk y h1 h2 ?_
  rcases hw with h | h | h
  · exact .inl (by rw [← F.h2]; exact h)
  · change (R0 .x10).toNat ≤ y.toNat ∧ y.toNat < (R0 .x10).toNat + 24 at h; omega
  · exact .inr (.inr h)

/-- **The layout's address**: aligned, its 192 bytes in a window and outside the contract's write set. -/
theorem Fx.lay (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) :
    (m0.getMem (R0 .x11 + 16#64)).toNat % 8 = 0 ∧ inWindow (m0.getMem (R0 .x11 + 16#64)) 192 = true ∧
      ∀ y : Word, (m0.getMem (R0 .x11 + 16#64)).toNat ≤ y.toNat →
        y.toNat < (m0.getMem (R0 .x11 + 16#64)).toNat + 192 → ¬ HeapW env live own XOut R0 m0 y := by
  obtain ⟨-, -, -, -, -, -, -, -, h8, hr, hk, -, hap, -⟩ := F.pre
  obtain ⟨hw, -⟩ := readOk_al hr h8 (by decide) (by decide)
  refine ⟨h8, hw, fun y h1 h2 hw' => hk y h1 h2 ?_⟩
  simp only [GenF.Layouts.Layout.byteSize, GenF.Layouts.Vec.byteSize] at hap h2
  rcases hw' with h | h | h
  · exact .inl h
  · change (R0 .x10).toNat ≤ y.toNat ∧ y.toNat < (R0 .x10).toNat + 24 at h; omega
  · exact .inr (.inr h)

/-- **The claims' array in a framed memory.** -/
theorem Fx.arr_at (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {M : MachineState}
    (hF : FrameW (HeapW env live own XOut R0 m0) m0 M) : ClaimArrH M (m0.getMem (R0 .x11)) claims cbs := by
  obtain ⟨-, -, -, -, -, -, ha, -⟩ := F.pre
  exact ClaimArrH.keep ha (fun y h1 h2 => hF y (F.notW_arr h1 h2)) fun y ⟨b, hb, hm⟩ =>
    hF y (F.notW_blk (List.mem_append_left _ hb) hm.1 hm.2)

/-- **The layout in a framed memory.** -/
theorem Fx.lay_at (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {M : MachineState}
    (hF : FrameW (HeapW env live own XOut R0 m0) m0 M) : LayoutAtH M (m0.getMem (R0 .x11 + 16#64)) l bc lbs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hl, -⟩ := F.pre
  obtain ⟨-, hw, hn⟩ := F.lay
  have := win_end hw
  exact layout_move hl (WK.of_rk (fun y h1 h2 => hF y (hn y h1 h2)) (by omega)) fun y ⟨b, hb, hm⟩ =>
    hF y (F.notW_blk (List.mem_append_right _ hb) hm.1 hm.2)

/-- **`self`'s header**: aligned, at or above the frame's top or inside a block in use not owned. -/
theorem Fx.self (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) :
    (R0 .x10).toNat % 8 = 0 ∧ ((top.toNat ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ 0xc0000000) ∨
      ∃ b ∈ live, b ∉ own ∧ b.addr ≤ (R0 .x10).toNat ∧ (R0 .x10).toNat + 24 ≤ b.stop) := by
  obtain ⟨⟨h8, h⟩, -⟩ := F.pre
  rw [F.h2] at h
  exact ⟨h8, h⟩

/-- **`self`'s three words are in a window.** -/
theorem Fx.selfWin (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) :
    inWindow (R0 .x10) 8 = true ∧ inWindow (R0 .x10 + 8#64) 8 = true ∧ inWindow (R0 .x10 + 16#64) 8 = true ∧
      (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 ∧ (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := by
  obtain ⟨-, h⟩ := F.self
  have hW := F.win
  have hsl := hW.stackLimit_ge
  have ht := F.room
  have hb : (R0 .x10).toNat + 24 ≤ 0xc0000000 := by
    rcases h with ⟨-, h⟩ | ⟨b, hb, -, -, h2⟩
    · exact h
    · have := (F.blk hb).2.1; have := hW.heapEnd_le; simp only [Hole.stop] at h2; omega
  have e8 : (R0 .x10 + 8#64).toNat = (R0 .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have e16 : (R0 .x10 + 16#64).toNat = (R0 .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  have hw : ∀ o, o + 8 ≤ 24 → inWindow (R0 .x10 + BitVec.ofNat 64 o) 8 = true := fun o ho => by
    have eo : (R0 .x10 + BitVec.ofNat 64 o).toNat = (R0 .x10).toNat + o := toNat_add_ofNat (by omega)
    rcases h with ⟨h1, -⟩ | ⟨b, hb, -, h1, h2⟩
    · exact hW.stackObj (by rw [eo]; omega) (by rw [eo]; omega)
    · obtain ⟨b1, b2, -⟩ := F.blk hb
      simp only [Hole.stop] at h2
      exact hW.heap (by rw [eo]; omega) (by rw [eo]; omega)
  exact ⟨by simpa using hw 0 (by omega), hw 8 (by omega), hw 16 (by omega), e8, e16⟩

end Fx

end Rv64mc.ProofF.Multilinear.ExtendClaims

/-
  Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Head

  **A claim's placement looked up** (labels 17 to 46): the column's bounds check (`panic_bounds_check` past the
  placements), the `Option<Placement>`'s tag; a `None` skips to the next claim (label 33) or the exit, a `Some` goes
  to label 47.
-/

import Rv64mcFaithful.ProofF.Multilinear.ExtendClaims.Entry

namespace Rv64mc.ProofF.Multilinear.ExtendClaims

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Shared.Contracts (ClaimArrH capTo growsP claimCost extendP ExtendClaimsPre ExtendClaimsFail)
open Rv64mc.GenF.Alloc.Vec.VecTStackWeightEE.ExtendDesugaredFilterMapH564fde45 (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needE : Nat} {top : Word}
  {R0 : Reg → Word} {m0 : MachineState} {cs : List (Model.StackWeightRust × E)} {claims : List ColumnClaim}
  {l : Model.LayoutRust} {cbs : List (List Hole)} {bc : Word} {lbs live own : List Hole} {τ : Nat}
  {Q : State rvIsa → Prop} {ret : Word} {rest : List Frame}


theorem shl24 (c : Nat) : BitVec.ofNat 64 c <<< 4 + BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (24 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **The words a claim's lookup reads**, in any memory framed since the entry: the placements' length and pointer,
the claim's column, each placement's tag (`None`'s `0`, `Some`'s `1`) and the words `stack_point` reads. -/
theorem Fx.look (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {M : MachineState}
    (hF : FrameW (HeapW env live own XOut R0 m0) m0 M) {j : Nat} (hj : j < claims.length) :
    inWindow ((m0.getMem (R0 .x11 + 16#64)) + 112#64) 8 = true ∧
      ((m0.getMem (R0 .x11 + 16#64)) + 112#64).toNat % 8 = 0 ∧
      inWindow ((m0.getMem (R0 .x11 + 16#64)) + 104#64) 8 = true ∧
      ((m0.getMem (R0 .x11 + 16#64)) + 104#64).toNat % 8 = 0 ∧
      M.getMem ((m0.getMem (R0 .x11 + 16#64)) + 112#64) = BitVec.ofNat 64 l.placements.length ∧
      l.placements.length < 2 ^ 64 ∧
      M.getMem ((m0.getMem (R0 .x11 + 16#64)) + 104#64) = m0.getMem ((m0.getMem (R0 .x11 + 16#64)) + 104#64) ∧
      inWindow ((m0.getMem (R0 .x11)) + BitVec.ofNat 64 (48 * j) + 24#64) 8 = true ∧
      ((m0.getMem (R0 .x11)) + BitVec.ofNat 64 (48 * j) + 24#64).toNat % 8 = 0 ∧
      M.getMem ((m0.getMem (R0 .x11)) + BitVec.ofNat 64 (48 * j) + 24#64) = BitVec.ofNat 64 claims[j].column ∧
      claims[j].column < 2 ^ 64 := by
  obtain ⟨l8, lw, ln⟩ := F.lay
  have le := win_end lw
  have hA := F.lay_at hF
  obtain ⟨b, hv, -⟩ := Shared.LayoutAtH.placements hA
  obtain ⟨cap, -, -, hle, hlt, -⟩ := hv.header
  have hl : M.getMem ((m0.getMem (R0 .x11 + 16#64)) + 112#64) = BitVec.ofNat 64 l.placements.length := by
    have := hv.len_eq; rw [Layout.addN] at this; exact this
  have e104 : ((m0.getMem (R0 .x11 + 16#64)) + 104#64).toNat = (m0.getMem (R0 .x11 + 16#64)).toNat + 104 :=
    toNat_add_ofNat (k := 104) (by omega)
  have e112 : ((m0.getMem (R0 .x11 + 16#64)) + 112#64).toNat = (m0.getMem (R0 .x11 + 16#64)).toNat + 112 :=
    toNat_add_ofNat (k := 112) (by omega)
  obtain ⟨-, hb, hne⟩ := F.arr
  rcases hne with h0 | ⟨p8, pw, -, -⟩
  · subst h0; simp at hj
  have pe := win_end pw
  have ec : ((m0.getMem (R0 .x11)) + BitVec.ofNat 64 (48 * j) + 24#64).toNat =
      (m0.getMem (R0 .x11)).toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (k := 24) (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  obtain ⟨-, hcl, hcs⟩ := F.arr_at hF
  obtain ⟨-, hcol, hcw, -⟩ := hcs j hj (hcl ▸ hj)
  rw [Layout.addN] at hcw
  refine ⟨win_sub lw (by omega) (by omega), by omega, win_sub lw (by omega) (by omega), by omega, hl,
    by omega, hF _ (ln _ (by omega) (by omega)), ?_, by omega, ?_, hcol⟩
  · exact F.claimWin hj (by omega)
  · rw [← Layout.addN] at hcw; exact hcw

/-- **Placement `k`'s element**, in any memory framed since the entry: in a window, aligned, its tag's low bit `0`
exactly for `None`, and the `Option<Placement>` there. -/
theorem Fx.plc (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {M : MachineState}
    (hF : FrameW (HeapW env live own XOut R0 m0) m0 M) {k : Nat} (hk : k < l.placements.length) :
    inWindow (m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64) + BitVec.ofNat 64 (24 * k)) 24 = true ∧
      (m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64) + BitVec.ofNat 64 (24 * k)).toNat % 8 = 0 ∧
      (m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64) + BitVec.ofNat 64 (24 * k)).toNat =
        (m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64)).toNat + 24 * k ∧
      (M.getMem (m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64) + BitVec.ofNat 64 (24 * k)) &&& 1#64 = 0#64 ↔
        l.placements[k] = none) ∧
      OptPlacementAtH M (m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64) + BitVec.ofNat 64 (24 * k))
        l.placements[k] := by
  obtain ⟨l8, lw, ln⟩ := F.lay
  have le := win_end lw
  have h104 : M.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64) = m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64) :=
    hF _ (ln _ (by rw [toNat_add_ofNat (k := 104) (by omega)]; omega)
      (by rw [toNat_add_ofNat (k := 104) (by omega)]; omega))
  obtain ⟨b, hv, hsub⟩ := Shared.LayoutAtH.placements (F.lay_at hF)
  have he := hv.elem hk
  obtain ⟨cap, -, hc, hle, hlt, hpb, -⟩ := hv.header
  obtain ⟨buf, hbuf, rfl⟩ := hv.blocks
  rw [hc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at hbuf
  have e : m0.getMem (R0 .x11 + 16#64) + BitVec.ofNat 64 GenF.Layouts.Layout.placements +
      BitVec.ofNat 64 GenF.Layouts.Vec.ptr = m0.getMem (R0 .x11 + 16#64) + 104#64 := Layout.addN _ _ _
  rw [e, h104] at he hpb hbuf
  obtain ⟨-, blk, rfl, hba, hbs⟩ := hbuf.resolve_left (by simp only [GenF.Layouts.OptionPlacement.byteSize]; omega)
  have hbl : blk ∈ live := ((F.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1) blk
    (List.mem_append_right _ (hsub.subset (List.mem_singleton_self _)))).1
  obtain ⟨b1, b2, b3⟩ := F.blk hbl
  have hal := le_alignSize (GenF.Layouts.OptionPlacement.byteSize * cap)
  simp only [GenF.Layouts.OptionPlacement.byteSize] at hal hbs hpb he
  have hW := F.win
  have ek : (m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64) + BitVec.ofNat 64 (24 * k)).toNat =
      (m0.getMem (m0.getMem (R0 .x11 + 16#64) + 104#64)).toNat + 24 * k := toNat_add_ofNat (by omega)
  refine ⟨hW.heap (by omega) (by omega), by omega, ek, ?_, he⟩
  rcases hpk : l.placements[k] with _ | pl <;> rw [hpk] at he
  · simp only [OptPlacementAtH, GenF.Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at he
    simp [he]
  · obtain ⟨ht, -⟩ := he
    simp only [GenF.Layouts.OptionPlacement.tagOffset, BitVec.add_zero] at ht
    simp [ht]

theorem add48 (p : Word) (j : Nat) : p + BitVec.ofNat 64 (48 * j) + 48#64 = p + BitVec.ofNat 64 (48 * (j + 1)) := by
  rw [show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, Layout.addN]; congr 2

/-- **A claim without a placement** leaves the vector's state as it was, at the next claim. -/
theorem Hs.skip {env : EnvH} {R0 : Reg → Word} {m0 M : MachineState} {cs : List (Model.StackWeightRust × E)}
    {claims : List ColumnClaim} {l : Model.LayoutRust} {live own : List Hole} {τ j : Nat} {c : ColumnClaim}
    (hc : claims[j]? = some c) (hn : l.placements.getD c.column none = none)
    (h : Hs env R0 m0 cs claims l live own τ (spent l claims (memNat m0 (R0 .x10).toNat) cs.length j) j M) :
    Hs env R0 m0 cs claims l live own τ (spent l claims (memNat m0 (R0 .x10).toNat) cs.length (j + 1)) (j + 1) M := by
  obtain ⟨e1, e2, e3⟩ := spent_succ_none (cap := memNat m0 (R0 .x10).toNat) (len := cs.length) hc hn
  unfold Hs; rw [e1, e2, e3]; exact h

set_option rv_sym.heap true in
theorem head17 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat} {R : Reg → Word}
    {M : MachineState} (hI : I17 env top R0 m0 cs claims l live own τ j R M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc τ (extendP l claims (memNat m0 (R0 .x10).toNat) cs.length) ∨ ExtendClaimsFail claims l) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h47 : ∀ c pl R M, I47 env top R0 m0 cs claims l live own τ j c pl R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩)
    (h33 : ∀ R M, I33 env top R0 m0 cs claims l live own τ (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩)
    (hx : ∀ R M, Iexit env top R0 m0 cs claims l live own τ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 34, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hO := F.hO
  obtain ⟨hj, hnf, hst, hs, h22⟩ := hI
  have h20 := hst.2.2.2.2.1
  have h2 := hst.1
  have hF := hst.2.2.2.2.2.2.2.2.1
  have hS := hst.2.2.2.2.2.2.2.2.2.1
  have hcd := hst.2.2.2.2.2.2.2.2.2.2
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  have hc0 : claims[j]? = some claims[j] := List.getElem?_eq_getElem hj
  obtain ⟨w112, a112, w104, a104, hlen, hlt, h104, wcol, acol, hcol, hclt⟩ := F.look hF hj
  obtain ⟨-, hb, -⟩ := F.arr
  have hend := F.pre.2.2.2.2.2.1
  rw [← h20] at w112 a112 w104 a104 hlen h104
  rw [← h22] at wcol acol hcol
  have hplc := fun k (hk : k < l.placements.length) => F.plc hF hk
  rw [← h20] at hplc
  have h19 := hst.2.2.2.1
  have hlast : R .x22 + 48#64 = R .x19 ↔ j + 1 = claims.length := by
    rw [h22, add48, h19, hend]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by simp only [GenF.Layouts.ColumnClaim.byteSize]; omega)] at this
      simp only [GenF.Layouts.ColumnClaim.byteSize] at this
      omega
    · intro h; rw [h]
  rv_introT h2
  rv_symTH hp stop [66, 94, 172] with [hL] using [hO]
  · exact w112
  · exact wcol
  -- the column past the placements
  · intro fr st r' m' h0 hacc
    rw [hcol, hlen, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hclt] at hc
    exact hstop fr st r' m' h0 (.inr ⟨claims[j], List.getElem_mem hj, hc⟩) hacc
  · exact w104
  all_goals
    have hcl : claims[j].column < l.placements.length := by
      first
      | (rw [hcol, hlen, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt hclt] at hc; exact hc)
      | (rw [hcol, hlen, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt hclt] at hc_1; exact hc_1)
  all_goals obtain ⟨pw, pa, -, ptag, popt⟩ := hplc _ hcl
  all_goals rw [hcol, h104, shl24]
  · exact win_sub pw le_rfl (by omega)
  · exact pa
  all_goals have hnf' := NF_succ hc0 hnf hcl
  -- no placement, the last claim
  · rw [hcol, h104, shl24] at hc_2
    have hgd : l.placements.getD claims[j].column none = none := by
      rw [List.getD_eq_getElem _ _ hcl]; exact ptag.1 hc_2
    have hn := hlast.1 hc
    refine hx _ M ⟨?_, ⟨rfl, hst.2.2.2.2.2.2⟩, ?_⟩
    · rw [← hn]; exact hnf'
    · rw [← hn]; exact Hs.skip hc0 hgd hs
  -- no placement, a next claim
  · rw [hcol, h104, shl24] at hc_2
    have hgd : l.placements.getD claims[j].column none = none := by
      rw [List.getD_eq_getElem _ _ hcl]; exact ptag.1 hc_2
    refine h33 _ M ⟨by have := mt hlast.2 hc; omega, hnf', ?_, Hs.skip hc0 hgd hs, ?_, ?_, ?_⟩
    · exact ⟨rfl, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2⟩
    · show R .x22 + 48#64 = _; rw [h22, add48]
    · exact hlen
    · show m0.getMem (R .x20 + 104#64) = _; rw [h20]
  -- a placement
  · rw [hcol, h104, shl24] at hc
    obtain ⟨pl, hpl⟩ : ∃ pl, l.placements[claims[j].column] = some pl := by
      rcases h : l.placements[claims[j].column] with _ | pl
      · exact absurd (ptag.2 h) hc
      · exact ⟨pl, rfl⟩
    refine h47 claims[j] pl _ M ⟨hc0, by rw [List.getElem?_eq_getElem hcl, hpl], hnf', ?_, hs, h22, ?_, ?_⟩
    · exact ⟨rfl, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2⟩
    · show R .x22 + 48#64 = _; rw [h22, add48]
    · show m0.getMem (R .x20 + 104#64) + _ = _; rw [h20]

set_option rv_sym.heap true in
/-- **Labels 33 to 46**: the next claim's lookup, past a claim without a placement. -/
theorem skip33 (F : Fx env p i L needE top R0 m0 cs claims l cbs bc lbs live own τ) {j : Nat} {R : Reg → Word}
    {M : MachineState} (hI : I33 env top R0 m0 cs claims l live own τ j R M)
    (hstop : ∀ fr st r' m', r' .x10 = 2 →
      (¬ Room env.alloc τ (extendP l claims (memNat m0 (R0 .x10).toNat) cs.length) ∨ ExtendClaimsFail claims l) →
      rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (h47 : ∀ c pl R M, I47 env top R0 m0 cs claims l live own τ j c pl R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 94, ret, top⟩ :: rest, R, M⟩)
    (h33 : ∀ R M, I33 env top R0 m0 cs claims l live own τ (j + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩)
    (hx : ∀ R M, Iexit env top R0 m0 cs claims l live own τ R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 172, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 66, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hO := F.hO
  obtain ⟨hj, hnf, hst, hs, h13, h11, h12⟩ := hI
  have h2 := hst.1
  have hF := hst.2.2.2.2.2.2.2.2.1
  have hS := hst.2.2.2.2.2.2.2.2.2.1
  have hcd := hst.2.2.2.2.2.2.2.2.2.2
  have hW := F.win
  have hwf := hW.winFacts
  unfold WinFacts at hwf
  have ht := F.room
  have hc0 : claims[j]? = some claims[j] := List.getElem?_eq_getElem hj
  obtain ⟨-, -, -, -, -, hlt, -, wcol, acol, hcol, hclt⟩ := F.look hF hj
  obtain ⟨-, hb, -⟩ := F.arr
  have hend := F.pre.2.2.2.2.2.1
  rw [← h13] at wcol acol hcol
  have hplc := fun k (hk : k < l.placements.length) => F.plc hF hk
  rw [← h12] at hplc
  have h19 := hst.2.2.2.1
  have hlast : R .x13 + 48#64 = R .x19 ↔ j + 1 = claims.length := by
    rw [h13, add48, h19, hend]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by simp only [GenF.Layouts.ColumnClaim.byteSize]; omega)] at this
      simp only [GenF.Layouts.ColumnClaim.byteSize] at this
      omega
    · intro h; rw [h]
  rv_introT h2
  rv_symTH hp stop [66, 94, 172] with [hL] using [hO]
  · exact wcol
  -- the column past the placements
  · intro fr st r' m' h0 hacc
    rw [hcol, h11, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hclt] at hc
    exact hstop fr st r' m' h0 (.inr ⟨claims[j], List.getElem_mem hj, hc⟩) hacc
  all_goals
    have hcl : claims[j].column < l.placements.length := by
      first
      | (rw [hcol, h11, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt hclt] at hc; exact hc)
      | (rw [hcol, h11, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt hclt] at hc_1; exact hc_1)
  all_goals obtain ⟨pw, pa, -, ptag, popt⟩ := hplc _ hcl
  all_goals rw [hcol, shl24]
  · exact win_sub pw le_rfl (by omega)
  · exact pa
  all_goals have hnf' := NF_succ hc0 hnf hcl
  -- a placement
  · rw [hcol, shl24] at hc
    obtain ⟨pl, hpl⟩ : ∃ pl, l.placements[claims[j].column] = some pl := by
      rcases h : l.placements[claims[j].column] with _ | pl
      · exact absurd (ptag.2 h) hc
      · exact ⟨pl, rfl⟩
    refine h47 claims[j] pl _ M ⟨hc0, by rw [List.getElem?_eq_getElem hcl, hpl], hnf', ?_, hs, h13, ?_, ?_⟩
    · exact ⟨rfl, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2⟩
    · show R .x13 + 48#64 = _; rw [h13, add48]
    · show R .x12 + _ = _; rw [h12]
  -- no placement, a next claim
  · rw [hcol, shl24] at hc_2
    have hgd : l.placements.getD claims[j].column none = none := by
      rw [List.getD_eq_getElem _ _ hcl]; exact ptag.1 hc_2
    refine h33 _ M ⟨by have := mt hlast.2 hc; omega, hnf', ?_, Hs.skip hc0 hgd hs, ?_, h11, h12⟩
    · exact ⟨rfl, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2⟩
    · show R .x13 + 48#64 = _; rw [h13, add48]
  -- no placement, the last claim
  · rw [hcol, shl24] at hc_2
    have hgd : l.placements.getD claims[j].column none = none := by
      rw [List.getD_eq_getElem _ _ hcl]; exact ptag.1 hc_2
    have hn := hlast.1 hc
    refine hx _ M ⟨?_, ⟨rfl, hst.2.2.2.2.2.2⟩, ?_⟩
    · rw [← hn]; exact hnf'
    · rw [← hn]; exact Hs.skip hc0 hgd hs

end Rv64mc.ProofF.Multilinear.ExtendClaims

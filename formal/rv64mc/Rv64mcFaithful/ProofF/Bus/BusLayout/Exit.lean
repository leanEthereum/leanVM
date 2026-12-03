/-
  Rv64mcFaithful.ProofF.Bus.BusLayout.Exit

  **`bus_layout`'s result** (wave B2), labels 136 to 161: the tables' placements copied into `T` (`memcpy`), the
  result's seven words stored, the sizes' buffer freed (`deallocate`, none without a size). From the first store on,
  the memory's frame is the contract's (`MmO`: `Mm` whose write set has `BusLayoutOut`).

  ## Main definitions

  * `MmO`, `TAt`, `Res`, `CX`, `C149`, `C161`

  ## Main results

  * `Mm.toO`, `MmO.store`, `MmO.call`, `MmO.free`, `stepW_above`, `TAt_keep`, `Res_keep`, `exit1`, `exit2`
-/

import Rv64mcFaithful.ProofF.Bus.BusLayout.Tables

namespace Rv64mc.ProofF.Bus.BusLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Pending Rv64mc.ProofF.Shared.Contracts
open LeanVM.Protocol.Verifier
open Rv64mc.ProofF.Auto (AllocAtS allocFacts free_hi)
open Rv64mc.GenF.Verifier.Bus.BusLayout (Link tmpl)

/-- **The memory from the result's stores on**: `Mm` with the contract's write set. -/
def MmO (env : EnvH) (live lv : List Hole) (τ' : Nat) (top ret : Word) (regs : Reg → Word) (m M : MachineState) :
    Prop :=
  (∃ g, AllocAt env.alloc M g lv ∧ g.list.hi ≤ τ') ∧
  (∀ y, ¬ HeapW env live [] BusLayoutOut regs m y → M.getMem y = m.getMem y) ∧
  (∀ y : Word, top.toNat - 96 ≤ y.toNat → y.toNat < top.toNat →
    M.getMem y = (Framework.mem0 m top ret regs).getMem y) ∧
  env.Static M ∧ WindowsH env top M ∧ M.code = m.code

theorem Mm.toO {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : Mm env live lv τ' top ret regs m M) : MmO env live lv τ' top ret regs m M := by
  obtain ⟨hA, hFr, hr⟩ := h
  refine ⟨hA, fun y hy => hFr y fun h => hy ?_, hr⟩
  rcases h with h | h | h | h
  · exact .inl h
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **`MmO` survives a store into the result.** -/
theorem MmO.store {env : EnvH} {live lv : List Hole} {τ' : Nat} {top ret : Word} {regs : Reg → Word}
    {m M : MachineState} (h : MmO env live lv τ' top ret regs m M)
    (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hlo : top.toNat ≤ (regs .x10).toNat) {a v : Word}
    (ha : BusLayoutOut regs m a) :
    MmO env live lv τ' top ret regs m (M.setMem a v) := by
  obtain ⟨⟨g, hA, hg⟩, hFr, hSv, hs, hW, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hW
  have hlay := env.layout
  have ha' := ha
  simp only [BusLayoutOut, GenF.Layouts.BusLayout.byteSize] at ha'
  refine ⟨⟨g, allocAt_keep (W := (· = a)) hA (fun y hy => MachineState.getMem_setMem_ne hy) fun b hb => ?_, hg⟩,
    fun y hy => ?_, fun y h1 h2 => ?_, EnvH.static_setMem hs ?_, hW.after MachineState.code_setMem,
    MachineState.code_setMem.trans hcd⟩
  · subst hb; constructor <;> omega
  · rw [MachineState.getMem_setMem_ne fun e => hy (HeapW.out (by subst e; exact ha))]
    exact hFr y hy
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    exact hSv y h1 h2
  · omega

/-- **`MmO` survives a call** entered below the saves, writing its stack, `Out` below the saves, the static data and
the heap outside the blocks in use, and returning an allocator with `lv'` in use. -/
theorem MmO.call {env : EnvH} {live lv0 lv lv' : List Hole} {τ' τ'' : Nat} {top ret sp : Word}
    {regs : Reg → Word} {m M M' : MachineState} {Out : Word → Prop} {g' : LHeap}
    (h : MmO env live lv0 τ' top ret regs m M)
    (hx2 : regs .x2 = top) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ lv)
    (hsp : sp.toNat ≤ top.toNat - 96)
    (hO : ∀ a, Out a → env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat - 96)
    (hf : FrameW (MayWriteH env.stackLimit env.alloc lv [] sp Out) M M') (hA : AllocAt env.alloc M' g' lv')
    (hhi : g'.list.hi ≤ τ'') (hs : env.Static M') (hc : M'.code = M.code) : MmO env live lv' τ'' top ret regs m M' := by
  obtain ⟨-, hFr, hSv, -, hWn, hcd⟩ := h
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hlay := env.layout
  refine ⟨⟨g', hA, hhi⟩, fun y hy => ?_, fun y h1 h2 => ?_, hs, hWn.after (by rw [hc]), hc.trans hcd⟩
  · rw [hf y fun hw => ?_]
    · exact hFr y hy
    rcases hw with h | h | h | ⟨h1, h2, hp⟩
    · exact hy (.inl ⟨h.1, by rw [hx2]; omega⟩)
    · have := hO y h; exact hy (.inl ⟨this.1, by rw [hx2]; omega⟩)
    · exact hy (.inr (.inr (.inl h)))
    · exact hy (.inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hl b hb, by simp, hm⟩⟩)))
  · rw [hf y fun hw => ?_]
    · exact hSv y h1 h2
    rcases hw with h | h | h | ⟨h1, h2, hp⟩
    · omega
    · have := hO y h; omega
    · omega
    · omega

/-- **`MmO` survives a free** at the slot `top - 128`: `deallocate`'s frame over the blocks still in use, then the
`used` store into the allocator's static. -/
theorem MmO.free {env : EnvH} {live lv rest : List Hole} {τ' τ'' : Nat} {top ret A v : Word} {regs : Reg → Word}
    {m M m' : MachineState} {g' : LHeap} (h : MmO env live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat) (hl : ∀ b ∈ live, b ∈ rest)
    (hf : FrameW (StepW env rest (top + 18446744073709551488#64)) M m') (hAh : A.toNat = env.alloc.heap)
    (hA : AllocAt env.alloc (m'.setMem A v) g' rest) (hhi : g'.list.hi ≤ τ'') (hs : env.Static m')
    (hc : m'.code = M.code) : MmO env live rest τ'' top ret regs m (m'.setMem A v) := by
  have hsl := env.alloc_ok.2.2.2.2
  have hst := env.alloc_fields
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -, -, -, -, -, -, -, -, -, w18⟩ := h.2.2.2.2.1.winFacts
  have hlay := env.layout
  refine h.call (Out := fun _ => False) hx2 (by omega) hl (by rw [e128]; omega) (fun _ h => h.elim)
    (hf.setMem (StepW.static (by omega) (by omega))) hA hhi (EnvH.static_setMem hs ?_)
    (MachineState.code_setMem.trans hc)
  rw [hAh]; rcases hsl with h | h
  · left; omega
  · right; omega

/-- **The tables' placements at `T`**, the placements after the framework's. -/
def TAt (M : MachineState) (T : Word) (fl : List Nat) (bl : List BusBlock) : Prop :=
  ∀ u (h : u < bl.length) (h' : fl.length + u < (pls fl bl).length),
    PlacementAtH M (T + BitVec.ofNat 64 (16 * u)) (pls fl bl)[fl.length + u]

/-- **The result's seven words at `a`**: the framework's `Vec` (capacity `n`, `P`, length `k`), the tables' (`nb`,
`T`, `nb`), the depth. -/
def Res (M : MachineState) (a : Word) (fl : List Nat) (bl : List BusBlock) (P T : Word) : Prop :=
  M.getMem a = BitVec.ofNat 64 (fl.length + bl.length) ∧ M.getMem (a + 8#64) = P ∧
  M.getMem (a + 16#64) = BitVec.ofNat 64 fl.length ∧ M.getMem (a + 24#64) = BitVec.ofNat 64 bl.length ∧
  M.getMem (a + 32#64) = T ∧ M.getMem (a + 40#64) = BitVec.ofNat 64 bl.length ∧
  M.getMem (a + 48#64) = BitVec.ofNat 64 (Model.stackOffsetsRust (sizes fl bl)).2

/-- **After the result's stores**, `lv` in use: `P` and `T` with their placements, the result. -/
def CX (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (lv : List Hole) (P : Word) (bP : List Hole) (T : Word) (bT : List Hole)
    (M : MachineState) : Prop :=
  MmO env live lv (τ + busLayoutP (fl.length + bl.length) fl.length) top ret regs m M ∧
  BlkOk env live P (16 * (fl.length + bl.length)) bP ∧ BlkOk env (bP ++ live) T (16 * bl.length) bT ∧
  PlAt M P fl bl (fl.length + bl.length) ∧ TAt M T fl bl ∧ Res M (regs .x10) fl bl P T

/-- **Before freeing the sizes** (label 149). -/
def C149 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (S : Word) (bS : List Hole) (P : Word) (bP : List Hole) (T : Word)
    (bT : List Hole) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x18 = S ∧ R .x23 = BitVec.ofNat 64 (fl.length + bl.length) ∧
    R .x27 = regs .x27) ∧
  BlkOk env live S (8 * (fl.length + bl.length)) bS ∧
  CX env live τ top ret regs m fl bl (bT ++ bP ++ bS ++ live) P bP T bT M

/-- **Before the epilogue** (label 161). -/
def C161 (env : EnvH) (live : List Hole) (τ : Nat) (top ret : Word) (regs : Reg → Word) (m : MachineState)
    (fl : List Nat) (bl : List BusBlock) (P : Word) (bP : List Hole) (T : Word) (bT : List Hole) (R : Reg → Word)
    (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551488#64 ∧ R .x27 = regs .x27) ∧
  CX env live τ top ret regs m fl bl (bT ++ bP ++ live) P bP T bT M

set_option maxHeartbeats 152000 in -- one executor run over the copy and the stores, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 136 to 149**: the tables' placements copied into `T`, the result stored. -/
theorem exit1 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {P : Word}
    {bP : List Hole} {T : Word} {bT : List Hole} {R : Reg → Word} {M : MachineState}
    (hC : C136 env live τ top ret regs m fl bl S bS P bP T bT R M)
    (h149 : ∀ R M, C149 env live τ top ret regs m fl bl S bS P bP T bT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 298, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 272, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hstk := F.stk
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, hx10, hx10b, hx10a, -, -, -, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize, GenF.Layouts.BusLayout.byteSize] at hb hx10b
  obtain ⟨nM, hM, hnM⟩ := F.hM
  obtain ⟨hR, hMm, hBS, hBP, hBT, hT8, hPl⟩ := hC
  have hSt := hMm.2.2.2.1
  have hWn := hMm.2.2.2.2.1
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have hW' := hWn.callee (top' := top + 18446744073709551488#64) (by rw [e128]; omega)
  have hk16 : BitVec.ofNat 64 fl.length <<< 4 = BitVec.ofNat 64 (16 * fl.length) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; simp; omega
  have hnbT : (BitVec.ofNat 64 (16 * bl.length)).toNat = 16 * bl.length := by
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨⟨g, hA, -⟩, -⟩ := id hMm
  have hPr : 0 < fl.length + bl.length → P.toNat % 8 = 0 ∧ env.alloc.bottom ≤ P.toNat ∧
      P.toNat + 16 * (fl.length + bl.length) ≤ env.alloc.top := fun h => by
    obtain ⟨bp, rfl, -, -, h3, -, h4, h5, h6⟩ := hBP.one (by omega); exact ⟨h6, h4, by omega⟩
  have hTr : 0 < bl.length → T.toNat % 8 = 0 ∧ env.alloc.bottom ≤ T.toNat ∧
      T.toNat + 16 * bl.length ≤ env.alloc.top ∧
      (T.toNat + 16 * bl.length ≤ P.toNat ∨ P.toNat + 16 * (fl.length + bl.length) ≤ T.toNat) := fun h => by
    obtain ⟨bp, rfl, hp1, -, hp3, -, -, -, -⟩ := hBP.one (by omega)
    obtain ⟨bt, rfl, ht1, -, ht3, -, ht4, ht5, ht6⟩ := hBT.one (by omega)
    have hd := disj_head hA.1.2.2.1 (b := bp) (by simp)
    simp only [Disj, Hole.stop] at hd
    exact ⟨ht6, ht4, by omega, by omega⟩
  have hPend : P.toNat + 16 * (fl.length + bl.length) < 2 ^ 64 := by
    by_cases h0 : fl.length + bl.length = 0
    · rw [h0]; have := P.isLt; omega
    · have := hPr (by omega); omega
  have eP : (P + BitVec.ofNat 64 (16 * fl.length)).toNat = P.toNat + 16 * fl.length := toNat_add_lt (by omega)
  have hTb : T.toNat + 16 * bl.length < 2 ^ 64 := by
    by_cases h0 : bl.length = 0
    · rw [h0]; have := T.isLt; omega
    · have := hTr (by omega); omega
  have hlo : top.toNat ≤ (regs .x10).toNat := by rw [← hx2]; exact hx10
  rv_introT hR
  rv_symTH hp stop [298] with [hL, hnM, hstk] using [hM]
  all_goals (try simp only [hk16, eP, hnbT]); (try simp only [hk16, hnbT] at hret1_14 hret1_16 hret1_17)
  -- `memcpy`'s source
  · rcases Nat.eq_zero_or_pos bl.length with h0 | h0
    · left; omega
    obtain ⟨p1, p2, p3⟩ := hPr (by omega)
    right
    refine ⟨hWn.heap (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega), .inl (by omega)⟩
  · rcases Nat.eq_zero_or_pos bl.length with h0 | h0
    · left; omega
    obtain ⟨t1, t2, t3, -⟩ := hTr h0
    right; right; omega
  · rcases Nat.eq_zero_or_pos bl.length with h0 | h0
    · omega
    obtain ⟨t1, t2, t3, t4⟩ := hTr h0
    omega
  -- the copy and the stores
  · have hm1 : ∀ y : Word, ¬ (T.toNat ≤ y.toNat ∧ y.toNat < T.toNat + 16 * bl.length) →
        y.toNat < env.stackLimit.toNat → m1.getMem y = M.getMem y := fun y h1 h2 => hret1_14 y (by
      rintro (⟨h3, -⟩ | ⟨h3, h4⟩)
      · omega
      · exact h1 ⟨by omega, h4⟩)
    have hMm1 := Mm.write hMm hx2 (by omega) (fun c hc => by simp [hc]) (fun y hy => by
      rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [e128] at h2; exact .inl ⟨h1, by omega⟩
      · rcases Nat.eq_zero_or_pos bl.length with h0 | h0
        · exfalso; omega
        obtain ⟨bt, rfl, ht1, -, ht3, ht4, -, -, -⟩ := hBT.one (by omega)
        exact .inr ⟨bt, by simp, fun h => ht4 (by simp [h]), by simp only [Hole.Mem, Hole.stop]; omega⟩)
      hret1_14 hret1_15 hret1_18
    have hO : ∀ c : Word, c.toNat < 56 → BusLayoutOut regs m (regs .x10 + c) := fun c hc => by
      simp only [BusLayoutOut, GenF.Layouts.BusLayout.byteSize]; rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      omega
    have hO0 : BusLayoutOut regs m (regs .x10) := by
      simp only [BusLayoutOut, GenF.Layouts.BusLayout.byteSize]; omega
    have hl96 : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_lt (by omega)
    have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_lt (by omega)
    have e24 : (regs .x10 + 24#64).toNat = (regs .x10).toNat + 24 := toNat_add_lt (by omega)
    have e32 : (regs .x10 + 32#64).toNat = (regs .x10).toNat + 32 := toNat_add_lt (by omega)
    have e40 : (regs .x10 + 40#64).toNat = (regs .x10).toNat + 40 := toNat_add_lt (by omega)
    have e48 : (regs .x10 + 48#64).toNat = (regs .x10).toNat + 48 := toNat_add_lt (by omega)
    refine h149 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x18 .., Tactic.rf_get_x23 .., Tactic.rf_get_x27 ..⟩, hBS,
      ((((((hMm1.toO.store hl96 hlo (hO 32#64 (by decide))).store hl96 hlo (hO 40#64 (by decide))).store hl96 hlo
        (hO 48#64 (by decide))).store hl96 hlo hO0).store hl96 hlo (hO 8#64 (by decide))).store hl96 hlo
        (hO 16#64 (by decide))).store hl96 hlo (hO 24#64 (by decide)),
      hBP, ⟨hBT.1, fun b hb => ?_⟩, PlAt_keep hPl le_rfl hPend fun y h1 h2 => ?_, fun u hu hu' => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hBT.2 b hb
      exact ⟨fun h => h1 (by rcases List.mem_append.1 h with h | h <;> simp [h]), h2⟩
    · obtain ⟨p1, p2, p3⟩ := hPr (by omega)
      rd [e8, e16, e24, e32, e40, e48]
      refine hm1 y (fun h => ?_) (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := hTr (by omega)
      omega
    · obtain ⟨p1, p2, p3⟩ := hPr (by omega)
      obtain ⟨t1, t2, t3, t4⟩ := hTr (by omega)
      obtain ⟨h0, hv, hi⟩ := hPl (fl.length + u) (by omega) hu'
      have eT : (T + BitVec.ofNat 64 (8 * (2 * u))).toNat = T.toNat + 8 * (2 * u) := toNat_add_lt (by omega)
      have eT' : (T + BitVec.ofNat 64 (8 * (2 * u + 1))).toNat = T.toNat + 8 * (2 * u + 1) :=
        toNat_add_lt (by omega)
      have hcp := fun j (hj : 8 * j + 8 ≤ 16 * bl.length) => getMem_copy (k := j) t1 (by rw [eP]; omega) (by omega)
        (by rw [eP]; omega) hj hret1_16
      refine ⟨h0, ?_, ?_⟩
      · show MachineState.getMem _ (T + BitVec.ofNat 64 (16 * u) + BitVec.ofNat 64 0) = _
        rw [addC (by omega) (show 16 * u + 0 = 8 * (2 * u) by omega)]
        rd [e8, e16, e24, e32, e40, e48, eT]
        rw [hcp (2 * u) (by omega),
          addC (by omega) (show 16 * fl.length + 8 * (2 * u) = 16 * (fl.length + u) + 0 by omega)]
        rw [← addC (S := P) (a := 16 * (fl.length + u)) (c := 0) (by omega) rfl]
        exact hv
      · show MachineState.getMem _ (T + BitVec.ofNat 64 (16 * u) + BitVec.ofNat 64 8) = _
        rw [addC (by omega) (show 16 * u + 8 = 8 * (2 * u + 1) by omega)]
        rd [e8, e16, e24, e32, e40, e48, eT']
        rw [hcp (2 * u + 1) (by omega),
          addC (by omega) (show 16 * fl.length + 8 * (2 * u + 1) = 16 * (fl.length + u) + 8 by omega)]
        rw [← addC (S := P) (a := 16 * (fl.length + u)) (c := 8) (by omega) rfl]
        exact hi
    · unfold Res
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rd [e8, e16, e24, e32, e40, e48]

/-- **A write set of a callee entered below `a` keeps it**, `a` on the stack. -/
theorem stepW_above {env : EnvH} {rest : List Hole} {sp a top : Word} {M M' : MachineState}
    (hf : FrameW (StepW env rest sp) M M') (hw : WindowsH env top M) (hsp : sp.toNat ≤ a.toNat)
    (ha : env.stackLimit.toNat ≤ a.toNat) : M'.getMem a = M.getMem a := by
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hw
  refine hf a ?_
  rintro (⟨-, h⟩ | h | ⟨h1, h2⟩ | ⟨h1, h2, -⟩)
  · omega
  · exact h
  · omega
  · omega

/-- **A buffer kept word by word keeps the tables' placements.** -/
theorem TAt_keep {M M' : MachineState} {T : Word} {fl : List Nat} {bl : List BusBlock} (h : TAt M T fl bl)
    (hT : T.toNat + 16 * bl.length < 2 ^ 64)
    (hk : ∀ a : Word, T.toNat ≤ a.toNat → a.toNat < T.toNat + 16 * bl.length → M'.getMem a = M.getMem a) :
    TAt M' T fl bl := fun u hu hu' => by
  have := h u hu hu'
  simp only [PlacementAtH, GenF.Layouts.Placement.variables, GenF.Layouts.Placement.index] at this ⊢
  have e : (T + BitVec.ofNat 64 (16 * u)).toNat = T.toNat + 16 * u := toNat_add_lt (by omega)
  refine ⟨this.1, ?_, ?_⟩
  · rw [hk _ (by rw [toNat_add_lt (by omega), e]; omega) (by rw [toNat_add_lt (by omega), e]; omega)]
    exact this.2.1
  · rw [hk _ (by rw [toNat_add_lt (by omega), e]; omega) (by rw [toNat_add_lt (by omega), e]; omega)]
    exact this.2.2

/-- **The result's words kept word by word.** -/
theorem Res_keep {M M' : MachineState} {a P T : Word} {fl : List Nat} {bl : List BusBlock}
    (h : Res M a fl bl P T) (ha : a.toNat + 56 < 2 ^ 64)
    (hk : ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + 56 → M'.getMem y = M.getMem y) :
    Res M' a fl bl P T := by
  have e : ∀ c : Word, c.toNat < 56 → (a + c).toNat = a.toNat + c.toNat := fun c hc => by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have k : ∀ c : Word, c.toNat < 56 → M'.getMem (a + c) = M.getMem (a + c) := fun c hc =>
    hk _ (by rw [e c hc]; omega) (by rw [e c hc]; omega)
  obtain ⟨h0, h8, h16, h24, h32, h40, h48⟩ := h
  exact ⟨by rw [hk a le_rfl (by omega), h0], by rw [k _ (by decide), h8], by rw [k _ (by decide), h16],
    by rw [k _ (by decide), h24], by rw [k _ (by decide), h32], by rw [k _ (by decide), h40],
    by rw [k _ (by decide), h48]⟩

set_option maxHeartbeats 31000 in -- one executor run over the free, its branches and their closing
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 149 to 161**: the sizes' buffer freed (`deallocate`), none when there is no size. -/
theorem exit2 {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop}
    {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState} {live : List Hole} {τ : Nat}
    {fl : List Nat} {bl : List BusBlock}
    (F : Fx env p i L need Q ret top rest regs m live τ fl bl) {S : Word} {bS : List Hole} {P : Word}
    {bP : List Hole} {T : Word} {bT : List Hole} {R : Reg → Word} {M : MachineState}
    (hC : C149 env live τ top ret regs m fl bl S bS P bP T bT R M)
    (h161 : ∀ R M, C161 env live τ top ret regs m fl bl P bP T bT R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 322, ret, top⟩ :: rest, R, M⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 298, ret, top⟩ :: rest, R, M⟩ := by
  have hp := F.hp
  have hL := F.hL
  have hae := F.hae
  have hstk := F.stk
  have hx2 := F.x2
  have hlim := F.lim
  obtain ⟨-, hx10, hx10b, -, -, -, -, -, -, -, hb⟩ := F.pre
  simp only [GenF.Layouts.Placement.byteSize, GenF.Layouts.BusLayout.byteSize] at hb hx10b
  obtain ⟨nD, hDe, hnD⟩ := F.hDe
  obtain ⟨hR, hBS, hMO, hBP, hBT, hPl, hTA, hRes⟩ := hC
  obtain ⟨⟨g, hA, hτ⟩, -, -, hSt, hWn, -⟩ := id hMO
  obtain ⟨i1, i2, -⟩ := imgFacts hae
  have hA8 : L.d_ALLOCATOR_4.hi + L.d_ALLOCATOR_4.lo = 0xa0002008#64 := hL.d_ALLOCATOR_4.trans F.hD.2.2.2.2
  have eA : (L.d_ALLOCATOR_4.hi + L.d_ALLOCATOR_4.lo).toNat = env.alloc.heap := by rw [hA8, i1]; rfl
  obtain ⟨f1, f2, f3, f4⟩ := allocFacts env hWn
  have hsl := env.stackLimit.isLt
  have hlo : top.toNat ≤ (regs .x10).toNat := by rw [← hx2]; exact hx10
  rcases Nat.eq_zero_or_pos (fl.length + bl.length) with h0 | h0
  · obtain ⟨⟨-, rfl⟩ | ⟨h, -⟩, -⟩ := hBS
    · have hn0 : BitVec.ofNat 64 (fl.length + bl.length) = 0#64 := by rw [h0]
      rw [hn0] at hR
      rv_introT hR
      rv_symTH hp stop [322] with [hL, hnD, hstk]
      rw [List.append_nil] at hMO
      exact h161 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x27 ..⟩, hMO, hBP, hBT, hPl, hTA, hRes⟩
    · omega
  obtain ⟨bs, rfl, hbs1, hbs2, hbs3, hbsl, hbs4, hbs5, hbs6⟩ := hBS.one (by omega)
  have hnd := canon_nodup hA.1.2.2.1
  have hbn : bs ∉ bT ++ bP := fun h =>
    (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 _ h _ (List.mem_singleton_self _) rfl
  have hbm : bs ∈ bT ++ bP ++ [bs] ++ live := by simp
  have hr : (bT ++ bP ++ [bs] ++ live).erase bs = bT ++ bP ++ live := by
    rw [List.erase_append_left _ (by simp), List.erase_append_right _ hbn]; simp
  obtain ⟨l', hd, -⟩ := deallocate_canon _ _ bs hA.1.2.2.1 hbm
  have ha := hDe.site hae hbm hr hd eA
  have hA' := AllocAtS.intro hA
  have hO8 : (BitVec.ofNat 64 (fl.length + bl.length) <<< 3).toNat = 8 * (fl.length + bl.length) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; simp; omega
  have hal8 : alignSize (BitVec.ofNat 64 (fl.length + bl.length) <<< 3).toNat = bs.size := by rw [hO8, hbs2]
  have hn0 : BitVec.ofNat 64 (fl.length + bl.length) ≠ 0#64 := fun h => by
    have := congrArg BitVec.toNat h; simp at this; omega
  have e128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  obtain ⟨bp, rfl, hbp1, -, hbp3, -, hbp4, hbp5, -⟩ := hBP.one (by omega)
  rv_introT hR
  rv_symTH hp stop [322] with [hL, hnD, hstk] using [ha]
  · exact absurd ‹BitVec.ofNat 64 _ = 0#64› hn0
  have hAne : ∀ y : Word,
      env.stackLimit.toNat < y.toNat ∨ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) →
      y ≠ L.d_ALLOCATOR_4.hi + L.d_ALLOCATOR_4.lo := fun y hy =>
    Tactic.ne_of_toNat (by rw [eA]; rcases f2 with h | h <;> omega)
  refine h161 _ _ ⟨⟨Tactic.rf_get_x2 .., Tactic.rf_get_x27 ..⟩, MmO.free hMO hx2 hlim (fun b hb => by simp [hb])
    hret1_14 eA hret1_18.get ((free_hi hA.1 hbm hd).trans hτ) hret1_15 hret1_19, hBP, hBT,
    PlAt_keep hPl le_rfl (by omega) fun y h1 h2 => ?_, ?_, Res_keep hRes (by omega) fun y h1 h2 => ?_⟩
  · rw [MachineState.getMem_setMem_ne (hAne y (by omega))]
    exact stepW_keep hret1_14 hWn (b := bp) (by simp) (by simp only [Hole.Mem, Hole.stop]; omega) (by omega)
      (by omega)
  · rcases Nat.eq_zero_or_pos bl.length with h0 | h0
    · exact TAt_keep hTA (by rw [h0]; have := T.isLt; omega) fun y h1 h2 => absurd h2 (by omega)
    obtain ⟨bt, rfl, hbt1, -, hbt3, -, hbt4, hbt5, -⟩ := hBT.one (by omega)
    exact TAt_keep hTA (by omega) fun y h1 h2 => by
      rw [MachineState.getMem_setMem_ne (hAne y (by omega))]
      exact stepW_keep hret1_14 hWn (b := bt) (by simp) (by simp only [Hole.Mem, Hole.stop]; omega) (by omega)
        (by omega)
  · rw [MachineState.getMem_setMem_ne (hAne y (by omega))]
    exact stepW_above hret1_14 hWn (by rw [e128]; omega) (by omega)

end Rv64mc.ProofF.Bus.BusLayout

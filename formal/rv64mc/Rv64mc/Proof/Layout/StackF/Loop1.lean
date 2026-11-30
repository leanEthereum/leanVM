/-
  Rv64mc.Proof.Layout.StackF.Loop1

  `stack`'s first loop and the sizes' header with values: `StackT.loop1`'s and `StackT.at86`'s runs, carrying the
  blocks `stacked_blocks` returned and the sizes written so far, each `kappas[block]` read from the entry's kappas
  (`frame_read`). `StackT.at86`'s run is cut once more, after `reserve` (instruction 100, `I100`, `at100F`), so that
  each part stays under the default heartbeats.

  ## Main definitions

  * `X1`, `X86`, `I100`

  ## Main results

  * `ws_get`, `words_nil`, `loop1F`, `at100F`, `at86F`
-/

import Rv64mc.Proof.Layout.StackF.Mid

namespace Rv64mc.Proof.Layout.StackF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Spec.Layout (UsizesAt ElemsAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT)
open Rv64mc.Proof.Runtime.ReserveT (ReserveSpecT)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.StackT
open Rv64mc.Gen.Verifier.Layout.Stack (Link tmpl)

/-- **The first loop's values** with `k + 1` blocks left: `x19` the blocks' count, the blocks at `B`, before the
    sizes' block `P`, which holds the first `nb - 1 - k` sizes. -/
def X1 (kappas : List Nat) (B P : Word) (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x19).toNat = (blocksOf kappas).length ∧ UsizesAt M B (blocksOf kappas) ∧
    B.toNat + 8 * (blocksOf kappas).length ≤ P.toNat ∧
    WordsAt M P ((wsOf kappas).take ((blocksOf kappas).length - 1 - k))

/-- The size of block `j` is the kappa its column holds. -/
theorem ws_get (kappas : List Nat) {j : Nat} (hj : j < (blocksOf kappas).length) :
    (wsOf kappas)[j]'(by simp only [wsOf, sizesOf, List.length_map]; exact hj) =
      BitVec.ofNat 64 (kappas[(blocksOf kappas)[j]]'(blocks_lt kappas hj)) := by
  simp only [wsOf, sizesOf, List.getElem_map]
  rw [List.getD_eq_getElem]

set_option rv_sym.heap true in
/-- **The first loop**, from its head: `block_kappas.push(kappas[block])` for each block, then `at136F`. -/
theorem loop1F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needP : Nat} (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top B P : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {kappas : List Nat}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnP : env.stackLimit.toNat + 128 + needP ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hK : BufT env m (regs .x12) (regs .x11) 8) (hn : (regs .x12).toNat = kappas.length)
    (hKv : UsizesAt m (regs .x11) kappas)
    (h136 : ∀ R M, Inv136 env m top ret regs B R M → X136 kappas B R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, L1 env m top ret regs B P k R M → X1 kappas B P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => L1 env m top ret regs B P k R M ∧ X1 kappas B P k R M)
    (fun k R M hI ih => ?_) |> fun h k R M h1 h2 => h k R M ⟨h1, h2⟩
  obtain ⟨⟨hR2, hR8, hR9, hR20, hR21, hR18, hR11, hR22, hR23, hsv, hn8, hk, hB1, hB8, hB2, hP1, hP8, hP2, h12, h13,
    h14, h15, hsl, hF, hS, hc⟩, hnb, hBv, hBP, hPv⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM := hF.2.1
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have h1 := Runtime.CloneT.toNat_add_neg (t := R .x15) (c := 18446744073709551615#64) (k := 1) rfl (by omega)
  have hj : (blocksOf kappas).length - 1 - k < (blocksOf kappas).length := by omega
  have hbj := blocks_lt kappas hj
  have hbr : M.getMem (R .x14) = BitVec.ofNat 64 (blocksOf kappas)[(blocksOf kappas).length - 1 - k] :=
    usizes_read hBv hj (by omega)
  have hbt : (M.getMem (R .x14)).toNat = (blocksOf kappas)[(blocksOf kappas).length - 1 - k] := by
    rw [hbr, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR18
    (And.intro hR11 (And.intro hR22 (And.intro hR23 hsv))))))))
  rv_introT hR
  rv_symT hp stop [118] with [hL] using [hpb]
  have hb : (M.getMem (R .x14)).toNat < (regs .x12).toNat := by
    rw [BitVec.lt_def] at hc; exact hc
  clear hc
  obtain ⟨hK1, hK2, hK8⟩ : 0x10000000 ≤ (regs .x11).toNat ∧
      (regs .x11).toNat + 8 * (regs .x12).toNat ≤ (env.next m).toNat ∧ (regs .x11).toNat % 8 = 0 := by
    rcases hK with h | ⟨h1, h2, h3⟩
    · omega
    · unfold Env.Live at h2; exact ⟨h1, by omega, h3⟩
  have hsh : (M.getMem (R .x14) <<< 3).toNat = 8 * (M.getMem (R .x14)).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  have hA : (regs .x11 + M.getMem (R .x14) <<< 3).toNat = (regs .x11).toNat + 8 * (M.getMem (R .x14)).toNat := by
    rw [BitVec.toNat_add, hsh]; omega
  have hval : M.getMem (regs .x11 + M.getMem (R .x14) <<< 3) =
      (wsOf kappas)[(blocksOf kappas).length - 1 - k]'(by simp only [wsOf, sizesOf, List.length_map]; exact hj) := by
    rw [ws_get kappas hj, frame_read hF (by omega)]
    exact usizes_read hKv (by omega) (by rw [hA, hbt])
  have hst := fun v => store_ok (a := R .x13) (v := v) hlim hsl hF hS hc_1 (by omega) (by omega)
  have hBv' := fun v => words_store (c := R .x13) (v := v) hBv (.inr (by rw [List.length_map]; omega))
  have hwl : (wsOf kappas).length = (blocksOf kappas).length := by simp only [wsOf, sizesOf, List.length_map]
  have hPv' := words_snoc (c := R .x13) (v := M.getMem (regs .x11 + M.getMem (R .x14) <<< 3)) hPv
    (by rw [hwl]; exact hj) (by rw [hwl]; omega) (by omega) hval
  have x1 : (R .x12 + 1#64).toNat = (R .x12).toNat + 1 := toNat_add_ofNat (by omega)
  have x8 : (R .x13 + 8#64).toNat = (R .x13).toNat + 8 := toNat_add_ofNat (by omega)
  have x8' : (R .x14 + 8#64).toNat = (R .x14).toNat + 8 := toNat_add_ofNat (by omega)
  clear hsl hF hS
  rv_symT hp stop [114, 136] with [hL]
  · have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [h1]; simp; omega))
    refine ih (k - 1) _ _ (by omega) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, hB1,
      hB8, ?_, hP1, hP8, ?_, ?_, ?_, ?_, ?_, (hst _).1, (hst _).2.1, (hst _).2.2.1, (hst _).2.2.2.1⟩, hnb, hBv' _,
      hBP, ?_⟩ <;> try simp only [Tactic.rf]
    all_goals first
      | exact hn8
      | (rw [show (blocksOf kappas).length - 1 - (k - 1) = (blocksOf kappas).length - 1 - k + 1 by omega];
         exact hPv')
      | (rw [(hst _).2.2.2.2]; omega)
      | (rw [x1]; omega)
      | (rw [x8]; omega)
      | (rw [x8']; omega)
      | (rw [h1]; omega)
      | omega
  · have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [h1] at this; simp at this; omega
    subst hk0
    refine h136 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, (hst _).1, (hst _).2.1,
      (hst _).2.2.1, (hst _).2.2.2.1⟩ ⟨hnb, hBv' _, ?_⟩ <;> simp only [Tactic.rf]
    · exact BitVec.eq_of_toNat_eq (by rw [x1]; omega)
    · exact hn8
    · exact .inr ⟨hB1, hB8, by rw [(hst _).2.2.2.2]; omega⟩
    · exact .inr ⟨by omega, by unfold Env.Live; rw [(hst _).2.2.2.2]; omega, hP8⟩
    · rw [show (blocksOf kappas).length - 1 - 0 + 1 = (wsOf kappas).length by rw [hwl]; omega,
        List.take_length] at hPv'
      exact hPv'

theorem words_nil {M : MachineState} {a : Word} {ws : List Word} (hl : ws.length = 0) : WordsAt M a ws :=
  ⟨by rw [hl]; simpa using a.isLt, fun k hk => absurd hk (by omega)⟩

/-- **The values at instruction 86**, after `alloc`: `x19` the blocks' count, the blocks at `B`, before the sizes'
    block `x10`. -/
def X86 (kappas : List Nat) (B : Word) (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x19).toNat = (blocksOf kappas).length ∧ UsizesAt M B (blocksOf kappas) ∧
    ((blocksOf kappas).length = 0 ∨ B.toNat + 8 * (blocksOf kappas).length ≤ (R .x10).toNat)

/-- The state at instruction 100, after `reserve`: the sizes' header at `sp + 0x18` with pointer `P` and length `0`,
    the blocks at `B` (`x21`), `x19` of them. -/
def I100 (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (B P : Word) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551488#64 ∧ R .x8 = regs .x12 ∧ R .x9 = regs .x10 ∧ R .x20 = regs .x11 ∧ R .x21 = B ∧
    R .x18 = R .x19 <<< 3 ∧ R .x22 = regs .x22 ∧ R .x23 = regs .x23 ∧ Saved regs R ∧ (R .x19).toNat * 8 < 2 ^ 63 ∧
    ((R .x19).toNat = 0 ∨ (0x10000000 ≤ B.toNat ∧ B.toNat % 8 = 0 ∧ B.toNat + 8 * (R .x19).toNat ≤ (env.next M).toNat ∧
      (env.next m).toNat ≤ P.toNat ∧ P.toNat % 8 = 0 ∧ P.toNat + 8 * (R .x19).toNat ≤ (env.next M).toNat)) ∧
    M.getMem (top + 18446744073709551520#64) = P ∧ M.getMem (top + 18446744073709551528#64) = 0#64 ∧
    Slots M top ret regs ∧ env.Frame top Tactic.F m M ∧ env.Static M ∧ M.code = m.code

set_option rv_sym.heap true in
/-- **From instruction 100**: the first loop or `at136F`. -/
theorem at100F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top B P : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {kappas : List Nat} (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hlim : env.stackLimit.toNat + 128 ≤ top.toNat)
    (h136 : ∀ R M, Inv136 env m top ret regs B R M → X136 kappas B R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 136, ret, top⟩ :: rest, R, M⟩)
    (hl1 : ∀ P k R M, L1 env m top ret regs B P k R M → X1 kappas B P k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 114, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I100 env m top ret regs B P R M → (R .x19).toNat = (blocksOf kappas).length →
      UsizesAt M B (blocksOf kappas) →
      ((blocksOf kappas).length = 0 ∨ B.toNat + 8 * (blocksOf kappas).length ≤ P.toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hnb hBv hBPx
  obtain ⟨hR2, hR8, hR9, hR20, hR21, hR18, hR22, hR23, hsv, hn8, hBP, p1, l1, hsl1, hF1, hS1, hc1⟩ := hI
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hn1 := hF1.1
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR18
    (And.intro hR22 (And.intro hR23 hsv)))))))
  rv_introT hR
  rv_symT hp stop [114, 136] with [_hL]
  · have h0 : (blocksOf kappas).length = 0 := by rw [← hnb, hc]; rfl
    refine h136 _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, hn8, ?_, ?_, hsl1, hF1, hS1,
      hc1⟩ ⟨hnb, hBv, words_nil (by simp [h0])⟩ <;> simp only [Tactic.rf]
    · rw [l1, hc]
    · exact .inl (by rw [hc]; rfl)
    · exact .inl (by rw [hc]; rfl)
  · have hnb0 : (R .x19).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hB1, hB8, hB2, hP1, hP8, hP2⟩ := hBP.resolve_left hnb0
    refine hl1 P ((R .x19).toNat - 1) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl,
      ?_, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8, ?_, hB1, hB8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hsl1, hF1, hS1,
      hc1⟩ ⟨hnb, hBv, ?_, ?_⟩ <;> try simp only [Tactic.rf]
    all_goals first
      | exact p1
      | exact hP1
      | exact hP8
      | (rw [show (blocksOf kappas).length - 1 - ((R .x19).toNat - 1) = 0 by omega, List.take_zero]
         exact words_nil rfl)
      | (rw [l1, p1]; simp)
      | (rw [l1]; simp)
      | omega

set_option rv_sym.heap true in
/-- **From instruction 86**: the sizes' header built and `reserve`d, then `at100F`. -/
theorem at86F {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needR : Nat} (hre : ReserveSpecT env 8 8 p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top B : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {kappas : List Nat}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hnR : env.stackLimit.toNat + 128 + needR ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h100 : ∀ P R M, I100 env m top ret regs B P R M → (R .x19).toNat = (blocksOf kappas).length →
      UsizesAt M B (blocksOf kappas) →
      ((blocksOf kappas).length = 0 ∨ B.toNat + 8 * (blocksOf kappas).length ≤ P.toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 100, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Inv86 env m top ret regs B R M → X86 kappas B R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI hX
  obtain ⟨hR2, hR8, hR9, hR20, hR21, hR18, hR22, hR23, hsv, hn8, h11, hBP, hsl, hF, hS, hc⟩ := hI
  obtain ⟨hnb, hBv, hBPx⟩ := hX
  have hlay := env.layout
  have := hW.nextAddr_ge
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hF.1
  have hnM := hF.2.1
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 128 → (top + c).toNat = top.toNat - k :=
    fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
  have e128 := g 18446744073709551488#64 128 rfl (by omega)
  have e104 := g 18446744073709551512#64 104 rfl (by omega)
  have e96 := g 18446744073709551520#64 96 rfl (by omega)
  have e88 := g 18446744073709551528#64 88 rfl (by omega)
  have hR := And.intro hR2 (And.intro hR8 (And.intro hR9 (And.intro hR20 (And.intro hR21 (And.intro hR18
    (And.intro hR22 (And.intro hR23 hsv)))))))
  have hP0 : (R .x11).toNat = 0 ∨ ((env.next m).toNat ≤ (R .x10).toNat ∧ (R .x10).toNat % 8 = 0 ∧
      (R .x10).toNat + 8 * (R .x11).toNat ≤ (env.next M).toNat) := by
    rcases hBP with h0 | ⟨-, -, -, h1, h2, h3⟩
    · exact .inl (by omega)
    · exact .inr ⟨h1, h2, by omega⟩
  have hBn : (blocksOf kappas).length = 0 ∨ B.toNat + 8 * (blocksOf kappas).length ≤ (env.next M).toNat :=
    hBP.imp (fun h => by omega) fun ⟨_, _, h, _⟩ => by omega
  have hBv3 : UsizesAt (hdr M top (R .x11) (R .x10)) B (blocksOf kappas) := by
    have hl : (List.map (BitVec.ofNat 64) (blocksOf kappas)).length = (blocksOf kappas).length := List.length_map ..
    exact words_store (words_store (words_store hBv (by rw [hl, e104]; omega)) (by rw [hl, e96]; omega))
      (by rw [hl, e88]; omega)
  obtain ⟨hV3, hlv3, hcap3, hptr3, hlen3, hsl3, hF3, hS3, hc3, hN3⟩ :=
    hdr_ok (ret := ret) (regs := regs) hlim h16 hW hsl hF hS hc (by omega) hP0
  simp only [hdr] at hV3 hlv3 hcap3 hptr3 hlen3 hsl3 hF3 hS3 hc3 hN3 hBv3
  clear hP0
  have hle3 := hV3.2.2
  have hBv3' : True → UsizesAt ((((M.setMem (top + 18446744073709551512#64) (R .x11)).setMem
      (top + 18446744073709551520#64) (R .x10)).setMem (top + 18446744073709551528#64) 0#64)) B (blocksOf kappas) :=
    fun _ => hBv3
  clear hBv3 hBv
  rv_introT hR
  rv_symT hp stop [100] with [hL] using [hre]
  have p8 : top + 18446744073709551512#64 + 8#64 = top + 18446744073709551520#64 := by rw [BitVec.add_assoc]; rfl
  have p16 : top + 18446744073709551512#64 + 16#64 = top + 18446744073709551528#64 := by
    rw [BitVec.add_assoc]; rfl
  obtain ⟨-, hp1⟩ := hret1_17 (by rw [hcap3, hlen3]; simp only [BitVec.toNat_ofNat]; omega)
  have p1 : m1.getMem (top + 18446744073709551520#64) = R .x10 := by rw [← p8, ← vecPtr_eq, hp1, hptr3]
  have l1 : m1.getMem (top + 18446744073709551528#64) = 0#64 := by rw [← p16, ← vecLen_eq, hret1_16, hlen3]
  have hgo' : ∀ b : Word, GrowOut (updReg (Tactic.rf (R .x0) L.s4.hi (top + 18446744073709551488#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (regs .x12) (regs .x10) (top + 18446744073709551512#64) (R .x19) (R .x12) (R .x13)
      (R .x14) (R .x15) (R .x16) (R .x17) (R .x19 <<< 3) (R .x19) (regs .x11) B (regs .x22) (regs .x23) (regs .x24)
      (regs .x25) (regs .x26) (regs .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 200#64))
      (hdr M top (R .x11) (R .x10)) b → b.toNat = top.toNat - 104 ∨ b.toNat = top.toNat - 96 := fun b hb => by
    unfold GrowOut at hb
    rw [rvCapAt_eq, rvPtrAt_eq] at hb
    rcases hb with hb | hb
    · exact .inl (by rw [hb]; exact e104)
    · refine .inr (by rw [hb]; exact (congrArg BitVec.toNat p8).trans e96)
  have hF1 : env.Frame top Tactic.F m m1 := hF3.trans hret1_14 (by rw [e128]; omega) fun b hb => Or.inl (by
    rcases hgo' b hb with h | h <;> rw [h] <;> omega)
  have hsl1 : Slots m1 top ret regs := slots_keep (by omega)
    (fun a h1 h2 => keep1_1 a (BitVec.le_def.2 (by rw [e128]; omega)) fun hb => by
      rcases hgo' a hb with h | h <;> omega) hsl3
  have hBv1 : UsizesAt m1 B (blocksOf kappas) := words_frame hret1_14
    (by rw [List.length_map, hN3]; exact hBn) (fun b hb => by rcases hgo' b hb with h | h <;> omega) (hBv3' trivial)
  have hc1 := hret1_25.trans hc3
  have hn1 := hret1_14.1
  rw [hN3] at hn1
  have hBP1 : (R .x19).toNat = 0 ∨ (0x10000000 ≤ B.toNat ∧ B.toNat % 8 = 0 ∧
      B.toNat + 8 * (R .x19).toNat ≤ (env.next m1).toNat ∧ (env.next m).toNat ≤ (R .x10).toNat ∧
      (R .x10).toNat % 8 = 0 ∧ (R .x10).toNat + 8 * (R .x19).toNat ≤ (env.next m1).toNat) :=
    hBP.imp_right fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, Nat.le_trans h3 hn1, h4, h5, Nat.le_trans h6 hn1⟩
  have hS1 := hret1_15
  clear keep1_1 keep1_2 hret1_14 hret1_15 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23
    hret1_24 hret1_25 hgo' hV3 hlv3 hle3 hsl3 hF3 hS3 hc3 hp1 hBv3' hBP
  exact h100 (R .x10) _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩, hn8, hBP1, p1, l1, hsl1, hF1,
    hS1, hc1⟩ hnb hBv1 hBPx

end Rv64mc.Proof.Layout.StackF

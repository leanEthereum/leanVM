/-
  Rv64mc.Proof.Bytecode.BytecodeNewW.Loop

  `Bytecode::new`'s blocks loop, functionally (`loopW`, from instruction 228, label 114): `BytecodeNewT.loop114`'s
  invariant with the digest at `sp` and the blocks made so far, block `j` `Model.blockMembersRust` of chunk `j`
  (`LInvW`). Each pass calls `block_members` (`BmT`) on chunk `j`, the slice's words being kept (`words_keep`), and
  moves its result into block `j` (`pass_ok`, `pass_fn`).

  ## Main definitions

  * `LInvW`

  ## Main results

  * `loopW`
-/

import Rv64mc.Proof.Bytecode.BytecodeNewW.Pass

namespace Rv64mc.Proof.Bytecode.BytecodeNewW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bytecode.MembersReprT (ElemT MembersT MembersVecT)
open Rv64mc.Proof.Bytecode.BlocksReprT (BlocksT After)
open Rv64mc.Proof.Bytecode.GroupByWordT (ne_of_toNat toNat_neg)
open Rv64mc.Proof.Bytecode.BytecodeNewT (Common Mem slots LInv114 st3 pass_ok)
open Rv64mc.Gen.Verifier.Bytecode.Bytecode.New (Link tmpl)

/-- The blocks loop's head with `k + 1` chunks left: `LInv114`, the digest at `sp`, and the blocks made so far, block
    `j` `Model.blockMembersRust` of chunk `j`, its buffers after the `K` headers. -/
def LInvW (env : Env) (ws : List Word) (m : MachineState) (top ret : Word) (regs : Reg → Word) (K Bk : Word)
    (k : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  LInv114 env m top ret regs K Bk k R M ∧
    BytesAt M (top + 18446744073709551488#64) (Model.fiatShamirIvRust ws) ∧
    ∀ j, j < K.toNat - (k + 1) → BlockW env (Bk.toNat + 24 * K.toNat) M (Bk + BitVec.ofNat 64 (24 * j))
      (Model.blockMembersRust (chunk ws j))

set_option hygiene false in
/-- `pass_ok` and `pass_fn` after the `n`-th call's hypotheses (`hretn_*`, `keepn_*`), for the loop's two paths. -/
local macro "passW" n:num : tactic => do
  let h (k : Nat) := Lean.mkIdent (Lean.Name.mkSimple s!"hret{n.getNat}_{k}")
  let k1 := Lean.mkIdent (Lean.Name.mkSimple s!"keep{n.getNat}_1")
  let k2 := Lean.mkIdent (Lean.Name.mkSimple s!"keep{n.getNat}_2")
  `(tactic| (
    obtain ⟨hM', hnx', hbl', haf'⟩ := pass_ok (q := R .x20) (i := j) hMem (by omega) $(h 14)
      (fun a ha => by simp only [SretVecOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha; exact ha)
      $k1 $k2 $(h 28) $(h 15)
      ⟨⟨$(h 16), ⟨$(h 17), $(h 18), $(h 19), $(h 20)⟩, $(h 21)⟩, $(h 22)⟩ $(h 23) hB0 hBn hB8 hge (by omega) h20
      hbl haf
    obtain ⟨hdg', hbw'⟩ := pass_fn (ws := ws) (q := R .x20) (i := j) (by omega) hnM $(h 14)
      (fun a ha => by simp only [SretVecOut, Tactic.rf_set_x1, Tactic.rf_get_x10] at ha; exact ha)
      $k2 ⟨⟨$(h 16), ⟨$(h 17), $(h 18), $(h 19), $(h 20)⟩, $(h 21)⟩, $(h 22)⟩ $(h 23) $(h 24) $(h 25) $(h 26)
      $(h 27) hBn hB8 (by omega) h20 h16 hdg hbw))

set_option rv_sym.heap true in
/-- **The blocks loop, functionally**, from its head to the tail. -/
theorem loopW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needB : Nat} (hn : 128 ≤ need) (hnB : 128 + needB ≤ need)
    (hbm : BmT env p L.blockMembers.idx needB)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {ws : List Word} (hws : WordsAt m (regs .x11) ws) (hl : (regs .x12).toNat = ws.length)
    (hx : top.toNat ≤ (regs .x10).toNat) {K Bk : Word}
    (htail : ∀ R M, Common env m top ret regs R M → R .x21 = K → R .x19 = Bk → R .x18 = K →
      BlocksT env M Bk K.toNat → After M Bk K.toNat K.toNat → (env.next M).toNat ≥ Bk.toNat + 24 * K.toNat →
      BytesAt M (top + 18446744073709551488#64) (Model.fiatShamirIvRust ws) →
      (∀ j, j < K.toNat → BlockW env (Bk.toNat + 24 * K.toNat) M (Bk + BitVec.ofNat 64 (24 * j))
        (Model.blockMembersRust (chunk ws j))) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 238, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, LInvW env ws m top ret regs K Bk k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 228, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (LInvW env ws m top ret regs K Bk) fun k R M hIW ih => ?_
  obtain ⟨hI, hdg, hbw⟩ := hIW
  have hlay := env.layout
  obtain ⟨hcom, h21, h19, hK63, hB0, hB8, hBn, hs0, hs8, hsn, j, hj, h18, h20, h11, h22, hk1, hk2, hbl, haf⟩ :=
    id hI
  obtain ⟨-, -, -, -, -, -, -, hMem⟩ := id hcom
  have hnM := hMem.1.2.1
  have hW1 := hW.heapEnd_le
  have hge := hW.next_ge
  have hnm := hMem.1.1
  have hjk : K.toNat - (k + 1) = j := by omega
  rw [hjk] at hbw
  have hwM := words_keep hMem hx hws (by rw [← hl]; exact hsn) (by omega) (by omega)
  have hx11 : R .x11 = regs .x11 + BitVec.ofNat 64 (131072 * j) :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega)]; omega)
  have hwc : WordsAt M (R .x11) (chunk ws j) := by rw [hx11]; exact words_chunk hwM j (by omega)
  have hcl : (chunk ws j).length = min 16384 (R .x22).toNat := by rw [chunk_length]; congr 1; omega
  have hbm' := hbm (chunk ws j)
  clear hws hwM hx11
  rv_introT hI
  have hxn := (env.next m).isLt
  rv_symT hp stop [228, 238] through [196] with [hL] using [hbm']
  on_goal 2 => exact absurd (BitVec.sub_self _) hc
  on_goal 1 => passW 1
  on_goal 2 => passW 2
  on_goal 3 => passW 2
  all_goals
    have h18' : (R .x18 + 1#64) = BitVec.ofNat 64 (j + 1) := by
      rw [h18]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
  · -- the last chunk, shorter than `0x4000` words
    have hx := BitVec.lt_def.1 hc_1
    have hk0 : k = 0 := by simp only [BitVec.toNat_ofNat] at hx; omega
    subst hk0
    have hjK : j + 1 = K.toNat := by omega
    rw [hjK] at hbl' haf' hbw'
    exact htail _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (by show R .x18 + 1#64 = K; rw [h18', hjK]; exact BitVec.eq_of_toNat_eq (by simp)) hbl' haf' (hBn.trans hnx')
      hdg' hbw'
  · -- the last chunk, of `0x4000` words
    have hx := congrArg BitVec.toNat hc
    rw [BitVec.toNat_add] at hx
    simp only [BitVec.toNat_ofNat] at hx
    have hk0 : k = 0 := by omega
    subst hk0
    have hjK : j + 1 = K.toNat := by omega
    rw [hjK] at hbl' haf' hbw'
    exact htail _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩ rfl rfl
      (by show R .x18 + 1#64 = K; rw [h18', hjK]; exact BitVec.eq_of_toNat_eq (by simp)) hbl' haf' (hBn.trans hnx')
      hdg' hbw'
  · -- a full chunk, more left
    have hx : (R .x22 + 18446744073709535232#64).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [BitVec.toNat_add] at hx
    simp only [BitVec.toNat_ofNat] at hx
    have hx' := BitVec.le_def.1 hc_1
    simp only [BitVec.toNat_ofNat] at hx'
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have h22' : (R .x22 + 18446744073709535232#64).toNat = (R .x22).toNat - 16384 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    refine ih (k - 1) _ _ (by omega) ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hM'⟩, rfl, rfl, hK63, hB0, hB8,
      hBn.trans hnx', hs0, hs8, hsn, j + 1, by omega, h18', ?_, ?_, ?_, ?_, ?_, hbl', haf'⟩, hdg',
      by rw [show K.toNat - (k - 1 + 1) = j + 1 by omega]; exact hbw'⟩
    · show (R .x20 + 24#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x11 + 131072#64).toNat = _
      rw [toNat_add_ofNat (by omega)]; omega
    · show (R .x22 + 18446744073709535232#64).toNat + _ = _
      rw [h22']; omega
    · show _ < (R .x22 + 18446744073709535232#64).toNat
      rw [h22']; omega
    · show (R .x22 + 18446744073709535232#64).toNat ≤ _
      rw [h22']; omega

end Rv64mc.Proof.Bytecode.BytecodeNewW

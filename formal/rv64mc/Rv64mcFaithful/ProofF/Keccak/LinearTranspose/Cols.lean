/-
  Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Cols

  `linear_transpose`'s second loop, the column sums: from label 59 (index 118) the sums zeroed by `memset`, then
  `columns[j % 320] += g[j]` for `j < 1600` (the head at label 82, index 164, the index by a multiplication), to
  label 100 (index 200).

  ## Main definitions

  * `RegsC`

  ## Main results

  * `cols_entry`, `cstep`, `cols`
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Entry

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.ProofF.Shared (MemsetGH)
open Rv64mc.Proof.Keccak (PairsAt)
open Rv64mc.Proof.Keccak.LinearTranspose (gF colsF colsF_succ cols_addr cols_addr8)

/-- Registers at the column sums' head (label 82), position `j`. -/
def RegsC (top : Word) (regs R : Reg → Word) (j : Nat) : Prop :=
  RegsB top regs R ∧ R .x10 = BitVec.ofNat 64 j ∧ R .x9 = top + cO + BitVec.ofNat 64 (16 * j) ∧
    R .x11 = top + cO + BitVec.ofNat 64 (16 * j) + 8#64 ∧ R .x12 = top + gO + BitVec.ofNat 64 (16 * j) + 8#64 ∧
    R .x13 = 14757395258967641293#64 ∧ R .x14 = 18446744073709546496#64 ∧ R .x15 = 1600#64

set_option rv_sym.heap true in
/-- **The column sums zeroed** (label 59), to their loop's head at position `0`. -/
theorem cols_entry (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {needM : Nat} (hms : MemsetGH env p L.memset.idx needM) {ws : List E}
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hW : WindowsH env top m) (hlim : env.stackLimit.toNat + 30816 + needM ≤ top.toNat) (htal : top.toNat % 16 = 0)
    {R : Reg → Word} {M : MachineState} (hR : RegsB top regs R) (hK : KS env ret top regs m M)
    (hg : PairsAt M (top + gO) (gF ws) 1600)
    (hk : ∀ R' M', RegsC top regs R' 0 → KS env ret top regs m M' → PairsAt M' (top + gO) (gF ws) 1600 →
      PairsAt M' (top + cO) (colsF ws 0) 320 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨h2, b8, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩ := hR
  have hR := h2
  have hWM : WindowsH env top M := hW.after hK.2.2.2
  have hsp : (top + spO).toNat = top.toNat - 30816 := toNat_off rfl (by omega)
  have hco : (top + cO).toNat = top.toNat - 5192 := toNat_off rfl (by omega)
  have hgo : (top + gO).toNat = top.toNat - 30792 := toNat_off rfl (by omega)
  have htl := hW.top_le
  rv_introT hR
  rv_symTH hp stop [164] with [hL, hlim] using [hms]
  · exact hK.2.2.1
  -- after `memset`: the frame, `g` kept, the sums zero
  have h5120 : (5120#64 : Word).toNat = 5120 := rfl
  rw [h5120] at hret1_14 hret1_16
  have hK1 := hK.call (by omega) hret1_14 (fun a ha => by
    rcases ha with ha | ha
    · rw [hsp] at ha; omega
    · rw [hco] at ha; omega) hret1_15 hret1_18
  have hg1 : PairsAt m1 (top + gO) (gF ws) 1600 := hg.congr (by rw [hgo]; omega) fun b hb => hret1_14 b fun hw => by
    unfold InRange at hb; rw [hgo] at hb
    rcases hw with hw | hw
    · rw [hsp] at hw; omega
    · rw [hco] at hw; omega
  have hc1 : PairsAt m1 (top + cO) (colsF ws 0) 320 := by
    intro c hc
    have h0 : colsF ws 0 c = (0#64, 0#64) := by
      unfold colsF; rw [Model.colsUpTo_zero, Model.limbs_zero]; rfl
    rw [h0]
    have zero : ∀ o, o < 5120 → o % 8 = 0 →
        m1.getMem (top + cO + BitVec.ofNat 64 o) = 0#64 := by
      intro o ho ho8
      have eo : (top + cO + BitVec.ofNat 64 o).toNat = top.toNat - 5192 + o := by
        rw [BitVec.toNat_add, hco, BitVec.toNat_ofNat]; omega
      refine Rv64mc.Proof.Keccak.LinearTranspose.getMem_eq_zero (by rw [eo]; omega) (by rw [eo]; omega)
        fun k hk => ?_
      rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
      exact (hret1_16 (o + k) (by omega)).trans rfl
    refine ⟨zero (16 * c) (by omega) (by omega), ?_⟩
    have := zero (16 * c + 8) (by omega) (by omega)
    rwa [← BitVec.ofNat_add_ofNat, ← BitVec.add_assoc] at this
  refine hk _ _ ⟨⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18]; exact b18,
    by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20, by rw [Tactic.rf_get_x21]; exact b21,
    by rw [Tactic.rf_get_x22]; exact b22, by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
    by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26, by rw [Tactic.rf_get_x27]; exact b27⟩,
    rfl, by rw [Tactic.rf_get_x9, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero],
    by rw [Tactic.rf_get_x11, BitVec.add_assoc, BitVec.add_assoc]; rfl,
    by rw [Tactic.rf_get_x12, BitVec.add_assoc, BitVec.add_assoc]; rfl, rfl, rfl, rfl⟩ hK1 hg1 hc1

/-- Two offsets from one base, added into one. -/
theorem ofs_eq1 (T : Word) {a c b : Nat} (h : a + c = b) :
    T + BitVec.ofNat 64 a + BitVec.ofNat 64 c = T + BitVec.ofNat 64 b := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat, h]

/-- **One position of the column sums on memory**: `columns[j % 320] += g[j]` by its two stores. -/
theorem cmem {env : EnvH} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {ws : List E} {j : Nat}
    (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat) (hj : j < 1600) (hK : KS env ret top regs m M)
    (hg : PairsAt M (top + gO) (gF ws) 1600) (hc : PairsAt M (top + cO) (colsF ws j) 320) :
    let A := top + cO + BitVec.ofNat 64 (16 * (j % 320))
    let M' := (M.setMem A ((colsF ws j (j % 320)).1 ^^^ (gF ws j).1)).setMem (A + 8#64)
      ((colsF ws j (j % 320)).2 ^^^ (gF ws j).2)
    KS env ret top regs m M' ∧ PairsAt M' (top + gO) (gF ws) 1600 ∧
      PairsAt M' (top + cO) (colsF ws (j + 1)) 320 := by
  intro A M'
  have hjm := Nat.mod_lt j (show 320 > 0 by decide)
  have hck := toNat_c (top := top) (by omega) (k := j % 320) hjm.le
  have hco : (top + cO).toNat = top.toNat - 5192 := toNat_off rfl (by omega)
  have hgo : (top + gO).toNat = top.toNat - 30792 := toNat_off rfl (by omega)
  refine ⟨(hK.set (by omega) (by rw [hck.1]; omega) (by rw [hck.1]; omega)).set (by omega) (by rw [hck.2]; omega)
    (by rw [hck.2]; omega), ?_, ?_⟩
  · exact (hg.store_out (by rw [hgo]; omega) (by rw [hck.1, hgo]; omega)).store_out (by rw [hgo]; omega)
      (by rw [hck.2, hgo]; omega)
  · have := hc.set (by rw [hco]; omega) hjm
      ((colsF ws j (j % 320)).1 ^^^ (gF ws j).1, (colsF ws j (j % 320)).2 ^^^ (gF ws j).2)
    intro c hc'
    rw [colsF_succ ws hj c]
    exact this c hc'

set_option rv_sym.heap true in
/-- **One position of the column sums** (label 82): `columns[j % 320] += g[j]`, to the head at `j + 1` or label
100 after the last. -/
theorem cstep (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {ws : List E} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hW : WindowsH env top m) (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat)
    (htal : top.toNat % 16 = 0) {j : Nat} (hj : j < 1600) {R : Reg → Word} {M : MachineState}
    (hR : RegsC top regs R j) (hK : KS env ret top regs m M) (hg : PairsAt M (top + gO) (gF ws) 1600)
    (hc : PairsAt M (top + cO) (colsF ws j) 320)
    (k164 : j + 1 < 1600 → ∀ R' M', RegsC top regs R' (j + 1) → KS env ret top regs m M' →
      PairsAt M' (top + gO) (gF ws) 1600 → PairsAt M' (top + cO) (colsF ws (j + 1)) 320 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R', M'⟩)
    (k200 : j + 1 = 1600 → ∀ R' M', RegsB top regs R' → KS env ret top regs m M' →
      PairsAt M' (top + gO) (gF ws) 1600 → PairsAt M' (top + cO) (colsF ws 1600) 320 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hB, h10, h9, h11, h12, h13, h14, h15⟩ := hR
  have hR := And.intro hB.1 (And.intro h10 (And.intro h9 (And.intro h11 (And.intro h12 (And.intro h13
    (And.intro h14 h15))))))
  have hWM : WindowsH env top M := hW.after hK.2.2.2
  have hjm := Nat.mod_lt j (show 320 > 0 by decide)
  have hck := toNat_c (top := top) (by omega) (k := j % 320) hjm.le
  have htl := hW.top_le
  have sc0 := stk_ok hW hK.2.2.2 (a := top + cO + BitVec.ofNat 64 (16 * (j % 320))) (by rw [hck.1]; omega)
    (by rw [hck.1]; omega)
  have sc8 := stk_ok hW hK.2.2.2 (a := top + cO + BitVec.ofNat 64 (16 * (j % 320)) + 8#64) (by rw [hck.2]; omega)
    (by rw [hck.2]; omega)
  have sc8' : ∀ v, RiscvZkvm.Rv64.noCodeAt (M.setMem (top + cO + BitVec.ofNat 64 (16 * (j % 320))) v)
      (top + cO + BitVec.ofNat 64 (16 * (j % 320)) + 8#64) 8 = true := fun v =>
    (stk_ok hW (by rw [MachineState.code_setMem]; exact hK.2.2.2) (by rw [hck.2]; omega) (by rw [hck.2]; omega)).2
  have hgk := toNat_g (top := top) (by omega) (k := j) hj.le
  have sg0 := stk_ok hW hK.2.2.2 (a := top + gO + BitVec.ofNat 64 (16 * j)) (by rw [hgk.1]; omega)
    (by rw [hgk.1]; omega)
  have sg8 := stk_ok hW hK.2.2.2 (a := top + gO + BitVec.ofNat 64 (16 * j) + 8#64) (by rw [hgk.2]; omega)
    (by rw [hgk.2]; omega)
  obtain ⟨cv0, cv8⟩ := hc (j % 320) hjm
  obtain ⟨gv0, gv8⟩ := hg j hj
  obtain ⟨hK', hg', hc'⟩ := cmem hlim hj hK hg hc
  rv_introT hR
  rv_symTH hp stop [164, 200] with [hlim]
  all_goals try rw [cols_addr _ hj]
  all_goals try rw [cols_addr8 _ hj]
  all_goals try first
    | with_reducible exact sc0.1 | with_reducible exact sc0.2 | with_reducible exact sc8.1
    | with_reducible exact sc8' _
    | (rw [hck.1]; omega) | (rw [hck.2]; omega)
  all_goals rw [cv0, cv8, gv0, gv8]
  all_goals obtain ⟨-, b8, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩ := hB
  · have hj1 : j + 1 < 1600 := by
      by_contra hn
      exact hc (by rw [show j = 1599 by omega]; rfl)
    refine k164 hj1 _ _ ⟨⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18]; exact b18,
      by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20,
      by rw [Tactic.rf_get_x21]; exact b21, by rw [Tactic.rf_get_x22]; exact b22,
      by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
      by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26,
      by rw [Tactic.rf_get_x27]; exact b27⟩, by rw [Tactic.rf_get_x10]; bvn,
      by rw [Tactic.rf_get_x9]; exact ofs_eq1 _ (by omega), by rw [Tactic.rf_get_x11]; exact ofs_eq _ (by omega),
      by rw [Tactic.rf_get_x12]; exact ofs_eq _ (by omega), rfl, rfl, rfl⟩ hK' hg' hc'
  · have hj1 : j + 1 = 1600 := by
      have := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
    refine k200 hj1 _ _ ⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18]; exact b18,
      by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20,
      by rw [Tactic.rf_get_x21]; exact b21, by rw [Tactic.rf_get_x22]; exact b22,
      by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
      by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26,
      by rw [Tactic.rf_get_x27]; exact b27⟩ hK' hg' (by rw [← hj1]; exact hc')

/-- **The column sums' loop**, from its head at position `0` to label 100 with every sum. -/
theorem cols (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {ws : List E} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hW : WindowsH env top m) (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat)
    (htal : top.toNat % 16 = 0)
    (k200 : ∀ R' M', RegsB top regs R' → KS env ret top regs m M' →
      PairsAt M' (top + gO) (gF ws) 1600 → PairsAt M' (top + cO) (colsF ws 1600) 320 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R', M'⟩) :
    ∀ n j R M, j + n + 1 = 1600 → RegsC top regs R j → KS env ret top regs m M →
      PairsAt M (top + gO) (gF ws) 1600 → PairsAt M (top + cO) (colsF ws j) 320 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 164, ret, top⟩ :: rest, R, M⟩ := by
  intro n
  induction n with
  | zero =>
    intro j R M h hR hK hg hc
    exact cstep env p i L hp hW hlim htal (by omega) hR hK hg hc (fun h' => absurd h' (by omega)) (fun _ => k200)
  | succ n ih =>
    intro j R M h hR hK hg hc
    exact cstep env p i L hp hW hlim htal (by omega) hR hK hg hc
      (fun _ R' M' hR' hK' hg' hc' => ih (j + 1) R' M' (by omega) hR' hK' hg' hc')
      (fun _ => k200)

end Rv64mc.ProofF.Keccak.LinearTranspose

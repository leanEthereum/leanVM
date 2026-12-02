/-
  Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Out

  `linear_transpose`'s last loop, the result: from its head (label 161, index 322), position `j` of the buffer at
  `P` is `g[j] + columns[(x + 1) % 5][z] + columns[(x + 4) % 5][(z + 1) % 64]` (`x = j / 64 % 5` by a
  multiplication, the two rows by masks), to the head at `j + 1` or label 170 (index 340) after the last.

  ## Main definitions

  * `outF`

  ## Main results

  * `rstep`
-/

import Rv64mcFaithful.ProofF.Keccak.LinearTranspose.Alloc

namespace Rv64mc.ProofF.Keccak.LinearTranspose

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.GenF.Verifier.Keccak.LinearTransposeE (Link tmpl)
open Rv64mc.Proof.Keccak (PairsAt)
open Rv64mc.Proof.Keccak.LinearTranspose (gF colsF outE outE_limbs xval)
open Rv64mc.Proof.Runtime.SavedT (Saved)

/-- **A store into the result's block keeps `KH`**: the block is in use, apart from the blocks in use at entry and
from the holes, in the heap. -/
theorem KH.set {env : EnvH} {live own : List Hole} {τ : Nat} {ret top : Word} {regs : Reg → Word}
    {m M : MachineState} {P x v : Word} (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat)
    (hK : KH env live own τ ret top regs m P M) (hlo : P.toNat ≤ x.toNat) (hhi : x.toNat < P.toNat + ltP) :
    KH env live own τ ret top regs m P (M.setMem x v) := by
  obtain ⟨hs, hf, hst, hc, ⟨h', hA, hhi'⟩, hfr, hb, he, h8⟩ := hK
  have hlay := env.layout
  have hss := env.stat_le_stack
  have hD : ∀ b ∈ live, Disj ⟨P.toNat, ltP⟩ b :=
    (List.pairwise_cons.1 (List.pairwise_append.1 hA.1.2.2.1.disj).2.1).1
  have hmem : (⟨P.toNat, ltP⟩ : Hole).Mem x.toNat := by simp only [Hole.Mem, Hole.stop]; omega
  refine ⟨Saved.keep (by omega) (fun a h1 _ => MachineState.getMem_setMem_ne fun e => by rw [e] at h1; omega)
    slots6 hs, hf.setMem (HeapW.free (by omega) (by omega) fun b hb' => (hD b hb').not_mem hmem),
    env.static_frame M _ (fun a h1 _ => MachineState.getMem_setMem_ne fun e => by rw [e] at h1; omega) hst,
    by rw [MachineState.code_setMem]; exact hc, ⟨h', ?_, hhi'⟩, hfr, hb, he, h8⟩
  refine allocAt_keep' hA (W := fun a => a = x) (FrameW.setMem (FrameW.refl _ _) rfl) fun a ha => ?_
  subst ha
  have := env.alloc_ok; unfold AllocEnv.Ok at this
  exact ⟨by omega, fun g hg hgm => (Canon.hole_live hA.1.2.2.1 hg (List.mem_cons_self ..)).not_mem hgm hmem⟩

theorem xnz {x : Nat} (h : ¬ BitVec.ofNat 64 x = 0#64) : x ≠ 0 := fun e => h (by subst e; rfl)

theorem succ_lt {j : Nat} (hj : j < 1600) (h : ¬ BitVec.ofNat 64 j + 1#64 = 1600#64) : j + 1 < 1600 := by
  by_contra hn
  exact h (by rw [show j = 1599 by omega]; rfl)

theorem succ_eq {j : Nat} (hj : j < 1600) (h : BitVec.ofNat 64 j + 1#64 = 1600#64) : j + 1 = 1600 := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  omega

theorem xz {x : Nat} (hx : x < 5) : BitVec.ofNat 64 x = 0#64 → x = 0 := fun h => by
  have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega

/-- The row `(x + 1) % 5`'s offset, as the code masks it. -/
theorem maskA : ∀ x, x < 5 → ((BitVec.ofNat 64 x + 1#64) <<< 10 &&&
    BinOp.ult.eval (BitVec.ofNat 64 x + 18446744073709551612#64) 1#64 <<< 4 + 18446744073709551600#64) =
    BitVec.ofNat 64 (1024 * ((x + 1) % 5)) := by decide +kernel

/-- The row `(x + 4) % 5`'s offset for `x ≠ 0`. -/
theorem rowB : ∀ x, x < 5 → x ≠ 0 → BitVec.ofNat 64 x <<< 10 + 18446744073709550592#64 =
    BitVec.ofNat 64 (1024 * ((x + 4) % 5)) := by decide +kernel

theorem colA (T : Word) (j a : Nat) :
    T + (BitVec.ofNat 64 j &&& 63#64) <<< 4 + BitVec.ofNat 64 (1024 * a) =
      T + BitVec.ofNat 64 (16 * (64 * a + j % 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and]
  rw [show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem colB (T : Word) (j b : Nat) :
    T + BitVec.ofNat 64 (1024 * b) + (BitVec.ofNat 64 j + 1#64 &&& 63#64) <<< 4 =
      T + BitVec.ofNat 64 (16 * (64 * b + (j + 1) % 64)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_and]
  rw [show (63 : Nat) % 2 ^ 64 = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem colB0 (top w : Word) : top + 18446744073709550520#64 + w = top + cO + BitVec.ofNat 64 (1024 * 4) + w := by
  rw [BitVec.add_assoc top cO]; rfl

/-- **One position of the result on memory**: its two stores into the result's block. -/
theorem rmem {env : EnvH} {live own : List Hole} {τ : Nat} {ret top : Word} {regs : Reg → Word}
    {m M : MachineState} {P : Word} {ws : List E} {j : Nat} (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat)
    (hj : j < 1600) (hK : KH env live own τ ret top regs m P M) (hg : PairsAt M (top + gO) (gF ws) 1600)
    (hcols : PairsAt M (top + cO) (colsF ws 1600) 320) (ho : PairsAt M P (fun k => Model.limbs (outE ws k)) j) :
    let M' := (M.setMem (P + BitVec.ofNat 64 (16 * j)) (Model.limbs (outE ws j)).1).setMem
      (P + BitVec.ofNat 64 (16 * j) + 8#64) (Model.limbs (outE ws j)).2
    KH env live own τ ret top regs m P M' ∧ PairsAt M' (top + gO) (gF ws) 1600 ∧
      PairsAt M' (top + cO) (colsF ws 1600) 320 ∧ PairsAt M' P (fun k => Model.limbs (outE ws k)) (j + 1) := by
  intro M'
  have hPt := hK.2.2.2.2.2.2.2.1
  have hlay := env.layout
  have hss := env.stat_le_stack
  rw [ltP_eq] at hPt
  have e0 : (P + BitVec.ofNat 64 (16 * j)).toNat = P.toNat + 16 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have e8 : (P + BitVec.ofNat 64 (16 * j) + 8#64).toNat = P.toNat + 16 * j + 8 := by
    rw [BitVec.toNat_add, e0]; simp only [BitVec.toNat_ofNat]; omega
  have hgo : (top + gO).toNat = top.toNat - 30792 := toNat_off rfl (by omega)
  have hco : (top + cO).toNat = top.toNat - 5192 := toNat_off rfl (by omega)
  refine ⟨(hK.set hlim (by rw [e0]; omega) (by rw [e0, ltP_eq]; omega)).set hlim (by rw [e8]; omega)
    (by rw [e8, ltP_eq]; omega), ?_, ?_, ho.push (by omega)⟩
  · exact (hg.store_out (by rw [hgo]; omega) (.inl (by rw [e0, hgo]; omega))).store_out (by rw [hgo]; omega)
      (.inl (by rw [e8, hgo]; omega))
  · exact (hcols.store_out (by rw [hco]; omega) (.inl (by rw [e0, hco]; omega))).store_out (by rw [hco]; omega)
      (.inl (by rw [e8, hco]; omega))

/-- Position `j`'s limbs, from `g` and the two column sums in the code's order. -/
theorem outv (ws : List E) {j : Nat} :
    (colsF ws 1600 (64 * ((j / 64 % 5 + 1) % 5) + j % 64)).1 ^^^ (gF ws j).1 ^^^
        (colsF ws 1600 (64 * ((j / 64 % 5 + 4) % 5) + (j + 1) % 64)).1 = (Model.limbs (outE ws j)).1 ∧
      (colsF ws 1600 (64 * ((j / 64 % 5 + 1) % 5) + j % 64)).2 ^^^ (gF ws j).2 ^^^
        (colsF ws 1600 (64 * ((j / 64 % 5 + 4) % 5) + (j + 1) % 64)).2 = (Model.limbs (outE ws j)).2 := by
  have ea : 16 * (64 * ((j / 64 % 5 + 1) % 5) + j % 64) / 16 = 64 * ((j / 64 % 5 + 1) % 5) + j % 64 :=
    Nat.mul_div_cancel_left _ (by decide)
  have eb : 16 * (64 * ((j / 64 % 5 + 4) % 5) + (j + 1) % 64) / 16 =
      64 * ((j / 64 % 5 + 4) % 5) + (j + 1) % 64 := Nat.mul_div_cancel_left _ (by decide)
  obtain ⟨h1, h2⟩ := outE_limbs ws (j := j) (a := 16 * (64 * ((j / 64 % 5 + 1) % 5) + j % 64))
    (b := 16 * (64 * ((j / 64 % 5 + 4) % 5) + (j + 1) % 64)) ea (by rw [eb]; omega)
  rw [ea, eb] at h1 h2
  exact ⟨h1, h2⟩

-- one executor run over both rows' paths, each to the next head and to the exit
set_option maxHeartbeats 1400000 in
set_option rv_sym.heap true in
/-- **One position of the result** (label 161): `g[j]` and two column sums, stored at `P + 16 j`, to the head at
`j + 1` or label 170 after the last. -/
theorem rstep (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {ws : List E} {live own : List Hole} {τ : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hW : WindowsH env top m)
    (hlim : env.stackLimit.toNat + 30816 ≤ top.toNat) (htal : top.toNat % 16 = 0) {P : Word} {j : Nat}
    (hj : j < 1600) {R : Reg → Word} {M : MachineState} (hR : RegsR top regs R P j)
    (hK : KH env live own τ ret top regs m P M) (hg : PairsAt M (top + gO) (gF ws) 1600)
    (hcols : PairsAt M (top + cO) (colsF ws 1600) 320) (ho : PairsAt M P (fun k => Model.limbs (outE ws k)) j)
    (k322 : j + 1 < 1600 → ∀ R' M', RegsR top regs R' P (j + 1) → KH env live own τ ret top regs m P M' →
      PairsAt M' (top + gO) (gF ws) 1600 → PairsAt M' (top + cO) (colsF ws 1600) 320 →
      PairsAt M' P (fun k => Model.limbs (outE ws k)) (j + 1) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 322, ret, top⟩ :: rest, R', M'⟩)
    (k340 : j + 1 = 1600 → ∀ R' M', RegsB top regs R' → R' .x10 = P → KH env live own τ ret top regs m P M' →
      PairsAt M' P (fun k => Model.limbs (outE ws k)) 1600 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 340, ret, top⟩ :: rest, R', M'⟩) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 322, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hB, h10, h11, h12, h13, h14, h15, h16⟩ := hR
  have hR := And.intro hB.1 (And.intro h10 (And.intro h11 (And.intro h12 (And.intro h13 (And.intro h14
    (And.intro h15 h16))))))
  have hx5 : j / 64 % 5 < 5 := Nat.mod_lt _ (by decide)
  have hkA : 64 * ((j / 64 % 5 + 1) % 5) + j % 64 < 320 := by omega
  have hkB : 64 * ((j / 64 % 5 + 4) % 5) + (j + 1) % 64 < 320 := by omega
  have htl := hW.top_le
  -- the result's words: in the heap, in a window
  have hP : True → (P + BitVec.ofNat 64 (16 * j)).toNat = P.toNat + 16 * j ∧
      (P + BitVec.ofNat 64 (16 * j) + 8#64).toNat = P.toNat + 16 * j + 8 ∧
      inWindow (P + BitVec.ofNat 64 (16 * j)) 8 = true ∧ inWindow (P + BitVec.ofNat 64 (16 * j) + 8#64) 8 = true ∧
      WindowsH env top M ∧ P.toNat % 8 = 0 := fun _ => by
    have hPt := hK.2.2.2.2.2.2.2.1
    have hPb := hK.2.2.2.2.2.2.1
    have hP8 := hK.2.2.2.2.2.2.2.2
    rw [ltP_eq] at hPt
    have hWf := hW.winFacts
    unfold WinFacts at hWf
    have e0 : (P + BitVec.ofNat 64 (16 * j)).toNat = P.toNat + 16 * j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have e8 : (P + BitVec.ofNat 64 (16 * j) + 8#64).toNat = P.toNat + 16 * j + 8 := by
      rw [BitVec.toNat_add, e0]; simp only [BitVec.toNat_ofNat]; omega
    exact ⟨e0, e8, inWindow_iff.2 (.inl ⟨by rw [e0]; omega, by rw [e0]; omega⟩),
      inWindow_iff.2 (.inl ⟨by rw [e8]; omega, by rw [e8]; omega⟩), hW.after hK.2.2.2.1, hP8⟩
  -- the step's facts, hidden from the executor's closers
  have hF : True → _ := fun _ => And.intro (hcols _ hkA) (And.intro (hcols _ hkB) (And.intro (hg j hj)
    (And.intro (rmem hlim hj hK hg hcols ho) (And.intro (toNat_c (top := top) (by omega) hkA.le)
      (And.intro (toNat_c (top := top) (by omega) hkB.le) (toNat_g (top := top) (by omega) hj.le))))))
  rv_introT hR
  rv_symTH hp stop [322, 340] through [256, 258] with [hlim]
  all_goals
    obtain ⟨⟨cA0, cA8⟩, ⟨cB0, cB8⟩, ⟨g0, g8⟩, ⟨hK', hg', hc', ho'⟩, hck, hcb, hgk⟩ := hF trivial
    obtain ⟨pe0, pe8, pw0, pw8, hWM, hP8⟩ := hP trivial
    try rw [xval hj]
    try rw [xval hj] at hc_1
    try rw [xval hj] at hc
    try rw [maskA _ hx5]
    try rw [rowB _ hx5 (xnz hc)]
    try rw [rowB _ hx5 (xnz hc_1)]
    try rw [colB0, show (1024 * 4 : Nat) = 1024 * ((j / 64 % 5 + 4) % 5) by rw [xz hx5 hc]]
    try rw [colB0, show (1024 * 4 : Nat) = 1024 * ((j / 64 % 5 + 4) % 5) by rw [xz hx5 hc_1]]
    try rw [colA]
    try rw [colB]
  -- the windows and alignments of the step's accesses
  all_goals try first
    | exact (stk_ok hW hK.2.2.2.1 (by rw [hgk.1]; omega) (by rw [hgk.1]; omega)).1
    | exact (stk_ok hW hK.2.2.2.1 (by rw [hgk.2]; omega) (by rw [hgk.2]; omega)).1
    | exact (stk_ok hW hK.2.2.2.1 (by rw [hck.1]; omega) (by rw [hck.1]; omega)).1
    | exact (stk_ok hW hK.2.2.2.1 (by rw [hck.2]; omega) (by rw [hck.2]; omega)).1
    | exact (stk_ok hW hK.2.2.2.1 (by rw [hcb.1]; omega) (by rw [hcb.1]; omega)).1
    | exact (stk_ok hW hK.2.2.2.1 (by rw [hcb.2]; omega) (by rw [hcb.2]; omega)).1
    | (rw [hgk.1]; omega) | (rw [hgk.2]; omega) | (rw [hck.1]; omega) | (rw [hck.2]; omega)
    | (rw [hcb.1]; omega) | (rw [hcb.2]; omega)
    | (rw [pe0]; omega) | (rw [pe8]; omega)
    | exact pw0 | exact pw8 | exact (hWM.noCodeAt pw0 (by decide))
    | exact ((hW.after (by rw [MachineState.code_setMem]; exact hK.2.2.2.1)).noCodeAt pw8 (by decide))
  -- the result's position and the continuations
  all_goals
    rw [cA0, cA8, cB0, cB8, g0, g8, (outv ws).1, (outv ws).2]
    obtain ⟨-, b8, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27⟩ := hB
  all_goals first
    | exact k322 (succ_lt hj hc) _ _ ⟨⟨rfl, by rw [Tactic.rf_get_x8]; exact b8,
        by rw [Tactic.rf_get_x18]; exact b18,
        by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20,
        by rw [Tactic.rf_get_x21]; exact b21, by rw [Tactic.rf_get_x22]; exact b22,
        by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
        by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26,
        by rw [Tactic.rf_get_x27]; exact b27⟩, rfl, rfl,
        by rw [Tactic.rf_get_x12]; exact ofs_eq _ (by omega), by rw [Tactic.rf_get_x13]; exact ofs_eq _ (by omega),
        rfl, rfl, by rw [Tactic.rf_get_x16]; bvn⟩ hK' hg' hc' ho'
    | exact k340 (succ_eq hj hc) _ _ ⟨rfl, by rw [Tactic.rf_get_x8]; exact b8, by rw [Tactic.rf_get_x18]; exact b18,
        by rw [Tactic.rf_get_x19]; exact b19, by rw [Tactic.rf_get_x20]; exact b20,
        by rw [Tactic.rf_get_x21]; exact b21, by rw [Tactic.rf_get_x22]; exact b22,
        by rw [Tactic.rf_get_x23]; exact b23, by rw [Tactic.rf_get_x24]; exact b24,
        by rw [Tactic.rf_get_x25]; exact b25, by rw [Tactic.rf_get_x26]; exact b26,
        by rw [Tactic.rf_get_x27]; exact b27⟩ rfl hK' (by rw [← succ_eq hj hc]; exact ho')

end Rv64mc.ProofF.Keccak.LinearTranspose

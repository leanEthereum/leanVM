/-
  Rv64mc.Proof.WalkT.S7sA

  The first pieces of `S7` from `I541s` (template labels 541 to 585): `S7A`'s `pa0`, `pa1`, `pa2` with `H5` of the
  column claims' buffer in place of `FreshC`. Across the frame stores (labels 554 to 558) `H5` is kept by `H5.keep`
  (the memory `Rl` to the one before); across `grow_one` it moves to the new buffer by `H5.reloc` (the new buffer at
  or above the old `NEXT`, every word below it kept); the push uses `push_okS`.

  ## Main results

  * `pa0s`, `pa1s`, `pa2s`
-/

import Rv64mc.Proof.WalkT.S7sDefs
import Rv64mc.Proof.WalkT.S7A

namespace Rv64mc.Proof.WalkT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Bus.GkrT (VecOk vecOk_of)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `st7` at a frame word `top + c`. -/
local macro "st7m" a:term:max v:term:max : term =>
  `(st7 (a := $a) (v := $v) hB hO hR hC hlim (by tn) (by tn) (by tn) (by tn))

/-- **Labels 541 to 559**: the keccak result's tag; an `Err` into the result and `X192`, else its words into the
    frame, `J559s`. -/
theorem pa0s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : Part env p i need 1082 I541s [(1118, J559s), (384, X192)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g559 : Goes env p i Q ret top rest regs m 1118 J559s := houts (1118, J559s) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hres, h70⟩, h0, hH⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hwS := hC.wS
  have haS := hC.aS
  have hhS := hC.hS
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hwS
  simp only [Layouts.ResultSummary.byteSize] at hwS
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hLS (And.intro hW3 (And.intro hCl hres)))))
  clear hB hO hLS hW3 hCl hres
  rv_introT hR'
  rv_symT hp stop [1118, 384] with [hlim]
  · obtain ⟨hB, -, hL, h3, -⟩ := hX.down
    exact g192 _ _ (x192_out hB hL h3 hC hlim rfl)
  · obtain ⟨hB, hO, hL, h3, hCl, hres⟩ := hX.down
    obtain ⟨v0, v24, v48⟩ := hres hc
    have hR : R7 env top regs M (R .x22) := by rw [h22]; exact ⟨hL, h3, hCl⟩
    obtain ⟨hB, hO, hR, n1⟩ := st7m (top + 18446744073709551424#64) (M.getMem (top + 18446744073709551112#64))
    obtain ⟨hB, hO, hR, n2⟩ := st7m (top + 18446744073709551432#64) (M.getMem (top + 18446744073709551120#64))
    obtain ⟨hB, hO, hR, n3⟩ := st7m (top + 18446744073709551440#64) (M.getMem (top + 18446744073709551056#64))
    obtain ⟨hB, hO, hR, n4⟩ := st7m (top + 18446744073709551448#64) (M.getMem (top + 18446744073709551064#64))
    obtain ⟨hB, hO, hR, n5⟩ := st7m (top + 18446744073709551456#64) (M.getMem (top + 18446744073709551072#64))
    have hn5 : (env.next M).toNat ≤ (env.next (((((M.setMem (top + 18446744073709551424#64)
        (M.getMem (top + 18446744073709551112#64))).setMem (top + 18446744073709551432#64)
        (M.getMem (top + 18446744073709551120#64))).setMem (top + 18446744073709551440#64)
        (M.getMem (top + 18446744073709551056#64))).setMem (top + 18446744073709551448#64)
        (M.getMem (top + 18446744073709551064#64))).setMem (top + 18446744073709551456#64)
        (M.getMem (top + 18446744073709551072#64)))).toNat := by rw [n5, n4, n3, n2, n1]
    have o0 := (vecOk_of v0).mono hn5
    have o24 := (vecOk_of v24).mono hn5
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at o0 o24
    refine g559 _ _ ⟨⟨rfl, rfl, hB, hO⟩, hR, by rw [h22]; exact h0, ?_, ?_, rfl, ?_, ⟨_, o24⟩, fun h25 => ?_⟩
    · simp (disch := decide) only [rd_ne]
      refine hH.keep (Rl.of (by rw [n5, n4, n3, n2, n1]) (fun b hb _ => ?_) (fun b hb => ?_) (fun b hb => ?_)) <;>
        rw [MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne,
          MachineState.getMem_setMem_ne, MachineState.getMem_setMem_ne] <;>
        exact Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    · refine (h22.trans h70).trans ?_
      simp (disch := decide) only [rd_ne]
    · simp (disch := decide) only [rd_ne, rd_eq]
      exact o0
    · simp only [BitVec.add_assoc, BitVec.reduceAdd] at v48
      have o48 := (vecOk_of (v48 h25)).mono hn5
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at o48
      simp (disch := decide) only [rd_ne, rd_eq]
      exact o48

/-- **Labels 559 to 569**: the outputs' claim `None` to `J585`; else `grow_one` when the claims are full, then
    `J569s`. -/
theorem pa1s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG) :
    Part env p i need 1118 J559s [(1138, J569s), (1170, J585)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g569 : Goes env p i Q ret top rest regs m 1138 J569s := houts (1138, J569s) (by simp)
  have g585 : Goes env p i Q ret top rest regs m 1170 J585 := houts (1170, J585) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hH, h70, h14, hpt, hs, h25⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x14 = 18446744073709551615#64 := ⟨hR, h14⟩
  clear hR h14
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hgo' := go_sealed (ret := ret) hgo hC hlim htop hal
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt (And.intro hs h25)))))
  clear hB hO hR7 hpt hs h25
  rv_introT hR'
  rv_symT hp stop [1138, 1170] with [hL, hlim] using [hgo']
  · obtain ⟨hB, hO, hR7, hpt, hs, -⟩ := hX.down
    exact g585 _ _ ⟨⟨rfl, hR8, hB, hO⟩, hR7, h0, hpt, hs⟩
  · obtain ⟨hB, hO, hR7, hpt, hs, h25⟩ := hX.down
    have hle := hR7.2.2.2.1
    exact g569 _ _ ⟨⟨rfl, hR8, hB, hO⟩, hR7, Nat.lt_of_le_of_ne hle fun e => hc (BitVec.eq_of_toNat_eq e), hH,
      h70, hpt, hs, h25 hc_1⟩
  · obtain ⟨hB, hO, hR7, -⟩ := hX.down
    unfold GoPre
    exact ⟨rfl, rfl, hB, hO, hR7, hc⟩
  · obtain ⟨hB0, -, -, hpt, ⟨c, hs⟩, h25⟩ := hX.down
    have hmM : (env.next m).toNat ≤ (env.next M).toNat := hB0.1.1.1
    unfold GoPost at hret1_16
    obtain ⟨bB, bO, bR, blt, bn, bfr, bnx, bk⟩ := hret1_16
    have k : ∀ c : Word, c ≠ 18446744073709551320#64 → c ≠ 18446744073709551328#64 →
        top.toNat - 1264 ≤ (top + c).toNat → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c h1 h2 h3 => bk _ h3 (off_ne h1) (off_ne h2)
    have k70 := k 18446744073709550464#64 (by decide) (by decide) (by tn)
    have k430 := k 18446744073709551424#64 (by decide) (by decide) (by tn)
    have k438 := k 18446744073709551432#64 (by decide) (by decide) (by tn)
    have k440 := k 18446744073709551440#64 (by decide) (by decide) (by tn)
    have k448 := k 18446744073709551448#64 (by decide) (by decide) (by tn)
    have k450 := k 18446744073709551456#64 (by decide) (by decide) (by tn)
    have nb : ∀ b : Word, b.toNat < top.toNat - 560 →
        b ≠ top + 18446744073709551320#64 ∧ b ≠ top + 18446744073709551328#64 := fun b hb =>
      ⟨Tactic.ne_of_toNat (by tn), Tactic.ne_of_toNat (by tn)⟩
    have nt : ∀ b : Word, top.toNat ≤ b.toNat →
        b ≠ top + 18446744073709551320#64 ∧ b ≠ top + 18446744073709551328#64 := fun b hb =>
      ⟨Tactic.ne_of_toNat (by tn), Tactic.ne_of_toNat (by tn)⟩
    have hf' : H5 env top regs m m1 (m1.getMem (top + 18446744073709551320#64))
        (m1.getMem (top + 18446744073709551328#64)) :=
      hH.reloc hmM bfr bn bnx (fun b hb' => bk b (by omega) (nt b hb').1 (nt b hb').2)
        fun b hb' => by
          have hb2 : top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 560 := by
            rcases hb' with h | h | h
            · exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.sub_le_sub_left (by decide) _)⟩
            · exact ⟨(Nat.sub_le_sub_left (by decide) _).trans h.1,
                Nat.lt_of_lt_of_le h.2 (Nat.sub_le_sub_left (by decide) _)⟩
            · exact ⟨(Nat.sub_le_sub_left (by decide) _).trans h.1, h.2⟩
          exact bk b ((Nat.sub_le_sub_left (by decide) _).trans hb2.1) (nb b hb2.2).1 (nb b hb2.2).2
    refine g569 _ _ ⟨⟨rfl, hR8, bB, bO⟩, bR, blt, hf', by rw [k70]; exact h70, ?_, ⟨c, hs.mono bn⟩, ?_⟩
    · rw [k440, k448, k450]; exact hpt.mono bn
    · rw [k430, k438]; exact (h25 hc_1).mono bn

/-- **Labels 569 to 585**: the outputs' claim pushed at the count, which becomes one more, `J585`. -/
theorem pa2s (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : Part env p i need 1138 J569s [(1170, J585)] := by
  intro Q ret top rest regs m hstop hstk hal hW h2 hC houts R M hI
  have g585 : Goes env p i Q ret top rest regs m 1170 J585 := houts (1170, J585) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨hR, hR8, hB, hO⟩, hR7, hlt, hH, h70, hpt, hs, h25⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt (And.intro hs h25)))))
  clear hB hO hpt hs h25
  rv_introT hR'
  have hb := hR7.2.2.1
  have hc48 := hR7.2.2.2.2.1
  have hw := fun {k : Nat} (hk : k ≤ 40) (hk8 : k % 8 = 0) => push_w (n := R .x22) hb hlt hc48 hnx hW' hk hk8
  have w0 := hw (k := 0) (by omega) (by omega)
  simp only [BitVec.add_zero] at w0
  have hP := PLift.up (And.intro w0 (fun {k : Nat} (hk : k ≤ 40) (hk8 : k % 8 = 0) => hw hk hk8))
  clear hR7 hw w0
  rv_symT hp stop [1170] with [hlim]
  · exact hP.down.1.1
  · exact hP.down.1.2
  · exact (hP.down.2 (k := 8) (by omega) (by omega)).1
  · exact (hP.down.2 (k := 8) (by omega) (by omega)).2
  · exact (hP.down.2 (k := 16) (by omega) (by omega)).1
  · exact (hP.down.2 (k := 16) (by omega) (by omega)).2
  · exact (hP.down.2 (k := 24) (by omega) (by omega)).1
  · exact (hP.down.2 (k := 24) (by omega) (by omega)).2
  · exact (hP.down.2 (k := 32) (by omega) (by omega)).1
  · exact (hP.down.2 (k := 32) (by omega) (by omega)).2
  · exact (hP.down.2 (k := 40) (by omega) (by omega)).1
  · exact (hP.down.2 (k := 40) (by omega) (by omega)).2
  · obtain ⟨hB, hO, hR7, hpt, hs, h25⟩ := hX.down
    obtain ⟨bB, bO, bR, bne, beq, bpt, bs⟩ := push_okS (v23 := R .x23) (v24 := R .x24) hB hR7 hlt hH h70 hpt hs h25
      hC hlim htop
    rw [← beq] at bR bne
    apply g585
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rfl
    · exact hR8
    · exact bB
    · exact bO
    · exact bR
    · exact bne
    · exact bpt
    · exact bs

end Rv64mc.Proof.WalkT

/-
  Rv64mc.Proof.WalkC.S7EC

  The third sub-part of `walk`'s combined part `S7E` (template labels 569 to 585, `pa2E`): `WalkB.pa2X`'s run from
  `J569E`, the outputs' claim pushed at the claims' length. Its memory facts are `push_sep`'s, the six words the
  run stores being the openings' (`Regs559`); `f585_push` gives `F585` with the length one more.

  ## Main results

  * `f585_push`, `pa2E`
-/

import Rv64mc.Proof.WalkC.S7EB

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM R7 K H5 push6 push_w push_okS mul48')
open Rv64mc.Proof.WalkW (Gh FrF CCs slot)
open Rv64mc.Proof.WalkB (J569X J585X push_b7)
open Rv64mc.Spec.Keccak.VerifyKeccak (OpeningsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`F585` after the push** of the outputs' claim at the length `s6` (`J569E`'s facts at `M`), the length one
    more. -/
theorem f585_push {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top : Word}
    {regs R : Reg → Word} {m M : MachineState} (hC : Ctx env top regs m)
    (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m) (hB : BaseM env ret top regs m M)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hR7 : R7 env top regs M (R .x22))
    (hlt : (R .x22).toNat < (M.getMem (top + 18446744073709551320#64)).toNat)
    (hH : H5 env top regs m M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)))
    (hFS : F541S env bc pi pf top M) (hRg : Regs559 top R M) (hn25 : R .x25 ≠ 18446744073709551615#64)
    {R' : Reg → Word} (hx : R' .x22 = R .x22 + 1#64) :
    F585 env bc pi pf top R'
      (push6 M (M.getMem (top + 18446744073709551328#64) + (R .x22 <<< 5 + R .x22 <<< 4)) (R .x25)
        (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 (R .x23)
        (R .x24)) := by
  have hlay := env.layout
  obtain ⟨g, bus, claims, o, ks, tk, ⟨hRn, hT⟩, hG, -, -, hOp, hRob, hAp⟩ := hFS
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hRg
  have s48 : slot top + 48#64 = top + 18446744073709551104#64 := by
    unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have s56 : slot top + 56#64 = top + 18446744073709551112#64 := by
    unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have s64 : slot top + 64#64 = top + 18446744073709551120#64 := by
    unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have s72 : slot top + 72#64 = top + 18446744073709551128#64 := by
    unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have s80 : slot top + 80#64 = top + 18446744073709551136#64 := by
    unfold slot; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have s48' : slot top + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs = top + 18446744073709551104#64 := s48
  obtain ⟨pt, w, hout⟩ : ∃ pt w, o.outputs = some (pt, w) := by
    have o3 := hOp.2.2
    revert o3
    cases o.outputs with
    | none => intro o3; rw [s48'] at o3; exact absurd (r1.trans o3) hn25
    | some pw => intro _; exact ⟨pw.1, pw.2, rfl⟩
  have hcl := hR7.2.2
  have hl6 : (R .x22).toNat = (M.getMem (top + 18446744073709551336#64)).toNat := by rw [r6]
  have hc48 := hcl.2.2.1
  have hlv : (M.getMem (top + 18446744073709551328#64)).toNat + 48 * (M.getMem (top + 18446744073709551320#64)).toNat
      ≤ (env.next M).toNat := by
    rcases hcl.1 with h0 | ⟨-, hl, -⟩
    · omega
    · unfold Env.Live at hl; omega
  have hq0 := hH.1.resolve_left (by omega)
  obtain ⟨T, F, C, O⟩ := push_sep hC hAl hB hlim hT hOp hRob hAp hout (by omega) hlv hq0
  rw [s48, s56, s64, s72, s80, ← r1, ← r4, ← r5, ← r2, ← r3] at T F C O
  have ea : M.getMem (top + 18446744073709551328#64) + (R .x22 <<< 5 + R .x22 <<< 4) =
      M.getMem (top + 18446744073709551328#64) +
        BitVec.ofNat 64 (48 * (M.getMem (top + 18446744073709551336#64)).toNat) := by
    have e : R .x22 <<< 5 + R .x22 <<< 4 = BitVec.ofNat 64 (48 * (M.getMem (top + 18446744073709551336#64)).toNat) :=
      BitVec.eq_of_toNat_eq (by rw [mul48' (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hl6])
    rw [e]
  rw [ea]
  have hal : (M.getMem (top + 18446744073709551328#64) +
      BitVec.ofNat 64 (48 * (M.getMem (top + 18446744073709551336#64)).toNat)).toNat + 48 < 2 ^ 64 := by
    rw [toNat_add_ofNat (by omega)]; have := env.heapEnd.isLt; have := hB.1.1.2.1; omega
  refine ⟨g, bus, claims, o, ks, tk, ⟨hRn, T⟩, hG, F, ?_, O⟩
  rw [WalkT.push6_get hal (.inr (by
    rw [toNat_add_ofNat (by omega)]; have := hB.1.1.2.1; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
    hx, r6]
  exact C

/-- **`Cp559` after the push** of the outputs' claim into the heap below the frame, `a2`, `a3` kept. -/
theorem cp_push {top q n v0 v1 v2 v3 v4 v5 : Word} {R R' : Reg → Word} {M : MachineState} (h : Cp559 top R M)
    (hq : q.toNat + 48 * n.toNat + 48 ≤ top.toNat - 1264) (hn : 48 * n.toNat < 2 ^ 63) (hlim : 1264 ≤ top.toNat)
    (h12 : R' .x12 = R .x12) (h13 : R' .x13 = R .x13) :
    Cp559 top R' (push6 M (q + (n <<< 5 + n <<< 4)) v0 v1 v2 v3 v4 v5) := by
  have ea : (q + (n <<< 5 + n <<< 4)).toNat = q.toNat + 48 * n.toNat := by
    rw [BitVec.toNat_add, mul48' hn]; exact Nat.mod_eq_of_lt (by omega)
  have g : ∀ c : Word, top.toNat - 1264 ≤ (top + c).toNat →
      (push6 M (q + (n <<< 5 + n <<< 4)) v0 v1 v2 v3 v4 v5).getMem (top + c) = M.getMem (top + c) :=
    fun c hc => WalkT.push6_get (by rw [ea]; omega) (.inr (by rw [ea]; omega))
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [g _ (by tn), g _ (by tn)]; exact c1
  · rw [g _ (by tn), g _ (by tn)]; exact c2
  · rw [g _ (by tn), g _ (by tn)]; exact c3
  · rw [g _ (by tn), h12]; exact c4
  · rw [g _ (by tn), h13]; exact c5

theorem pa2E (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : PartC env p i need 1138 J569E [(1170, J585E)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts R M hI
  have g585 : Goes env p i Q ret top rest regs m 1170 (J585E bc pi pf) := houts (1170, J585E) (by simp)
  clear houts hF
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, hR7, hlt, hH, h70, hpt, hs, h25⟩, h13, hb7⟩, hFS, hRg, hn25, hCp⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt (And.intro hs (And.intro h25
    (And.intro hb7 (And.intro hFS (And.intro hRg (And.intro hn25 hCp))))))))))
  replace hC := fun (_ : True) => hC
  replace hAl := fun (_ : True) => hAl
  replace hH := fun (_ : True) => hH
  clear hB hO hpt hs h25 hb7 hCB hFS hRg hn25 hCp
  rv_introT hR'
  have hb := hR7.2.2.1
  have hc48 := hR7.2.2.2.2.1
  have hw := fun {k : Nat} (hk : k ≤ 40) (hk8 : k % 8 = 0) => WalkT.push_w (n := R .x22) hb hlt hc48 hnx hW' hk hk8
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
  · obtain ⟨hB, hO, hR7, hpt, hs, h25, hb7, hFS, hRg, hn25, hCp⟩ := hX.down
    have hH := hH trivial
    have hbB := push_b7 (v25 := R .x25) (v23 := R .x23) (v24 := R .x24) (hC trivial) hlim hB.2.2.2
      hR7.2.2 (hH.1.resolve_left (by omega)) hlt hnx hb7
    obtain ⟨bB, bO, bR, bne, beq, bpt, bs⟩ := push_okS (v23 := R .x23) (v24 := R .x24) hB hR7 hlt hH h70 hpt hs h25
      (hC trivial) hlim htop
    have hn1 : (R .x22 + 1#64).toNat = (R .x22).toNat + 1 := by
      have := hR7.2.2.2.1; have := hR7.2.2.2.2.1
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have hFP := fun (R' : Reg → Word) (hx : R' .x22 = R .x22 + 1#64) =>
      f585_push (R' := R') (hC trivial) (hAl trivial) hB hlim hR7 hlt hH hFS hRg hn25 hx
    rw [← beq] at bR bne
    apply g585
    refine ⟨⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, h13, ?_⟩, ?_, ?_⟩
    · rfl
    · exact hR8
    · exact bB
    · exact bO
    · exact bR
    · exact bne
    · exact bpt
    · exact bs
    · exact hbB _ (by rw [Tactic.rf_get_x22]; exact (congrArg BitVec.toNat beq).trans hn1)
    · exact hFP _ (by rw [Tactic.rf_get_x22]; exact beq)
    · have hcl := hR7.2.2
      have hc48 := hcl.2.2.1
      have hlv : (M.getMem (top + 18446744073709551328#64)).toNat +
          48 * (M.getMem (top + 18446744073709551320#64)).toNat ≤ (env.next M).toNat := by
        rcases hcl.1 with h0 | ⟨-, hl, -⟩
        · omega
        · unfold Env.Live at hl; omega
      exact cp_push hCp (by have := hB.1.1.2.1; omega) (by omega) (by omega)
        (by rw [Tactic.rf_get_x12]) (by rw [Tactic.rf_get_x13])


/-- **`S7E` to `J585E`** (labels 541 to 585): the Keccak result's words stored, the outputs' claim pushed (`grow_one`
    when full), or its `Err` to `X192C`. -/
theorem s7EA (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat +
          Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut) :
    PartC env p i need 1082 I541E [(1170, J585E), (384, X192C)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts
  have g585 : Goes env p i Q ret top rest regs m 1170 (J585E bc pi pf) := houts (1170, J585E) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 (X192C bc pi pf) := houts (384, X192C) (by simp)
  have q569 := pa2E p i L hp (by omega) bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨g585, fun _ h => nomatch h⟩)
  have q559 := pa1E p i L hp hL hnG hgo bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨q569, List.forall_mem_cons.2 ⟨g585, fun _ h => nomatch h⟩⟩)
  exact pa0E p i L hp (by omega) bc pi pf hstk hal hW h2 hC hCB hAl hF
    (List.forall_mem_cons.2 ⟨q559, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.pa2E' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.pa2E

/-- info: 'Rv64mc.Proof.WalkC.s7EA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.s7EA

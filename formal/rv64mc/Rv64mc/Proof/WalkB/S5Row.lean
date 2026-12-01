/-
  Rv64mc.Proof.WalkB.S5Row

  Row `k`'s reserve and the inner loop's setup in `walk`'s part `S5X` with no abort (template labels 372 to 381 and
  338 to 346), `WalkT.rs` and `WalkT.pi` re-run with `XL5`: `do_reserve_and_handle` (`BoolB1a.doReserveW`'s
  statement) on the claims' header for the row's values, its budget `gaBudget` at most `cR5` (the capacity below the
  length and the values' count, at most `157`), the claims copied into the new buffer (`XL5.grow`); the setup to the
  inner loop's head (`IInvB`) with the row's first column in `s4`.

  ## Main definitions

  * `IInvB`

  ## Main results

  * `ga_le`, `rsB`, `piB`
-/

import Rv64mc.Proof.WalkB.S5Head

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.WalkT (Inv Goes Ctx tr sp St5 Rl H5 RowsS RowI IInv sh48)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`grow_amortized`'s charge for the claims' reserve**: a capacity below the length and the count, at most
    `157`, within `cR5`. -/
theorem ga_le {c l v : Nat} (hc : c < l + v) (hl : l + v ≤ 157) : (2 * c + l + v + 8) * 48 + 7 ≤ cR5 := by
  unfold cR5; omega

/-- **A word of a claim copied by a grow**: element `j` (below the old capacity), offset `o`. -/
theorem grown_word {M m1 : MachineState} {c q c' q' : Word} (hb : BufT env M c q 48) (hb' : BufT env m1 c' q' 48)
    (hcc : c.toNat ≤ c'.toNat)
    (hby : ∀ k, k < c.toNat * 48 → m1.getByte (q' + BitVec.ofNat 64 k) = M.getByte (q + BitVec.ofNat 64 k))
    {j o : Nat} (hj : j < c.toNat) (ho : o + 8 ≤ 48) (ho8 : o % 8 = 0) :
    m1.getMem (q' + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) =
      M.getMem (q + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 o) := by
  rcases hb with h0 | ⟨q1, q2, q3⟩
  · omega
  rcases hb' with h0 | ⟨r1, r2, r3⟩
  · omega
  unfold Env.Live at q2 r2
  have hnM := (env.next M).isLt
  have hnX := (env.next m1).isLt
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Layout.ExtendTrustedT.word_of_grown (C := c.toNat) (fun k hk => hby k hk) q3 r3 (by omega) (by omega)
    (by have : 48 * j + 48 ≤ c.toNat * 48 := by omega
        omega) (by omega)

/-- `grow_amortized`'s charge at the reserve's registers. -/
theorem ga_at {r R : Reg → Word} {M : MachineState} {top : Word} (h10 : r .x10 = top + 18446744073709551320#64)
    (h11 : r .x11 = R .x18) (h12 : r .x12 = R .x24) (h14 : r .x14 = 48#64) :
    Runtime.GrowAmortizedB.gaBudget r M =
      (2 * (M.getMem (top + 18446744073709551320#64)).toNat + (R .x18).toNat + (R .x24).toNat + 8) * 48 + 7 := by
  unfold Runtime.GrowAmortizedB.gaBudget
  rw [h10, h11, h12, h14, Runtime.GrowOne.rvCapAt_eq]
  rfl

/-- **The column claims' reserve with no abort** (labels 372 to 381): `do_reserve_and_handle` for the row's values,
    to label 338 with room for them, one more reserve charged. -/
theorem rsB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR : Nat} (hnR : 1264 + needR ≤ need)
    (hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (Runtime.GrowAmortizedB.GrowPreB env)
      (fun regs m r' m' => Runtime.DoReserveB.DoReservePostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowAmortizedB.gaBudget regs m) GrowOut)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {Ms : MachineState} {c0 q0 rq rn : Word}
    {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc) {k : Nat}
    (gP : Goes env p i Q ret top rest regs m 676
      (RowIB Ms c0 q0 rq rn La k (k + 1) fun c l v => l.toNat + v.toNat ≤ c.toNat)) :
    Goes env p i Q ret top rest regs m 744
      (RowIB Ms c0 q0 rq rn La k k fun c l v => c.toNat < l.toNat + v.toNat) := by
  intro R M ⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, h24, h26, hv, c, q, l, hS, h18, h25, hc8, hd0, hd8, hP⟩,
    h20, hlb, hXL⟩
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  have hst : env.Static M := hS.base.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hS.base.1.1.2.1
  have rc : rvCapAt (top + 18446744073709551320#64) = top + 18446744073709551320#64 := by
    rw [Runtime.GrowOne.rvCapAt_eq]
  have rp : rvPtrAt (top + 18446744073709551320#64) = top + 18446744073709551328#64 := by
    simp only [Runtime.GrowOne.rvPtrAt_eq, BitVec.add_assoc, BitVec.reduceAdd]
  have h48 : (48#64).toNat = 48 := rfl
  have h8' : (8#64).toNat = 8 := rfl
  have hcb := hS.cl.1
  have hc63 := hS.cl.2.2.1
  have hcl := hS.cl.2.1
  have hvn : (R .x24).toNat = Bus.BusBalB.wOf k := by rw [h24]; exact (rowsW_words hSB.rows hk6).2
  rw [hd8] at hlb hXL
  rw [hd0] at hXL
  have hroom : (env.next M).toNat + 1000000 ≤ env.heapEnd.toNat :=
    room5 hXL.nx hSB.nx hCB.fit (by have := wPre5_le (k := k) (by omega); omega) (by omega)
  have hlv : l.toNat + (R .x24).toNat ≤ 157 := by
    rw [hvn]; have := wPre5_succ hk6; have := wPre5_le (k := k + 1) (by omega); omega
  have hP' : c.toNat < l.toNat + (R .x24).toNat := hP
  clear hP
  have hX := PLift.up (And.intro hS hXL)
  clear hS hXL
  rv_introT hR'
  rv_symT hp stop [676] with [hL, hlim] using [hdr]
  all_goals try simp only [rc, rp, hc8, hd0, h48, h8', Layouts.RawVecInner.byteSize]
  all_goals try (first
      | decide
      | (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | (right; rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
      | exact hc63)
  · rcases hcb with h | h
    · exact .inl h
    · exact .inr h.2.1
  · exact hcb
  · rw [h18]; omega
  · rw [h18]; have := wOf_pos hk6; omega
  · rw [ga_at rfl rfl rfl rfl, hc8, h18]
    have := ga_le hP' hlv
    unfold cR5 at this
    omega
  have hga := ga_at (M := M) (r := updReg (Tactic.rf (R .x0) L.s19.hi (top + 18446744073709550352#64) (R .x3)
    (R .x4) (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551320#64) (R .x18) (R .x24) 8#64 48#64
    (R .x15) (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26)
    (R .x27) (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 1516#64)) rfl rfl rfl rfl
  rw [hga, hc8] at hret1_24
  simp only [rc, rp, hc8, hd0, h48] at hret1_16 hret1_17 hret1_18 hret1_21 hret1_22
  rw [h18] at hret1_16
  have e320 : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have e328 : (top + 18446744073709551320#64 + 8#64).toNat = top.toNat - 288 := by
    rw [BitVec.toNat_add, e320, BitVec.toNat_ofNat]; omega
  have ho : ∀ a, GrowOut (updReg (Tactic.rf (R .x0) L.s19.hi (top + 18446744073709550352#64) (R .x3) (R .x4)
      (R .x5) (R .x6) (R .x7) (R .x8) (R .x9) (top + 18446744073709551320#64) (R .x18) (R .x24) 8#64 48#64 (R .x15)
      (R .x16) (R .x17) (R .x18) (R .x19) (R .x20) (R .x21) (R .x22) (R .x23) (R .x24) (R .x25) (R .x26) (R .x27)
      (R .x28) (R .x29) (R .x30) (R .x31)) .x1 (L.base + 1516#64)) M a →
      a.toNat = top.toNat - 296 ∨ a.toNat = top.toNat - 288 := fun a ha => by
    rcases WalkT.growOut_at (b := top + 18446744073709551320#64) ha rfl with e | e <;> rw [e]
    · exact .inl e320
    · exact .inr e328
  obtain ⟨hS0, hXL⟩ := hX.down
  obtain ⟨hS', rd⟩ := hS0.grow hC hH hlim htop hret1_14 hret1_25 hret1_15 ho
    (by omega) hret1_17 hret1_18 hret1_21 hret1_22
  have nw : ∀ a : Word, top.toNat - 1264 ≤ a.toNat → a.toNat ≠ top.toNat - 296 → a.toNat ≠ top.toNat - 288 →
      m1.getMem a = M.getMem a := fun a h1 h2 h3 => rd a h1 fun h => by rcases ho a h with e | e <;> omega
  have hnM1 : (env.next M).toNat ≤ (env.next m1).toNat := hret1_14.1
  have hXL' : XL5 env top La (m1.getMem (top + 18446744073709551328#64)) l
      ((env.next Ms).toNat + (cC5 * l.toNat + cR5 * (k + 1))) m1 := by
    refine hXL.grow ?_ (nw _ (by tn) (by tn) (by tn)) (fun k' hk' => nw _ ?_ ?_ ?_) fun j hj => ⟨?_, ?_⟩
    · have := hXL.nx
      rw [Nat.mul_succ]
      have : (2 * c.toNat + (R .x18).toNat + (R .x24).toNat + 8) * 48 + 7 ≤ cR5 := by
        rw [h18]; exact ga_le hP' hlv
      omega
    · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn, BitVec.toNat_ofNat]
      omega
    · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn, BitVec.toNat_ofNat]
      omega
    · rw [BitVec.toNat_add, show (top + 18446744073709551088#64).toNat = top.toNat - 528 by tn, BitVec.toNat_ofNat]
      omega
    · exact grown_word hcb hret1_21 (by omega) hret1_18 (by omega) (by omega) rfl
    · exact grown_word hcb hret1_21 (by omega) hret1_18 (by omega) (by omega) rfl
  have e3d8 : m1.getMem (top + 18446744073709551336#64) = l := by rw [nw _ (by tn) (by tn) (by tn)]; exact hd8
  refine gP _ _ ⟨⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, h24, h26, hv, _, _, l, hS', ?_, rfl, rfl, rfl, ?_,
    ?_⟩, h20, ?_, ?_⟩
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h88
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h28
  · rw [nw _ (by tn) (by tn) (by tn)]; exact h30
  · exact e3d8
  · exact e3d8
  · exact hret1_16
  · rw [e3d8]; exact hlb
  · rw [e3d8]; exact hXL'

/-- **The inner loop's head with no abort** (label 347), `t` of row `k`'s values done: `IInv`, the next claim's
    column in `s4`, the values' count `TABLE_WIDTHS[k]`, the claims' length at the row's start at most `4` and the
    widths before row `k`, `XL5` of the claims within a clone per claim and `k + 1` reserves. -/
def IInvB (Ms : MachineState) (c0 q0 rq rn : Word) (La : Model.LayoutRust) (k : Nat) (c q l0 vn vp : Word)
    (t : Nat) : Inv := fun env ret top regs m R M =>
  IInv Ms c0 q0 rq rn k c q l0 vn vp t env ret top regs m R M ∧ R .x20 = BitVec.ofNat 64 (cb5 k + t) ∧
    vn.toNat = Bus.BusBalB.wOf k ∧ l0.toNat ≤ 4 + wPre5 k ∧
    XL5 env top La q (BitVec.ofNat 64 (l0.toNat + t))
      ((env.next Ms).toNat + (cC5 * (l0.toNat + t) + cR5 * (k + 1))) M

set_option hygiene false in
/-- One frame store of `St5.frame`, its side goals closed. -/
local macro "s5f" : tactic => `(tactic| refine WalkT.St5.frame ?_ hC hH hlim (by tn) (by tn)
  (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  (by unfold WalkT.W5; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The inner loop's setup with no abort** (labels 338 to 346), to the inner loop's head with no value done. -/
theorem piB (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) {Ms : MachineState}
    {c0 q0 rq rn : Word} {La : Model.LayoutRust} {bc : Model.BytecodeRust} (hH : H5 env top regs m Ms c0 q0)
    (hRS : RowsS env Ms c0 q0 rq rn) (hSB : SB5 env top regs m Ms c0 q0 rq rn La bc) {k : Nat}
    (gI : ∀ c q l, Goes env p i Q ret top rest regs m 694 (IInvB Ms c0 q0 rq rn La k c q l
      (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 40))) (Ms.getMem (rq + BitVec.ofNat 64 (48 * k + 32))) 0)) :
    Goes env p i Q ret top rest regs m 676
      (RowIB Ms c0 q0 rq rn La k (k + 1) fun c l v => l.toNat + v.toNat ≤ c.toNat) := by
  intro R M ⟨⟨hR, h8, h22, h19, h27, hk6, hkn, h88, h28, h30, h24, h26, hv, c, q, l, hS, h18, h25, hc8, hd0, hd8, hP⟩,
    h20, hlb, hXL⟩
  have htl := top.isLt
  have hlay := env.layout
  have htop := hW.top_le
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hW' : Windows env (top + 18446744073709550352#64) M :=
    (hW.after hS.base.1.2.1 hS.base.1.1.1).callee (by tn)
  rw [hd0, hd8] at hXL
  rw [hd8] at hlb
  have hXL' := XL5.frame (a := top + 18446744073709550496#64) (v := R .x25) hXL hS hlim (by tn) (by tn)
    (.inl (by tn))
  have hvn := (rowsW_words hSB.rows hk6).2
  have hX := PLift.up (And.intro hS hXL')
  clear hS hXL hXL'
  rv_introT hR'
  rv_symT hp stop [694] with [hlim]
  obtain ⟨hS, hXL⟩ := hX.down
  obtain ⟨hB1, hB2⟩ := WalkT.rowB hRS hkn
  rw [← h24, ← h26] at hB2
  have hnl := (env.next Ms).isLt
  rcases hB2 with h0 | ⟨v1, v2, v3⟩
  · omega
  unfold Env.Live at v2
  have hsh4 : (R .x24 <<< 4).toNat = 16 * (R .x24).toNat := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have el : BitVec.ofNat 64 (l.toNat + 0) = l := by simp
  refine gI c q l _ _ ⟨⟨rfl, h8, h22, h19, h27, hk6, hkn, ?_, ?_, ?_, ?_, ?_, ?_, hB1, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ?_, hvn, hlb, ?_⟩
  on_goal 13 => rw [el]; s5f; exact hS
  all_goals try simp (config := { decide := true }) only [← h24, ← h26, Tactic.rf, MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_ne, ne_eq, BitVec.add_right_inj, not_false_eq_true]
  · exact h88
  · exact h28
  · exact h30
  · exact v1
  · omega
  · exact v3
  · exact hv
  · exact hP
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, hsh4, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  · rw [h18]
  · rw [sh48, h25, h18, Nat.add_zero]
  · exact hc8
  · exact hd0
  · exact h25
  · rw [Nat.add_zero]; exact h20
  · rw [el, Nat.add_zero]; exact hXL

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.rsB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.rsB

/-- info: 'Rv64mc.Proof.WalkB.piB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.piB

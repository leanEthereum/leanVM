/-
  Rv64mc.Proof.WalkC.S7ED3

  The last sub-parts of `walk`'s combined part `S7E` (template labels 632 to 661): `WalkB.pb3aX`'s run from `J632E`
  (`Box::new_uninit`, `pb3aE`), keeping `F632` at the memory before the box (`J634E`), and `WalkB.pb3bX`'s run from
  `J634E` (the placed ring claim boxed, the stack claims' vector and the iterator stored, `pb3bE`) to `I661E`.
  `f661E_fin` gives `F661E` there: the transcript, `FrF` and the column claims kept from the memory before the box
  (the box's stores lie at or above its `NEXT`, the frame's apart from `KW7`), the box the stack claim
  `(PlacedRing(q, rw), rt)` (its words those `F632` names), the iterator's end the cursor plus `48 n`, each column
  claim's point below that `NEXT`, so `Away` from the stack claims' header and box.

  ## Main results

  * `box10_56`, `box10_64`, `box10_72`, `f632_regs`, `pb3aE`, `f661E_fin`, `pb3bE`
-/

import Rv64mc.Proof.WalkC.S7ED2

namespace Rv64mc.Proof.WalkC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM J632 J634 R7 K rd_ne rd_eq X192 I661 box10 box10_get
  box10_hdr box10_mem box_w fin_ok base_call_k ClaimsV ne_k ne_k0 rd_k mul48')
open Rv64mc.Proof.WalkW (InvW Gh GhOk RunEq Rest FrF CCs kOpen stackClaims slot lay sclA)
open Rv64mc.Proof.WalkB (J632X J634X I661B fin6 fin661B box10_48 kB_kC fit7 cB7 kC)
open Rv64mc.Spec.Whir.RingWeight (EVecAt RingWeightAt)
open Rv64mc.Spec.Whir.StackWeight (StackWeightAt)
open Rv64mc.Spec.Whir.StackedOpening (ClaimsAt)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A word of the box at a fixed offset. -/
local macro "boxk" : tactic => `(tactic| (unfold box10; simp (disch := first
    | exact ne_k h (by decide) (by decide) (by decide)
    | exact (ne_k0 h (by decide) (by decide)).symm
    | exact ne_k0 h (by decide) (by decide)
    | decide) only [MachineState.getMem_setMem_ne, rd_k]))

/-- The box's eighth word. -/
theorem box10_56 {M : MachineState} {b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} (h : b.toNat + 80 < 2 ^ 64) :
    (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 56#64) = v7 := by boxk

/-- The box's ninth word. -/
theorem box10_64 {M : MachineState} {b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} (h : b.toNat + 80 < 2 ^ 64) :
    (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 64#64) = v8 := by boxk

/-- The box's tenth word. -/
theorem box10_72 {M : MachineState} {b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} :
    (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 72#64) = v9 := MachineState.getMem_setMem_eq

/-- `F632` of other registers with the same `s5` to `s11`. -/
theorem f632_regs {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {top : Word} {R R' : Reg → Word}
    {M : MachineState} (h : F632 env bc pi pf top R M) (e21 : R' .x21 = R .x21) (e22 : R' .x22 = R .x22)
    (e23 : R' .x23 = R .x23) (e24 : R' .x24 = R .x24) (e25 : R' .x25 = R .x25) (e26 : R' .x26 = R .x26)
    (e27 : R' .x27 = R .x27) : F632 env bc pi pf top R' M := by
  unfold F632 at h ⊢
  rw [e21, e22, e23, e24, e25, e26, e27]
  exact h

/-- **Labels 632 to 634**, combined: `Box::new_uninit`, `J634E` (`F632` at the memory before the box). -/
theorem pb3aE (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 1264 + needB ≤ need)
    (hbox : HoldsT env p L.boxNewUninit.idx needB (Fits env Runtime.BoxNewUninitB.boxBudget)
      (fun _ m r' m' => ((r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80) ∧
        (env.next m').toNat ≤ (env.next m).toNat + 87)) :
    PartC env p i need 1264 J632E [(1268, J634E)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts R M hI
  have g634 : Goes env p i Q ret top rest regs m 1268 (J634E bc pi pf) := houts (1268, J634E) (by simp)
  clear houts hF hAl
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, hR7, h0, v1, v2⟩, hb7⟩, hFk⟩ := hI
  obtain ⟨lmw, hLW⟩ := hR7.1.1
  have hq : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  clear hLW
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hfit : (env.next M).toNat + cB7 ≤ env.heapEnd.toNat := fit7 hb7.1.2.2 hCB.fit kB_kC
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro v1 (And.intro v2 (And.intro hb7
    (And.intro hFk hq)))))))
  replace hC := fun (_ : True) => hC
  clear hB hO hR7 v1 v2 hb7 hCB hFk hq
  rv_introT hR'
  rv_symT hp stop [1268] with [hL, hlim] using [hbox]
  · unfold Runtime.BoxNewUninitB.boxBudget; unfold cB7 at hfit; omega
  · obtain ⟨hB, hO, hR7, v1, v2, hb7, hFk, hq⟩ := hX.down
    have hfr := hret1_17
    obtain ⟨hB', hO', rd, hb⟩ := base_call_k hB hO (hC trivial) hlim hret1_14 hret1_19 hret1_15 (fun _ h => h.elim)
      (fun _ h => h.elim)
    have hk : ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat - 1264 ≤ b.toNat) → m1.getMem b = M.getMem b :=
      fun b hb' => hb'.elim (hb b) fun h => rd b h id
    exact g634 _ _ ⟨⟨⟨⟨rfl, rfl, hB', hO'⟩, h0, hret1_16, M, hB.1.1.1, hfr.1, hfr.2, hR7, hO, v1, v2, hk⟩,
      by have := hb7.1.2.2; have := hret1_18; unfold kC cB7; omega, M, hB, hfr.1, hret1_14.1, hk, hR7.2.2, v1.2.2,
      hb7⟩, M, hB, hq, hfr.1, hk, f632_regs hFk (by rw [Tactic.rf_get_x21]) (by rw [Tactic.rf_get_x22])
        (by rw [Tactic.rf_get_x23]) (by rw [Tactic.rf_get_x24]) (by rw [Tactic.rf_get_x25])
        (by rw [Tactic.rf_get_x26]) (by rw [Tactic.rf_get_x27])⟩

/-! ## `F661E` -/

/-- **`F661E` after the box's and the frame's stores**, from `F632` at the memory `M1` before the box. -/
theorem f661E_fin {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {ret top b n : Word}
    {regs R : Reg → Word} {m M M1 Y : MachineState} (hC : Ctx env top regs m)
    (hAl : Spec.Walk.Execution.PreAl env bc pi pf regs m) (hB1 : BaseM env ret top regs m M1)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (hal : top.toNat % 8 = 0) (htop : top.toNat ≤ 0xc0000000)
    (hq1 : M1.getMem (lay top + 144#64) = regs .x11) (hF : F632 env bc pi pf top R M1) (hn : R .x22 = n)
    (f2 : (env.next M1).toNat ≤ b.toNat) (f3 : b.toNat + 80 ≤ (env.next M).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hk : ∀ x : Word, (x.toNat < (env.next M1).toNat ∨ top.toNat - 1264 ≤ x.toNat) → M.getMem x = M1.getMem x)
    (hYn : env.next Y = env.next M)
    (hYg : ∀ x : Word, (x.toNat < b.toNat ∨ b.toNat + 80 ≤ x.toNat) → Y.getMem x = M.getMem x)
    (y0 : Y.getMem b = R .x24) (y8 : Y.getMem (b + 8#64) = M.getMem (top + 18446744073709551408#64))
    (y16 : Y.getMem (b + 16#64) = M.getMem (top + 18446744073709551416#64)) (y24 : Y.getMem (b + 24#64) = R .x25)
    (y32 : Y.getMem (b + 32#64) = M.getMem (top + 18446744073709551392#64))
    (y40 : Y.getMem (b + 40#64) = M.getMem (top + 18446744073709551400#64)) (y48 : Y.getMem (b + 48#64) = R .x27)
    (y56 : Y.getMem (b + 56#64) = R .x26) (y64 : Y.getMem (b + 64#64) = R .x23)
    (y72 : Y.getMem (b + 72#64) = R .x21) :
    F661E env bc pi pf top (fin6 Y top b n) := by
  have hl := env.layout
  have hend := env.heapEnd.isLt
  have hnm1 : (env.next M1).toNat ≤ (env.next M).toNat := by omega
  obtain ⟨g, cl, s, t, rt, rw, q, hRn, hS, ⟨w23, w21, wp, wc⟩, h27, hvq, h26⟩ := hF
  have hq1' : Y.getMem (top + 18446744073709551328#64) = M1.getMem (top + 18446744073709551328#64) :=
    (hYg _ (.inr (by tn))).trans (hk _ (.inr (by tn)))
  generalize hXd : fin6 Y top b n = X
  have kX : ∀ x : Word, (x.toNat < top.toNat - 560 ∨ (top.toNat - 536 ≤ x.toNat ∧ x.toNat < top.toNat - 152) ∨
      top.toNat - 128 ≤ x.toNat) → X.getMem x = Y.getMem x := fun x hx => by
    rw [← hXd]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have r460 : X.getMem (top + 18446744073709551472#64) = b := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r2c0 : X.getMem (top + 18446744073709551056#64) = M1.getMem (top + 18446744073709551328#64) := by
    rw [← hXd, ← hq1']; simp (disch := decide) only [rd_ne, rd_eq]
  have r2c8 : X.getMem (top + 18446744073709551064#64) =
      M1.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4) := by
    rw [← hXd, ← hq1']; simp (disch := decide) only [rd_ne, rd_eq]
  have hXn : env.next X = env.next M := by
    rw [← hXd]
    simp only [fin6]
    rw [Env.next_setMem_stack (by tn), Env.next_setMem_stack (by tn), Env.next_setMem_stack (by tn),
      Env.next_setMem_stack (by tn), Env.next_setMem_stack (by tn), Env.next_setMem_stack (by tn), hYn]
  have kX1 : ∀ x : Word, (x.toNat < (env.next M1).toNat ∨ (top.toNat - 1264 ≤ x.toNat ∧
      (x.toNat < top.toNat - 560 ∨ (top.toNat - 536 ≤ x.toNat ∧ x.toNat < top.toNat - 152) ∨
        top.toNat - 128 ≤ x.toNat))) → X.getMem x = M1.getMem x := fun x hx => by
    rcases hx with hx | ⟨hx1, hx2⟩
    · rw [kX x (.inl (by omega)), hYg x (.inl (by omega)), hk x (.inl hx)]
    · rw [kX x hx2, hYg x (.inr (by omega)), hk x (.inr hx1)]
  have kB : ∀ k, k ≤ 72 → X.getMem (b + BitVec.ofNat 64 k) = Y.getMem (b + BitVec.ofNat 64 k) := fun k hk' =>
    kX _ (.inl (by rw [toNat_add_ofNat (by omega)]; omega))
  have hA : WalkT.Agree env top M1 X :=
    ⟨by rw [hXn]; exact hnm1, fun x hx => kX1 x (.inl hx), fun x hx => kX1 x (.inr ⟨by omega, .inr (.inr (by omega))⟩)⟩
  have hH : HeapKept env M1 X := ⟨hA.next, hA.below⟩
  have hS' := hS.keep hC hAl hB1 hlim hal hq1 hA fun x hx => kX1 x (.inr ⟨by unfold KW7 FrW at hx; omega,
    by unfold KW7 FrW at hx; omega⟩)
  obtain ⟨hT', hG', hF', hCC'⟩ := hS'
  have e288 : X.getMem (top + 18446744073709551328#64) = M1.getMem (top + 18446744073709551328#64) :=
    kX1 _ (.inr ⟨by tn, .inr (.inl ⟨by tn, by tn⟩)⟩)
  rw [e288] at hCC'
  have hCC1 := hS.2.2.2
  have hlen := hCC1.1.1
  have hlv := hCC1.2
  unfold Env.Live at hlv
  simp only [Layouts.ColumnClaim.byteSize] at hlv
  have hnl : n.toNat = cl.length := by
    rw [← hn, hlen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hm1 := (env.next M1).isLt
  have hb80 : b.toNat + 80 < 2 ^ 64 := by omega
  have eb : ∀ k, k ≤ 72 → (b + BitVec.ofNat 64 k).toNat = b.toNat + k := fun k hk' => toNat_add_ofNat (by omega)
  have kBM : ∀ k, k ≤ 72 → k % 8 = 0 → ∀ v : Word, Y.getMem (b + BitVec.ofNat 64 k) = v →
      X.getMem (b + BitVec.ofNat 64 k) = v := fun k hk' _ v hv => (kB k hk').trans hv
  -- the ring weight's words at the box
  have wp' := wp.keep hH
  have wc' := wc.keep hH
  have m208 : M.getMem (top + 18446744073709551408#64) = M1.getMem (top + 18446744073709551408#64) :=
    hk _ (.inr (by tn))
  have m200 : M.getMem (top + 18446744073709551416#64) = M1.getMem (top + 18446744073709551416#64) :=
    hk _ (.inr (by tn))
  have m224 : M.getMem (top + 18446744073709551392#64) = M1.getMem (top + 18446744073709551392#64) :=
    hk _ (.inr (by tn))
  have m216 : M.getMem (top + 18446744073709551400#64) = M1.getMem (top + 18446744073709551400#64) :=
    hk _ (.inr (by tn))
  have x0 : X.getMem b = R .x24 := (kX b (.inl (by omega))).trans y0
  have x8 := kBM 8 (by omega) (by omega) _ (y8.trans m208)
  have x16 := kBM 16 (by omega) (by omega) _ (y16.trans m200)
  have x24 := kBM 24 (by omega) (by omega) _ y24
  have x32 := kBM 32 (by omega) (by omega) _ (y32.trans m224)
  have x40 := kBM 40 (by omega) (by omega) _ (y40.trans m216)
  have x48 := kBM 48 (by omega) (by omega) _ y48
  have x56 := kBM 56 (by omega) (by omega) _ y56
  have x64 := kBM 64 (by omega) (by omega) _ y64
  have x72 := kBM 72 (by omega) (by omega) _ y72
  have hps : vecPtr X (sclA top) = b := by
    unfold vecPtr; simp only [sclA, Layouts.Vec.ptr, BitVec.add_assoc, BitVec.reduceAdd]; exact r460
  refine ⟨g, q, rw, rt, cl, s, t, ⟨hRn, hT'⟩, hG', hF', ?_, n, ?_, ?_, ?_⟩
  · rw [hps]
    refine ⟨by unfold Env.Live; rw [hXn]; simp only [Layouts.StackClaim.byteSize, List.length_singleton]; omega,
      fun k hk' => ?_⟩
    obtain rfl : k = 0 := by simp at hk'; omega
    simp only [List.getElem_cons_zero, Layouts.StackClaim.byteSize, Layouts.StackClaim.f0, Layouts.StackClaim.f1,
      Nat.mul_zero, Nat.zero_add, BitVec.add_zero]
    refine ⟨⟨?_, by omega, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Layouts.StackWeight.PlacedRing.f0, Layouts.Placement.variables, Nat.add_zero]
      rw [x48, h27]
    · simp only [Layouts.StackWeight.PlacedRing.f0, Layouts.Placement.index, Nat.reduceAdd]
      rw [x56, h26]
    · simp only [Layouts.StackWeight.PlacedRing.f1, Layouts.RingWeight.point, BitVec.add_zero]
      refine evec_of_wv wp' ?_ ?_ ?_ <;>
        simp only [vecCap, vecPtr, vecLen, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_zero]
      · exact x0
      · exact x8
      · exact x16
    · simp only [Layouts.StackWeight.PlacedRing.f1, Layouts.RingWeight.coefficients, BitVec.add_zero]
      refine evec_of_wv wc' ?_ ?_ ?_ <;>
        simp only [vecCap, vecPtr, vecLen, Layouts.Vec.cap, Layouts.Vec.ptr, Layouts.Vec.len, BitVec.add_zero,
          BitVec.add_assoc, BitVec.reduceAdd]
      · exact x24
      · exact x32
      · exact x40
    · simp only [EAt, Layouts.E.c0, Layouts.E.c1, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
      exact ⟨x64.trans w23, x72.trans w21⟩
  · simp only [slot]; rw [r2c0, ← hn]; exact hCC'
  · simp only [slot]
    rw [r2c8, r2c0]
    congr 1
    exact BitVec.eq_of_toNat_eq (by rw [mul48' (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  · intro k hk'
    have hc := hCC1.1.2 k hk'
    obtain ⟨-, -, -, hpl, -⟩ := hc
    have ek : (M1.getMem (top + 18446744073709551328#64) + BitVec.ofNat 64 (48 * k)).toNat =
        (M1.getMem (top + 18446744073709551328#64)).toNat + 48 * k := toNat_add_ofNat (by omega)
    have ep : vecPtr X (M1.getMem (top + 18446744073709551328#64) + BitVec.ofNat 64 (48 * k) +
        BitVec.ofNat 64 Layouts.ColumnClaim.point) = vecPtr M1 (M1.getMem (top + 18446744073709551328#64) +
        BitVec.ofNat 64 (48 * k) + BitVec.ofNat 64 Layouts.ColumnClaim.point) := by
      unfold vecPtr
      simp only [Layouts.ColumnClaim.point, Layouts.Vec.ptr, BitVec.add_zero]
      exact kX1 _ (.inl (by rw [toNat_add_ofNat (by omega), ek]; omega))
    simp only [slot]
    rw [r2c0]
    simp only [Layouts.ColumnClaim.byteSize] at hpl ⊢
    rw [ep]
    unfold Env.Live at hpl
    unfold Runtime.ExtendDesugaredT.Away
    rw [hps]
    refine ⟨.inl ?_, .inl (by omega)⟩
    simp only [sclA]
    rw [show (top + 18446744073709551464#64).toNat = top.toNat - 152 by tn]
    omega

/-- **Labels 634 to 661**, combined: the placed ring claim into the box, the stack claims' vector and the iterator
    into the frame, `I661E`. -/
theorem pb3bE (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : PartC env p i need 1268 J634E [(1322, I661E)] := by
  intro bc pi pf Q ret top rest regs m hstk hal hW h2 hC hCB hAl hF houts R M hI
  have g661 : Goes env p i Q ret top rest regs m 1322 (I661E bc pi pf) := houts (1322, I661E) (by simp)
  clear houts hF
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, h0, ha, M0, f1, f2, f3, hR7, hO0, v1, v2, hk⟩, hnM, M1, hB1, g2, hM1, hk1, hcl1,
    hv24, hb7⟩, M2, hB2, hq2, hn2, hk2, hF2⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hge : 0x10000000 ≤ (env.next m).toNat := hW.next_ge
  have bw := fun {k : Nat} (hk : k ≤ 72) (hk8 : k % 8 = 0) =>
    box_w (env := env) (b := R .x10) (by omega) f3 hnx hW.heapEnd_le ha hk hk8
  have w0 := bw (k := 0) (by omega) (by omega)
  simp only [BitVec.add_zero] at w0
  have hP := PLift.up (And.intro w0 (fun {k : Nat} (hk : k ≤ 72) (hk8 : k % 8 = 0) => bw hk hk8))
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hO0 (And.intro v1 (And.intro v2 hk))))))
  have hY := PLift.up (And.intro hnM (And.intro hB1 (And.intro g2 (And.intro hM1 (And.intro hk1 (And.intro hcl1
    (And.intro hv24 hb7)))))))
  have hZ := PLift.up (And.intro hB2 (And.intro hq2 (And.intro hn2 (And.intro hk2 hF2))))
  replace hC := fun (_ : True) => hC
  replace hAl := fun (_ : True) => hAl
  clear bw w0 hB hO hR7 hO0 v1 v2 hk hnM hB1 g2 hM1 hk1 hcl1 hv24 hb7 hCB hB2 hq2 hn2 hk2 hF2
  rv_introT hR'
  rv_symT hp stop [1322] with [hlim]
  obtain ⟨hB, hO, hR7, hO0, v1, v2, hk⟩ := hX.down
  obtain ⟨hnM, hB1, g2, hM1, hk1, hcl1, hv24, hb7⟩ := hY.down
  obtain ⟨hB2, hq2, hn2, hk2, hF2⟩ := hZ.down
  have hb80 : (R .x10).toNat + 80 < 2 ^ 64 := by omega
  have hbm := box10_mem (v0 := R .x24) (v1 := M.getMem (top + 18446744073709551408#64))
    (v2 := M.getMem (top + 18446744073709551416#64)) (v3 := R .x25) (v4 := M.getMem (top + 18446744073709551392#64))
    (v5 := M.getMem (top + 18446744073709551400#64)) (v6 := R .x27) (v7 := R .x26) (v8 := R .x23) (v9 := R .x21)
    hB.1 hlim (by omega) f3 hnx
  obtain ⟨y0, y8, y16, y24, y32, y40⟩ := box10_hdr (M := M) (v0 := R .x24)
    (v1 := M.getMem (top + 18446744073709551408#64)) (v2 := M.getMem (top + 18446744073709551416#64))
    (v3 := R .x25) (v4 := M.getMem (top + 18446744073709551392#64)) (v5 := M.getMem (top + 18446744073709551400#64))
    (v6 := R .x27) (v7 := R .x26) (v8 := R .x23) (v9 := R .x21) hb80
  have y48 := box10_48 (M := M) (v0 := R .x24)
    (v1 := M.getMem (top + 18446744073709551408#64)) (v2 := M.getMem (top + 18446744073709551416#64))
    (v3 := R .x25) (v4 := M.getMem (top + 18446744073709551392#64)) (v5 := M.getMem (top + 18446744073709551400#64))
    (v6 := R .x27) (v7 := R .x26) (v8 := R .x23) (v9 := R .x21) hb80
  have y56 := box10_56 (M := M) (v0 := R .x24)
    (v1 := M.getMem (top + 18446744073709551408#64)) (v2 := M.getMem (top + 18446744073709551416#64))
    (v3 := R .x25) (v4 := M.getMem (top + 18446744073709551392#64)) (v5 := M.getMem (top + 18446744073709551400#64))
    (v6 := R .x27) (v7 := R .x26) (v8 := R .x23) (v9 := R .x21) hb80
  have y64 := box10_64 (M := M) (v0 := R .x24)
    (v1 := M.getMem (top + 18446744073709551408#64)) (v2 := M.getMem (top + 18446744073709551416#64))
    (v3 := R .x25) (v4 := M.getMem (top + 18446744073709551392#64)) (v5 := M.getMem (top + 18446744073709551400#64))
    (v6 := R .x27) (v7 := R .x26) (v8 := R .x23) (v9 := R .x21) hb80
  have y72 := box10_72 (M := M) (b := R .x10) (v0 := R .x24)
    (v1 := M.getMem (top + 18446744073709551408#64)) (v2 := M.getMem (top + 18446744073709551416#64))
    (v3 := R .x25) (v4 := M.getMem (top + 18446744073709551392#64)) (v5 := M.getMem (top + 18446744073709551400#64))
    (v6 := R .x27) (v7 := R .x26) (v8 := R .x23) (v9 := R .x21)
  have hC := hC trivial
  have h3281 : M1.getMem (tr top + 328#64) = regs .x13 := hB1.2.2.2
  exact g661 _ _ ⟨⟨fin_ok rfl hR8 hB h0 ha f1 f2 f3 hR7 hO0 v1 v2 hk hbm.1 hbm.2 (fun x hx => box10_get hb80 hx) y0
    y8 y16 y24 y32 y40 hC hlim htop hge hal, fin661B hC hlim h3281 hB1.1.1.1 hnM hnx g2 f3 hM1 hk1 hcl1 hv24 hb7
    hbm.2 (fun x hx => box10_get hb80 hx) y0 y16 y48⟩,
    f661E_fin hC (hAl trivial) hB2 hlim (by omega) htop hq2 hF2 rfl hn2 f3 hnx hk2 hbm.2 (fun x hx => box10_get hb80 hx)
      y0 y8 y16 y24 y32 y40 y48 y56 y64 y72⟩

end Rv64mc.Proof.WalkC

/-- info: 'Rv64mc.Proof.WalkC.pb3aE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.pb3aE

/-- info: 'Rv64mc.Proof.WalkC.pb3bE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkC.pb3bE

/-
  Rv64mc.Proof.WalkB.S7XC

  The last pieces of `walk`'s part `S7X` (template labels 632 to 661) with no abort accepted: `WalkT.S7Fin`'s `pb3a`
  (`Box::new_uninit`, through `BoolB0.boxNewUninitW`'s statement, `Fits` of `87` bytes from the allowance `cB7`) and
  `S7End`'s `pb3b` (the placed ring claim boxed, the stack claims' vector and the iterator stored), then `S7X`
  whole (`s7X`). At `I661B` (`fin661B`): the Model layout of `B7` at the memory before the box, kept by the box's and
  the frame's stores (`RelB`); the iterator's claims fitting it (`ClaimM` turned into `ClaimOk`, at most `160`); the
  ring claim a `PlacedRing` whose variables (`QKECCAK`'s, `log_steps + 6`) are at most `stack_log` and its point's
  length (`SC`); the placements, below `NEXT` before the box, `Away` from the stack claims' header and box.

  ## Main definitions

  * `J634X`

  ## Main results

  * `box10_48`, `fin661B`, `pb3aX`, `pb3bX`, `s7X`
-/

import Rv64mc.Proof.WalkB.S7XB

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM J632 J634 R7 K rd_ne rd_eq X192 I661 box10 box10_get
  box10_hdr box10_mem box_w fin_ok base_call_k ClaimsV ne_k ne_k0 rd_k mul48')
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Bus.GkrT (VecOk)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.StackClaimsOkB (StackClaimsOk WeightOk)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- The box's seventh word. -/
theorem box10_48 {M : MachineState} {b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : Word} (h : b.toNat + 80 < 2 ^ 64) :
    (box10 M b v0 v1 v2 v3 v4 v5 v6 v7 v8 v9).getMem (b + 48#64) = v6 := by
  unfold box10
  simp (disch := first
    | exact ne_k h (by decide) (by decide) (by decide)
    | exact (ne_k0 h (by decide) (by decide)).symm
    | exact ne_k0 h (by decide) (by decide)
    | decide) only [MachineState.getMem_setMem_ne, rd_k]

/-- **Label 634 with no abort** (pc 1268), the box (`a0`) allocated: `J634`, `NEXT` within `kC`, and a memory `M1`
    before the box (`NEXT` at most the box) where `B7` holds within `kB` with `J632X`'s facts, the claims `ClaimsV`, the
    weight's point's capacity (`s8`) below `2^59`, the memory agreeing with `M1` below its `NEXT` and on the frame,
    `BaseM` at `M1`. -/
def J634X : Inv := fun env ret top regs m R M =>
  J634 env ret top regs m R M ∧ (env.next M).toNat ≤ (env.next m).toNat + kC ∧
    ∃ M1 : MachineState, BaseM env ret top regs m M1 ∧ (env.next M1).toNat ≤ (R .x10).toNat ∧
      (env.next M1).toNat ≤ (env.next M).toNat ∧
      (∀ b : Word, (b.toNat < (env.next M1).toNat ∨ top.toNat - 1264 ≤ b.toNat) → M.getMem b = M1.getMem b) ∧
      ClaimsV env M1 (M1.getMem (top + 18446744073709551320#64)) (M1.getMem (top + 18446744073709551328#64))
        (R .x22) ∧ (R .x24).toNat * 16 < 2 ^ 63 ∧
      B7 env top m kB M1 (M1.getMem (top + 18446744073709551320#64)) (M1.getMem (top + 18446744073709551328#64))
        fun l => PC (R .x22).toNat top M1 l ∧
          (M1.getMem (top + 18446744073709551416#64)).toNat = l.keccak.logSteps + 6 ∧
          (R .x27).toNat = l.keccak.logSteps + 6 ∧ l.keccak.logSteps + 6 ≤ l.stackLog


/-- The six frame stores after the box (label 653 on): the stack claims' header (capacity and length `1`, pointer
    `b`) and the iterator over the `n` column claims with the `Layout`. -/
abbrev fin6 (Y : MachineState) (top b n : Word) : MachineState :=
  (((((Y.setMem (top + 18446744073709551464#64) 1#64).setMem (top + 18446744073709551472#64) b).setMem
    (top + 18446744073709551480#64) 1#64).setMem (top + 18446744073709551056#64)
    (Y.getMem (top + 18446744073709551328#64))).setMem (top + 18446744073709551064#64)
    (Y.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4))).setMem (top + 18446744073709551072#64)
    (top + 18446744073709550864#64)

/-- **`I661B`'s facts beyond `I661`** after the box's and the frame's stores: `TB` within `k7` and the Model layout of
    `B7` at `M1` with `OodW`, the iterator's claims fitting it (`ItFit`), the ring claim's `SC`, the placements `Away`
    from the stack claims. -/
theorem fin661B {top b n v24 v27 : Word} {regs : Reg → Word} {m M M1 Y : MachineState}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (h328 : M1.getMem (tr top + 328#64) = regs .x13) (hm1 : (env.next m).toNat ≤ (env.next M1).toNat)
    (hnM : (env.next M).toNat ≤ (env.next m).toNat + kC) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (f2 : (env.next M1).toNat ≤ b.toNat) (f3 : b.toNat + 80 ≤ (env.next M).toNat)
    (hM1 : (env.next M1).toNat ≤ (env.next M).toNat)
    (hk : ∀ x : Word, (x.toNat < (env.next M1).toNat ∨ top.toNat - 1264 ≤ x.toNat) → M.getMem x = M1.getMem x)
    (hcl : ClaimsV env M1 (M1.getMem (top + 18446744073709551320#64)) (M1.getMem (top + 18446744073709551328#64)) n)
    (hv24 : v24.toNat * 16 < 2 ^ 63)
    (hb7 : B7 env top m kB M1 (M1.getMem (top + 18446744073709551320#64))
      (M1.getMem (top + 18446744073709551328#64)) fun l => PC n.toNat top M1 l ∧
        (M1.getMem (top + 18446744073709551416#64)).toNat = l.keccak.logSteps + 6 ∧
        v27.toNat = l.keccak.logSteps + 6 ∧ l.keccak.logSteps + 6 ≤ l.stackLog)
    (hYn : env.next Y = env.next M)
    (hYg : ∀ x : Word, (x.toNat < b.toNat ∨ b.toNat + 80 ≤ x.toNat) → Y.getMem x = M.getMem x)
    (hY0 : Y.getMem b = v24) (hY16 : Y.getMem (b + 16#64) = M.getMem (top + 18446744073709551416#64))
    (hY48 : Y.getMem (b + 48#64) = v27) :
    TB env top m k7 (fin6 Y top b n) ∧ LayM env (fin6 Y top b n) (lay top) fun l => OodW top (fin6 Y top b n) l ∧
      ItFit top (fin6 Y top b n) ∧ Runtime.ExtendDesugaredB.SC l.stackLog (scl top) (fin6 Y top b n) ∧
      Runtime.ExtendDesugaredT.Away (fin6 Y top b n) (scl top) ((fin6 Y top b n).getMem (lay top + 104#64))
        (24 * ((fin6 Y top b n).getMem (lay top + 112#64)).toNat) := by
  have hl := env.layout
  have hend := env.heapEnd.isLt
  obtain ⟨hTB1, l, bc, hOk, hRw, hB1, hK1, hO1, ⟨hn160, hcm⟩, h428, h27, hle⟩ := hb7
  have hq1 : Y.getMem (top + 18446744073709551328#64) = M1.getMem (top + 18446744073709551328#64) :=
    (hYg _ (.inr (by tn))).trans (hk _ (.inr (by tn)))
  generalize hXd : fin6 Y top b n = X
  have kX : ∀ x : Word, (x.toNat < top.toNat - 560 ∨ (top.toNat - 536 ≤ x.toNat ∧ x.toNat < top.toNat - 152) ∨
      top.toNat - 128 ≤ x.toNat) → X.getMem x = Y.getMem x := fun x hx => by
    rw [← hXd]
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne
      (Tactic.ne_of_toNat (by tn)), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
  have r458 : X.getMem (top + 18446744073709551464#64) = 1#64 := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r460 : X.getMem (top + 18446744073709551472#64) = b := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r468 : X.getMem (top + 18446744073709551480#64) = 1#64 := by
    rw [← hXd]; simp (disch := decide) only [rd_ne, rd_eq]
  have r2c0 : X.getMem (top + 18446744073709551056#64) = M1.getMem (top + 18446744073709551328#64) := by
    rw [← hXd, ← hq1]; simp (disch := decide) only [rd_ne, rd_eq]
  have r2c8 : X.getMem (top + 18446744073709551064#64) =
      M1.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4) := by
    rw [← hXd, ← hq1]; simp (disch := decide) only [rd_ne, rd_eq]
  have r2d0 : X.getMem (top + 18446744073709551072#64) = top + 18446744073709550864#64 := by
    rw [← hXd]; simp (disch := decide) only [rd_eq]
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
  have ea := lay_toNat (top := top) (by omega)
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by
    rw [toNat_add_ofNat (by have := top.isLt; omega), etr]; omega
  have hr : RelB env top M1 X (M1.getMem (top + 18446744073709551320#64))
      (M1.getMem (top + 18446744073709551328#64)) :=
    ⟨by rw [hXn]; exact hM1, fun x hx _ => kX1 x (.inl hx),
      fun x hx => kX1 x (.inr ⟨by omega, .inr (.inr (by omega))⟩),
      fun x hx => by unfold InRange at hx; rw [ea] at hx; exact kX1 x (.inr ⟨by omega, .inl (by omega)⟩)⟩
  have hBX := hK1 X hr
  -- the claims' buffer
  have hbl := claims_below hcl
  obtain ⟨hbf, hnc, hc48, -⟩ := hcl
  generalize hq : M1.getMem (top + 18446744073709551328#64) = q at *
  generalize hcc : M1.getMem (top + 18446744073709551320#64) = c at *
  have hq48 : q.toNat + 48 * c.toNat ≤ (env.next M1).toNat ∨ c.toNat = 0 := by
    rcases hbf with h0 | ⟨-, h2, -⟩
    · exact .inr h0
    · unfold Env.Live at h2; exact .inl (by omega)
  have hnb : q.toNat + 48 * n.toNat < 2 ^ 64 := by
    have := q.isLt; have := (env.next M1).isLt; rcases hq48 with h | h <;> nlinarith
  have eqn : (q + (n <<< 5 + n <<< 4)).toNat = q.toNat + 48 * n.toNat := by
    rw [BitVec.toNat_add, mul48' (by omega), Nat.mod_eq_of_lt hnb]
  refine ⟨tb_of hC h328 hTB1 (by rw [hXn]; exact hM1) (fun x hx => kX1 x (.inl (by omega)))
    (fun x hx => kX1 x (.inr ⟨by omega, .inr (.inr (by omega))⟩))
    (kX1 _ (.inr ⟨by rw [etr]; omega, .inl (by rw [etr]; omega)⟩))
    (kX1 _ (.inr ⟨by rw [e328]; omega, .inl (by rw [e328]; omega)⟩))
    (by rw [hXn]; have := kC_k7; omega), l, bc, hBX, hOk, hRw, ?_, ?_, ?_, ?_⟩
  · unfold OodW at hO1 ⊢
    rw [kX1 _ (.inr ⟨by tn, .inl (by tn)⟩)]; exact hO1
  · unfold ItFit
    simp only [slot, BitVec.add_assoc, BitVec.reduceAdd]
    rw [r2c0, r2c8, r2d0, eqn]
    refine ⟨by omega, fun j hj => ?_⟩
    have hj' : j < n.toNat := by omega
    have hb' := hbl j hj'
    have := (env.next M1).isLt
    refine claimOk_of_m hBX hOk ((hcm j hj').of_words (kX1 _ (.inl ?_)) (kX1 _ (.inl ?_))) <;>
      rw [toNat_add_ofNat (by omega)] <;> omega
  · unfold Runtime.ExtendDesugaredB.SC StackClaimsOk
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecLen_eq]
    simp only [scl, BitVec.add_assoc, BitVec.reduceAdd]
    rw [r460, r468]
    intro i hi
    obtain rfl : i = 0 := by simp at hi; omega
    simp only [Nat.mul_zero, BitVec.add_zero]
    have hb80 : b.toNat + 80 < 2 ^ 64 := by omega
    have eb : ∀ k, k ≤ 72 → (b + BitVec.ofNat 64 k).toNat = b.toNat + k := fun k hk' => toNat_add_ofNat (by omega)
    have x0 : X.getMem b = v24 := (kX b (.inl (by omega))).trans hY0
    have x16 : X.getMem (b + 16#64) = M1.getMem (top + 18446744073709551416#64) :=
      ((kX _ (.inl (by rw [eb 16 (by omega)]; omega))).trans hY16).trans (hk _ (.inr (by tn)))
    have x48 : X.getMem (b + 48#64) = v27 := (kX _ (.inl (by rw [eb 48 (by omega)]; omega))).trans hY48
    refine ⟨fun h => ?_, fun h => ?_, fun _ _ => ⟨?_, ?_⟩⟩
    · rw [x0] at h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    · rw [x0] at h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    · rw [x48]; omega
    · rw [x16, x48]; exact BitVec.eq_of_toNat_eq (by omega)
  · unfold Runtime.ExtendDesugaredT.Away
    rw [Runtime.VecHdrT.vecPtr_eq, Runtime.VecHdrT.vecCap_eq]
    simp only [scl, lay, BitVec.add_assoc, BitVec.reduceAdd]
    rw [r460, r458]
    rw [kX1 _ (.inr ⟨by tn, .inl (by tn)⟩), kX1 _ (.inr ⟨by tn, .inl (by tn)⟩)]
    obtain ⟨p112, -, -⟩ := placements_at hB1
    have hlv := placements_live hB1
    unfold Env.Live at hlv
    simp only [lay, BitVec.add_assoc, BitVec.reduceAdd] at p112 hlv
    rw [p112, BitVec.toNat_ofNat]
    have : l.placements.length < 2 ^ 63 := (placements_at hB1).2.1
    rw [Nat.mod_eq_of_lt (by omega)]
    have es : (top + 18446744073709551464#64).toNat = top.toNat - 152 := by tn
    rw [es]
    simp only [BitVec.toNat_ofNat]
    exact ⟨.inl (by omega), .inl (by omega)⟩


theorem kB_kC : kB + cB7 ≤ k7 := by have := kC_k7; unfold kC at this; omega

/-- **Labels 632 to 634 with no abort**: `Box::new_uninit`, `J634X`. -/
theorem pb3aX (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB : Nat} (hnB : 1264 + needB ≤ need)
    (hbox : HoldsT env p L.boxNewUninit.idx needB (Fits env Runtime.BoxNewUninitB.boxBudget)
      (fun _ m r' m' => ((r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80) ∧
        (env.next m').toNat ≤ (env.next m).toNat + 87)) :
    PartB env p i need 1264 J632X [(1268, J634X)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g634 : Goes env p i Q ret top rest regs m 1268 J634X := houts (1268, J634X) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hR7, h0, v1, v2⟩, hb7⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x8 = regs .x10 := ⟨hR, hR8⟩
  clear hR hR8
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hfit : (env.next M).toNat + cB7 ≤ env.heapEnd.toNat := fit7 hb7.1.2.2 hCB.fit kB_kC
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro v1 (And.intro v2 hb7)))))
  replace hC := fun (_ : True) => hC
  clear hB hO hR7 v1 v2 hb7 hCB
  rv_introT hR'
  rv_symT hp stop [1268] with [hL, hlim] using [hbox]
  · unfold Runtime.BoxNewUninitB.boxBudget; unfold cB7 at hfit; omega
  · obtain ⟨hB, hO, hR7, v1, v2, hb7⟩ := hX.down
    have hfr := hret1_17
    obtain ⟨hB', hO', rd, hb⟩ := base_call_k hB hO (hC trivial) hlim hret1_14 hret1_19 hret1_15 (fun _ h => h.elim)
      (fun _ h => h.elim)
    have hk : ∀ b : Word, (b.toNat < (env.next M).toNat ∨ top.toNat - 1264 ≤ b.toNat) → m1.getMem b = M.getMem b :=
      fun b hb' => hb'.elim (hb b) fun h => rd b h id
    exact g634 _ _ ⟨⟨⟨rfl, rfl, hB', hO'⟩, h0, hret1_16, M, hB.1.1.1, hfr.1, hfr.2, hR7, hO, v1, v2, hk⟩,
      by have := hb7.1.2.2; have := hret1_18; unfold kC cB7; omega, M, hB, hfr.1, hret1_14.1, hk, hR7.2.2, v1.2.2, hb7⟩


/-- **Labels 634 to 661 with no abort**: the placed ring claim into the box, the stack claims' vector and the
    iterator into the frame, `I661B`. -/
theorem pb3bX (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : PartB env p i need 1268 J634X [(1322, I661B)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g661 : Goes env p i Q ret top rest regs m 1322 I661B := houts (1322, I661B) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, h0, ha, M0, f1, f2, f3, hR7, hO0, v1, v2, hk⟩, hnM, M1, hB1, g2, hM1, hk1, hcl1,
    hv24, hb7⟩ := hI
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
  replace hC := fun (_ : True) => hC
  clear bw w0 hB hO hR7 hO0 v1 v2 hk hnM hB1 g2 hM1 hk1 hcl1 hv24 hb7 hCB
  rv_introT hR'
  rv_symT hp stop [1322] with [hlim]
  obtain ⟨hB, hO, hR7, hO0, v1, v2, hk⟩ := hX.down
  obtain ⟨hnM, hB1, g2, hM1, hk1, hcl1, hv24, hb7⟩ := hY.down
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
  have hC := hC trivial
  have h3281 : M1.getMem (tr top + 328#64) = regs .x13 := hB1.2.2.2
  exact g661 _ _ ⟨fin_ok rfl hR8 hB h0 ha f1 f2 f3 hR7 hO0 v1 v2 hk hbm.1 hbm.2 (fun x hx => box10_get hb80 hx) y0
    y8 y16 y24 y32 y40 hC hlim htop hge hal, fin661B hC hlim h3281 hB1.1.1.1 hnM hnx g2 f3 hM1 hk1 hcl1 hv24 hb7
    hbm.2 (fun x hx => box10_get hb80 hx) y0 y16 y48⟩

/-- **`S7X`**: from `I541X`, through `grow_one`, the push, `ring_switch`, `committed` and the box, to `I661B`, or
    `X192`, with no abort. `hgo`, `hrs`, `hcmW`, `hbox` are `BoolB1a2.growOneColumnClaimW`'s,
    `BoolB2a4.ringSwitchW`'s, `BoolB3b.committedW`'s and `BoolB0.boxNewUninitW`'s statements, `hcmF`
    `LayoutLeafT.committed`'s; `hpt` (`HRsPt`) is owed by `ring_switch`'s track. -/
theorem s7X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needR needC needB : Nat} (hnG : 1264 + needG ≤ need) (hnR : 1264 + needR ≤ need)
    (hnC : 1264 + needC ≤ need) (hnB : 1264 + needB ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (Runtime.GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => Runtime.GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Runtime.GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut)
    (hrs : HoldsT env p L.ringSwitch.idx needR (Whir.RingSwitchB.PreB env)
      (fun regs m r' m' => Whir.RingSwitchB.PostB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + Whir.RingSwitchB.rsBudget regs m)
      Whir.RingSwitchT.Out)
    (hpt : HRsPt env p L.ringSwitch.idx needR)
    (hcmF : Layout.CommittedT.specT env p L.committed.idx needC)
    (hcmW : HoldsT env p L.committed.idx needC (CmPreB env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) Spec.Layout.Committed.Out)
    (hbox : HoldsT env p L.boxNewUninit.idx needB (Fits env Runtime.BoxNewUninitB.boxBudget)
      (fun _ m r' m' => ((r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80) ∧
        (env.next m').toNat ≤ (env.next m).toNat + 87)) :
    S7X env p i need := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts
  have g661 : Goes env p i Q ret top rest regs m 1322 I661B := houts (1322, I661B) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  have q634 := pb3bX p i L hp (by omega) hstk hal hW h2 hC hCB (List.forall_mem_cons.2 ⟨g661, fun _ h => nomatch h⟩)
  have q632 := pb3aX p i L hp hL hnB hbox hstk hal hW h2 hC hCB
    (List.forall_mem_cons.2 ⟨q634, fun _ h => nomatch h⟩)
  have q606 := pb2X p i L hp hL hnC hcmF hcmW hstk hal hW h2 hC hCB
    (List.forall_mem_cons.2 ⟨q632, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  have q585 := pb1X p i L hp hL hnR hrs hpt hstk hal hW h2 hC hCB
    (List.forall_mem_cons.2 ⟨q606, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)
  exact s7XA p i L hp hL hnG hgo hstk hal hW h2 hC hCB
    (List.forall_mem_cons.2 ⟨q585, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s7X' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s7X

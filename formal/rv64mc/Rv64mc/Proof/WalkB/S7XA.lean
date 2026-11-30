/-
  Rv64mc.Proof.WalkB.S7XA

  The first pieces of `walk`'s part `S7X` (template labels 541 to 585) with no abort accepted: `WalkT.S7sA`'s
  `pa0s`, `pa1s`, `pa2s` carrying `S7`'s B facts (`B7`). From `I541X`, the keccak result's facts at the Model layout
  of `H5B` (`b7_541`: `relink` equates its `stack_log` and heights with the cut's); across the frame stores by `FK`;
  across `grow_one` (62, no abort, `BoolB1a2.growOneColumnClaimW`'s statement) by `B7.reloc` to the new buffer, the
  claims' words copied (`claimsM_grown`); across the push by `RelB` (the stores inside the buffer), the pushed claim
  fitting by `qk_ok`.

  ## Main results

  * `b7_541`, `pa0X`, `claimsM_grown`, `goSealedX`, `pa1X`, `push_b7`, `pa2X`, `s7XA` (labels 541 to 585)
-/

import Rv64mc.Proof.WalkB.S7XDefs

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Inv Goes Ctx sp tr fw BaseM J559s J569s J585 R7 K st7 rd_ne rd_eq x192_out X192 I541 GoPre
  GoPost base_call_k off_ne ClaimsV layS_keep_b w3_keep_b H5 Rl push6 push_w push_okS mul48')
open Rv64mc.Proof.Runtime.GrowOneB (GrowOnePreB GrowOnePostB growOneBudget)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Bus.GkrT (VecOk vecOk_of)
open Rv64mc.Proof.Runtime.ExtendDesugaredB (ClaimOk)
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)
open Rv64mc.Gen.Verifier.Walk (Link tmpl)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `st7` at a frame word `top + c`. -/
local macro "st7m" a:term:max v:term:max : term =>
  `(st7 (a := $a) (v := $v) hB hO hR hC hlim (by tn) (by tn) (by tn) (by tn))

/-- **`B7` at `I541X`** unless the keccak result is `Err`: the claims at `sp + 0x3d0` fitting `H5B`'s layout, the
    result's point (`slot + 16`) and outputs' point (`slot + 64`) `log_steps + 6` long, `64` slices. -/
theorem b7_541 {ret top : Word} {regs R : Reg → Word} {m M : MachineState} (hI : I541X env ret top regs m R M)
    (hne : M.getMem (slot top) ≠ 18446744073709551615#64) :
    B7 env top m k6 M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      fun l => (M.getMem (top + 18446744073709551336#64)).toNat ≤ 159 ∧
        ClaimsM l (M.getMem (top + 18446744073709551328#64)) (M.getMem (top + 18446744073709551336#64)).toNat M ∧
        (M.getMem (top + 18446744073709551072#64)).toNat = l.keccak.logSteps + 6 ∧
        (M.getMem (top + 18446744073709551096#64)).toNat = 64 ∧
        (M.getMem (top + 18446744073709551104#64) ≠ 18446744073709551615#64 →
          (M.getMem (top + 18446744073709551120#64)).toNat = l.keccak.logSteps + 6) := by
  obtain ⟨⟨-, hSP, hnx, hLM⟩, -, -, hHB⟩ := hI
  obtain ⟨l0, bc0, hB0, hOk0, -, hO0, hCF, hres⟩ := hLM
  obtain ⟨hG, h16, h40, h64⟩ := hres hne
  obtain ⟨l1, bc1, hOk1, hR1, hB1, hK1⟩ := hHB
  obtain ⟨es, eh⟩ := relink hB0 hB1 hOk0 hOk1
  have ek : l0.keccak = l1.keccak := by rw [hOk0.ok.keccak.1, hOk1.ok.keccak.1, eh]
  simp only [slot, BitVec.add_assoc, BitVec.reduceAdd] at h16 h40 h64
  refine ⟨⟨hG, hSP, hnx⟩, l1, bc1, hOk1, hR1, hB1, hK1, ?_, hCF.1, fun j hj => claimM_of_ok hB1 hOk1 (hCF.2 j hj),
    by rw [h16, ek], h40, fun h => by rw [h64 h, ek]⟩
  unfold OodW at hO0 ⊢
  rw [hO0, es]

/-- **Labels 541 to 559 with no abort**: the keccak result's tag; an `Err` into the result and `X192`, else its words
    into the frame, `J559X`. -/
theorem pa0X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : PartB env p i need 1082 I541X [(1118, J559X), (384, X192)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g559 : Goes env p i Q ret top rest regs m 1118 J559X := houts (1118, J559X) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  have hb7 := PLift.up fun hne => b7_541 hI hne
  obtain ⟨⟨⟨⟨hR, hR8, hB, hO⟩, hLS, hW3, hCl, h22, hres, h70⟩, -⟩, h0, hH, -⟩ := hI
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
  clear hB hO hLS hW3 hCl hres hCB
  rv_introT hR'
  rv_symT hp stop [1118, 384] with [hlim]
  · obtain ⟨hB, -, hL, h3, -⟩ := hX.down
    exact g192 _ _ (x192_out hB hL h3 hC hlim rfl)
  · obtain ⟨hB, hO, hL, h3, hCl, hres⟩ := hX.down
    obtain ⟨v0, v24, v48⟩ := hres hc
    have hb7' := hb7.down hc
    have hbl := claims_below hCl
    have hnm : (env.next m).toNat ≤ (env.next M).toNat := hB.1.1.1
    have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB.2.2.2
    have hR : R7 env top regs M (R .x22) := by rw [h22]; exact ⟨hL, h3, hCl⟩
    have f1 := FK.set (FK.refl (env := env) (top := top) (M := M)) hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551424#64) (v := M.getMem (top + 18446744073709551112#64))
    have f2 := FK.set f1 hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551432#64) (v := M.getMem (top + 18446744073709551120#64))
    have f3 := FK.set f2 hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551440#64) (v := M.getMem (top + 18446744073709551056#64))
    have f4 := FK.set f3 hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551448#64) (v := M.getMem (top + 18446744073709551064#64))
    have f5 := FK.set f4 hlim hnx (by tn) (by tn)
      (a := top + 18446744073709551456#64) (v := M.getMem (top + 18446744073709551072#64))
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
    refine g559 _ _ ⟨⟨⟨rfl, rfl, hB, hO⟩, hR, by rw [h22]; exact h0, ?_, ?_, rfl, ?_, ⟨_, o24⟩, fun h25 => ?_⟩, ?_, ?_⟩
    · simp (disch := decide) only [rd_ne]
      refine hH.keep (WalkT.Rl.of (by rw [n5, n4, n3, n2, n1]) (fun b hb _ => ?_) (fun b hb => ?_)
        (fun b hb => ?_)) <;>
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
    · obtain ⟨-, l, bc, -, -, -, -, -, -, -, -, h40, -⟩ := hb7'
      exact h40
    · have hfk := f5.1
      have hn := f5.2
      simp (disch := decide) only [rd_ne]
      refine hb7'.keep (hfk.relB _ _) (hfk.tb hC hnm h328 hb7'.1 (by rw [hn]; exact hb7'.1.2.2)) hfk.2.2.2.2.1
        fun l bc _ _ ⟨hc9, hcm, h16, _, h64⟩ => ⟨⟨by rw [h22]; exact hc9, ?_, ?_⟩, fun h25 => ?_⟩
      · rw [h22]; simp (disch := decide) only [rd_ne]; exact hcm.keep hbl hfk.1.2
      · rw [rd_eq (by decide)]; exact h16
      · rw [Tactic.rf_get_x25] at h25
        unfold PO; simp (disch := decide) only [rd_ne]; rw [rd_eq (by decide)]; exact h64 h25


/-! ## `grow_one` with no abort -/

/-- A claim fitting `l` moved: its two words at `c'` in `X` those at `c` in `M`. -/
theorem ClaimM.move {l : Model.LayoutRust} {c c' : Word} {M X : MachineState} (h : ClaimM l c M)
    (h16 : X.getMem (c' + 16#64) = M.getMem (c + 16#64)) (h24 : X.getMem (c' + 24#64) = M.getMem (c + 24#64)) :
    ClaimM l c' X := by
  unfold ClaimM at h ⊢; rw [h16, h24]; exact h

/-- **The claims fitting `l` across a grow** of their buffer (the header at `h`): every claim's words in the new
    block are the old block's (`Grown`'s bytes). -/
theorem claimsM_grown {h : Word} {need : Nat} {l : Model.LayoutRust} {n : Word} {M X : MachineState}
    (hc : ClaimsV env M (M.getMem h) (M.getMem (h + 8#64)) n) (hG : Grown env M X h need 48)
    (hR : RawVecT env X h 48) (hnx : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hneed : (M.getMem h).toNat + 1 ≤ need) (hm : ClaimsM l (M.getMem (h + 8#64)) n.toNat M) :
    ClaimsM l (X.getMem (h + 8#64)) n.toNat X := by
  have hlay := env.layout
  obtain ⟨hb, hl, -, -⟩ := hc
  obtain ⟨-, -, hb', hc'⟩ := id hR
  simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hb' hc'
  obtain ⟨hcap, -, hby⟩ := hG
  simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq] at hcap hby
  intro j hj
  rcases hb with hb | ⟨-, hb, ha⟩
  · omega
  rcases hb' with hb' | ⟨h0', hb', ha'⟩
  · omega
  unfold Env.Live at hb hb'
  have hw' := (Runtime.VecReprT.BufT.inWin (.inr ⟨h0', hb', ha'⟩) hnx).resolve_left (by
    intro h0; rcases Nat.mul_eq_zero.1 h0 with h0 | h0 <;> omega)
  unfold Rv64mc.Proof.Runtime.MemsetT.InWin at hw'
  have e : (X.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j)).toNat = (X.getMem (h + 8#64)).toNat + 48 * j :=
    toNat_add_ofNat (by omega)
  have eo : (M.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j)).toNat = (M.getMem (h + 8#64)).toNat + 48 * j :=
    toNat_add_ofNat (by omega)
  have kw : ∀ c : Nat, c ≤ 40 → c % 8 = 0 →
      X.getMem (X.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c) =
        M.getMem (M.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c) := fun c hc hc8 => by
    have e1 : (X.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c).toNat =
        (X.getMem (h + 8#64)).toNat + 48 * j + c := by rw [toNat_add_ofNat (by omega), e]
    have e2 : (M.getMem (h + 8#64) + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 c).toNat =
        (M.getMem (h + 8#64)).toNat + 48 * j + c := by rw [toNat_add_ofNat (by omega), eo]
    refine Transcript.getMem_of_bytes (by rw [e1]; omega) (by rw [e2]; omega) fun b hb8 => ?_
    have := hby (48 * j + c + b) (by omega)
    rwa [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← BitVec.add_assoc,
      ← BitVec.add_assoc] at this
  exact (hm j hj).move (kw 16 (by omega) (by omega)) (kw 24 (by omega) (by omega))

/-- `grow_one`'s arguments at its call (label 566) with no abort, sealed: `GoPre`, the capacity at most `159`, the
    heap holding `cG7`. -/
@[irreducible] def GoPreX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) : Prop :=
  GoPre env ret top regs m r M' ∧ (r .x22).toNat ≤ 159 ∧ (env.next M').toNat + cG7 ≤ env.heapEnd.toNat

/-- After `grow_one` with no abort, sealed: `GoPost`, `NEXT` within `cG7`, the claims fitting any layout moved. -/
@[irreducible] def GoPostX (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (r : Reg → Word)
    (M' : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  GoPost env ret top regs m r M' r' m' ∧ (env.next m').toNat ≤ (env.next M').toNat + cG7 ∧
    ∀ l : Model.LayoutRust, ClaimsM l (M'.getMem (top + 18446744073709551328#64)) (r .x22).toNat M' →
      ClaimsM l (m'.getMem (top + 18446744073709551328#64)) (r .x22).toNat m'

/-- **`grow_one`'s no-abort contract at its call** (label 566), from `GoPreX` to `GoPostX`. -/
theorem goSealedX {p : Lprog (Op Reg) Reg} {j needG : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState}
    (hgo : HoldsT env p j needG (GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut)
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hal : top.toNat % 16 = 0) :
    HoldsT env p j needG (GoPreX env ret top regs m) (GoPostX env ret top regs m) Spec.Runtime.GrowOut := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have eh : (top + 18446744073709551320#64).toNat = top.toNat - 296 := by tn
  have eh8 : (top + 18446744073709551328#64).toNat = top.toNat - 288 := by tn
  have e8 : top + 18446744073709551320#64 + 8#64 = top + 18446744073709551328#64 := by
    rw [BitVec.add_assoc]; rfl
  refine Isa.TContract.mono hgo (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold GoPreX at hcp
    obtain ⟨hcp, h159, hfit⟩ := hcp
    unfold GoPre at hcp
    obtain ⟨e2, e10, hB, -, ⟨-, -, hb, hle, hc48, -⟩, e22⟩ := hcp
    have hnM : (env.next M').toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
    unfold GrowOnePreB Runtime.GrowAmortizedT.GrowPreT GrowPre RawVecT Fits growOneBudget
    rw [e10]
    simp only [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8, Layouts.RawVecInner.byteSize,
      Layouts.ColumnClaim.byteAlign, Layouts.ColumnClaim.byteSize]
    have h159' : (M'.getMem (top + 18446744073709551320#64)).toNat ≤ 159 := by rw [← e22]; exact h159
    have := grow_fit h159'
    exact ⟨⟨⟨⟨.inr (by rw [e2, eh, hsp]; omega), by omega⟩, by omega, by omega, by omega, hb.live, hc48⟩,
      .inr ⟨by omega, by omega⟩, by omega, hb, hc48⟩, by omega, by omega, by omega⟩
  · have he2 := hpre.1.1.2
    have hcp := hpre.1.2.2.2.2.1
    unfold GoPreX at hcp
    obtain ⟨hcp, h159, -⟩ := hcp
    unfold GoPre at hcp
    obtain ⟨e2, e10, hB, hO, ⟨hL, h3, hCl⟩, e22⟩ := hcp
    have e2' : top' = sp top := he2.symm.trans e2
    subst e2'
    obtain ⟨⟨⟨hG, hR⟩, -⟩, hnb⟩ := hP
    unfold GrowOnePost at hG
    rw [e10] at hG hR
    simp only [Runtime.GrowOne.rvCapAt_eq] at hG
    have hout : ∀ a, GrowOut r M' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat := fun a h => by
      unfold GrowOut at h; simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h <;> rw [h] <;> omega
    have hnt : ∀ a, GrowOut r M' a → a.toNat + 8 ≤ top.toNat - 1112 ∨ top.toNat - 752 ≤ a.toNat := fun a h => by
      have := hout a h; unfold GrowOut at h
      simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h <;> rw [h] <;> omega
    obtain ⟨hB', hO', rd, hb⟩ := base_call_k hB hO hC hlim hf hc hst hout hnt
    have nG : ∀ a : Word, a ≠ top + 18446744073709551320#64 → a ≠ top + 18446744073709551328#64 →
        ¬ GrowOut r M' a := fun a h1 h2 h => by
      unfold GrowOut at h; simp only [e10, Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, e8] at h
      rcases h with h | h
      · exact h1 h
      · exact h2 h
    have hnx' : (env.next m').toNat ≤ env.heapEnd.toNat := hf.2.1
    obtain ⟨hCl', hcap⟩ := WalkT.claimsV_grown e8 hCl hG hR hf.1 hnx' (Nat.le_refl _)
    have kw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1128) ∨
        (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) → m'.getMem b = M'.getMem b := fun b hb' =>
      rd b (by omega) (nG b (Tactic.ne_of_toNat (by rw [eh]; omega)) (Tactic.ne_of_toNat (by rw [eh8]; omega)))
    have hL' := layS_keep_b hL hlim hf.1 hb fun b h1 h2 => kw b (.inr ⟨h1, h2⟩)
    have h3' := w3_keep_b h3 hlim hf.1 hb fun b h1 h2 => kw b (.inl ⟨h1, h2⟩)
    refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
    unfold GoPostX GoPost
    have hfr := hG.2.1.1
    simp only [Runtime.GrowOne.rvPtrAt_eq, e8] at hfr
    refine ⟨⟨hB', hO', ⟨hL', h3', hCl'⟩, by rw [e22]; omega, hf.1, hfr, hb, fun a h1 h2 h3 => rd a h1 (nG a h2 h3)⟩,
      ?_, fun l hm => ?_⟩
    · unfold growOneBudget at hnb
      rw [e10, Runtime.GrowOne.rvCapAt_eq, ← e22] at hnb
      have := grow_fit h159
      simp only [Layouts.ColumnClaim.byteSize] at hnb
      omega
    · rw [← e8] at hm ⊢
      refine claimsM_grown (h := top + 18446744073709551320#64) (by rw [e8, ← e22] at *; exact hCl) hG ?_ hnx'
        (Nat.le_refl _) hm
      simpa only [Runtime.GrowOne.rvCapAt_eq] using hR


/-- `B7` with a larger allowance and a weaker property. -/
theorem B7.mono {top : Word} {m M : MachineState} {k k' : Nat} {c q : Word} {P P' : Model.LayoutRust → Prop}
    (h : B7 env top m k M c q P) (hk : k ≤ k')
    (hP : ∀ l bc, LayoutOkI l → BuiltLayoutAt env M (lay top) l bc → P l → P' l) : B7 env top m k' M c q P' :=
  have h' := h.imp hP
  ⟨h'.1.mono hk, h'.2⟩

theorem k6_kA : k6 ≤ kA := by unfold kA; omega

theorem kA_k7 : k6 + cG7 ≤ k7 := by have := kC_k7; unfold kC kB kA at this; omega

/-- **Labels 559 to 569 with no abort**: the outputs' claim `None` to `J585X`; else `grow_one` when the claims are
    full, then `J569X`. -/
theorem pa1X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut) :
    PartB env p i need 1118 J559X [(1138, J569X), (1170, J585X)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g569 : Goes env p i Q ret top rest regs m 1138 J569X := houts (1138, J569X) (by simp)
  have g585 : Goes env p i Q ret top rest regs m 1170 J585X := houts (1170, J585X) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hR7, h0, hH, h70, h14, hpt, hs, h25⟩, h13, hb7⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 ∧ R .x14 = 18446744073709551615#64 := ⟨hR, h14⟩
  clear hR h14
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hfit : (env.next M).toNat + cG7 ≤ env.heapEnd.toNat := fit7 hb7.1.2.2 hCB.fit kA_k7
  have h159 : (R .x22).toNat ≤ 159 := by obtain ⟨-, l, bc, -, -, -, -, -, ⟨h, -⟩⟩ := hb7; exact h.1
  have hgo' := goSealedX (ret := ret) hgo hC hlim htop hal
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt (And.intro hs (And.intro h25
    (And.intro hb7 hfit)))))))
  replace hC := fun (_ : True) => hC
  clear hB hO hR7 hpt hs h25 hb7 hfit hCB
  rv_introT hR'
  rv_symT hp stop [1138, 1170] with [hL, hlim] using [hgo']
  · obtain ⟨hB, hO, hR7, hpt, hs, -, hb7, -⟩ := hX.down
    exact g585 _ _ ⟨⟨⟨rfl, hR8, hB, hO⟩, hR7, h0, hpt, hs⟩, h13, hb7.mono k6_kA
      fun _ _ _ _ ⟨⟨h1, h2, h3⟩, _⟩ => ⟨⟨by rw [Tactic.rf_get_x22]; omega, h2⟩, h3⟩⟩
  · obtain ⟨hB, hO, hR7, hpt, hs, h25, hb7, -⟩ := hX.down
    have hle := hR7.2.2.2.1
    exact g569 _ _ ⟨⟨⟨rfl, hR8, hB, hO⟩, hR7, Nat.lt_of_le_of_ne hle fun e => hc (BitVec.eq_of_toNat_eq e), hH,
      h70, hpt, hs, h25 hc_1⟩, h13, hb7.mono k6_kA fun _ _ _ _ ⟨ha, hpo⟩ => ⟨ha, hpo hc_1⟩⟩
  · obtain ⟨hB, hO, hR7, -, -, -, -, hfit⟩ := hX.down
    unfold GoPreX GoPre
    exact ⟨⟨rfl, rfl, hB, hO, hR7, hc⟩, h159, hfit⟩
  · obtain ⟨hB0, -, -, hpt, ⟨c, hs⟩, h25, hb7, -⟩ := hX.down
    have hmM : (env.next m).toNat ≤ (env.next M).toNat := hB0.1.1.1
    have h328 : M.getMem (tr top + 328#64) = regs .x13 := hB0.2.2.2
    unfold GoPostX at hret1_16
    obtain ⟨hgp, hgn, hgc⟩ := hret1_16
    unfold GoPost at hgp
    obtain ⟨bB, bO, bR, blt, bn, bfr, bnx, bk⟩ := hgp
    have k : ∀ c : Word, c ≠ 18446744073709551320#64 → c ≠ 18446744073709551328#64 →
        top.toNat - 1264 ≤ (top + c).toNat → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c h1 h2 h3 => bk _ h3 (off_ne h1) (off_ne h2)
    have k70 := k 18446744073709550464#64 (by decide) (by decide) (by tn)
    have k430 := k 18446744073709551424#64 (by decide) (by decide) (by tn)
    have k438 := k 18446744073709551432#64 (by decide) (by decide) (by tn)
    have k440 := k 18446744073709551440#64 (by decide) (by decide) (by tn)
    have k448 := k 18446744073709551448#64 (by decide) (by decide) (by tn)
    have k450 := k 18446744073709551456#64 (by decide) (by decide) (by tn)
    have k60 := k 18446744073709550448#64 (by decide) (by decide) (by tn)
    have nb : ∀ b : Word, b.toNat < top.toNat - 560 →
        b ≠ top + 18446744073709551320#64 ∧ b ≠ top + 18446744073709551328#64 := fun b hb =>
      ⟨Tactic.ne_of_toNat (by tn), Tactic.ne_of_toNat (by tn)⟩
    have nt : ∀ b : Word, top.toNat ≤ b.toNat →
        b ≠ top + 18446744073709551320#64 ∧ b ≠ top + 18446744073709551328#64 := fun b hb =>
      ⟨Tactic.ne_of_toNat (by tn), Tactic.ne_of_toNat (by tn)⟩
    have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
    have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by
      rw [toNat_add_ofNat (by have := top.isLt; omega), etr]; omega
    have ea := lay_toNat (top := top) (by omega)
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
    have hr : RelB env top M m1 (M.getMem (top + 18446744073709551320#64))
        (M.getMem (top + 18446744073709551328#64)) :=
      ⟨bn, fun b hb' _ => bnx b hb', fun b hb' => bk b (by omega) (nt b hb').1 (nt b hb').2,
        fun b hb' => by unfold InRange at hb'; rw [ea] at hb'
                        exact bk b (by omega) (nb b (by omega)).1 (nb b (by omega)).2⟩
    have htb : TB env top m kA m1 :=
      tb_of (hC trivial) h328 hb7.1 bn (fun b hb' => bnx b (by omega))
        (fun b hb' => bk b (by omega) (nt b hb').1 (nt b hb').2)
        (bk _ (by rw [etr]; omega) (nb _ (by rw [etr]; omega)).1 (nb _ (by rw [etr]; omega)).2)
        (bk _ (by rw [e328]; omega) (nb _ (by rw [e328]; omega)).1 (nb _ (by rw [e328]; omega)).2)
        (by have := hb7.1.2.2; unfold kA; omega)
    refine g569 _ _ ⟨⟨⟨rfl, hR8, bB, bO⟩, bR, blt, hf', by rw [k70]; exact h70, ?_, ⟨c, hs.mono bn⟩, ?_⟩, h13,
      hb7.reloc hr (.inr (.inr bfr)) htb k60 fun l _ _ _ ⟨⟨h1, h2, h3⟩, hpo⟩ => ⟨⟨h1, hgc l h2, ?_⟩, ?_⟩⟩
    · rw [k440, k448, k450]; exact hpt.mono bn
    · rw [k430, k438]; exact (h25 hc_1).mono bn
    · rw [k450]; exact h3
    · unfold PO; rw [k438]; exact hpo hc_1


/-- The push's fourth word. -/
theorem push6_24 {M : MachineState} {a v0 v1 v2 v3 v4 v5 : Word} (ha : a.toNat + 48 < 2 ^ 64) :
    (push6 M a v0 v1 v2 v3 v4 v5).getMem (a + 24#64) = v3 := by
  have e : ∀ k, k ≤ 40 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
  have e24 := e 24 (by omega)
  have e32 := e 32 (by omega)
  have e40 := e 40 (by omega)
  have ne : ∀ x y : Word, x.toNat ≠ y.toNat → x ≠ y := fun _ _ => Tactic.ne_of_toNat
  unfold push6
  rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
    MachineState.getMem_setMem_eq]

/-- **The push's B facts**: from `J569X`'s at `M`, after the six stores of the outputs' claim at `q + 48 n`, `B7`
    within `kA` with `n + 1` claims fitting `l` (the pushed one on `QKECCAK` by `qk_ok`, its point the outputs'). -/
theorem push_b7 {top n v25 v23 v24 : Word} {regs : Reg → Word} {m M : MachineState}
    (hC : Ctx env top regs m) (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat)
    (h328 : M.getMem (tr top + 328#64) = regs .x13)
    (hcl : ClaimsV env M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64)) n)
    (hq0 : (env.next m).toNat ≤ (M.getMem (top + 18446744073709551328#64)).toNat)
    (hlt : n.toNat < (M.getMem (top + 18446744073709551320#64)).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hb : B7 env top m kA M (M.getMem (top + 18446744073709551320#64)) (M.getMem (top + 18446744073709551328#64))
      fun l => PA n.toNat top M l ∧ PO top M l) (n' : Word) (hn' : n'.toNat = n.toNat + 1) :
    B7 env top m kA (push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
        (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24)
      ((push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
        (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23
        v24).getMem (top + 18446744073709551320#64))
      ((push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
        (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23
        v24).getMem (top + 18446744073709551328#64))
      fun l => PC n'.toNat top (push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
          (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23 v24) l ∧
        ((push6 M (M.getMem (top + 18446744073709551328#64) + (n <<< 5 + n <<< 4)) v25
          (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64)) 4#64 v23
          v24).getMem (top + 18446744073709551456#64)).toNat = l.keccak.logSteps + 6 := by
  have hl := env.layout
  obtain ⟨hbf, -, hc48, -⟩ := hcl
  obtain ⟨e, hq0, hqL, hqa⟩ := WalkT.slot_toNat hbf hlt hc48 hnx
  generalize hq : M.getMem (top + 18446744073709551328#64) = q at *
  generalize hc : M.getMem (top + 18446744073709551320#64) = c at *
  generalize ha : q + (n <<< 5 + n <<< 4) = a at *
  have hal : a.toNat + 48 < 2 ^ 64 := by have := env.heapEnd.isLt; omega
  generalize hX : push6 M a v25 (M.getMem (top + 18446744073709551424#64)) (M.getMem (top + 18446744073709551432#64))
    4#64 v23 v24 = X
  have kX : ∀ b : Word, b.toNat < a.toNat ∨ a.toNat + 48 ≤ b.toNat → X.getMem b = M.getMem b := fun b hb' => by
    rw [← hX]; exact WalkT.push6_get hal hb'
  have kS : ∀ b : Word, env.stackLimit.toNat ≤ b.toNat → X.getMem b = M.getMem b := fun b hb' => kX b (.inr (by omega))
  have hnX : env.next X = env.next M := by
    rw [← hX]; unfold push6
    have ek : ∀ k, k ≤ 40 → (a + BitVec.ofNat 64 k).toNat = a.toNat + k := fun k hk => toNat_add_ofNat (by omega)
    have nn : ∀ k, k ≤ 40 → a + BitVec.ofNat 64 k ≠ env.nextAddr := fun k hk h => by
      have := congrArg BitVec.toNat h; rw [ek k hk] at this; omega
    rw [Tactic.next_setMem (nn 40 (by omega)), Tactic.next_setMem (nn 32 (by omega)),
      Tactic.next_setMem (nn 24 (by omega)), Tactic.next_setMem (nn 16 (by omega)),
      Tactic.next_setMem (nn 8 (by omega)), Tactic.next_setMem (by simpa using nn 0 (by omega))]
  have etr : (tr top).toNat = top.toNat - 1112 := fw (by omega) rfl
  have e328 : (tr top + 328#64).toNat = top.toNat - 784 := by
    rw [toNat_add_ofNat (by have := top.isLt; omega), etr]; omega
  have ea := lay_toNat (top := top) (by omega)
  have hr : RelB env top M X c q :=
    ⟨by rw [hnX], fun b _ hb' => by rcases hb' with h | h <;> exact kX b (by omega), fun b hb' => kS b (by omega),
      fun b hb' => by unfold InRange at hb'; rw [ea] at hb'; exact kS b (by omega)⟩
  have htb : TB env top m kA X :=
    tb_of hC h328 hb.1 (by rw [hnX]) (fun b hb' => kX b (.inl (by omega))) (fun b hb' => kS b (by omega))
      (kS _ (by rw [etr]; omega)) (kS _ (by rw [e328]; omega)) (by rw [hnX]; exact hb.1.2.2)
  have eqa : q + BitVec.ofNat 64 (48 * n.toNat) = a := by
    rw [← ha]
    exact congrArg (q + ·) (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, mul48' (by omega)]; omega))
  have x16 : X.getMem (a + 16#64) = M.getMem (top + 18446744073709551432#64) := by
    rw [← hX]; exact (WalkT.push6_hdr hal).2.2
  have x24 : X.getMem (a + 24#64) = 4#64 := by rw [← hX]; exact push6_24 hal
  rw [kS (top + 18446744073709551320#64) (by tn), kS (top + 18446744073709551328#64) (by tn), hc, hq, hn']
  refine hb.keep hr htb (kS _ (by tn)) fun l _ hOk _ ⟨⟨h159, hcm, h450⟩, hpo⟩ => ⟨⟨by omega, fun j hj => ?_⟩, ?_⟩
  · rw [kS _ (by tn), hq]
    rw [hq] at hcm
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have ej : (q + BitVec.ofNat 64 (48 * j)).toNat = q.toNat + 48 * j := toNat_add_ofNat (by omega)
      exact (hcm j hj).of_words (kX _ (.inl (by rw [toNat_add_ofNat (by omega), ej]; omega)))
        (kX _ (.inl (by rw [toNat_add_ofNat (by omega), ej]; omega)))
    · rw [eqa]
      obtain ⟨h4, hqk⟩ := qk_ok hOk
      refine ⟨by rw [x24]; exact h4, fun p hp' => ?_⟩
      rw [x24] at hp'
      rw [x16, (hqk p hp').1]
      exact hpo
  · rw [kS _ (by tn)]; exact h450

/-- **Labels 569 to 585 with no abort**: the outputs' claim pushed at the count, which becomes one more,
    `J585X`. -/
theorem pa2X (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) : PartB env p i need 1138 J569X [(1170, J585X)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts R M hI
  have g585 : Goes env p i Q ret top rest regs m 1170 J585X := houts (1170, J585X) (by simp)
  clear houts
  have hlim : env.stackLimit.toNat + 1264 ≤ top.toNat := by omega
  obtain ⟨⟨⟨hR, hR8, hB, hO⟩, hR7, hlt, hH, h70, hpt, hs, h25⟩, h13, hb7⟩ := hI
  have hR' : R .x2 = top + 18446744073709550352#64 := hR
  clear hR
  have hlay := env.layout
  have htop := hW.top_le
  have esp : (top + 18446744073709550352#64).toNat = top.toNat - 1264 := by tn
  have hst : env.Static M := hB.1.2.2.1
  have hnx : (env.next M).toNat ≤ env.heapEnd.toNat := hB.1.1.2.1
  have hW' : Windows env (top + 18446744073709550352#64) M := (hW.after hB.1.2.1 hB.1.1.1).callee (by omega)
  have hX := PLift.up (And.intro hB (And.intro hO (And.intro hR7 (And.intro hpt (And.intro hs (And.intro h25
    hb7))))))
  replace hC := fun (_ : True) => hC
  clear hB hO hpt hs h25 hb7 hCB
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
  · obtain ⟨hB, hO, hR7, hpt, hs, h25, hb7⟩ := hX.down
    have hbB := push_b7 (v25 := R .x25) (v23 := R .x23) (v24 := R .x24) (hC trivial) hlim hB.2.2.2
      hR7.2.2 (hH.1.resolve_left (by omega)) hlt hnx hb7
    obtain ⟨bB, bO, bR, bne, beq, bpt, bs⟩ := push_okS (v23 := R .x23) (v24 := R .x24) hB hR7 hlt hH h70 hpt hs h25
      (hC trivial) hlim htop
    have hn1 : (R .x22 + 1#64).toNat = (R .x22).toNat + 1 := by
      have := hR7.2.2.2.1; have := hR7.2.2.2.2.1
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [← beq] at bR bne
    apply g585
    refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, h13, ?_⟩
    · rfl
    · exact hR8
    · exact bB
    · exact bO
    · exact bR
    · exact bne
    · exact bpt
    · exact bs
    · exact hbB _ (by rw [Tactic.rf_get_x22]; exact (congrArg BitVec.toNat beq).trans hn1)


/-- **`S7X` to `J585X`** (labels 541 to 585) with no abort: the keccak result's words stored, the outputs' claim pushed
    (`grow_one` when full), or its `Err` to `X192`. -/
theorem s7XA (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG : Nat} (hnG : 1264 + needG ≤ need)
    (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG
      (GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize)
      (fun regs m r' m' => GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + growOneBudget Layouts.ColumnClaim.byteSize regs m)
      Spec.Runtime.GrowOut) :
    PartB env p i need 1082 I541X [(1170, J585X), (384, X192)] := by
  intro Q ret top rest regs m hstk hal hW h2 hC hCB houts
  have g585 : Goes env p i Q ret top rest regs m 1170 J585X := houts (1170, J585X) (by simp)
  have g192 : Goes env p i Q ret top rest regs m 384 X192 := houts (384, X192) (by simp)
  have q569 := pa2X p i L hp (by omega) hstk hal hW h2 hC hCB (List.forall_mem_cons.2 ⟨g585, fun _ h => nomatch h⟩)
  have q559 := pa1X p i L hp hL hnG hgo hstk hal hW h2 hC hCB
    (List.forall_mem_cons.2 ⟨q569, List.forall_mem_cons.2 ⟨g585, fun _ h => nomatch h⟩⟩)
  exact pa0X p i L hp (by omega) hstk hal hW h2 hC hCB
    (List.forall_mem_cons.2 ⟨q559, List.forall_mem_cons.2 ⟨g192, fun _ h => nomatch h⟩⟩)

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.s7XA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.s7XA

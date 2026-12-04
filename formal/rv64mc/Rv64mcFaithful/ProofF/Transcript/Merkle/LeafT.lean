/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.LeafT

  **After the leaf's hash** (part 2's tails, labels 137 to 149 and 304, 305): from `Lf k`, the leaf's digest at
  `0x30`, the siblings' count read; none to `Chk k` (label 306), else the loop's registers set to `SibAt k 0`
  (label 174).

  ## Main definitions

  * `Lf`

  ## Main results

  * `lf_sib0`, `lf_tail`, `lf_tail'`
-/

import Rv64mcFaithful.ProofF.Transcript.Merkle.Sib

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Transcript.NextScalars (Cx)
open Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle (Link tmpl)

variable {X : Ctx} {need : Nat}

/-- **Path `k`'s leaf hashed** (labels 137 and 304): `s2` its address, the leaf's digest at `0x30`. -/
def Lf (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M ∧ r .x18 = X.path k ∧ DigestAtH M (X.at_ 0x30) (Model.hashLeafRust (X.P k).leaf)

theorem shl5 (n : Nat) : BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

set_option rv_sym.heap true in
/-- **The siblings' loop entered** (labels 139 to 149): to `SibAt k 0`. -/
theorem lf_sib0 {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hS : ∀ R M, SibAt X k 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hF : Lf X k R M) (h10 : R .x10 = BitVec.ofNat 64 X.height)
    (hh : X.height ≠ 0) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 278, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨hLp, hx18, hD⟩ := hF
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  have C := Ctx.cx O F H
  obtain ⟨h32, hsw, -⟩ := sibs_at O C F hPh hCk.2.1 (j := 0) (by omega)
  obtain ⟨-, -, h48, -, hp8, hpl, hph, -⟩ := path_at O C F hPh.2.1 hCk.2.1
  have hx18n : (R .x18).toNat = (X.path k).toNat := by rw [hx18]
  have hW := O.win.after F.code
  have hroom := O.room'
  have hal := O.align
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  have e30 := O.at_toNat (o := 0x30) (by omega)
  simp only [Ctx.at_eq, BitVec.reduceAdd] at e30 hD
  have d0 := digest_words hD (by omega) (i := 0) (by decide)
  have d1 := digest_words hD (by omega) (i := 1) (by decide)
  have d2 := digest_words hD (by omega) (i := 2) (by decide)
  have d3 := digest_words hD (by omega) (i := 3) (by decide)
  simp only [Nat.reduceMul, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at d0 d1 d2 d3
  rw [← hx18] at h32 h48
  rv_introT hx2
  rv_symTH hp stop [348]
  refine hS _ _ ⟨hLp.scr O ((FrameW.refl _ M).setMem ?_) (by simp only [MachineState.code_setMem]) rfl, ?_,
    Nat.pos_of_ne_zero hh, rfl, ?_, ?_, ?_, d0, d1, d2, d3⟩
  · unfold Scr; rw [top_add O (by decide), O.sp_toNat]; simp only [BitVec.toNat_ofNat]; omega
  · simp only [Ctx.at_eq, BitVec.reduceAdd]; rw [MachineState.getMem_setMem_eq, hx18]
  · show M.getMem (R .x18 + 32#64) = _; rw [h32]; simp
  · show M.getMem (R .x18 + 32#64) + R .x10 <<< 5 = _; rw [h32, h10, shl5]
  · exact h48

set_option rv_sym.heap true in
/-- **The siblings' count tested** (labels 137, 138): none to `Chk k`, else to `SibAt k 0`. -/
theorem lf_tail {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hS : ∀ R M, SibAt X k 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hC : ∀ R M, Chk X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 612, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hF : Lf X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 274, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨hLp, hx18, hD⟩ := id hF
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  have C := Ctx.cx O F H
  obtain ⟨-, h40, -, -, hp8, hpl, hph, -, hsl⟩ := path_at O C F hPh.2.1 hCk.2.1
  have hsh := (shape_at hPh hCk.2.1).2
  rw [hsh] at h40 hsl
  have hx18n : (R .x18).toNat = (X.path k).toNat := by rw [hx18]
  have hW := O.win.after F.code
  have hroom := O.room'
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rw [← hx18] at h40
  rv_introT hx2
  rv_symTH hp stop [278, 612]
  · have h0 : X.height = 0 := by
      have := congrArg BitVec.toNat (h40.symm.trans hc)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl] at this
      exact this
    refine hC _ _ ⟨hLp.regs rfl, hx18, ?_⟩
    rw [← Proof.Merkle.RootP.climbTo_length, hsh, h0, Proof.Merkle.RootP.climbTo_zero]
    exact hD
  · refine lf_sib0 hp O hS ⟨hLp.regs rfl, hx18, hD⟩ h40 fun h0 => hc ?_
    rw [h40, h0]

set_option rv_sym.heap true in
/-- **The siblings' count tested** (labels 304, 305): none to `Chk k`, else to `SibAt k 0`. -/
theorem lf_tail' {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (O : X.Ok need)
    {Q : State rvIsa → Prop} {rest : List Frame} {k : Nat}
    (hS : ∀ R M, SibAt X k 0 R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 348, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    (hC : ∀ R M, Chk X k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 612, X.regs .x1, X.top⟩ :: rest, R, M⟩)
    {R : Reg → Word} {M : MachineState} (hF : Lf X k R M) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 608, X.regs .x1, X.top⟩ :: rest, R, M⟩ := by
  obtain ⟨hLp, hx18, hD⟩ := id hF
  obtain ⟨F, H, T, hPh, hFx, hCk, hR⟩ := id hLp
  have C := Ctx.cx O F H
  obtain ⟨-, h40, -, -, hp8, hpl, hph, -, hsl⟩ := path_at O C F hPh.2.1 hCk.2.1
  have hsh := (shape_at hPh hCk.2.1).2
  rw [hsh] at h40 hsl
  have hx18n : (R .x18).toNat = (X.path k).toNat := by rw [hx18]
  have hW := O.win.after F.code
  have hroom := O.room'
  have hw := O.win.winFacts
  unfold WinFacts at hw
  have hx2 : R .x2 = X.top + 18446744073709551232#64 := F.2.2.1
  rw [← hx18] at h40
  rv_introT hx2
  rv_symTH hp stop [278, 612]
  · refine lf_sib0 hp O hS ⟨hLp.regs rfl, hx18, hD⟩ h40 fun h0 => hc ?_
    rw [h40, h0]
  · have h0 : X.height = 0 := by
      have := congrArg BitVec.toNat (h40.symm.trans hc)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsl] at this
      exact this
    refine hC _ _ ⟨hLp.regs rfl, hx18, ?_⟩
    rw [← Proof.Merkle.RootP.climbTo_length, hsh, h0, Proof.Merkle.RootP.climbTo_zero]
    exact hD

end Rv64mc.ProofF.Transcript.Merkle

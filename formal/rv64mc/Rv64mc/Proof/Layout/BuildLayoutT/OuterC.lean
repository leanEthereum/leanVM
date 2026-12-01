/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterC

  `build_layout`'s outer loop from `pull`'s `extend_trusted`'s return (label 257): `count_columns` of the table's tag
  (`CountColumnsWinT`'s contract: its slice readable) and `reserve(count, n)` (`rs_post`: `SF` again, the old blocks'
  coordinates moved with a grown buffer's bytes), sealed at these calls (`cc_sealed`, `rs_sealed`), to the inner
  loop's head (`II`) or, with no count columns, label 208 (`P208`). `SFc`: `SF` with `count` holding more blocks
  than its length word says, as in the inner loop. `sf_call`: `SF` across a callee writing only frame words from
  `sp + 0xa0` up.

  ## Main definitions

  * `CPre`, `CcPost`, `RsPost`, `SFc`, `II`, `P208`

  ## Main results

  * `rs_post`, `sf_call`, `cc_sealed`, `rs_sealed`, `shl48`, `pc_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterA
import Rv64mc.Proof.Layout.CountColumnsWinT

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Layout.PairT (KeptOrFresh)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`SF` after `reserve(count, n)`**, and `count`'s length kept with room for `n` more. -/
theorem rs_post {M X MT : MachineState} {top ret : Word} {regs r r' : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hS : SF env top ret regs m MT B hc hp hl M) (hnm : (env.next m).toNat ≤ (env.next MT).toNat)
    (r10 : r .x10 = hC top) (hF : env.Frame (top + 18446744073709551072#64) (GrowOut r M) M X)
    (hcd : X.code = M.code) (hst : env.Static X) (hR : ReservePost env 48 r M r' X) (hV' : VecT env X (hC top) 48) :
    SF env top ret regs m MT B hc hp hl X ∧ vecLen X (hC top) = vecLen M (hC top) ∧
      (vecLen M (hC top)).toNat + (r .x11).toNat ≤ (vecCap X (hC top)).toNat := by
  obtain ⟨hM, hFV, hFW, hHF, hTF, vP, vQ, vC, dPQ, dPC, dQC⟩ := hS
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hTm := hTF.2.2.2.2.1
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have qP : (hP top).toNat = top.toNat - 456 := top_sub rfl (by omega)
  have qQ : (hQ top).toNat = top.toNat - 432 := top_sub rfl (by omega)
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have q8 : (hC top + 8#64).toNat = top.toNat - 400 := by rw [toNat_add_ofNat (by omega), qC]; omega
  have hO : ∀ a, GrowOut r M a → (hC top).toNat ≤ a.toNat ∧ a.toNat < (hC top).toNat + 24 := fun a ho => by
    unfold GrowOut at ho; rw [r10, rvCapAt_eq, rvPtrAt_eq] at ho
    rcases ho with rfl | rfl <;> omega
  obtain ⟨hB', -⟩ := sfb_call hlim htop ⟨hM, hFV, hFW, hHF, hTF⟩ hnm hF hcd hst fun a ho => by
    have := hO a ho; exact .inl ⟨by omega, by omega⟩
  obtain ⟨hlen, hfit, hgrow⟩ := hR
  rw [r10] at hlen hfit hgrow
  have hag : ∀ x : Word, x.toNat < (env.next M).toNat → X.getMem x = M.getMem x := fun x hx =>
    hF.2.2 x fun hw => by
      rcases hw with ⟨h1, -⟩ | ⟨h1, -⟩ | h1 | h1
      · omega
      · omega
      · subst h1; omega
      · have := hO x h1; omega
  have hcases : (vecCap X (hC top) = vecCap M (hC top) ∧ vecPtr X (hC top) = vecPtr M (hC top) ∧
      (vecLen M (hC top)).toNat + (r .x11).toNat ≤ (vecCap X (hC top)).toNat) ∨
      ((vecCap M (hC top)).toNat < (vecLen M (hC top)).toNat + (r .x11).toNat ∧
        Grown env M X (hC top) ((vecLen M (hC top)).toNat + (r .x11).toNat) 48) := by
    by_cases h : (r .x11).toNat ≤ (vecCap M (hC top)).toNat - (vecLen M (hC top)).toNat
    · obtain ⟨e1, e2⟩ := hfit h
      have := vC.1.2.2
      exact .inl ⟨e1, e2, by rw [e1]; omega⟩
    · exact .inr ⟨by have := vC.1.2.2; omega, hgrow h⟩
  have hkf : KeptOrFresh env M X (hC top) := by
    rcases hcases with ⟨e1, e2, -⟩ | ⟨-, -, ⟨g1, -⟩, -⟩
    · exact .inl ⟨e2, e1⟩
    · right; rw [vecPtr_eq, ← rvPtrAt_eq]; exact g1
  have hs := step_of (t := hC top) (o1 := hP top) (o2 := hQ top) (MT := MT) hsp (by omega) hnx hTm (by omega)
    ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hF
    (fun a ho => .inl (hO a ho)) hkf
  have ea : ∀ (P : Word) (i c : Nat),
      P + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64 c = P + BitVec.ofNat 64 (48 * i + c) :=
    fun P i c => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  have hK : KW3 M (hC top) (vecPtr X (hC top)) X (vecLen M (hC top)).toNat := by
    intro i hi
    obtain ⟨e, hlt, hbn⟩ := VI.blk_lt vC hi
    rcases hcases with ⟨e1, e2, -⟩ | ⟨gc, g0, ⟨g1, g2⟩, g3⟩
    · rw [e2]
      refine ⟨hag _ (by omega), hag _ (by rw [toNat_add_ofNat (by omega)]; omega),
        hag _ (by rw [toNat_add_ofNat (by omega)]; omega)⟩
    · have hl := vC.1.2.2
      have p18 := PairFormT.vecT_bufCap hV'
      have hb0 := PairFormT.vecT_bufCap vC.1
      unfold ExtendTrustedT.bufHi at hlt
      simp only [rvCapAt_eq, rvPtrAt_eq] at g0 g1 g2 g3
      rw [vecCap_eq] at hl hlt hb0 p18 gc
      rw [vecPtr_eq] at hlt hb0 p18 ⊢
      rcases hb0 with h0 | ⟨b1, b2, b3⟩
      · omega
      · unfold Env.Live at b2
        have c18 : (X.getMem (hC top + 8#64)).toNat % 8 = 0 := by
          rcases p18 with h0 | ⟨-, -, c3⟩
          · omega
          · exact c3
        have hbig := (env.next X).isLt
        have w := fun o (h1 : o + 8 ≤ (M.getMem (hC top)).toNat * 48) (h2 : o % 8 = 0) =>
          ExtendTrustedT.word_of_grown g3 b3 c18 (by omega) (by omega) h1 h2
        refine ⟨w _ (by omega) (by omega), ?_, ?_⟩
        · rw [ea, ea]; exact w _ (by omega) (by omega)
        · rw [ea, ea]; exact w _ (by omega) (by omega)
  have hl' : (vecLen X (hC top)).toNat ≤ (vecCap X (hC top)).toNat := hV'.2.2
  rw [hlen] at hl'
  obtain ⟨wC, wP, wQ, d1, d2, d3⟩ := hs.v3 (fun _ _ => ⟨fun ⟨a, b, c⟩ => ⟨c, a, b⟩, fun ⟨c, a, b⟩ => ⟨a, b, c⟩⟩)
    vC vP vQ dPC.symm dQC.symm dPQ hV' hl' hK (fun j h1 h2 => absurd h2 (by omega))
  have lP : vecLen X (hP top) = vecLen M (hP top) := by rw [vecLen_eq, vecLen_eq, hs.o1.2.2]
  have lQ : vecLen X (hQ top) = vecLen M (hQ top) := by rw [vecLen_eq, vecLen_eq, hs.o2.2.2]
  obtain ⟨a1, a2, a3, a4, a5⟩ := hB'
  refine ⟨⟨a1, a2, a3, a4, a5, by rw [lP]; exact wP, by rw [lQ]; exact wQ, by rw [hlen]; exact wC, d3, d1.symm,
    d2.symm⟩, hlen, ?_⟩
  rcases hcases with ⟨-, -, h⟩ | ⟨-, g0, -⟩
  · exact h
  · rw [rvCapAt_eq] at g0; rw [vecCap_eq]; exact g0

/-- **`SF` across a callee** from `sp` writing at most frame words from `sp + 0xa0` to the saved words. -/
theorem sf_call {M X MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {out : Word → Prop} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hS : SF env top ret regs m MT B hc hp hl M)
    (hnm : (env.next m).toNat ≤ (env.next MT).toNat)
    (hF : env.Frame (top + 18446744073709551072#64) out M X) (hcd : X.code = M.code) (hst : env.Static X)
    (hout : ∀ a, out a → top.toNat - 384 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) :
    SF env top ret regs m MT B hc hp hl X ∧
      ∀ a : Word, top.toNat - 544 ≤ a.toNat → ¬ out a → X.getMem a = M.getMem a := by
  obtain ⟨hM, hFV, hFW, hHF, hTF, hV⟩ := hS
  have hlay := env.layout
  have hnx := hM.1.2.1
  obtain ⟨hB', rd⟩ := sfb_call hlim htop ⟨hM, hFV, hFW, hHF, hTF⟩ hnm hF hcd hst fun a ho => by
    have := hout a ho
    exact .inl ⟨(Nat.sub_le_sub_left (by decide) _).trans this.1, this.2⟩
  have hK : Kb (env.next M).toNat M X := Kb.frame hF (Nat.le_refl _) hnx fun a ho => by
    have := hout a ho; omega
  have rdc : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551232 →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have := c.isLt
    have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
    exact rd _ (by omega) fun ho => by have := hout _ ho; omega
  have h8 : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551216 →
      X.getMem (top + c + 8#64) = M.getMem (top + c + 8#64) ∧
        X.getMem (top + c + 16#64) = M.getMem (top + c + 16#64) := fun c h1 h2 => by
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact ⟨rdc _ (by simp; omega) (by simp; omega), rdc _ (by simp; omega) (by simp; omega)⟩
  have lP : vecLen X (hP top) = vecLen M (hP top) := by
    rw [vecLen_eq, vecLen_eq]; exact (h8 _ (by decide) (by decide)).2
  have lQ : vecLen X (hQ top) = vecLen M (hQ top) := by
    rw [vecLen_eq, vecLen_eq]; exact (h8 _ (by decide) (by decide)).2
  have lC : vecLen X (hC top) = vecLen M (hC top) := by
    rw [vecLen_eq, vecLen_eq]; exact (h8 _ (by decide) (by decide)).2
  obtain ⟨a1, a2, a3, a4, a5⟩ := hB'
  refine ⟨⟨a1, a2, a3, a4, a5, ?_⟩, rd⟩
  rw [lP, lQ, lC]
  exact hV.keep hF.1 hK (rdc _ (by decide) (by decide)) (h8 _ (by decide) (by decide)).1
    (h8 _ (by decide) (by decide)).2 (rdc _ (by decide) (by decide)) (h8 _ (by decide) (by decide)).1
    (h8 _ (by decide) (by decide)).2 (rdc _ (by decide) (by decide)) (h8 _ (by decide) (by decide)).1
    (h8 _ (by decide) (by decide)).2

/-- At `count_columns`' and `reserve`'s calls, sealed: the stack pointer, `SF`, `NEXT` at the entry at most at
    `tables`' return; for `reserve`, `a0` the header of `count`. -/
@[irreducible] def CPre (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word)
    (res : Bool) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = top + 18446744073709551072#64 ∧ (res = true → r .x10 = hC top) ∧ SF env top ret regs m MT B hc hp hl M ∧
    (env.next m).toNat ≤ (env.next MT).toNat

/-- After `count_columns`, sealed: `SF`, the returned slice readable. -/
@[irreducible] def CcPost (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word)
    (_r : Reg → Word) (_M : MachineState) (r' : Reg → Word) (X : MachineState) : Prop :=
  SF env top ret regs m MT B hc hp hl X ∧ CountColumnsWinT.SliceIn _r _M r' X

/-- After `reserve(count, n)`, sealed: `SF`, `count`'s length kept, room for `n` more. -/
@[irreducible] def RsPost (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word)
    (r : Reg → Word) (M : MachineState) (_r' : Reg → Word) (X : MachineState) : Prop :=
  SF env top ret regs m MT B hc hp hl X ∧ vecLen X (hC top) = vecLen M (hC top) ∧
    (vecLen M (hC top)).toNat + (r .x11).toNat ≤ (vecCap X (hC top)).toNat

/-- **`count_columns`' second contract at `build_layout`'s call.** -/
theorem cc_sealed {p : Lprog (Op Reg) Reg} {j needC : Nat} {ret top : Word} {regs : Reg → Word} {m MT : MachineState}
    {B hc hp hl : Word} (hcc : CountColumnsWinT.SpecT env p j needC)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needC (CPre env top ret regs m MT B hc hp hl false) (CcPost env top ret regs m MT B hc hp hl)
      (Stop := AbortStop) := by
  refine Isa.TContract.mono hcc (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', trivial, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  have hcp := hpre.1.2.2.2.2.1
  unfold CPre at hcp
  obtain ⟨r2, -, hS, hnm⟩ := hcp
  refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
  unfold CcPost
  rw [← hpre.1.1.2, r2] at hf
  exact ⟨(sf_call hlim htop hS hnm hf hc' hst fun _ h => h.elim).1, hP'.2⟩

/-- **`Vec<BusBlock>::reserve`'s contract at `build_layout`'s call** on `count`. -/
theorem rs_sealed {p : Lprog (Op Reg) Reg} {j needR : Nat} {ret top : Word} {regs : Reg → Word} {m MT : MachineState}
    {B hc hp hl : Word} (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p j needR)
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) :
    HoldsT env p j needR (CPre env top ret regs m MT B hc hp hl true) (RsPost env top ret regs m MT B hc hp hl)
      GrowOut AbortStop := by
  have qC : (hC top).toNat = top.toNat - 408 := top_sub rfl (by omega)
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  refine Isa.TContract.mono hres (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', ?_, h6'⟩, hW'⟩) (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP'⟩, hc'⟩ => ?_)
    (fun _ _ _ _ _ _ _ h => h)
  · unfold CPre at hcp
    obtain ⟨r2, r10, hS, -⟩ := hcp
    have vC := hS.2.2.2.2.2.2.2.1
    obtain ⟨hw, ⟨-, hal, hb, hcap⟩, hl⟩ := vC.1
    unfold ReservePre GrowPre Env.Owned
    rw [r10 rfl, r2, hsp, qC]
    refine ⟨⟨⟨.inr (by omega), by simp only [Layouts.Vec.byteSize]; omega⟩,
      ⟨⟨.inr (by omega), by simp only [Layouts.RawVecInner.byteSize]; omega⟩, by decide, by decide,
      by decide, ?_, hcap⟩, hl⟩, vC.1⟩
    rcases hb with h | ⟨-, h2, -⟩
    · exact .inl h
    · exact .inr h2
  · have hcp := hpre.1.2.2.2.2.1
    unfold CPre at hcp
    obtain ⟨r2, r10, hS, hnm⟩ := hcp
    refine ⟨⟨ha, hf, hst, ?_⟩, hc'⟩
    unfold RsPost
    rw [← hpre.1.1.2, r2] at hf
    have hV2 := hP'.2
    rw [r10 rfl] at hV2
    exact rs_post hlim htop hS hnm (r10 rfl) hf hc' hst hP'.1 hV2

/-- `48 l` as the code computes it. -/
theorem shl48 (l : Word) : l <<< 5 + l <<< 4 = BitVec.ofNat 64 (48 * l.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- **`SF` with `count` holding `nC` blocks**, its length word possibly behind. -/
def SFc (env : Env) (top ret : Word) (regs : Reg → Word) (m MT : MachineState) (B hc hp hl : Word) (nC : Nat)
    (M : MachineState) : Prop :=
  Mem env ret top regs m M ∧ FV top regs M ∧ FW top M hc hl B ∧ HF env regs hc hp hl M ∧ TF env MT B M ∧
    V3 env (env.next MT).toNat M (hP top) (hQ top) (hC top) (vecLen M (hP top)).toNat (vecLen M (hQ top)).toNat nC

/-- **The inner loop's head** (label 272) for table `k`'s `n` count columns at `cols`, `j` stored: `count` holding
    `L0 + j` blocks behind its length `L0`, room for `n`, the store cursor `x8`, the count `x18`, the columns left
    `x24`, the column cursor `x23`, each column a readable word. -/
def II (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k n j : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl cols L0, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ R .x22 = B + BitVec.ofNat 64 (80 * k) ∧ k < hl.toNat ∧
    (env.next m).toNat ≤ (env.next MT).toNat ∧ SFc env top ret regs m MT B hc hp hl (L0 + j) M ∧
    (vecLen M (hC top)).toNat = L0 ∧ L0 + n ≤ (vecCap M (hC top)).toNat ∧ j < n ∧
    R .x18 = BitVec.ofNat 64 (L0 + j) ∧ R .x8 = vecPtr M (hC top) + BitVec.ofNat 64 (48 * (L0 + j)) ∧
    R .x24 = BitVec.ofNat 64 (n - j) ∧ R .x23 = cols + BitVec.ofNat 64 (8 * j) ∧
    ∀ i, i < n → inWindow (cols + BitVec.ofNat 64 (8 * i)) 8 = true ∧ (cols + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0

/-- **At label 208** after table `k`'s blocks: `count` holding `nC` blocks, `nC` in `x18`, its length word behind. -/
def P208 (env : Env) (top ret : Word) (regs : Reg → Word) (m : MachineState) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ MT B hc hp hl nC, R .x2 = top + 18446744073709551072#64 ∧ R .x27 = BitVec.ofNat 64 k ∧ R .x21 = hl ∧
    R .x9 = hp ∧ R .x20 = regs .x13 ∧ k < hl.toNat ∧ (env.next m).toNat ≤ (env.next MT).toNat ∧
    R .x18 = BitVec.ofNat 64 nC ∧ (vecLen M (hC top)).toNat ≤ nC ∧ nC ≤ (vecCap M (hC top)).toNat ∧
    SFc env top ret regs m MT B hc hp hl nC M

set_option rv_sym.heap true in
/-- **From `pull`'s `extend_trusted`'s return** (pc 514): `count_columns`, `reserve(count, n)`, then the inner loop's
    head (pc 544) or, with no count columns, label 208 (pc 416). -/
theorem pc_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needR : Nat} (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need)
    (hcc : CountColumnsWinT.SpecT env p L.countColumns.idx needC)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p L.vecBusBlock_Reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) {k : Nat}
    (h544 : ∀ n R M, II env top ret regs m k n 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 544, ret, top⟩ :: rest, R, M⟩)
    (h416 : ∀ R M, P208 env top ret regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TB env top ret regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 514, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hcx, hq, hl, r2, r27, r21, r9, r20, r22, hk, hSF, hnm⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hM := hSF.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hk6 : k < 6 := by have := hSF.2.2.2.1.2.1; omega
  have hTw := hSF.2.2.2.2.1.2.1
  have hTa := hSF.2.2.2.2.1.2.2.1
  have hBlt : B.toNat + 480 < 2 ^ 64 := hTw.lt
  have w72 : inWindow (R .x22 + 72#64) 8 = true ∧ (R .x22 + 72#64).toNat % 8 = 0 := by
    rw [r22]
    exact hTw.dword_add (k := 72) hWM hTa (toNat_add_ofNat (by omega)) (by omega) (by omega)
  have hpre : CPre env top ret regs m MT B hcx hq hl false R M := by
    unfold CPre; exact ⟨r2, fun h => absurd h (by decide), hSF, hnm⟩
  replace hpre := fun _ : True => hpre
  rv_introT r2
  rv_symT hp stop [544, 416] with [hL, hnC, hnR] using [cc_sealed (ret := ret) (regs := regs) (m := m) (MT := MT)
    (B := B) (hc := hcx) (hp := hq) (hl := hl) hcc hlim htl, rs_sealed (ret := ret) (regs := regs) (m := m)
    (MT := MT) (B := B) (hc := hcx) (hp := hq) (hl := hl) hres hlim htl]
  · exact w72.1
  · have h := hpre trivial
    unfold CPre at h ⊢
    exact ⟨by rw [up1, Tactic.rf_get_x2], fun h => absurd h (by decide), h.2.2⟩
  · unfold CcPost at hret1_16
    unfold CPre
    exact ⟨by rw [up1, Tactic.rf_get_x2], fun _ => by rw [up1, Tactic.rf_get_x10], hret1_16.1, hnm⟩
  all_goals
    unfold CcPost at hret1_16
    unfold RsPost at hret2_16
    obtain ⟨hS2, hl2, hc2⟩ := hret2_16
    rw [up1, Tactic.rf_get_x11] at hc2
    have el : MachineState.getMem m2 (top + 18446744073709551224#64) = vecLen m2 (hC top) := by
      rw [vecLen_eq, BitVec.add_assoc]; rfl
    have ep : MachineState.getMem m2 (top + 18446744073709551216#64) = vecPtr m2 (hC top) := by
      rw [vecPtr_eq, BitVec.add_assoc]; rfl
  · refine h416 _ _ ⟨MT, B, hcx, hq, hl, (vecLen m2 (hC top)).toNat, by rw [Tactic.rf_get_x2],
      by rw [Tactic.rf_get_x27, r27], by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9],
      by rw [Tactic.rf_get_x20, r20], hk, hnm, by rw [Tactic.rf_get_x18, el]; simp, Nat.le_refl _,
      hS2.2.2.2.2.2.2.2.1.1.2.2, hS2⟩
  · have hn0 : (r1 .x11).toNat ≠ 0 := fun h => ‹¬r1 .x11 = 0#64› (BitVec.eq_of_toNat_eq h)
    refine h544 (r1 .x11).toNat _ _ ⟨MT, B, hcx, hq, hl, r1 .x10, (vecLen m2 (hC top)).toNat, by rw [Tactic.rf_get_x2],
      by rw [Tactic.rf_get_x27, r27], by rw [Tactic.rf_get_x21, r21], by rw [Tactic.rf_get_x9, r9],
      by rw [Tactic.rf_get_x20, r20], by rw [Tactic.rf_get_x22, r22], hk, hnm, hS2, rfl, by rw [hl2]; exact hc2,
      by omega, by rw [Tactic.rf_get_x18, el]; simp, ?_, by rw [Tactic.rf_get_x24]; simp,
      by rw [Tactic.rf_get_x23]; simp, fun i hi => hret1_16.2 i hi⟩
    rw [Tactic.rf_get_x8, ep, el, shl48, Nat.add_zero]

end Rv64mc.Proof.Layout.BuildLayoutT

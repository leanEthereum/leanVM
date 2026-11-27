/-
  Rv64mc.Proof.Whir.VerifyWhirT.RoundS

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>`, third part (template steps 138 to 163,
  program counters 276 to 328): `next_scalars`' `Err` to the exit; its result's length checked (a panic below four);
  the four scalars loaded (`ld_goals`); three scratch spills (`sm_store`); `grind_check(7)` (`sm_call`); its `Err` to
  the exit; else `SInv`, whose memory part `SM` adds the three scratch words to the round loop's facts.

  ## Main definitions

  * `SM`, `SInv`

  ## Main results

  * `sm_keep`, `sm_call`, `sm_store`, `ld8`, `ld_goals`, `gc_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.RoundN
import Rv64mc.Proof.Transcript.GrindCheckT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of a stored memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq, and_self])

/-- **The round's memory after the spills of step 142 to 147**: the rounds' length `r` below their capacity, the
    scratch words `sp + 0x128` (`16` times `alphas`' length), `sp + 0x120` (the rounds left), `sp + 0x130`
    (`alphas`' length), `RdW`, `LvM`. -/
def SM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv r : Nat) (M : MachineState) : Prop :=
  r < (vecCap M (top + 18446744073709551344#64)).toNat ∧ vecLen M (top + 18446744073709551344#64) = BitVec.ofNat 64 r ∧
    M.getMem (top + 18446744073709551208#64) =
      BitVec.ofNat 64 (16 * (vecLen M (top + 18446744073709551296#64)).toNat) ∧
    M.getMem (top + 18446744073709551200#64) =
      BitVec.ofNat 64 ((vecCap M (top + 18446744073709551344#64)).toNat - r) ∧
    M.getMem (top + 18446744073709551216#64) = vecLen M (top + 18446744073709551296#64) ∧ RdW top lv M ∧
    LvM env ret top regs m lv M

/-- **`SM` kept** by a memory with `BaseM`, `NEXT` no lower, agreeing on `[top - 600, top - 248)` but the scratch
    words `[top - 440, top - 416)` and on `glued`'s buffer. -/
theorem sm_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat}
    (h : SM env ret top regs m lv r M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 440 ≤ a.toNat ∧ a.toNat < top.toNat - 416) → X.getMem a = M.getMem a)
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) :
    SM env ret top regs m lv r X := by
  have kw : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 →
      ¬ (18446744073709551176 ≤ c.toNat ∧ c.toNat < 18446744073709551200) →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact hk _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  have hd : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat + 16 < 18446744073709551368 →
      (c.toNat + 16 < 18446744073709551176 ∨ 18446744073709551200 ≤ c.toNat) →
      vecCap X (top + c) = vecCap M (top + c) ∧ vecLen X (top + c) = vecLen M (top + c) := fun c h1 h2 h3 => by
    obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top c X
    have e16 : (c + 16#64).toNat = c.toNat + 16 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [cX, cM, lX, lM]
    exact ⟨kw c h1 (by omega) (by omega), kw (c + 16#64) (by omega) (by omega) (by omega)⟩
  obtain ⟨cA, lA⟩ := hd 18446744073709551296#64 (by decide) (by decide) (by decide)
  obtain ⟨cR, lR⟩ := hd 18446744073709551344#64 (by decide) (by decide) (by decide)
  obtain ⟨hr, hlr, w128, w120, w130, ⟨w90, we8⟩, hLv⟩ := h
  refine ⟨by rw [cR]; exact hr, by rw [lR]; exact hlr, ?_, ?_, ?_, ⟨?_, ?_⟩,
    lvm_keep hLv hB hn hlim
      (fun a h1 h2 h3 => hk a h1 h2 fun h => h3 ⟨h.1, h.2.trans_le (Nat.sub_le_sub_left (by decide) _)⟩) hg⟩
  · rw [kw 18446744073709551208#64 (by decide) (by decide) (by decide), lA]; exact w128
  · rw [kw 18446744073709551200#64 (by decide) (by decide) (by decide), cR]; exact w120
  · rw [kw 18446744073709551216#64 (by decide) (by decide) (by decide), lA]; exact w130
  · rw [kw 18446744073709551056#64 (by decide) (by decide) (by decide)]; exact w90
  · rw [cR, kw 18446744073709551144#64 (by decide) (by decide) (by decide)]; exact we8

/-- **`SM` across a call** from `sp` writing at most the transcript, which it leaves `TranscriptAtT` with its
    proof's address. -/
theorem sm_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat}
    {out' : Word → Prop} (h : SM env ret top regs m lv r M)
    (hO0 : OwnedT env m top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → InRange (regs .x10) Layouts.Transcript.byteSize a)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (regs .x10)) (hP : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64)) :
    SM env ret top regs m lv r X := by
  have hLv := h.2.2.2.2.2.2
  have hlay := env.layout
  obtain ⟨b1, rd1⟩ := base_call hLv.base hlim htr hro hf hc hs (fun a ha => .inr (.inl (hout a ha))) hk hT hP
  refine sm_keep h b1 hf.1 (by omega) (fun a h1 h2 _ => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1)
    fun ho => ?_) (glued_rd hLv hO0 (by omega) hf fun a ho => .inr (hout a ho))
  have := hout a ho
  unfold InRange at this; omega

/-- **`SM` from the round loop's head** after the stores of steps 142 to 147. -/
theorem sm_store {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {lv r : Nat}
    {R : Reg → Word} (h : RInv env ret top regs m lv r R M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    SM env ret top regs m lv r (((M.setMem (top + 18446744073709551208#64) (R .x9)).setMem
      (top + 18446744073709551200#64) (R .x18)).setMem (top + 18446744073709551216#64) (R .x27)) := by
  have hlay := env.layout
  obtain ⟨-, -, -, h27, h9, hr, h18, hlr, ⟨w90, we8⟩, hLv⟩ := h
  have hB := hLv.base
  have b3 : BaseM env ret top regs m (((M.setMem (top + 18446744073709551208#64) (R .x9)).setMem
      (top + 18446744073709551200#64) (R .x18)).setMem (top + 18446744073709551216#64) (R .x27)) := by
    repeat' (first | exact hB | refine (base_slot ?_ hO0 hlim hnx ?_ ?_).1)
    all_goals tn
  have hn : env.next (((M.setMem (top + 18446744073709551208#64) (R .x9)).setMem
      (top + 18446744073709551200#64) (R .x18)).setMem (top + 18446744073709551216#64) (R .x27)) = env.next M := by
    repeat rw [Env.next_setMem_stack (by tn)]
  have hk : ∀ a : Word, (a.toNat ≠ top.toNat - 408 ∧ a.toNat ≠ top.toNat - 416 ∧ a.toNat ≠ top.toNat - 400) →
      (((M.setMem (top + 18446744073709551208#64) (R .x9)).setMem (top + 18446744073709551200#64) (R .x18)).setMem
        (top + 18446744073709551216#64) (R .x27)).getMem a = M.getMem a := fun a ⟨n1, n2, n3⟩ => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  have hd : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551344#64) →
      vecCap (((M.setMem (top + 18446744073709551208#64) (R .x9)).setMem (top + 18446744073709551200#64)
        (R .x18)).setMem (top + 18446744073709551216#64) (R .x27)) (top + c) = vecCap M (top + c) ∧
      vecLen (((M.setMem (top + 18446744073709551208#64) (R .x9)).setMem (top + 18446744073709551200#64)
        (R .x18)).setMem (top + 18446744073709551216#64) (R .x27)) (top + c) = vecLen M (top + c) := by
    intro c hc
    obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top c (((M.setMem (top + 18446744073709551208#64)
      (R .x9)).setMem (top + 18446744073709551200#64) (R .x18)).setMem (top + 18446744073709551216#64) (R .x27))
    rw [cX, cM, lX, lM]
    rcases hc with rfl | rfl <;> exact ⟨by rd, by rd⟩
  obtain ⟨cA, lA⟩ := hd _ (.inl rfl)
  obtain ⟨cR, lR⟩ := hd _ (.inr rfl)
  refine ⟨by rw [cR]; exact hr, by rw [lR]; exact hlr, by rd; rw [lA, h9], by rd; rw [cR, h18], by rd; rw [lA, h27],
    ⟨by rd; exact w90, by rw [cR]; rd; exact we8⟩, lvm_keep hLv b3 (by rw [hn]) (by omega) (fun a h1 h2 h3 => hk a
    ⟨by omega, by omega, by omega⟩) (fun b h1 h2 => hk b ?_)⟩
  have hb := hLv.g.1
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hb
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  have hnM := hB.1.1.2.1
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb; omega

/-- The four elements a vector of `E`s with at least four holds: each word of the first `64` bytes in a window and
    aligned. -/
theorem ld8 {env : Env} {M m : MachineState} {a top : Word} (hv : VecT env M a 16)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (h4 : 4 ≤ (vecLen M a).toNat) (hW : Windows env top m) (k : Nat)
    (hk : k < 8) : inWindow (vecPtr M a + BitVec.ofNat 64 (8 * k)) 8 = true ∧
      (vecPtr M a + BitVec.ofNat 64 (8 * k)).toNat % 8 = 0 := by
  obtain ⟨hb, hl, -⟩ := Layout.FormReprT.vecT_buf hv
  have hw := hb.inWin hn
  rcases hb with hb | ⟨-, -, ha⟩
  · omega
  rcases hw with hw | hw
  · omega
  have hlt := hw
  unfold InWin at hlt
  have e : (vecPtr M a + BitVec.ofNat 64 (8 * k)).toNat = (vecPtr M a).toNat + 8 * k :=
    toNat_add_ofNat (by have := env.layout; omega)
  exact ⟨(hw.sub (x := vecPtr M a + BitVec.ofNat 64 (8 * k)) (w := 8) (by rw [e]; omega)
    (by rw [e]; omega)).inWindow hW, by rw [e]; omega⟩

/-- The eight words the round loads from the vector `next_scalars(4)` returned (steps 150 to 158), once the length
    checks have passed: each in a window and aligned. -/
theorem ld_goals {env : Env} {M m : MachineState} {top : Word}
    (hV : M.getMem (top + 18446744073709551232#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551232#64) 16)
    (hn : (env.next M).toNat ≤ env.heapEnd.toNat) (hW : Windows env top m)
    (c1 : ¬ M.getMem (top + 18446744073709551232#64) = 18446744073709551615#64)
    (c4 : 2#64 < M.getMem (top + 18446744073709551248#64))
    (c5 : ¬ M.getMem (top + 18446744073709551248#64) = 3#64) :
    inWindow (M.getMem (top + 18446744073709551240#64)) 8 = true ∧
    (M.getMem (top + 18446744073709551240#64)).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551240#64) + 8#64) 8 = true ∧
    (M.getMem (top + 18446744073709551240#64) + 8#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551240#64) + 16#64) 8 = true ∧
    (M.getMem (top + 18446744073709551240#64) + 16#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551240#64) + 24#64) 8 = true ∧
    (M.getMem (top + 18446744073709551240#64) + 24#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551240#64) + 32#64) 8 = true ∧
    (M.getMem (top + 18446744073709551240#64) + 32#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551240#64) + 40#64) 8 = true ∧
    (M.getMem (top + 18446744073709551240#64) + 40#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551240#64) + 48#64) 8 = true ∧
    (M.getMem (top + 18446744073709551240#64) + 48#64).toNat % 8 = 0 ∧
    inWindow (M.getMem (top + 18446744073709551240#64) + 56#64) 8 = true ∧
    (M.getMem (top + 18446744073709551240#64) + 56#64).toNat % 8 = 0 := by
  have hv := hV c1
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551232#64 M
  simp only [BitVec.reduceAdd] at pe le
  have h4 : 4 ≤ (vecLen M (top + 18446744073709551232#64)).toNat := by
    rw [le]
    have e2 : 2 < (M.getMem (top + 18446744073709551248#64)).toNat := BitVec.lt_def.1 c4
    have e3 : (M.getMem (top + 18446744073709551248#64)).toNat ≠ 3 := fun h =>
      c5 (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
    omega
  have L := fun k hk => ld8 hv hn h4 hW k hk
  rw [pe] at L
  have L0 := L 0 (by omega)
  simp only [Nat.mul_zero, BitVec.add_zero] at L0
  exact ⟨L0.1, L0.2, (L 1 (by omega)).1, (L 1 (by omega)).2, (L 2 (by omega)).1, (L 2 (by omega)).2,
    (L 3 (by omega)).1, (L 3 (by omega)).2, (L 4 (by omega)).1, (L 4 (by omega)).2, (L 5 (by omega)).1,
    (L 5 (by omega)).2, (L 6 (by omega)).1, (L 6 (by omega)).2, (L 7 (by omega)).1, (L 7 (by omega)).2⟩

/-- **After `grind_check(7)`** (step 164): the stack pointer, the transcript `x8`, `SM`. -/
def SInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv r : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x8 = regs .x10 ∧ SM env ret top regs m lv r M

set_option rv_sym.heap true in
/-- **The round's scalars** (steps 138 to 163): `next_scalars`' `Err` to the exit, its length checks (a panic below
    four), the four scalars loaded, the scratch spills, `grind_check(7)`, its `Err` to the exit, else `SInv`. -/
theorem gc_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG needP : Nat} (hnG : 704 + needG ≤ need) (hnP : 704 + needP ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv r : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, SInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, NInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 276, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩, h10, h14, h11, hV⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h8 (And.intro h19 (And.intro h10 (And.intro h14 h11))))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h9 (And.intro hr
    (And.intro h18 (And.intro hlr hV)))))))
  clear hLv hRd h27 h9 hr h18 hlr hV
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 328] with [hL, hlim] using [hgc, hpb]
  all_goals
    obtain ⟨hLv, hRd, h27, h9, hr, h18, hlr, hV⟩ := hX.down
    have hB := hLv.base
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hB⟩
  all_goals try have H := ld_goals hV hnM hW hc_1 hc_4 hc
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · exact H.2.2.2.2.1
  · exact H.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  all_goals
    have e3 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 416 ∨ top.toNat ≤ x.toNat →
        (((M.setMem (top + 18446744073709551208#64) (R Reg.x9)).setMem (top + 18446744073709551200#64)
          (R Reg.x18)).setMem (top + 18446744073709551216#64) (R Reg.x27)).getMem x = M.getMem x := fun x hx => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  · have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e3 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e3 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e3 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  all_goals
    have hT5 : TranscriptAtT env m5 (regs .x10) :=
      ⟨⟨hret5_16, hret5_17, hret5_18, hret5_19⟩, hret5_20, hret5_21, hret5_22, hret5_23, hret5_24⟩
    have hS := sm_call (sm_store ⟨hR_1, hR_2, hR_3, h27, h9, hr, h18, hlr, hRd, hLv⟩ hO0 hlim hnx) hO0 hlim htr hro
      hret5_14 hret5_30 hret5_15 (fun a ha => by
        have o2' := o2
        simp only [Layouts.Transcript.byteSize] at o2'
        simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
          Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
        rcases ha with h | h
        · omega
        · subst h; rw [toNat_add_ofNat (by omega)]; omega) keep5_1 hT5 hret5_29
  · exact hexit _ _ ⟨rfl, hS.2.2.2.2.2.2.base⟩
  · exact hok _ _ ⟨rfl, rfl, hS⟩

end Rv64mc.Proof.Whir.VerifyWhirT

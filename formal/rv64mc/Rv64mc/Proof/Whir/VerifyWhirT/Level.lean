/-
  Rv64mc.Proof.Whir.VerifyWhirT.Level

  A level's start in `verify_whir::<verify_stacked_opening::{closure#1}>` (template steps 51 to 108, program
  counter 102): `folds[lv]` (the fold count `F`), the check that `32 F` fits an `isize` (else `handle_error`),
  `alloc(32 F)` for the rounds' vector (none when `F = 0`), the registers spilled into the frame, then the round
  loop's head (step 130) with `RInv` at `0` rounds, or, when `F = 0`, the code after the rounds (step 241) with
  `AInv`.

  `LvM` is what memory keeps from the spills through the rounds: `BaseM`, the level's frame words (`LvW`, which the
  rest of the level reads back), the `alphas`, `glued` and rounds vectors (`VecT`), their buffers allocated since
  the entry, `glued`'s apart from the other two, `glued` `GluedT`.

  ## Main definitions

  * `LvW`, `LvM`, `RInv`, `AInv`

  ## Main results

  * `ownSlice_mono`, `gElem_keep`, `gluedT_keep`, `lvl_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.Entry
import Rv64mc.Proof.Runtime.AllocT
import Rv64mc.Proof.Runtime.HaltT
import Rv64mc.Proof.Runtime.GrowOneT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `OwnSlice` reads memory only through `NEXT`: kept where `NEXT` is no lower. -/
theorem ownSlice_mono {env : Env} {m m' : MachineState} {top a : Word} {n : Nat} (h : OwnSlice env m top a n)
    (hn : (env.next m).toNat ≤ (env.next m').toNat) : OwnSlice env m' top a n :=
  h.imp_right fun ⟨⟨ho, hl⟩, hw⟩ => ⟨⟨ho.imp_left fun h => by omega, hl⟩, hw⟩

/-- **A glued claim kept** by a memory agreeing on its 48 first bytes, `NEXT` no lower. -/
theorem gElem_keep {env : Env} {M X : MachineState} {top g : Word} (h : GElemT env M top g)
    (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, g.toNat ≤ b.toNat → b.toNat < g.toNat + 48 → X.getMem b = M.getMem b) :
    GElemT env X top g := by
  obtain ⟨hw, ha, h1, h2⟩ := h
  have hlt := hw
  unfold InWin at hlt
  have := env.layout
  have kc : ∀ c : Nat, c ≤ 40 → X.getMem (g + BitVec.ofNat 64 c) = M.getMem (g + BitVec.ofNat 64 c) := fun c hc =>
    hk _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
  have k0 : X.getMem g = M.getMem g := hk g (Nat.le_refl _) (by omega)
  refine ⟨hw, ha, fun e => ?_, fun e => ?_⟩
  · rw [k0] at e
    rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, show (24#64 : Word) = BitVec.ofNat 64 24 from rfl,
      kc 16 (by omega), kc 24 (by omega)]
    exact ownSlice_mono (h1 e) hn
  · rw [k0] at e
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl,
      show (32#64 : Word) = BitVec.ofNat 64 32 from rfl, show (40#64 : Word) = BitVec.ofNat 64 40 from rfl,
      kc 8 (by omega), kc 16 (by omega), kc 32 (by omega), kc 40 (by omega)]
    exact h2 e

/-- **A frame vector kept** by a memory agreeing on its three header words, `NEXT` no lower. -/
theorem vecT_of3 {env : Env} {M X : MachineState} {top c : Word} {s : Nat} (h : VecT env M (top + c) s)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (k0 : X.getMem (top + c) = M.getMem (top + c))
    (k8 : X.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)))
    (k16 : X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64))) : VecT env X (top + c) s := by
  obtain ⟨e0, e8, cM, -, lM⟩ := Runtime.SavedT.hdr_at top c M
  obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top c X
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2.keep (by rw [e0, k0]) (by rw [e8, k8]) hn, ?_⟩
  rw [cX, lX, k0, k16, ← cM, ← lM]
  exact h3

/-- **The glued claims kept** by a memory agreeing on their header and buffer, `NEXT` no lower. -/
theorem gluedT_keep {env : Env} {M X : MachineState} {top t c : Word} (hg : GluedT env M t (top + c))
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (k0 : X.getMem (top + c) = M.getMem (top + c))
    (k8 : X.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)))
    (k16 : X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64)))
    (hkb : ∀ b : Word, (vecPtr M (top + c)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + c)).toNat + 80 * (vecCap M (top + c)).toNat → X.getMem b = M.getMem b) :
    GluedT env X t (top + c) := by
  obtain ⟨hv, he⟩ := hg
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
  obtain ⟨-, -, -, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
  have kP : vecPtr X (top + c) = vecPtr M (top + c) := by rw [pX, pM, k8]
  have kL : vecLen X (top + c) = vecLen M (top + c) := by rw [lX, lM, k16]
  refine ⟨vecT_of3 hv hn k0 k8 k16, fun k hk => ?_⟩
  rw [kL] at hk
  rw [kP]
  obtain ⟨-, ⟨-, -, hb, hc⟩, hl⟩ := hv
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  have hkc : k < (vecCap M (top + c)).toNat := by omega
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb
    have e : (vecPtr M (top + c) + BitVec.ofNat 64 (80 * k)).toNat = (vecPtr M (top + c)).toNat + 80 * k :=
      toNat_add_ofNat (by have := env.layout; have := env.heapEnd.isLt; omega)
    exact gElem_keep (he k hk) hn fun b h1 h2 => hkb b (by omega) (by rw [e] at h2; omega)

/-- A store into the stack below `top` stays in a frame from `top` that writes nothing else. -/
theorem fr_store {env : Env} {top a v : Word} {M X : MachineState} (h : env.Frame top Tactic.F M X)
    (hlo : env.stackLimit.toNat ≤ a.toNat) (hhi : a.toNat < top.toNat) :
    env.Frame top Tactic.F M (X.setMem a v) :=
  h.trans (Env.Frame.setMem_stack h.2.1 hlo hhi) (Nat.le_refl _) fun _ h => False.elim h

/-- **The level's frame words** that the rest of the level reads back (spilled at steps 61 to 102, unchanged until
    the next level's): the level `lv` (`sp + 0xf0`), the levels' count (`0x68`, above `lv`, the queries' count
    `0xc8`), the folds' and rates' buffers (`0x80`, `0x70`) in windows and aligned, the queries' slice
    (`0xc0`, `0xc8`), `log_n` (`0xd0`), the root (`0xb8`), the captures (`0x78`), the transcript (`0xf8`), the
    capacity bound `0xa8`. -/
def LvW (env : Env) (top : Word) (regs : Reg → Word) (lv : Nat) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551152#64) = BitVec.ofNat 64 lv ∧
    lv < (M.getMem (top + 18446744073709551016#64)).toNat ∧
    M.getMem (top + 18446744073709551112#64) = M.getMem (top + 18446744073709551016#64) ∧
    InWin env (M.getMem (top + 18446744073709551040#64)) (8 * (M.getMem (top + 18446744073709551016#64)).toNat) ∧
    (M.getMem (top + 18446744073709551040#64)).toNat % 8 = 0 ∧
    InWin env (M.getMem (top + 18446744073709551024#64)) (8 * (M.getMem (top + 18446744073709551016#64)).toNat) ∧
    (M.getMem (top + 18446744073709551024#64)).toNat % 8 = 0 ∧
    DeriveConfigT.QueriesOk env (regs .x11).toNat (regs .x12).toNat (M.getMem (top + 18446744073709551104#64))
      (M.getMem (top + 18446744073709551112#64)) ∧
    M.getMem (top + 18446744073709551120#64) = regs .x11 ∧ M.getMem (top + 18446744073709551096#64) = regs .x15 ∧
    M.getMem (top + 18446744073709551032#64) = regs .x16 ∧ M.getMem (top + 18446744073709551160#64) = regs .x10 ∧
    M.getMem (top + 18446744073709551080#64) = 9223372036854775800#64

/-- **What memory keeps through a level's rounds**: `BaseM`; `LvW`; `alphas` (`sp + 0x180`) a vector of `E`s, its
    pointer cached at `sp + 0x100`; `glued` (`sp + 0x198`) `GluedT`; the rounds (`sp + 0x1b0`) a vector of 32-byte
    `FoldRound`s; the three buffers allocated since the entry, `glued`'s apart from the two others. -/
structure LvM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (M : MachineState) :
    Prop where
  base : BaseM env ret top regs m M
  w : LvW env top regs lv M
  aV : VecT env M (top + 18446744073709551296#64) 16
  aP : M.getMem (top + 18446744073709551168#64) = vecPtr M (top + 18446744073709551296#64)
  aF : FreshV env m M (top + 18446744073709551296#64)
  g : GluedT env M top (top + 18446744073709551320#64)
  gF : FreshV env m M (top + 18446744073709551320#64)
  ag : ApartV M (top + 18446744073709551296#64) 16 (top + 18446744073709551320#64) 80
  rV : VecT env M (top + 18446744073709551344#64) 32
  rF : FreshV env m M (top + 18446744073709551344#64)
  rg : ApartV M (top + 18446744073709551344#64) 32 (top + 18446744073709551320#64) 80

/-- The rounds' frame words: `8 lv` (`sp + 0x90`), the fold count (`0xe8`) the rounds' capacity. -/
def RdW (top : Word) (lv : Nat) (M : MachineState) : Prop :=
  M.getMem (top + 18446744073709551056#64) = BitVec.ofNat 64 (8 * lv) ∧
    vecCap M (top + 18446744073709551344#64) = M.getMem (top + 18446744073709551144#64)

/-- **The round loop's head** (step 130), `r` rounds done of the fold count `F` (the rounds' capacity): the stack
    pointer, the transcript `x8`, the niche `x19`, the rounds left `x18`, `alphas`' length `x27` and byte length
    `x9`, the rounds' length `r`, `RdW`, `LvM`. -/
def RInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv r : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x8 = regs .x10 ∧ R .x19 = 18446744073709551615#64 ∧
    R .x27 = vecLen M (top + 18446744073709551296#64) ∧
    R .x9 = BitVec.ofNat 64 (16 * (vecLen M (top + 18446744073709551296#64)).toNat) ∧
    r < (vecCap M (top + 18446744073709551344#64)).toNat ∧
    R .x18 = BitVec.ofNat 64 ((vecCap M (top + 18446744073709551344#64)).toNat - r) ∧
    vecLen M (top + 18446744073709551344#64) = BitVec.ofNat 64 r ∧ RdW top lv M ∧ LvM env ret top regs m lv M

/-- **After the rounds** (step 241): the stack pointer, the niche `x19`, `alphas`' length `x27`, the rounds'
    pointer `x13` and length `x22`, the rounds full, `RdW`, `LvM`. -/
def AInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧
    R .x27 = vecLen M (top + 18446744073709551296#64) ∧ R .x13 = vecPtr M (top + 18446744073709551344#64) ∧
    R .x22 = vecLen M (top + 18446744073709551344#64) ∧
    vecLen M (top + 18446744073709551344#64) = vecCap M (top + 18446744073709551344#64) ∧ RdW top lv M ∧
    LvM env ret top regs m lv M

/-- **A vector in the frame** at `top + c`, below the slots, from its buffer and its words. -/
theorem hdr_vecT {env : Env} {M : MachineState} {top c : Word} {s : Nat}
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000)
    (hlo : top.toNat - 704 ≤ (top + c).toNat) (hhi : (top + c).toNat + 24 ≤ top.toNat)
    (ha : (top + c).toNat % 8 = 0) (hb : BufT env M (vecCap M (top + c)) (vecPtr M (top + c)) s)
    (hc : (vecCap M (top + c)).toNat * s < 2 ^ 63) (hl : (vecLen M (top + c)).toNat ≤ (vecCap M (top + c)).toNat) :
    VecT env M (top + c) s := by
  have hv : Layouts.Vec.byteSize = 24 := rfl
  have hr : Layouts.RawVecInner.byteSize = 16 := rfl
  refine ⟨.inr ⟨by omega, by rw [hv]; omega⟩, ⟨.inr ⟨by omega, by rw [hr]; omega⟩, ha, ?_, ?_⟩, hl⟩
  · rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq]; exact hb
  · rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq]; exact hc

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- A frame word of the spilled memory, read through the stores. -/
local macro "rd" : tactic =>
  `(tactic| simp (disch := decide) only [BitVec.reduceAdd, getMem_setMem_off, MachineState.getMem_setMem_eq, and_self])

/-- The spilled memory (steps 89 to 102): `BaseM`, a frame from `top` writing nothing else, `NEXT` kept, the
    `alphas` and `glued` headers, `alphas`' cached pointer and the transcript's word kept. -/
theorem spill_mem {env : Env} {ret top : Word} {regs : Reg → Word} {m M M2 X : MachineState}
    {c q v12 v25 v24 v17 v23 v90 x11 x15 x16 : Word}
    (hB : BaseM env ret top regs m M2) (hO : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hF : env.Frame top Tactic.F M M2)
    (k : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551312#64 ∨
      c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64 ∨
      c = 18446744073709551168#64 ∨ c = 18446744073709551160#64) → M2.getMem (top + c) = M.getMem (top + c))
    (hX : X = ((((((((((((M2.setMem (top + 18446744073709551016#64) v12).setMem (top + 18446744073709551120#64)
      x11).setMem (top + 18446744073709551024#64) v25).setMem (top + 18446744073709551104#64) v24).setMem
      (top + 18446744073709551112#64) v17).setMem (top + 18446744073709551096#64) x15).setMem
      (top + 18446744073709551224#64) v23).setMem (top + 18446744073709551032#64) x16).setMem
      (top + 18446744073709551344#64) c).setMem (top + 18446744073709551352#64) q).setMem
      (top + 18446744073709551360#64) 0#64).setMem (top + 18446744073709551136#64) q).setMem
      (top + 18446744073709551056#64) v90) :
    BaseM env ret top regs m X ∧ env.Frame top Tactic.F M X ∧ env.next X = env.next M2 ∧
      ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551312#64 ∨
        c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64 ∨
        c = 18446744073709551168#64 ∨ c = 18446744073709551160#64) → X.getMem (top + c) = M.getMem (top + c) := by
  have hlay := env.layout
  refine ⟨?_, ?_, ?_, fun c hc => ?_⟩
  · rw [hX]
    repeat' (first | exact hB | refine (base_slot ?_ hO hlim hnx ?_ ?_).1)
    all_goals tn
  · rw [hX]
    repeat' (first | exact hF | refine fr_store ?_ ?_ ?_)
    all_goals tn
  · rw [hX]
    repeat rw [Env.next_setMem_stack (by tn)]
  · rw [← k c hc, hX]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rd

/-- **The spills** (steps 89 to 102) after the level's first stores and `alloc`: `LvM` and `RdW` at the spilled
    memory, the rounds' vector empty with capacity the fold count `vF`. -/
theorem spill_ok {env : Env} {ret top : Word} {regs : Reg → Word} {m M M2 X : MachineState} {lv : Nat}
    {vF c q v12 v25 v24 v17 v23 v90 v6 : Word}
    (hB : BaseM env ret top regs m M2) (hO : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat)
    (htop : top.toNat ≤ 0xc0000000) (h16 : top.toNat % 16 = 0)
    (hF : env.Frame top Tactic.F M M2) (hnM : (env.next m).toNat ≤ (env.next M).toNat)
    (hvA : VecT env M (top + 18446744073709551296#64) 16)
    (hpA : M.getMem (top + 18446744073709551168#64) = vecPtr M (top + 18446744073709551296#64))
    (hG : GluedT env M top (top + 18446744073709551320#64))
    (hfA : FreshV env m M (top + 18446744073709551296#64)) (hfG : FreshV env m M (top + 18446744073709551320#64))
    (hAG : ApartV M (top + 18446744073709551296#64) 16 (top + 18446744073709551320#64) 80)
    (k : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551304#64 ∨ c = 18446744073709551312#64 ∨
      c = 18446744073709551320#64 ∨ c = 18446744073709551328#64 ∨ c = 18446744073709551336#64 ∨
      c = 18446744073709551168#64 ∨ c = 18446744073709551160#64) → M2.getMem (top + c) = M.getMem (top + c))
    (h8 : M.getMem (top + 18446744073709551160#64) = regs .x10)
    (wa8 : M2.getMem (top + 18446744073709551080#64) = 9223372036854775800#64)
    (wf0 : M2.getMem (top + 18446744073709551152#64) = BitVec.ofNat 64 lv)
    (we8 : M2.getMem (top + 18446744073709551144#64) = vF)
    (w80 : M2.getMem (top + 18446744073709551040#64) = v6)
    (hbq : BufT env M2 vF q 32) (hc32 : vF.toNat * 32 < 2 ^ 63) (hcF : c = vF)
    (hqF : vF = 0#64 ∨ (env.next M).toNat ≤ q.toNat)
    (hlv : lv < v12.toNat) (h12 : v12 = v17) (hw6 : InWin env v6 (8 * v12.toNat)) (ha6 : v6.toNat % 8 = 0)
    (hw25 : InWin env v25 (8 * v12.toNat)) (ha25 : v25.toNat % 8 = 0)
    (hQ : DeriveConfigT.QueriesOk env (regs .x11).toNat (regs .x12).toNat v24 v17)
    (h90 : v90 = BitVec.ofNat 64 (8 * lv))
    (hX : X = ((((((((((((M2.setMem (top + 18446744073709551016#64) v12).setMem (top + 18446744073709551120#64)
      (regs .x11)).setMem (top + 18446744073709551024#64) v25).setMem (top + 18446744073709551104#64) v24).setMem
      (top + 18446744073709551112#64) v17).setMem (top + 18446744073709551096#64) (regs .x15)).setMem
      (top + 18446744073709551224#64) v23).setMem (top + 18446744073709551032#64) (regs .x16)).setMem
      (top + 18446744073709551344#64) c).setMem (top + 18446744073709551352#64) q).setMem
      (top + 18446744073709551360#64) 0#64).setMem (top + 18446744073709551136#64) q).setMem
      (top + 18446744073709551056#64) v90) :
    LvM env ret top regs m lv X ∧ RdW top lv X ∧ vecLen X (top + 18446744073709551344#64) = 0#64 ∧
      vecPtr X (top + 18446744073709551344#64) = q ∧ vecCap X (top + 18446744073709551344#64) = vF ∧
      vecLen X (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64) := by
  have hlay := env.layout
  subst c
  obtain ⟨hBX, hFX, nX, kX⟩ := spill_mem hB hO hlim hnx hF k hX
  have hnMX : (env.next M).toNat ≤ (env.next X).toNat := hFX.1
  have hdr : ∀ c : Word, (c = 18446744073709551296#64 ∨ c = 18446744073709551320#64) →
      vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
        vecLen X (top + c) = vecLen M (top + c) ∧ X.getMem (top + c) = M.getMem (top + c) ∧
        X.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) ∧
        X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64)) := by
    intro c hc
    obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
    have k0 := kX c (by rcases hc with rfl | rfl <;> simp)
    have k8 := kX (c + 8#64) (by rcases hc with rfl | rfl <;> simp)
    have k16 := kX (c + 16#64) (by rcases hc with rfl | rfl <;> simp)
    rw [cX, cM, pX, pM, lX, lM]
    exact ⟨k0, k8, k16, k0, k8, k16⟩
  obtain ⟨cA, pA, lA, a0, a8, a16⟩ := hdr _ (.inl rfl)
  obtain ⟨cG, pG, -, g0, g8, g16⟩ := hdr _ (.inr rfl)
  obtain ⟨-, -, cR, pR, lR⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  simp only [BitVec.reduceAdd] at cR pR lR
  have hgl : vecCap M (top + 18446744073709551320#64) = 0#64 ∨
      (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * (vecCap M (top + 18446744073709551320#64)).toNat ≤
        (env.next M).toNat := by
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hG.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
    rcases hb with hb | ⟨-, hb, -⟩
    · exact .inl (BitVec.eq_of_toNat_eq (by simpa using hb))
    · unfold Env.Live at hb; exact .inr (by omega)
  have vR : vecCap X (top + 18446744073709551344#64) = vF ∧ vecPtr X (top + 18446744073709551344#64) = q ∧
      vecLen X (top + 18446744073709551344#64) = 0#64 := by
    rw [cR, pR, lR, hX]; rd
  refine ⟨⟨hBX, ?_, vecT_of3 hvA hnMX a0 a8 a16, ?_, ?_, gluedT_keep hG hnMX g0 g8 g16 fun b h1 h2 => ?_, ?_, ?_,
    ?_, ?_, ?_⟩, ⟨?_, ?_⟩, vR.2.2, vR.2.1, vR.1, lA⟩
  · unfold LvW
    rw [hX]
    rd
    rw [k 18446744073709551160#64 (by simp), h8, w80]
    exact ⟨wf0, hlv, h12.symm, hw6, ha6, hw25, ha25, hQ, trivial, trivial, trivial, rfl, wa8⟩
  · rw [kX _ (by simp), pA, hpA]
  · unfold FreshV; rw [cA, pA]; exact hfA
  · refine hFX.getMem_below_next (le_trans hFX.1 hFX.2.1) ?_ fun h => h
    rcases hgl with h | h
    · rw [h] at h2; simp at h2; omega
    · omega
  · unfold FreshV; rw [cG, pG]; exact hfG
  · unfold ApartV; rw [cA, pA, cG, pG]; exact hAG
  · refine hdr_vecT (c := 18446744073709551344#64) hlim htop (by tn) (by tn) (by tn) ?_ (by rw [vR.1]; exact hc32)
      (by rw [vR.1, vR.2.2]; simp)
    rw [vR.1, vR.2.1]
    exact hbq.mono (by rw [nX])
  · unfold FreshV; rw [vR.1, vR.2.1]; exact hqF.imp_right fun h => by omega
  · unfold ApartV; rw [vR.1, vR.2.1, cG, pG]
    rcases hqF with h | h
    · exact .inl h
    · rcases hgl with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inr (by omega)))
  · rw [hX]; rd; exact h90
  · rw [vR.1, hX]; rd; exact we8.symm

/-- The `j`-th word of `n` in a window, `j < n`, as the code addresses it (`a + (j << 3)`). -/
theorem idx8 {env : Env} {top a : Word} {m : MachineState} {n j : Nat} (h : InWin env a (8 * n))
    (ha : a.toNat % 8 = 0) (hj : j < n) (hw : Windows env top m) :
    (a + BitVec.ofNat 64 j <<< 3).toNat = a.toNat + 8 * j ∧ inWindow (a + BitVec.ofNat 64 j <<< 3) 8 = true ∧
      (a + BitVec.ofNat 64 j <<< 3).toNat % 8 = 0 := by
  have hl : InWin env a (8 * n) := h
  unfold InWin at hl
  have e1 : (BitVec.ofNat 64 j <<< 3 : Word) = BitVec.ofNat 64 (8 * j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    have := env.heapEnd.isLt
    rw [Nat.mod_eq_of_lt (a := j) (by omega)]
    omega
  have e : (a + BitVec.ofNat 64 j <<< 3).toNat = a.toNat + 8 * j := by
    rw [e1]; exact toNat_add_ofNat (by omega)
  refine ⟨e, ?_, by rw [e]; omega⟩
  exact (h.sub (x := a + BitVec.ofNat 64 j <<< 3) (w := 8) (by rw [e]; omega) (by rw [e]; omega)).inWindow hw

/-- `lv << 3` for a level below a count in a window. -/
theorem shl3 {env : Env} {a : Word} {n j : Nat} (h : InWin env a (8 * n)) (hj : j < n) :
    (BitVec.ofNat 64 j <<< 3 : Word) = BitVec.ofNat 64 (8 * j) := by
  unfold InWin at h
  have := env.heapEnd.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := j) (by omega)]
  omega

/-- **`AInv` from the spills** with no fold. -/
theorem ainv_of {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat} {vF q : Word}
    {R : Reg → Word}
    (hS : LvM env ret top regs m lv X ∧ RdW top lv X ∧ vecLen X (top + 18446744073709551344#64) = 0#64 ∧
      vecPtr X (top + 18446744073709551344#64) = q ∧ vecCap X (top + 18446744073709551344#64) = vF ∧
      vecLen X (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64))
    (h2 : R .x2 = top + 18446744073709550912#64) (h19 : R .x19 = 18446744073709551615#64)
    (h27 : vecLen M (top + 18446744073709551296#64) = R .x27) (h13 : R .x13 = q) (h22 : R .x22 = 0#64)
    (hF0 : vF = 0#64) : AInv env ret top regs m lv R X := by
  obtain ⟨hL, hR, l0, p0, c0, lA⟩ := hS
  exact ⟨h2, h19, by rw [lA, h27], by rw [p0, h13], by rw [l0, h22], by rw [l0, c0, hF0], hR, hL⟩

/-- **`RInv` at no round from the spills** with a fold. -/
theorem rinv_of {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat} {vF q : Word}
    {R : Reg → Word}
    (hS : LvM env ret top regs m lv X ∧ RdW top lv X ∧ vecLen X (top + 18446744073709551344#64) = 0#64 ∧
      vecPtr X (top + 18446744073709551344#64) = q ∧ vecCap X (top + 18446744073709551344#64) = vF ∧
      vecLen X (top + 18446744073709551296#64) = vecLen M (top + 18446744073709551296#64))
    (h2 : R .x2 = top + 18446744073709550912#64) (h8 : R .x8 = regs .x10) (h19 : R .x19 = 18446744073709551615#64)
    (h27 : vecLen M (top + 18446744073709551296#64) = R .x27) (h9 : R .x9 = R .x27 <<< 4) (h18 : R .x18 = vF)
    (hF0 : vF ≠ 0#64) : RInv env ret top regs m lv 0 R X := by
  obtain ⟨hL, hR, l0, -, c0, lA⟩ := hS
  have hv := Layout.FormReprT.vecT_buf hL.aV
  have hpos : 0 < vF.toNat := by
    rcases Nat.eq_zero_or_pos vF.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hF0
    · exact h
  refine ⟨h2, h8, h19, by rw [lA, h27], ?_, by rw [c0]; exact hpos, by rw [h18, c0]; simp, by rw [l0], hR, hL⟩
  rw [h9, ← h27, ← lA]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

open Lean Elab Tactic Meta in
/-- Names the memory of a total goal `X`, with `hXe : … = X`. -/
elab "gen_mem" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    unless t.isApp do throwError "gen_mem: not a total goal"
    let s ← whnfR t.appArg!
    unless s.isApp do throwError "gen_mem: no state"
    let (_, g') ← g.generalize #[{ expr := s.appArg!, xName? := some `X, hName? := some `hXe }]
    replaceMainGoal [g']

set_option hygiene false in
/-- A word of the frame at or above the stack pointer. -/
local macro "tl" : tactic =>
  `(tactic| exact Tactic.le_of_toNat
    (by rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **A level's start** (step 51): to the round loop's head with no round done, or, with no fold, past it. -/
theorem lvl_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needH : Nat} (hnA : 704 + needA ≤ need) (hnH : 704 + needH ≤ need)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA) (hhe : Aborts env p L.handleError.idx needH)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hrl : ∀ R M, RInv env ret top regs m lv 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩)
    (haf : ∀ R M, AInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hV
  obtain ⟨h2, h21, h19, h18, h26, h11, hlv, h12, hw6, ha6, hw25, ha25, hq, hB, h8, hvA, hlA, hpA, hG, hfA, hfG, hAG⟩ :=
    hV
  have hac : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop) :=
    hal.mono_stop fun _ _ _ _ _ h => h.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  obtain ⟨-, ld6, al6⟩ := idx8 hw6 ha6 hlv hW
  obtain ⟨-, ld25, al25⟩ := idx8 hw25 ha25 hlv hW
  have hR := And.intro h2 (And.intro h21 (And.intro h19 (And.intro h18 (And.intro h26 h11))))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hB (And.intro h8 (And.intro hvA (And.intro hlA (And.intro hpA (And.intro hG
    (And.intro hfA (And.intro hfG (And.intro hAG hq)))))))))
  clear hB h8 hvA hlA hpA hG hfA hfG hAG hq
  rv_symT hp stop [260, 482] with [hL, hlim, al6, al25] using [hac, hhe]
  all_goals try (first | exact ld6 | exact ld25)
  all_goals
    obtain ⟨hB, h8, hvA, hlA, hpA, hG, hfA, hfG, hAG, hq⟩ := hX.down
    have hlay := env.layout
    have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
    have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
    have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have htop := hW.top_le
    have cap := Runtime.CloneT.shl_ok (s := 5) (by decide) hc_1
    rw [show (2 : Nat) ^ 5 = 32 from rfl,
      show (9223372036854775800#64 : Word).toNat = 9223372036854775800 from rfl] at cap
  · gen_mem
    refine haf _ _ (ainv_of (spill_ok ?_ hO0 hlim hnx htop h16 ?_ hn0 hvA hpA hG hfA hfG hAG ?_ h8 ?_ ?_ ?_ ?_
      (.inl (by rw [hc]; rfl)) (by rw [hc]; decide) hc.symm (.inl hc) hlv h12 hw6 ha6 hw25 ha25 hq
      (shl3 hw6 hlv) hXe.symm) rfl rfl hlA rfl rfl hc)
    · repeat' (first | exact hB | refine (base_slot ?_ hO0 hlim hnx ?_ ?_).1)
      all_goals tn
    · repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
      all_goals tn
    · intro c hc; rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rd
    all_goals rd
  · exfalso; apply hc; apply BitVec.eq_of_toNat_eq
    have e := congrArg BitVec.toNat hc_2
    rw [cap.1, show (0#64 : Word).toNat = 0 from rfl] at e
    rw [show (0#64 : Word).toNat = 0 from rfl]
    omega
  · rw [cap.1]; omega
  · exact absurd (by rw [hc]; rfl) hc_2
  · have hF1 : env.Frame top Tactic.F M _ := Env.Frame.trans (by
      repeat' (first | exact Env.Frame.refl hnM | refine fr_store ?_ ?_ ?_)
      all_goals tn) hret2_14 (by tn) (fun _ h => False.elim h)
    have hT := tr_frame (ret := ret) (by
      repeat' (first | exact hB | refine (base_slot ?_ hO0 hlim hnx ?_ ?_).1)
      all_goals tn) hO0 (by tn) (by omega) hret2_14 (fun _ h => False.elim h)
    obtain ⟨b2, -⟩ := base_call (ret := ret) (by
      repeat' (first | exact hB | refine (base_slot ?_ hO0 hlim hnx ?_ ?_).1)
      all_goals tn) hlim htr hro hret2_14 hret2_19 hret2_15 (fun _ h => False.elim h) (fun a h _ => keep2_1 a h)
      hT.1 hT.2
    have hq1 := hret2_14.1
    gen_mem
    refine hrl _ _ (rinv_of (spill_ok b2 hO0 hlim hnx htop h16 hF1 hn0 hvA hpA hG hfA hfG hAG ?_ h8 ?_ ?_ ?_ ?_
      (.inr ⟨by omega, by unfold Env.Live; omega, hret2_17⟩) (by omega) rfl (.inr hret2_16) hlv h12 hw6 ha6 hw25 ha25 hq
      (shl3 hw6 hlv) hXe.symm) rfl h8 rfl hlA rfl rfl hc)
    · intro c hc
      refine (keep2_1 _ ?_).trans ?_
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tl
      · rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rd
    all_goals exact (keep2_1 _ (by tl)).trans (by rd)

end Rv64mc.Proof.Whir.VerifyWhirT

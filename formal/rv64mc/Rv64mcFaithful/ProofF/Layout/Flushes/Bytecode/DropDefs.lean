/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.DropDefs

  **What `bytecode`'s drops share**: a drop's state (`St`: `sp`, the allocator's addresses, the concatenation's
  pointer and length in `s1` and `s2`, the words at and above `sp` as at a snapshot `Ms`, the memory written only
  where a free may write, the static data, the code), the state between frees (`X`, with `HS`'s blocks left to free),
  and one free site closing a step (`site_step`).

  ## Main definitions

  * `St`, `X`

  ## Main results

  * `site_step`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Bytecode.C2
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free
import Rv64mcFaithful.ProofF.Shared.Lemmas.DropBridge

namespace Rv64mc.ProofF.Layout.Flushes.Bytecode

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps
open Rv64mc.ProofF.Alloc.Deallocate
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Layout.Flushes.Bytecode (Link tmpl)

/-- **A drop's state**: `sp`, the allocator's addresses in `s0` and `s8`, `k9` and `k18` in `s1` and `s2`, the words
at and above `sp` as at the snapshot `Ms`, the memory written only where a free may write (`Wr` from `sp`, over the
blocks in use `Ls` with `own` to free), the static data, the code. -/
def St (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (k9 k18 : Word) (r : Reg → Word)
    (M : MachineState) : Prop :=
  r .x2 = spOf top ∧ r .x8 = 0xa0002010#64 ∧ r .x24 = 0xa0002008#64 ∧ r .x9 = k9 ∧ r .x18 = k18 ∧
    (∀ a : Word, spOf top ≤ a → M.getMem a = Ms.getMem a) ∧ FrameW (Wr env (spOf top) Ls own) Ms M ∧
    env.Static M ∧ M.code = m0.code

/-- Between the frees: `later` left to free, `fin` in use at the end. -/
def X (env : EnvH) (top : Word) (m0 Ms : MachineState) (Ls own : List Hole) (k9 k18 : Word) (later fin : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  St env top m0 Ms Ls own k9 k18 r M ∧ HS env Ls own Ms M later fin

/-- The state at `pc` of `bytecode`, with registers `r` and memory `M` (the drops' name for `At`). -/
abbrev AtD (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {needP needS needC needK needD : Nat}
  {top ret : Word} {m0 : MachineState} {R0 : Reg → Word} {live own : List Hole} {τ : Nat} {f : Flushes}
  {operands : List Form} {ebs obs : List Hole}

/-- **A free site closes a step**: after the call and the `used` update, the drop's state for any registers that
keep `St`'s, the heap's state without the freed block, the words at and above `sp`. -/
theorem site_step (F : Fx env p i L needP needS needC needK needD top m0 R0 live own τ f operands ebs obs)
    {Ms : MachineState} {Ls own2 : List Hole} {k9 k18 : Word} {regsC r1 : Reg → Word} {M m1 : MachineState}
    {h : LHeap} {lv : List Hole} {b : Hole} {rem fin : List Hole}
    (hfr : ∀ a : Word, spOf top ≤ a → M.getMem a = Ms.getMem a) (hF : FrameW (Wr env (spOf top) Ls own2) Ms M)
    (hcode : M.code = m0.code) (hat : AllocAt env.alloc M h lv)
    (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own2) (hd : lv.diff (b :: rem) = fin)
    (hlo : ∀ c ∈ Ls, c ∉ own2 → c ∈ lv) (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = Ms.getMem a)
    (hC2 : regsC .x2 = spOf top) (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    (∀ r' : Reg → Word, r' .x2 = spOf top → r' .x8 = 0xa0002010#64 → r' .x24 = 0xa0002008#64 → r' .x9 = k9 →
      r' .x18 = k18 → St env top m0 Ms Ls own2 k9 k18 r' (m1.setMem allocA (m1.getMem allocA - r1 .x11))) ∧
      HS env Ls own2 Ms (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin ∧
      ∀ a : Word, spOf top ≤ a → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M.getMem a := by
  have hstk := F.stkD
  have eS : (spOf top).toNat = top.toNat - 208 := toNat_neg rfl (by omega)
  obtain ⟨hHS, hWr, hab, hS', hc'⟩ := free_site F.hae (top := spOf top) hC2 (by rw [eS]; omega) le_rfl
    hat hn hin hd hlo hkp h10 h11 h13 hf hpost hS1 hc1
  exact ⟨fun r' a2 a8 a24 a9 a18 => ⟨a2, a8, a24, a9, a18,
    fun a ha => (hab a ha).trans (hfr a ha), FrameW.trans hF hWr fun _ h => h, hS', hc'.trans hcode⟩, hHS, hab⟩

end Rv64mc.ProofF.Layout.Flushes.Bytecode

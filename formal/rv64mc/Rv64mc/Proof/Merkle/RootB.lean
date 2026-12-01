/-
  Rv64mc.Proof.Merkle.RootB

  `MerklePath::root` never aborts where the heap at entry holds its budget (`specB`, `rootBudget`: `hash_leaf`'s,
  `HashLeafB.hlBudget`, over the leaf's word count at `a1 + 16`): `RootT`'s total contract with no stopping set,
  under `PreB`, `RootT.PreT` and `Fits`. Only `hash_leaf` allocates or can abort (`hash_pair` and `memcpy` return),
  so the proof is `RootT.total`'s with `hash_leaf` through `HashLeafB`; `RootT.exit_ok` and `RootT.loop` are reused.
  `PreBP` adds the digest's slot `Placed` (for `HoldsT.within`; the path is owned, its leaf and siblings `Live`).

  ## Main definitions

  * `rootBudget`, `PreB`, `PreBP`, `specB`

  ## Main results

  * `total`, `totalP`, `preBP_lower`
-/

import Rv64mc.Proof.Merkle.RootT
import Rv64mc.Proof.Merkle.HashLeafB
import Rv64mc.Proof.Multilinear.OwnSliceB

namespace Rv64mc.Proof.Merkle.RootB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Merkle.RootT (PreT exit_ok loop cnt_eq le_of_inWin slot_facts)
open Rv64mc.Gen.Verifier.Merkle.MerklePath.Root (Link tmpl)

/-- `root`'s budget: `hash_leaf`'s over the leaf's word count. -/
def rootBudget (regs : Reg → Word) (m : MachineState) : Nat :=
  32 * (m.getMem (regs .x11 + 16#64)).toNat + 32

/-- The precondition with no abort: `RootT.PreT` and `Fits`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ Fits env rootBudget regs m

/-- `PreB` with the digest's slot `Placed`, what `HoldsT.within` asks. -/
def PreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreB env regs m ∧ Placed env m (regs .x10) Layouts.Digest.byteSize

/-- **`MerklePath::root` with no abort**: `PreB` to `True`, writing at most the slot's doublewords. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True) (fun regs _ => Spec.Hash.DigestOut (regs .x10))

set_option hygiene false in
/-- A saved register's slot after `hash_leaf` (call 1; its `out` is the digest at `sp`), read through the prologue's
    stores. -/
local macro "slot_l" k:num c:term:max : tactic => `(tactic| (
  rw [keep1_1 _ (slot_facts (c := $c) (e := 18446744073709551504#64) (k := $k) (d := 112) (by decide) (by decide)
      h112 (by decide) (by decide) (by decide) (by decide) hpre_16).1
    (slot_facts (c := $c) (e := 18446744073709551504#64) (k := $k) (d := 112) (by decide) (by decide) h112
      (by decide) (by decide) (by decide) (by decide) hpre_16).2]
  simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]))

set_option rv_sym.heap true in
/-- **`MerklePath::root` never aborts where the heap holds its budget.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needL needP needC : Nat} (hnL : 112 + needL ≤ need) (hnP : 112 + needP ≤ need)
    (hnC : 112 + needC ≤ need)
    (hhl : HashLeafB.specB env p L.hashLeaf.idx needL) (hhp : HashPairT.specT env p L.hashPair.idx needP)
    (hcp : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC) : specB env p i need := by
  show HoldsT env p i need (fun regs m => PreT env regs m ∧ Fits env rootBudget regs m) (fun _ _ _ _ => True)
    (fun regs _ => Spec.Hash.DigestOut (regs .x10))
  have hhl' : HoldsT env p L.hashLeaf.idx needL
      (fun regs m => HashLeafT.PreT env regs m ∧ Fits env HashLeafB.hlBudget regs m) (fun _ _ _ _ => True)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)) := hhl
  rv_autoT hp stop [262, 248] with [hL] using [hhl', hhp, hcp]
  -- `omega` here would split the precondition's disjunctions: the bound by terms.
  all_goals have h112 : 112 ≤ top.toNat :=
    Nat.le_trans (Nat.le_add_right 112 needC) (Nat.le_trans hnC (Nat.le_trans (Nat.le_add_left need _) hpre_3))
  all_goals have ho : env.Owned m top (regs .x10) Layouts.Digest.byteSize := ⟨hpre_2 ▸ hpre_6, hpre_7⟩
  · -- no siblings
    refine exit_ok env p i L hp hL hnC hcp hk hpre_3 hpre_16 hpre_17 hpre_5 ho hpre_8 _ _
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals clear hpre_6 hpre_8 hpre_9 hpre_11 hpre_13 hpre_14
    all_goals try simp only [Tactic.rf]
    case refine_6 => slot_l 8 18446744073709551608#64
    case refine_7 => slot_l 16 18446744073709551600#64
    case refine_8 => slot_l 24 18446744073709551592#64
    case refine_9 => slot_l 32 18446744073709551584#64
    case refine_10 => slot_l 40 18446744073709551576#64
    case refine_11 => slot_l 48 18446744073709551568#64
    all_goals rv_closeT
  · -- into the loop
    have hn0 : (m.getMem (regs .x11 + 40#64)).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    obtain ⟨hlv, hwn⟩ := hpre_14.resolve_left hn0
    have h32 := le_of_inWin hpre_17 hwn
    refine loop env p i L hp hL hnP hnC hhp hcp hk hpre_3 hpre_16 hpre_17 hpre_5 ho hpre_8 hlv hwn
      ((m.getMem (regs .x11 + 40#64)).toNat - 1) _ _ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals clear hpre_6 hpre_8 hpre_9 hpre_11 hpre_13 hpre_14 hwn
    all_goals try simp only [Tactic.rf]
    case refine_3 =>
      rw [show (m.getMem (regs .x11 + 40#64)).toNat - ((m.getMem (regs .x11 + 40#64)).toNat - 1 + 1) = 0 by omega]
      simp
    case refine_4 =>
      rw [show (m.getMem (regs .x11 + 40#64)).toNat - ((m.getMem (regs .x11 + 40#64)).toNat - 1 + 1) = 0 by omega]
    case refine_5 => exact cnt_eq hn0 (by omega)
    case refine_6 => omega
    case refine_10 => slot_l 8 18446744073709551608#64
    case refine_11 => slot_l 16 18446744073709551600#64
    case refine_12 => slot_l 24 18446744073709551592#64
    case refine_13 => slot_l 32 18446744073709551584#64
    case refine_14 => slot_l 40 18446744073709551576#64
    case refine_15 => slot_l 48 18446744073709551568#64
    all_goals rv_closeT

/-- **`MerklePath::root` never aborts from `PreBP`**: `total`, its precondition strengthened. -/
theorem totalP {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need) :
    HoldsT env p i need (PreBP env) (fun _ _ _ _ => True) (fun regs _ => Spec.Hash.DigestOut (regs .x10)) :=
  Isa.TContract.mono h (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
    (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h

variable {env : Env}

/-- `PreBP` at the heap end `hE = NEXT + rootBudget`: the slot `Placed`, the path owned, its leaf and siblings
    `Live`. -/
theorem preBP_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreBP env) ret top regs m)
    (hle : (env.next m).toNat + rootBudget regs m = hE.toNat) : PreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨⟨ho, hw, hop, hwp, ha, hl, hsb⟩, hf⟩, hpl⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨⟨ho, Runtime.WinB.InWin.lower hw hpl hn hge, hop,
    Runtime.WinB.InWin.lower hwp (Multilinear.OwnSliceB.placed_of_owned hop hlim) hn hge, ha, ?_, ?_⟩, ?_⟩, hpl⟩
  · exact hl.imp id fun ⟨hlv, hwl⟩ => ⟨hlv, Runtime.WinB.InWin.lower hwl (.inl hlv) hn hge⟩
  · exact hsb.imp id fun ⟨hlv, hwl⟩ => ⟨hlv, Runtime.WinB.InWin.lower hwl (.inl hlv) hn hge⟩
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

end Rv64mc.Proof.Merkle.RootB

/-- info: 'Rv64mc.Proof.Merkle.RootB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Merkle.RootB.total

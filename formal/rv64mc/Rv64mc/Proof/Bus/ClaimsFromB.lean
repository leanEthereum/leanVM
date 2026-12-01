/-
  Rv64mc.Proof.Bus.ClaimsFromB

  `<Vec<ColumnClaim> as From<[ColumnClaim; 2]>>::from` never aborts where the heap at entry holds its 96-byte block
  and `alloc`'s rounding (`FromSpecB`): `alloc` is called under `Fits` (`AllocB`), so its block is not null and
  `panic_nounwind_fmt` is reached on no path. The proof is `ClaimsFromT.total`'s, with `alloc` through `AllocSpecB`.

  ## Main definitions

  * `claimsBudget`, `FromPreB`, `FromSpecB`

  ## Main results

  * `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Bus.ClaimsFromT
import Rv64mc.Proof.Runtime.AllocB
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Bus.ClaimsFromB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Proof.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Runtime.AllocB (AllocSpecB allocBudget)
open Rv64mc.Proof.Runtime.MemcpyT (MemcpySpecT)
open Rv64mc.Proof.Runtime.TryAllocateInZT (getByte_setMem_apart)
open Rv64mc.Proof.Runtime.CloneT (toNat_add_neg)
open Rv64mc.Proof.Bus.ClaimsFromT (FromPreT FromPostT)

/-- `from`'s budget: the block of two 48-byte claims and `alloc`'s rounding. -/
def claimsBudget (_regs : Reg → Word) (_m : MachineState) : Nat := 103

/-- `from`'s precondition with no abort: `FromPreT` and `Fits`. -/
def FromPreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  FromPreT env regs m ∧ Fits env claimsBudget regs m

/-- **`Vec<ColumnClaim>::from([ColumnClaim; 2])` with no abort.** -/
def FromSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (FromPreB env) (FromPostT env) SretVecOut

set_option rv_sym.heap true in
/-- **`Vec<ColumnClaim>::from` with no abort**, with 32 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat)
    (L : Gen.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.Link)
    (hp : p[i]? = some (Gen.Alloc.Vec.VecColumnClaim.AsFromArrColumnClaimN2.From.tmpl L)) (hL : L.WF p)
    {need needA needM needP : Nat} (hnA : 32 + needA ≤ need) (hnM : 32 + needM ≤ need) (hnP : 32 + needP ≤ need)
    (hal : AllocSpecB env p L.alloc.idx needA) (hcp : MemcpySpecT env p L.memcpy.idx needM)
    (hpa : Aborts env p L.panicNounwindFmt.idx needP) : FromSpecB env p i need := by
  rv_autoT hp with [hL] using [hal, hcp, hpa]
  all_goals simp only [rvCapAt, rvPtrAt, Layouts.RawVecInner.cap, Layouts.RawVecInner.ptr] at *
  all_goals try rv_closeT
  all_goals
    have hl := env.layout
    have hW : Windows env top m := ‹_›
    have hEnd := hW.heapEnd_le
    have hge := hW.next_ge
    have hsrc : (regs .x11).toNat + 96 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x11).toNat := by
      rw [← hpre_2]; exact hpre_11
    have hown : (regs .x10).toNat + 24 ≤ (env.next m).toNat ∨ top.toNat ≤ (regs .x10).toNat := by
      rw [← hpre_2]; exact hpre_6
    have hn1 := hret1_14.2.1
    have ht32 : (top + 18446744073709551584#64).toNat = top.toNat - 32 := toNat_add_neg rfl (by omega)
    simp only [show (96#64 : Word).toNat = 96 from rfl] at *
  -- `memcpy`'s ranges: the fresh block, and the source below `NEXT` or in a caller's frame
  · exact Or.inr ⟨.inl ⟨by omega, by omega⟩, by unfold OffStack; omega,
      MemsetT.InWin.inWindow hpre_10 hW, by unfold OffStack; omega⟩
  -- the bytes copied, apart from the header's three words and from the prologue's slots
  · intro k hk
    have hx : (r1 .x10 + BitVec.ofNat 64 k).toNat = (r1 .x10).toNat + k := toNat_add_ofNat (by omega)
    have h8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (by omega)
    have h16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (by omega)
    rw [getByte_setMem_apart (by omega), getByte_setMem_apart (by omega), getByte_setMem_apart (by omega),
      hret3_17 k (by omega)]
    have hs : (regs .x11 + BitVec.ofNat 64 k).toNat = (regs .x11).toNat + k := toNat_add_ofNat (by omega)
    have ha := toNat_alignToDword (regs .x11 + BitVec.ofNat 64 k)
    have ht8 : (top + 18446744073709551608#64).toNat = top.toNat - 8 := toNat_add_neg rfl (by omega)
    have ht16 : (top + 18446744073709551600#64).toNat = top.toNat - 16 := toNat_add_neg rfl (by omega)
    have ht24 : (top + 18446744073709551592#64).toNat = top.toNat - 24 := toNat_add_neg rfl (by omega)
    rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
      Env.next_setMem_stack (by omega)] at keep1_2
    refine (getByte_congr (keep1_2 _ (by omega))).trans ?_
    have hne : ∀ c : Word, (top + c).toNat + 8 ≤ top.toNat → top.toNat ≤ (top + c).toNat + 32 →
        top + c ≠ alignToDword (regs .x11 + BitVec.ofNat 64 k) := fun c h1 h2 he => by
      have := congrArg BitVec.toNat he
      omega
    rw [getByte_setMem_ne (hne 18446744073709551584#64 (by rw [ht32]; omega) (by rw [ht32]; omega)),
      getByte_setMem_ne (hne 18446744073709551592#64 (by rw [ht24]; omega) (by rw [ht24]; omega)),
      getByte_setMem_ne (hne 18446744073709551600#64 (by rw [ht16]; omega) (by rw [ht16]; omega)),
      getByte_setMem_ne (hne 18446744073709551608#64 (by rw [ht8]; omega) (by rw [ht8]; omega))]

/-- `FromPreB` at the heap end `hE = NEXT + 103`: the result's slot and the array `Owned` (below `NEXT` or above
    the stack pointer), so `Placed`. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (FromPreB env) ret top regs m)
    (hle : (env.next m).toNat + claimsBudget regs m = hE.toNat) : FromPreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hp, hw, ha, hw', ho⟩, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  refine ⟨⟨hp, WinB.InWin.lower hw ?_ hn hge, ha, WinB.InWin.lower hw' ?_ hn hge, ho⟩, ?_⟩
  · rcases hp.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x10).toNat by omega)
  · rcases ho.1 with h1 | h1
    · exact .inl h1
    · rw [ht] at h1
      exact .inr (show env.stackLimit.toNat ≤ (regs .x11).toNat by omega)
  · unfold Fits
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`from`'s heap use**: `NEXT` at most `103` bytes higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FromSpecB env p i need)
    (hl : ∀ hE, FromSpecB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (FromPreB env)
      (fun regs m r' m' => FromPostT env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + claimsBudget regs m) SretVecOut :=
  HoldsT.within (Pre := FromPreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Bus.ClaimsFromB

/-- info: 'Rv64mc.Proof.Bus.ClaimsFromB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.ClaimsFromB.total

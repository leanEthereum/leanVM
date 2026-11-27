/-
  Rv64mc.Proof.Layout.TablesT.Copy

  The copies of `tables` (function 175) into its buffer `B`: for each `c < 6`, `memcpy(B + 80 c, T_c, 72)` from the
  frame `Table` `T_c`, then its tag `c` at `B + 80 c + 72`. `BT env B M c`: the first `c` `Table`s of the buffer
  copied, each `TB` (a `Vec<E>` and a `Flushes` whose footprint avoids `B`) with its tag. `mstep` carries `G`, the
  `Table` at `top - 648` and `BT` across one copy and its tag.

  ## Main definitions

  * `BT`

  ## Main results

  * `mc_pre`, `mstep`
-/

import Rv64mc.Proof.Layout.TablesT.Mid
import Rv64mc.Proof.Runtime.MemcpyT

namespace Rv64mc.Proof.Layout.TablesT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (MemOk)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub fkeep)
open Rv64mc.Proof.Layout.TablesBaseT

variable {env : Env}

/-- **The first `c` `Table`s of the buffer `B`** copied, each with its tag. -/
def BT (env : Env) (B : Word) (M : MachineState) (c : Nat) : Prop :=
  ∀ i, i < c → TB env B M (B + BitVec.ofNat 64 (80 * i)) ∧
    M.getMem (B + BitVec.ofNat 64 (80 * i + 72)) = BitVec.ofNat 64 i

/-- **`memcpy`'s precondition** for a copy of 72 bytes from a frame `Table` into the buffer. -/
theorem mc_pre {m : MachineState} {top D S : Word} (hW : Windows env top m)
    (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (hD1 : 0x10000000 ≤ D.toNat)
    (hD2 : D.toNat + 72 ≤ env.heapEnd.toNat) (hS : top.toNat ≤ S.toNat + 928 ∧ S.toNat + 72 ≤ top.toNat) :
    (72#64 : Word).toNat = 0 ∨
      ((0x10000000 ≤ D.toNat ∧ D.toNat + (72#64 : Word).toNat ≤ env.heapEnd.toNat ∨
          env.stackLimit.toNat ≤ D.toNat ∧ D.toNat + (72#64 : Word).toNat ≤ 0xc0000000) ∧
        OffStack env (top + 18446744073709550688#64) D (72#64 : Word).toNat ∧
        inWindow S (72#64 : Word).toNat = true ∧
        OffStack env (top + 18446744073709550688#64) S (72#64 : Word).toNat) := by
  have hlay := env.layout
  have htl := hW.top_le
  have q928 := top_sub (top := top) (c := 18446744073709550688#64) (k := 928) rfl (by omega)
  have hna := hW.nextAddr_ge
  have e : (72#64 : Word).toNat = 72 := rfl
  rw [e]
  refine .inr ⟨.inl ⟨hD1, hD2⟩, .inl (by omega), inWindow_iff.2 (by omega), .inr (by omega)⟩

/-- **A copy into the buffer and its tag** (`c < 6`): from the frame `Table` at `S` to `D = B + 80 c`, the tag `V = c`
    at `E = B + 80 c + 72`. `G`, the `Table` at `top - 648` and the buffer's first `c` `Table`s kept, the `c`-th
    added. -/
theorem mstep {m M M1 : MachineState} {top ret B D S E V : Word} {regs R : Reg → Word} {c : Nat}
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 928 ≤ top.toNat) (h16 : top.toNat % 16 = 0)
    (hc : c < 6) (hG : G env top ret regs m B 4 M) (hT4 : TB env B M (top + 18446744073709550968#64))
    (hBT : BT env B M c) (hS : TB env B M S) (hSf : top.toNat ≤ S.toNat + 928 ∧ S.toNat + 72 ≤ top.toNat)
    (hS8 : S.toNat % 8 = 0)
    (hf : env.Frame (top + 18446744073709550688#64) (CopyOut R M) M M1) (r10 : R .x10 = D) (r12 : R .x12 = 72#64)
    (hcp : ∀ k, k < (72#64 : Word).toNat → M1.getByte (D + BitVec.ofNat 64 k) = M.getByte (S + BitVec.ofNat 64 k))
    (hcode : M1.code = M.code) (hst : env.Static M1)
    (hD : D = B + BitVec.ofNat 64 (80 * c)) (hE : E = B + BitVec.ofNat 64 (80 * c + 72))
    (hV : V = BitVec.ofNat 64 c) :
    G env top ret regs m B 4 (M1.setMem E V) ∧ TB env B (M1.setMem E V) (top + 18446744073709550968#64) ∧
      BT env B (M1.setMem E V) (c + 1) := by
  have hlay := env.layout
  have htl := hW.top_le
  obtain ⟨hM, hB1, hB2, hB3, -, -⟩ := id hG
  have hx := hM.1.2.1
  have hge := hW.next_ge
  have hmM := hM.next_le
  have q648 := top_sub (top := top) (c := 18446744073709550968#64) (k := 648) rfl (by omega)
  have q928 := top_sub (top := top) (c := 18446744073709550688#64) (k := 928) rfl (by omega)
  have eB : ∀ j, j < 480 → (B + BitVec.ofNat 64 j).toNat = B.toNat + j := fun j hj => toNat_add_ofNat (by omega)
  have eD : D.toNat = B.toNat + 80 * c := by rw [hD, eB _ (by omega)]
  have eE : E.toNat = B.toNat + 80 * c + 72 := by rw [hE, eB _ (by omega)]; omega
  have ho : ∀ a, CopyOut R M a → D.toNat ≤ a.toNat ∧ a.toNat < D.toNat + 72 := fun a ha => by
    unfold CopyOut at ha; rw [r10, r12] at ha
    exact Hash.KeccakFT.dwords_bounds ha (by omega)
  have hn1 := hf.1
  have hx1 := hf.2.1
  have kp : ∀ x : Word, (top.toNat ≤ x.toNat + 928 ∨ x.toNat < (env.next M).toNat) → ¬ CopyOut R M x →
      M1.getMem x = M.getMem x := fun x hx' hno => by
    rcases hx' with h | h
    · exact fkeep hf (.inr (by omega)) (.inr (by omega)) (fun e => by rw [e] at h; omega) hno
    · exact fkeep hf (.inl (by omega)) (.inl h) (fun e => by rw [e] at h; omega) hno
  have kB : ∀ x : Word, (top.toNat ≤ x.toNat + 928 ∨ x.toNat < (env.next M).toNat ∧
      (x.toNat < D.toNat ∨ D.toNat + 72 ≤ x.toNat)) → M1.getMem x = M.getMem x := fun x hx' =>
    kp x (by omega) fun h => by have := ho x h; omega
  have hM1 : MemOk env top Tactic.F cs (vs ret regs) m M1 :=
    hM.call (K := 40) Runtime.SavedT.slots_le (by omega) (by omega) hf hcode hst
      (fun a ha => Tactic.mw_fresh ⟨by have := ho a ha; omega, by have := ho a ha; omega⟩)
      (fun a l1 l2 => kB a (.inl (by omega)))
  have hkB : ∀ x : Word, x.toNat < (env.next M).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
      M1.getMem x = M.getMem x := fun x l1 l2 => kB x (.inr ⟨l1, by omega⟩)
  have hG1 : G env top ret regs m B 4 M1 := hG.agree hW hlim h16 (le_refl _) hM1 hn1 fun x hx' => kB x (by
    rcases hx' with hx' | hx'
    · unfold Prot at hx'; omega
    · exact .inr ⟨hx'.1, by omega⟩)
  have hD8 : D.toNat % 8 = 0 := by omega
  have hDw : InWin env D 72 := .inl ⟨by omega, by omega⟩
  have hTD : TB env B M1 D := hS.copy hn1 hDw hD8 (fun w hw => SumFlatT.cp_word (n := 72) (w := w) hD8 hS8
    (by omega) (by omega) (by omega) fun k hk => hcp k (by rw [show (72#64 : Word).toNat = 72 from rfl]; exact hk)) hkB
  have hT41 : TB env B M1 (top + 18446744073709550968#64) := hT4.keep hn1 (.inr ⟨by omega, by omega⟩) (by omega)
    (fun b l1 l2 => kB b (.inl (by omega))) hkB
  have hBT1 : ∀ i, i < c → TB env B M1 (B + BitVec.ofNat 64 (80 * i)) ∧
      M1.getMem (B + BitVec.ofNat 64 (80 * i + 72)) = BitVec.ofNat 64 i := fun i hi => by
    have e1 := eB (80 * i) (by omega)
    have e2 := eB (80 * i + 72) (by omega)
    refine ⟨(hBT i hi).1.keep hn1 (.inl ⟨by omega, by omega⟩) (by omega) (fun b l1 l2 => kB b (.inr ⟨by omega, by
      omega⟩)) hkB, ?_⟩
    rw [kB _ (.inr ⟨by omega, by omega⟩)]; exact (hBT i hi).2
  have hx2 := hM1.1.2.1
  obtain ⟨hM2, hn2⟩ := hM1.fresh (K := 40) (a := E) (v := V) Runtime.SavedT.slots_le (by omega) (by omega)
    (by omega)
  have kE : ∀ x : Word, x.toNat ≠ E.toNat → (M1.setMem E V).getMem x = M1.getMem x := fun x h => get_ne h
  have hkE : ∀ x : Word, x.toNat < (env.next M1).toNat → (x.toNat < B.toNat ∨ B.toNat + 480 ≤ x.toNat) →
      (M1.setMem E V).getMem x = M1.getMem x := fun x l1 l2 => kE x (by omega)
  have hn2' : (env.next M1).toNat ≤ (env.next (M1.setMem E V)).toNat := by rw [hn2]
  refine ⟨hG1.agree hW hlim h16 (le_refl _) hM2 hn2' fun x hx' => kE x ?_,
    hT41.keep hn2' (.inr ⟨by omega, by omega⟩) (by omega) (fun b l1 l2 => kE b (by omega)) hkE, fun i hi => ?_⟩
  · rcases hx' with hx' | hx'
    · unfold Prot at hx'; omega
    · omega
  · have e1 := eB (80 * i) (by omega)
    have e2 := eB (80 * i + 72) (by omega)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · refine ⟨(hBT1 i hi).1.keep hn2' (.inl ⟨by omega, by omega⟩) (by omega) (fun b l1 l2 => kE b (by omega)) hkE,
        ?_⟩
      rw [kE _ (by omega)]; exact (hBT1 i hi).2
    · subst hi
      refine ⟨?_, ?_⟩
      · rw [← hD]
        exact hTD.keep hn2' hDw hD8 (fun b l1 l2 => kE b (by omega)) hkE
      · rw [← hE, MachineState.getMem_setMem_eq, hV]

end Rv64mc.Proof.Layout.TablesT

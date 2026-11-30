/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Bs2bLem

  What the bytecode's check (instructions 318 to 364) of `verify_bus_balance` needs beside its calls: the join at
  instruction 364 (`BInvF`: `BusBalT.BInv`, the run from there `fromFw`, the values), the bytecode apart from the
  writes (`bcApart_of`, from `PreR`), owned over its whole header at the call (`bc_owned`: the claims' buffer,
  allocated after the entry, puts `NEXT` 192 bytes above the entry's), `Kv` from a frame range and the heap
  (`kv_of`), a vector kept (`evec_kv`), the checked byte (`chk_false`, `chk_true`).

  ## Main definitions

  * `BInvF`

  ## Main results

  * `bcApart_of`, `next_grow`, `bc_owned`, `kv_of`, `evec_kv`, `chk_false`, `chk_true`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.Bs2bCalls
import Rv64mc.Proof.Bus.BusBalW.Mid.BcGhost
import Rv64mc.Proof.Bus.BusBalW.Tail.Res

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM BInv BcApart FR)

/-- **At the framework** (instruction 364): `BInv`; the run from there `fromFw` at the head's values `v`, the share
    and the bytecode point `bcp`; the transcript at `tc`; `MidV`; the share's limbs at `sp + 0x230`, `sp + 0x238`;
    the bytecode point at `sp + 0x240`. -/
def BInvF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  BInv env ret top regs m R M ∧ ∃ v share bcp tc,
    a.G = (fromFw a.l v share bcp).map (·, tc) ∧ TrF env a regs M tc ∧ MidV env a top M v ∧
    M.getMem (top + 18446744073709551024#64) = (Model.limbs share).1 ∧
    M.getMem (top + 18446744073709551032#64) = (Model.limbs share).2 ∧
    Spec.Bus.EVecAt env M (top + 18446744073709551040#64) bcp

variable {env : Env} {a : Arg} {top : Word} {regs : Reg → Word} {m M X Y : MachineState}

/-- **The bytecode apart from the result and the transcript**, from `PreR`. -/
theorem bcApart_of (hA : PreA env a regs m) : BcApart regs m := by
  obtain ⟨-, -, -, -, -, a1, a2⟩ := hA.1
  unfold Rv64mc.Spec.Bus.VerifyBusBalance.bytecodeOf Apart at a1 a2
  unfold BcApart Apart
  simp only [Layouts.Bytecode.byteSize, Layouts.ResultBusResult.byteSize, Layouts.Layout.bytecode,
    Layouts.Transcript.byteSize] at a1 a2 ⊢
  exact ⟨by omega, by omega⟩

/-- **`NEXT` 192 bytes above the entry's**: the claims' buffer, allocated after the entry, is live. -/
theorem next_grow {h : Word} {cs : List ColumnClaim} (hc : (env.next m).toNat ≤ (vecPtr M h).toNat)
    (hv : ClaimsV env M h cs) (hl : cs.length = 4) : (env.next m).toNat + 192 ≤ (env.next M).toNat := by
  obtain ⟨ptr, cap, hV, hL⟩ := hv
  rw [hV.ptr_eq] at hc
  unfold Env.Live at hL
  rw [hl] at hL
  simp only [Layouts.ColumnClaim.byteSize] at hL
  omega

theorem claimsOf_length (l : Model.LayoutRust) (v : V1) : (claimsOf l v).length = 4 := by
  simp [claimsOf]

/-- **The bytecode's whole header owned at the call**: owned over its first 32 bytes at the entry, in a window,
    `NEXT` 32 bytes above the entry's, its header below `2^64`. -/
theorem bc_owned {q sp : Word} (ho : env.Owned m top q 32) (hq : q.toNat + 64 < 2 ^ 64) (hsp : sp.toNat ≤ top.toNat)
    (hn : (env.next m).toNat + 32 ≤ (env.next X).toNat) : env.Owned X sp q Layouts.Bytecode.byteSize := by
  unfold Env.Owned at ho ⊢
  simp only [Layouts.Bytecode.byteSize]
  omega

/-- **`Kv` from a frame range and the heap**: `[top - 992, top - 552)` and the heap below `NEXT` kept, `NEXT` no
    lower. -/
theorem kv_of (hF : FR (top.toNat - 992) (top.toNat - 552) X Y)
    (hlo : ∀ b : Word, b.toNat < (env.next X).toNat → Y.getMem b = X.getMem b)
    (hn : (env.next X).toNat ≤ (env.next Y).toNat) : Kv env top X Y :=
  ⟨hn, fun x hx => by
    rcases hx with hx | hx
    · exact hlo x hx
    · have h := vw_rng2 hx
      exact hF x h.1 (by omega)⟩

/-- **A vector kept**: its header's three words and the heap below `NEXT`. -/
theorem evec_kv {A : Word} {xs : List E} (h : Spec.Bus.EVecAt env X A xs) (hk : HeapKept env X Y)
    (h0 : Y.getMem A = X.getMem A) (h8 : Y.getMem (A + 8#64) = X.getMem (A + 8#64))
    (h16 : Y.getMem (A + 16#64) = X.getMem (A + 16#64)) : Spec.Bus.EVecAt env Y A xs :=
  Tail.lvec_mv hk h h0 h8 h16 fun _ hl he => Spec.Transcript.keepEList hk he hl

theorem chk_false {b : Bool} (h : BitVec.zeroExtend 64 (boolByte b) = 0#64) : b = false := by
  cases b
  · rfl
  · exact absurd h (by decide)

theorem chk_true {b : Bool} (h : ¬ BitVec.zeroExtend 64 (boolByte b) = 0#64) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

end Rv64mc.Proof.Bus.BusBalW.Mid

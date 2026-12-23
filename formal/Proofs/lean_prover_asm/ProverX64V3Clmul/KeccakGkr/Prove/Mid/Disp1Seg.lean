module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Steps
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Disp1Done
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Compose

/-!
# `Witness::prove`'s `BitFold`s dispatch: the segment `702 → 883` (x86-64)

`folds_883`: `Folds883Stmt` for the callees' contracts `Folds883H` (`malloc`, `__tls_get_addr`
through its PLT entry, the futex wake, `drain`'s and the trampoline's contracts on the folds job
`FoldsDrainSpec`, `FoldsInlineSpec`, the closure's vtable) and the kit's `DispSpec` for `K1`'s code:
from the groups (`c702`) to the buffer (`c731`, `c702_step`, `c724_step`), `__tls_get_addr`
(`c731_step`, `c745_step`) and the dispatch (`disp_883`) to the `BitFold`s built (`c883`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

variable [Host]

/-- **The callees' contracts `702 → 883` takes**: `malloc`; `__tls_get_addr` and its PLT entry;
the closure's vtable; for some stack sizes within the call's, the futex wake's, `drain`'s on the
published folds job and the trampoline's. -/
def Folds883H (c : Call) : Prop :=
  MallocSpec c.rt c.S ∧ TlsGetAddrSpec c.rt c.S c.X.tb ∧ PltJmp "__tls_get_addr" ∧
    ProveVt c.Rd c.m0.dmem foldsVt foldsTramp ∧
    ∃ Sd Si Sw : Nat, Sd + drainFrame + 8 ≤ c.S ∧ Si + 8 ≤ c.S ∧ Sw + 8 ≤ c.S ∧
      FutexWakeSpec Sw ∧ FoldsDrainSpec c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell ∧
      FoldsInlineSpec c.rt Si c.X.T c.X.tbs c.X.off c.X.cell

end

public section

variable [Host] {k : Nat} {c : Call}

/-- **From the buffer** (`c731`) to the `BitFold`s built (`c883`), or a stop. -/
theorem from_731 (hp : Placed WitnessProve.code k) (he : Entry c) (hH : Folds883H c)
    (D : DispCode WitnessProve.code K1)
    (hds : ∀ {k c n Sd Si Sw Bf Val PreD PreI}, DispSpec D k c n Sd Si Sw Bf Val PreD PreI)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c731 (P731 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c883 (P883 c) g' st') st := by
  obtain ⟨-, htls, hplt, -, Sd, Si, Sw, hSd, hSi, hSw, hwake, hdr, hin⟩ := hH
  exact (c731_step hp he htls hplt hA).bind fun _ ⟨_, h⟩ ↦ (c745_step he hp h).bind
    fun _ ⟨_, h⟩ ↦ disp_883 hp he hSd hSi hSw hwake hdr hin D hds h

/-- **The `BitFold`s' dispatch** (`702 → 883`). -/
theorem folds_883 {H : Call → Prop} (hH : ∀ c, H c → Folds883H c)
    (D : DispCode WitnessProve.code K1)
    (hds : ∀ {k c n Sd Si Sw Bf Val PreD PreI}, DispSpec D k c n Sd Si Sw Bf Val PreD PreI) :
    Folds883Stmt H := @fun k c g st hp he hHc hA ↦ by
  have hF := hH c hHc
  refine (c702_step hp he hF.1 hA).bind fun _ h ↦ ?_
  rcases h with h | ⟨_, h⟩ | ⟨_, h⟩
  · exact .done _ (.inl h)
  · exact (c724_step hp he h).bind fun _ h ↦
      h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ from_731 hp he hF D hds h
  · exact from_731 hp he hF D hds h

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Prove.folds_883

end ProverX64V3Clmul.KeccakGkr.Prove

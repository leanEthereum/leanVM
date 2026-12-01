/-
  Rv64mc.Proof.Runtime.RaiseB

  **A functional contract proved at one heap end, combined with a no-abort contract at a lower one.** A functional
  proof (track P5's `…F`) takes its callees' total contracts, whose `alloc` holds only at the image's heap end
  (`hend`); `HoldsT.within` needs a caller's contract at every lower heap end (`Env.lowerHeap`). The machine does not
  depend on the environment, so a run of `e₀.lowerHeap h` is a run of `e₀`: from a no-abort contract at the lower end
  and a partial contract at `e₀` (from the functional total one, `HoldsT.holds_abort`), `HoldsT.of_holds_lower` gives
  the no-abort contract at the lower end with the functional postcondition too. Every `env.lowerHeap hE` of a lower
  end is again one of `e₀` (`Env.lowerHeap_lowerHeap`), and `e₀.lowerHeap e₀.heapEnd = e₀` (`Env.lowerHeap_self`),
  so a `Table` theorem stated at every `e₀.lowerHeap h` serves both the caller at `e₀` and `within`'s family.

  A caller stated at a plain `env` (B0's recipe) reaches that form through `Env.raise`: where the static data start at
  or above `HEAP_END` (at the image they start at the heap's end, `HEAP_END`), `env` is `env.raise.lowerHeap
  env.heapEnd` once its heap end is at most `HEAP_END` (`Env.raise_lowerHeap`), which `Windows` gives inside every
  contract (`HoldsT.of_heapEnd_le`).

  ## Main definitions

  * `Env.raise`

  ## Main results

  * `Env.lowerHeap_self`, `Env.lowerHeap_lowerHeap`, `Windows.raise`, `InWin.raise`, `HoldsT.of_holds_lower`
  * `Env.raise_heapEnd`, `Env.raise_lowerHeap`, `HoldsT.of_heapEnd_le`
-/

import Rv64mc.Core.HoldsB
import Rv64mc.Core.Holds
import Rv64mc.Proof.Runtime.MemsetT

namespace Rv64mc

open RiscvZkvm.Rv64 Lprog Lprog.RiscV

theorem Env.lowerHeap_self (e : Env) : e.lowerHeap e.heapEnd = e := by
  simp only [Env.lowerHeap, le_refl, ↓reduceIte]

/-- A lower end of a lower end is a lower end. -/
theorem Env.lowerHeap_lowerHeap (e : Env) (h hE : Word) :
    (e.lowerHeap h).lowerHeap hE = e.lowerHeap ((e.lowerHeap h).lowerHeap hE).heapEnd := by
  unfold Env.lowerHeap
  congr 1
  dsimp only
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `env` with its heap ending at `HEAP_END`, where its static data start no lower. -/
def Env.raise (env : Env) (hlo : 0x78000000 ≤ env.staticLo.toNat) : Env :=
  { env with
    heapEnd := 0x78000000#64
    layout := by have := env.layout; exact ⟨hlo, this.2⟩ }

theorem Env.raise_heapEnd (env : Env) (hlo : 0x78000000 ≤ env.staticLo.toNat) :
    (env.raise hlo).heapEnd = 0x78000000#64 := rfl

/-- **The bridge**: an `env` whose heap ends at most at `HEAP_END` is a lower end of its raise. -/
theorem Env.raise_lowerHeap (env : Env) (hlo : 0x78000000 ≤ env.staticLo.toNat)
    (he : env.heapEnd.toNat ≤ 0x78000000) : (env.raise hlo).lowerHeap env.heapEnd = env := by
  have he' : env.heapEnd.toNat ≤ (0x78000000#64 : Word).toNat := he
  cases env
  simp only [Env.lowerHeap, Env.raise, he', ↓reduceIte]

/-- `Windows` at the higher end, where that end is at most `HEAP_END`. -/
theorem Windows.raise {e₀ : Env} {h top : Word} {m : MachineState} (hw : Windows (e₀.lowerHeap h) top m)
    (he : e₀.heapEnd.toNat ≤ 0x78000000) : Windows e₀ top m :=
  { hw with heapEnd_le := he }

/-- `InWin` at the higher end. -/
theorem Proof.Runtime.MemsetT.InWin.raise {e₀ : Env} {h a : Word} {n : Nat}
    (hw : Proof.Runtime.MemsetT.InWin (e₀.lowerHeap h) a n) : Proof.Runtime.MemsetT.InWin e₀ a n := by
  have := e₀.lowerHeap_heapEnd_le h
  unfold Proof.Runtime.MemsetT.InWin at hw ⊢
  change _ ∨ (e₀.stackLimit.toNat ≤ a.toNat ∧ a.toNat + n ≤ 0xc0000000) at hw
  omega

namespace HoldsT

variable {e₀ : Env} {h : Word} {p : Lprog (Op Reg) Reg} {f : Nat} {need : Nat}
  {Pre Pre' : (Reg → Word) → MachineState → Prop}
  {Post Post' : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}
  {Out Out' : (Reg → Word) → MachineState → Word → Prop}
  {Stop : (Reg → Word) → MachineState → (Reg → Word) → MachineState → Prop}

/-- **A total contract at a lower heap end and a partial one at the higher end give the total one with both
    postconditions**, where the total one's precondition and `Windows` give the partial one's. -/
theorem of_holds_lower (ht : HoldsT (e₀.lowerHeap h) p f need Pre Post Out Stop)
    (hp : Holds e₀ p f need Pre' Post' Out')
    (hpre : ∀ regs m, Pre regs m → Windows (e₀.lowerHeap h) (regs .x2) m → Pre' regs m) :
    HoldsT (e₀.lowerHeap h) p f need Pre (fun regs m r' m' => Post regs m r' m' ∧ Post' regs m r' m') Out Stop :=
  (ht.contract.and_contract hp.contract
      (fun _ _ _ _ h => ⟨[], Isa.step_ok_of_ext_not_ok (fun _ _ _ _ h => by cases h) h⟩)
      (fun _ _ => WinOk.nil) fun _ _ _ _ _ h => h).mono
    (fun _ _ _ _ ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ =>
      ⟨⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩, ⟨he, hs, hst,
        by have := e₀.lowerHeap_heapEnd_le h; exact Nat.le_trans hn this,
        hpre _ _ hP (he.2 ▸ hw), hal⟩⟩)
    (fun _ _ _ _ _ _ _ ⟨⟨⟨ha, hf, hs, hq⟩, hc⟩, ⟨_, _, _, hq'⟩⟩ => ⟨⟨ha, hf, hs, hq, hq'⟩, hc⟩)
    fun _ _ _ _ _ _ _ h => h

/-- **A contract that needs the heap's end at most `HEAP_END`** holds: `Windows`, in every precondition, gives it. -/
theorem of_heapEnd_le {env : Env} (h : env.heapEnd.toNat ≤ 0x78000000 → HoldsT env p f need Pre Post Out Stop) :
    HoldsT env p f need Pre Post Out Stop :=
  fun Q ret top rest regs m hp => h hp.2.heapEnd_le Q ret top rest regs m hp

end HoldsT

end Rv64mc

/-- info: 'Rv64mc.HoldsT.of_holds_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.HoldsT.of_holds_lower

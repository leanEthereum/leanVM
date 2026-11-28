/-
  Rv64mc.Proof.Hash.KeccakHashB

  `keccak_hash`'s heap use: `KeccakHashT.KeccakHashSafeT` is already a contract with no abort, and it allocates
  nothing. `HashPreBP` adds the digest's slot `Placed` (the data's window, `inWindow`, does not read the heap's end),
  so `HashPreBP` holds again at the heap end lowered to `NEXT` (`preBP_lower`), and `HoldsT.within` with budget `0`
  gives `NEXT` kept from above (`within`).

  ## Main definitions

  * `HashPreBP`

  ## Main results

  * `preBP_lower`, `within`
-/

import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Hash.KeccakHashB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Hash.KeccakHashT (HashPreT KeccakHashSafeT)

/-- `HashPreT` with the digest's slot `Placed`, what `HoldsT.within` asks. -/
def HashPreBP (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  HashPreT env regs m ∧ Runtime.WinB.Placed env m (regs .x10) Layouts.Digest.byteSize

/-- `HashPreBP` at the heap end `hE = NEXT`. -/
theorem preBP_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (HashPreBP env) ret top regs m)
    (hle : (env.next m).toNat + 0 = hE.toNat) : HashPreBP (env.lowerHeap hE) regs m := by
  obtain ⟨⟨-, -, -, hn, ⟨⟨hw, hoff, hd⟩, hpl⟩, -⟩, -⟩ := h
  exact ⟨⟨Runtime.WinB.InWin.lower hw hpl hn (by omega), hoff, hd⟩, hpl⟩

/-- **`keccak_hash` keeps `NEXT`**, from its contract at every lower heap end. -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat}
    (h : KeccakHashSafeT env p i need) (hl : ∀ hE : Word, KeccakHashSafeT (env.lowerHeap hE) p i need) :
    HoldsT env p i need (HashPreBP env)
      (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)) := by
  have hP : ∀ e : Env, KeccakHashSafeT e p i need → HoldsT e p i need (HashPreBP e) (fun _ _ _ _ => True)
      (fun regs _ => Spec.Hash.DigestOut (regs .x10)) := fun _ h' =>
    Isa.TContract.mono h'
      (fun _ _ _ _ ⟨⟨he, hs, hst, hn, ⟨hP, _⟩, hal⟩, hW⟩ => ⟨⟨he, hs, hst, hn, hP, hal⟩, hW⟩)
      (fun _ _ _ _ _ _ _ h => h) fun _ _ _ _ _ _ _ h => h
  exact HoldsT.within (Pre := HashPreBP) (B := fun _ _ => 0) (hP env h) (fun hE => hP _ (hl hE))
    fun _ _ _ _ _ hp hE => preBP_lower hp hE

end Rv64mc.Proof.Hash.KeccakHashB

/-- info: 'Rv64mc.Proof.Hash.KeccakHashB.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Hash.KeccakHashB.within

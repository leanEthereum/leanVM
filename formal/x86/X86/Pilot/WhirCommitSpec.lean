module

public import X86.Pilot.WhirCommitCuts

/-!
# `stable_pcs::whir::commit_words`: the steps and their composition

One Prop per step between the cuts (`WhirCommitCuts`): the entry (`EntryOk`, to the keccak loop's head or, with no
zero block, past the hasher's copy), the keccak loop's turn (`KTurnOk`, the call of `keccak_f`) and back edge
(`KBackOk`, to the next head or past the copy), and everything after the hasher is built (`RestOk`, `H50` to the
return; split further in `WhirCommitRest`). `spec_of`: the contract from the steps, the keccak loop by the turns
left.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- At the return: the return address, RSP past it, the postcondition. -/
def Ret (SX : Nat) (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post SX m st.data

def EntryOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → Eventually stepX (fun st => K36 SX k m 0 st ∨ H50 SX k m st) ⟨m, Host.addrOf k⟩

def KTurnOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ j st, K36 SX k m j st → Eventually stepX (C40 SX k m j) st

def KBackOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ j st, C40 SX k m j st → Eventually stepX (fun st' => K36 SX k m (j + 1) st' ∨ H50 SX k m st') st

def RestOk (SX k : Nat) : Prop :=
  ∀ m, Pre SX m → ∀ st, H50 SX k m st → Eventually stepX (Ret SX m) st

/-- The keccak loop: from a head, past the copy. -/
theorem loopK {SX k : Nat} (ht : KTurnOk SX k) (hb : KBackOk SX k) {m : MachineData} (hpre : Pre SX m) :
    ∀ n j st, (argsOf m).zb - j = n → K36 SX k m j st → Eventually stepX (H50 SX k m) st := by
  intro n
  induction n with
  | zero => intro j st hn hK; exact absurd hK.lt (by omega)
  | succ n ih =>
    intro j st hn hK
    refine (ht m hpre j st hK).bind fun s1 hC => (hb m hpre j s1 hC).bind fun s2 h2 => ?_
    rcases h2 with h2 | h2
    · exact ih (j + 1) s2 (by omega) h2
    · exact .done _ h2

/-- **The contract from the steps.** -/
theorem spec_of {SX k : Nat} (he : EntryOk SX k) (ht : KTurnOk SX k) (hb : KBackOk SX k) (hr : RestOk SX k) :
    Spec (Host.addrOf k) (Pre SX) (Post SX) := fun m hpre =>
  (he m hpre).bind fun s1 h1 => by
    have hH : Eventually stepX (H50 SX k m) s1 := by
      rcases h1 with h1 | h1
      · exact loopK ht hb hpre _ 0 s1 rfl h1
      · exact .done _ h1
    exact hH.bind fun s2 h2 => hr m hpre s2 h2

end

end

end X86.Pilot.WhirCommit

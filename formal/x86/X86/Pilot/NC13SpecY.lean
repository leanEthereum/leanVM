module

public import X86.Pilot.NC13Spec
public import X86.Pilot.NC13BodyInv

/-!
# `gkr::Layer::pass`'s pool task (`New_call_13`): the contract over `EqPre`

`NC13Spec.spec` with the task loop's turn under `PreX` and `EqPre` (`TaskOkY`): `SplitEq::lanes`' precondition needs
`eq`'s 56 bytes data memory and apart from the high value it reads, which `PreX` does not state.
-/

namespace X86.Pilot.NC13SpecY

open X86.Sym X86.Pilot.NC13Model X86.Pilot.NC13Inv X86.Pilot.NC13Steps1 X86.Pilot.NC13Steps2 X86.Pilot.NC13Task
  X86.Pilot.NC13Steps3 X86.Pilot.NC13Steps3b X86.Pilot.NC13BodyInv

@[expose] public section

section
variable [Host]

/-- The precondition: `PreX` and what `SplitEq::lanes` needs of `eq`. -/
def PreY (m : MachineData) : Prop := PreX m ∧ EqPre m

theorem tasks {k : Nat} (htask : TaskOkY k) {m : MachineData} (hpre : PreY m) {b task : Nat} (st : MachineState)
    (hT : At58 k m b task st) : Eventually (step1 Host.exe) (AtT k m b) st :=
  Sym.loop (Q := AtT k m b) (fun n st => ∃ task, At58 k m b task st ∧ n = bHi m b - task)
    (fun _ st ⟨task, hT, hn⟩ => Eventually.mono (htask m hpre.1 hpre.2 b task st hT) fun _ h => h.elim
      (fun hT' => .inr ⟨bHi m b - (task + 1), by have := hT.hi; have := hT'.hi; omega, task + 1, hT', rfl⟩) .inl)
    ⟨task, hT, rfl⟩

theorem block {k : Nat} (hp : Placed X86.Code.F.New_call_13.code k) (htask : TaskOkY k)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) {m : MachineData} (hpre : PreY m) {b : Nat}
    (st : MachineState) (hH : At22 k m b st) :
    Eventually (step1 Host.exe) (fun st' => At22 k m (b + 1) st' ∨ EX k m st') st :=
  Eventually.bind (hstep hp hbl hpre.1 st hH) fun st1 h1 =>
    Eventually.bind (bstep hp hpre.1 st1 h1) fun st2 h2 =>
      Eventually.bind (h2.elim (fun hT => .done _ hT) fun h58 => tasks htask hpre st2 h58) fun st3 h3 =>
        Eventually.bind (c1Step hmc hpre.1 st3 h3) fun st4 h4 =>
          Eventually.bind (c2Step hp hmc hpre.1 st4 h4) fun st5 h5 => c3Step hp hpre.1 st5 h5

/-- **The contract** over `PreY`, given one turn of the task loop (`TaskOkY`), `stable_parallel::block` and
`memcpy`. -/
theorem spec {k : Nat} (hp : Placed X86.Code.F.New_call_13.code k) (htask : TaskOkY k)
    (hbl : Spec (Labels.label blockL) Block.Pre Block.Post)
    (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post) : Spec (Host.addrOf k) PreY Post := by
  intro m hpre
  have hblocks : ∀ {n : Nat} {st : MachineState}, (∃ b, n = eOf m - b ∧ At22 k m b st) →
      Eventually (step1 Host.exe) (EX k m) st :=
    Sym.loop (Q := EX k m) (fun n st => ∃ b, n = eOf m - b ∧ At22 k m b st)
      (fun _ st ⟨b, hn, hH⟩ => Eventually.mono (block hp htask hbl hmc hpre st hH) fun st' h' =>
        h'.elim (fun h' => .inr ⟨_, by have := hH.blk.lt; have := h'.blk.lt; omega, b + 1, rfl, h'⟩) .inl)
  refine Eventually.bind (entry hp hpre.1) fun st h => ?_
  refine Eventually.bind (h.elim (fun h => hblocks ⟨_, rfl, h⟩) fun h => .done _ h) fun st' h' => ?_
  exact exitStep hp hpre.1.toPre st' h'

end

end

end X86.Pilot.NC13SpecY

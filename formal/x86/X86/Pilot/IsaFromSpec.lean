module

public import X86.Pilot.IsaFromEntry2
public import X86.Pilot.IsaFromArm
public import X86.Pilot.IsaFromLast

/-!
# `Program::from`: the contract

`ivStep`: an IV turn, after the last word the hash, `free` and the return (`Steps.iv`). `steps`: the five steps from
the callees' contracts; `spec`: the contract (`spec_of_steps`).
-/

namespace X86.Pilot.IsaFrom

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExtKit X86.Pilot.ByteVecKit X86.Pilot.MallocKit
open X86.Code.F.From

@[expose] public section

/-- `g_pow`'s contract value (`GPow.gpowM`) is `gpD` over the machine's memory at its exponent: the stacked bytecode's
`g_pow` is the contract's. -/
theorem gpowM_gpD [XHost] (d : MachineData) : GPow.gpowM d = gpD d.dmem (GPow.eOf d) := rfl

section
variable [AllocModel] [XHost]

/-- **`Steps.iv`.** -/
theorem ivStep {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    (hkh : Spec (Labels.label khL) KeccakHash.Pre KeccakHash.Post) {m : MachineData} (hpre : Pre m) {P : BitVec 64}
    {d2 : MachineData} {w : Nat} {st : MachineState} (hA : AtV k m P d2 w st) :
    Eventually (stepX) (fun st' => AtV k m P d2 (w + 1) st' ∨ Ret m st') st :=
  Eventually.bind (ivTurn hp hse hpre hA) fun _ h1 => h1.elim (fun h => .done _ (.inl h)) fun h =>
    Eventually.mono (Eventually.bind (ivHash htop hkh hpre h) fun _ h2 => ivEnd hp hlibc hpre h2) fun _ h => .inr h

/-- **The steps**, from the callees' contracts. -/
theorem steps {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    (hkh : Spec (Labels.label khL) KeccakHash.Pre KeccakHash.Post) : Steps k :=
  ⟨entry hp hfe, fun _ hpre _ _ _ h => arm hp hpre h, fun _ hpre _ _ _ _ h => gturn hp hgp hpre h,
    fun _ hpre _ _ _ _ h => store hp hlibc.mallocOk hpre h, fun _ hpre _ _ _ _ h => ivStep hp hlibc htop hse hkh hpre h⟩

/-- **The contract**: placed anywhere, `Program::from` returns the program with its stacked bytecode and IV. -/
theorem spec {k : Nat} (hp : Placed code k) (hlibc : Alloc.Libc) (htop : Sd.TopOk)
    (hfe : Spec (Labels.label feL) FromElemU64.Pre FromElemU64.Post) (hgp : Spec (Labels.label gpL) GPow.Pre GPow.Post)
    (hse : Spec (Labels.label seL) SpecExtend.Pre SpecExtend.PostLv)
    (hkh : Spec (Labels.label khL) KeccakHash.Pre KeccakHash.Post) : Spec (Host.addrOf k) Pre Post :=
  spec_of_steps (steps hp hlibc htop hfe hgp hse hkh)

end

end

end X86.Pilot.IsaFrom

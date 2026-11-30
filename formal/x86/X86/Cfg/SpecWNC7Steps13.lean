module

public import X86.Cfg.SpecWNC7Kit2
public import X86.Cfg.SpecWNC7Walks
public import X86.Cfg.SpecWAlong
public import X86.Pilot.NC7Steps13
public import X86.Cfg.SpecWNC7Steps1
public import X86.Cfg.SpecWNC7Steps10
public import X86.Cfg.SpecWNC7Steps11
public import X86.Cfg.SpecWNC7Steps12
public import X86.Cfg.SpecWNC7Steps2
public import X86.Cfg.SpecWNC7Steps3
public import X86.Cfg.SpecWNC7Steps5
public import X86.Cfg.SpecWNC7Steps6
public import X86.Cfg.SpecWNC7Steps7
public import X86.Cfg.SpecWNC7Steps9

/-!
# The Keccak permutation's pool task, every step's writes confined: `NC7Steps13`

`kturns`, `kblock`, `kblocks`, `klanes` over `wstepX Alloc.Reg (Wt m)`.
-/

@[expose] public section

namespace X86.Pilot.NC7Steps13

open X86.Sym X86.Code.F.New_call_7 X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps9
  X86.Pilot.NC7Steps10 X86.Pilot.NC7Steps11 X86.Pilot.NC7Steps12
open X86.Cfg

section
variable [AllocModel] [XHost]

/-- **The row turns**: from row `i`, to 145. -/
theorem kturnsW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64}
    {l w i : Nat} (st : MachineState) (hK : K137 k m g sP uP l w i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (K145 k m g sP uP l w) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := K145 k m g sP uP l w) (fun n st => ∃ i, K137 k m g sP uP l w i
      st ∧ n = 64 - i)
    (fun _ st ⟨i, hK, hn⟩ => Eventually.monoWX (k137W hp hpre st hK) fun _ h => h.elim
      (fun h' => .inr ⟨64 - (i + 1), by have := h'.i64; omega, i + 1, h', rfl⟩) .inl) ⟨i, hK, rfl⟩

/-- **A committed block**: its rows read and transposed into the state; the next block, lane or the end. -/
theorem kblockW {k : Nat} (hp : Placed code k) (htr : SpecWX Alloc.Reg (Labels.label trL) Transpose64.Pre
    Transpose64.Wt Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (st : MachineState)
    (hK : K121 k m g sP uP l w st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => K121 k m g sP uP l (w + 1) st' ∨ K111 k m g sP uP (l + 1) st' ∨
      A238 k m g sP uP st') st :=
  Eventually.bindWX (k121W hp hpre st hK) fun s1 h1 =>
  Eventually.bindWX (kturnsW hp hpre s1 h1) fun s2 h2 =>
  Eventually.bindWX (k145W hp htr hpre s2 h2) fun s3 h3 =>
  k150W hp hpre s3 h3

/-- **The blocks of a lane**: from block `w`, to the next lane or the end. -/
theorem kblocksW {k : Nat} (hp : Placed code k) (htr : SpecWX Alloc.Reg (Labels.label trL) Transpose64.Pre
    Transpose64.Wt Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l w : Nat} (st : MachineState)
    (hK : K121 k m g sP uP l w st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => K111 k m g sP uP (l + 1) st' ∨ A238 k m g sP uP st') st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := fun st' => K111 k m g sP uP (l + 1) st' ∨ A238 k m g sP uP st')
    (fun n st => ∃ w, K121 k m g sP uP l w st ∧ n = 8 - w)
    (fun _ st ⟨w, hK, hn⟩ => Eventually.monoWX (kblockW hp htr hpre st hK) fun _ h => h.elim
      (fun h' => .inr ⟨8 - (w + 1), by have := h'.w8; omega, w + 1, h', rfl⟩) .inl) ⟨w, hK, rfl⟩

/-- **The committed lanes**: from lane `l`'s head, to the inputs' end. -/
theorem klanesW {k : Nat} (hp : Placed code k) (htr : SpecWX Alloc.Reg (Labels.label trL) Transpose64.Pre
    Transpose64.Wt Transpose64.Post)
    {m : MachineData} (hpre : PreA m) {g : Nat} {sP uP : BitVec 64} {l : Nat} (st : MachineState)
    (hK : K111 k m g sP uP l st) : Eventually (wstepX Alloc.Reg (Wt m)) (A238 k m g sP uP) st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := A238 k m g sP uP) (fun n st => ∃ l, K111 k m g sP uP l st ∧ n = 25 - l)
    (fun _ st ⟨l, hK, hn⟩ => Eventually.bindWX (k111W hp hpre st hK) fun s1 h1 =>
      Eventually.monoWX (kblocksW hp htr hpre s1 h1) fun _ h => h.elim
        (fun h' => .inr ⟨25 - (l + 1), by have := h'.l25; omega, l + 1, h', rfl⟩) .inl) ⟨l, hK, rfl⟩

end

end X86.Pilot.NC7Steps13

end

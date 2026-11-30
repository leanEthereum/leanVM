module

public import X86.Cfg.SpecWNC3B

/-!
# `product::polynomial`'s pool task, every step's writes confined: the item loop's contract

The pilot's loops and contract over `wstepX Alloc.Reg (Wt m)`, the fold's body confined (`BodyOkW`), the callees'
confined contracts.
-/

namespace X86.Pilot.NC3Spec

open X86.Sym X86.Alloc X86.Code.F.New_call_3 X86.Pilot.NC3Walks X86.Pilot.NC3Model X86.Pilot.NC3Entry
open X86.Pilot.NC3Item X86.Pilot.NC3Zero X86.Pilot.NC3Block X86.Pilot.NC3Out

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **The tasks loop**: from task `j`'s head, every task's contribution XORed in, to the fold's end. -/
theorem tasksW {k : Nat} {c : Cf} {BP : MachineData → Prop} (hbody : BodyOkW k c BP) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {i j : Nat} {d0 : DataMem} {sp bc bp : BitVec 64} (st : MachineState)
    (hT : T67 k c m i j d0 sp bc bp st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => ∃ bc' bp', A385 k c m i d0 sp bc' bp' st') st :=
  Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := fun st' => ∃ bc' bp', A385 k c m i d0 sp bc' bp' st')
    (fun n st => ∃ j bc bp, T67 k c m i j d0 sp bc bp st ∧ n = hiN m i - j)
    (fun _ st ⟨j, bc, bp, hT, hn⟩ => Eventually.monoWX (hbody m hpre hbp i j d0 sp bc bp st hT) fun _ h => h.elim
      (fun ⟨bc', bp', hT'⟩ => .inr ⟨hiN m i - (j + 1), by have := hT.lt; have := hT'.lt; omega, j + 1, bc', bp',
        hT', rfl⟩) .inl)
    ⟨j, bc, bp, hT, rfl⟩

/-- **An item**: from its head, its output written, to the next item's head or the exit. -/
theorem itemW {k : Nat} (hp : Placed X86.Code.F.New_call_3.code k) {c : Cf} {BP : MachineData → Prop}
    (hbody : BodyOkW k c BP) (hpm : SpecWX Alloc.Reg (Labels.label "posix_memalign") PosixMemalignPre Alloc.PmWin
      RustAllocNN.PmOk)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hbl : SpecWX Alloc.Reg (Labels.label blockL) Block.Pre Block.Wt Block.Post) {m : MachineData} (hpre : Pre m) (hbp
        : BP m)
    {i : Nat} (st : MachineState) (hH : H36 k c m i st) :
    Eventually (wstepX Alloc.Reg (Wt m)) (fun st' => H36 k c m (i + 1) st' ∨ X403 k c m st') st :=
  Eventually.bindWX (istepW hp hpm hpre st hH) fun st1 ⟨_, h1⟩ =>
    Eventually.bindWX (astepW hp hms hpre st1 h1) fun st2 h2 =>
      Eventually.bindWX (mstepW hp hbl hpre st2 h2) fun st3 h3 =>
        Eventually.bindWX (bstepW hp hpre st3 h3) fun st4 h4 =>
          Eventually.bindWX (h4.elim (fun hT => tasksW hbody hpre hbp st4 hT) fun hA => .done _ ⟨_, _, hA⟩)
            fun st5 ⟨_, _, h5⟩ => nstepW hp hpre st5 h5

/-- **The contract**: placed anywhere, the task writes each item's output, `out[i]` the bits and the sums, the sums
the XOR over the block's tasks of their contributions `c`, given the fold's body (`BodyOk`) and the callees'
contracts. -/
theorem specW {k : Nat} (hp : Placed X86.Code.F.New_call_3.code k) {c : Cf} {BP : MachineData → Prop}
    (hbody : BodyOkW k c BP) (hpm : SpecWX Alloc.Reg (Labels.label "posix_memalign") PosixMemalignPre Alloc.PmWin
      RustAllocNN.PmOk)
    (hms : SpecWX Alloc.Reg (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hbl : SpecWX Alloc.Reg (Labels.label blockL) Block.Pre Block.Wt Block.Post) :
    SpecWX Alloc.Reg (Host.addrOf k) (fun m => Pre m ∧ BP m) Wt (Post c) := by
  intro m ⟨hpre, hbp⟩
  refine Eventually.bindWX (entryW hp (c := c) hpre) fun st h => h.elim (fun hH => ?_) fun hX => exitW hp hpre st hX
  refine Sym.loop (tr := wstepX Alloc.Reg (Wt m)) (Q := Ret c m) (fun n st => ∃ i, H36 k c m i st ∧ n = eOf m - i) (fun
      n st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨i, hH, hn⟩ := hI
  have hlt := hH.it.lt
  exact Eventually.bindWX (itemW hp hbody hpm hms hbl hpre hbp st hH) fun st1 h => h.elim
    (fun hH' => .done _ (.inr ⟨eOf m - (i + 1), by omega, i + 1, hH', rfl⟩))
    fun hX => Eventually.monoWX (exitW hp hpre st1 hX) fun _ h => .inl h

end

end

end X86.Pilot.NC3Spec

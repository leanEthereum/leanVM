module

public import X86.Pilot.NC28Spec
public import X86.Cfg.SpecWNC28D

/-!
# `Dense::table`'s pool task, every step's writes confined: the contract
-/

namespace X86.Pilot.NC28Spec

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Steps1
open X86.Pilot.NC28Steps2 X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6
open X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10 X86.Pilot.NC28Steps12 X86.Pilot.NC28Steps13
open X86.Pilot.NC28Steps14 X86.Pilot.NC28Steps15 X86.Pilot.NC28Steps16 X86.Pilot.NC28Steps17

@[expose] public section

section
variable [XHostV]

/-- **The `x_at` turns**: from turn `j`, to turn 7. -/
theorem xturnsW {k : Nat} (hp : Placed code k)
  (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    {m : MachineData} (hpre : Pre m) {b t q j : Nat} (st : MachineState) (hX : X194 k m b t q j st) :
    Eventually (X86.wstep (Wt m)) (X194 k m b t q 7) st :=
  Sym.loop (tr := X86.wstep (Wt m)) (Q := X194 k m b t q 7) (fun n st => ∃ j, X194 k m b t q j st ∧ n = 7 - j)
    (fun _ st ⟨j, hX, hn⟩ => by
      by_cases hj : j < 7
      · exact Eventually.monoW (xstepW hp hxat hpre hj st hX) fun _ h => .inr ⟨7 - (j + 1), by omega, j + 1, h, rfl⟩
      · have h7 : j = 7 := by have := hX.j8; omega
        subst h7
        exact .done _ (.inl hX)) ⟨j, hX, rfl⟩

/-- **A chunk**: its copies, the eight `x_at` and the four products; the next chunk or the item's sums. -/
theorem chunkW {k : Nat} (hp : Placed code k)
  (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post) {m : MachineData}
      (hpre : Pre m)
    {b t q : Nat} (st : MachineState) (hC : C119 k m b t q st) :
    Eventually (X86.wstep (Wt m)) (fun st' => C119 k m b t (q + 1) st' ∨ F279 k m b t st') st :=
  Eventually.bindW (hstep0W hp hxat hpre st hC) fun s1 h1 =>
  Eventually.bindW (xturnsW hp hxat hpre s1 h1) fun s2 h2 =>
  Eventually.bindW (ustep0W hp hmul hpre s2 h2) fun s3 h3 =>
  Eventually.bindW (ustepW hp hmul hpre (j := 0) (by decide) s3 h3) fun s4 h4 =>
  Eventually.bindW (ustepW hp hmul hpre (j := 1) (by decide) s4 h4) fun s5 h5 =>
  Eventually.bindW (ustepW hp hmul hpre (j := 2) (by decide) s5 h5) fun s6 h6 =>
  wstepW hp hpre s6 h6

/-- **The chunks loop**: from chunk `q`'s head, to the item's sums. -/
theorem chunksW {k : Nat} (hp : Placed code k)
  (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post) {m : MachineData}
      (hpre : Pre m)
    {b t q : Nat} (st : MachineState) (hC : C119 k m b t q st) : Eventually (X86.wstep (Wt m)) (F279 k m b t) st :=
  Sym.loop (tr := X86.wstep (Wt m)) (Q := F279 k m b t) (fun n st => ∃ q, C119 k m b t q st ∧ n = cnt m t - q)
    (fun _ st ⟨q, hC, hn⟩ => Eventually.monoW (chunkW hp hxat hmul hpre st hC) fun _ h => h.elim
      (fun hC' => .inr ⟨cnt m t - (q + 1), by have := hC'.lt; omega, q + 1, hC', rfl⟩) .inl) ⟨q, hC, rfl⟩

/-- **An item**: its rows, the accumulators zeroed, its chunks, the copy and its values; the next item or the
block's output. -/
theorem itemW {k : Nat} (hp : Placed code k) (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData} (hpre : Pre m) {b t : Nat}
    (st : MachineState) (hI : I43 k m b t st) :
    Eventually (X86.wstep (Wt m)) (fun st' => I43 k m b (t + 1) st' ∨ S370 k m b st') st :=
  Eventually.bindW (istepW hp hpre st hI) fun s1 h1 =>
  Eventually.bindW (rstep1W hp hrow hpre s1 h1) fun s2 h2 =>
  Eventually.bindW (rstep2W hp hrow hpre s2 h2) fun s3 h3 =>
  Eventually.bindW (mstepW hp hms hpre s3 h3) fun s4 h4 =>
  Eventually.bindW (cstepW hp hpre s4 h4) fun s5 h5 =>
  Eventually.bindW (h5.elim (chunksW hp hxat hmul hpre s5) fun hF => .done _ hF) fun s6 h6 =>
  Eventually.bindW (fstepW hp hmc hpre s6 h6) fun s7 h7 =>
  gstepW hp hpre s7 h7

/-- **The items loop**: from item `t`'s head, to the block's output. -/
theorem itemsW {k : Nat} (hp : Placed code k) (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) {m : MachineData} (hpre : Pre m) {b t : Nat}
    (st : MachineState) (hI : I43 k m b t st) : Eventually (X86.wstep (Wt m)) (S370 k m b) st :=
  Sym.loop (tr := X86.wstep (Wt m)) (Q := S370 k m b) (fun n st => ∃ t, I43 k m b t st ∧ n = hiB m b - t)
    (fun _ st ⟨t, hI, hn⟩ => Eventually.monoW (itemW hp hrow hms hxat hmul hmc hpre st hI) fun _ h => h.elim
      (fun hI' => .inr ⟨hiB m b - (t + 1), by have := hI.it.lt; omega, t + 1, hI', rfl⟩) .inl) ⟨t, hI, rfl⟩

/-- **The contract**: placed anywhere, the task writes each block's four values to its output slot, `block`, `row`,
`memset`, `x_at`, `mul_unreduced` and `memcpy` taken by their contracts. -/
theorem specW {k : Nat} (hp : Placed code k) (hbl : SpecW (Labels.label blockL) Block.Pre Block.Wt Block.Post)
    (hrow : SpecW (Labels.label rowL) WhirRow.Pre WhirRow.Wt WhirRow.Post)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hxat : SpecW (Labels.label xatL) XmulXAtF128.Pre XmulXAtF128.Wt XmulXAtF128.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post) : SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => h.elim (fun hH => ?_) fun hR => .done _ hR
  refine Sym.loop (tr := X86.wstep (Wt m)) (Q := Ret m) (fun n st => ∃ b, H22 k m b st ∧ n = eOf m - b)
    (fun n st hI => ?_) ⟨_, hH, rfl⟩
  obtain ⟨b, hH, hn⟩ := hI
  have hlt := hH.lt
  exact Eventually.bindW (hstepW hp hbl hpre st hH) fun st1 hA => Eventually.bindW (bstepW hp hpre st1 hA) fun st2 h =>
    Eventually.bindW (h.elim (itemsW hp hrow hms hxat hmul hmc hpre st2) fun hS => .done _ hS) fun st3 hS =>
      Eventually.monoW (sstepW hp hpre st3 hS) fun _ h => h.elim
        (fun hH' => .inr ⟨eOf m - (b + 1), by omega, b + 1, hH', rfl⟩) .inl

end

end

end X86.Pilot.NC28Spec

module

public import X86.Pilot.NC36Step53

/-!
# The claim blocks task: the contract

The outer loop over the claims (`toHead`, then per claim `toCall`, `toScan`, the forward scan's turns `turn37`, the
backward scan's `back50` and `back53`), each loop by `Sym.loop` on the remaining count.
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Claim `i`**: from its head to the next claim's or the return. -/
theorem claim {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqPL) BasisEq.Pre BasisEq.Post)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H18 k m i st) :
    Eventually (stepX) (fun st' => H18 k m (i + 1) st' ∨ Ret m st') st := by
  refine Eventually.bind (toCall hp heq hpre st hH) fun st1 ⟨p, c, hpc, hC⟩ => ?_
  refine Eventually.bind (toScan hp hpre st1 hpc hC) fun st2 hF => ?_
  have fwd : Eventually (stepX) (Bk k m i p c (G m) 50) st2 :=
    Sym.loop (I := fun n s => ∃ t, F37 k m i p c t s ∧ n = G m - t) (fun n s ⟨t, hF', hn⟩ =>
      (turn37 hp hpre s hF').mono fun s' h => h.elim (fun h => .inr ⟨G m - (t + 1), by have := h.tG; omega,
        t + 1, h, rfl⟩) .inl) ⟨0, hF, rfl⟩
  refine Eventually.bind fwd fun st3 hB => ?_
  exact Sym.loop (I := fun n s => Bk k m i p c n 50 s) (fun n s hB' =>
    Eventually.bind (back50 hp hpre s hB') fun s' h => h.elim (fun h => .done _ (.inl (.inl h)))
      (fun h => h.elim (fun h => .done _ (.inl (.inr h))) fun ⟨hn, h53⟩ =>
        (back53 hp hpre s' h53 hn).mono fun s'' h => h.elim (fun h => .inl (.inl h))
          (fun h => h.elim (fun h => .inl (.inr h)) fun h => .inr ⟨n - 1, by omega, h⟩))) hB

/-- **The contract**: placed anywhere, the task maps claims `s..e` to their `ClaimBlocks`. -/
theorem spec {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqPL) BasisEq.Pre BasisEq.Post) :
    Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (toHead hp hpre) fun st h => h.elim (fun hH => ?_) (fun hR => .done _ hR)
  exact Sym.loop (I := fun n s => ∃ i, H18 k m i s ∧ n = eOf m - i) (Q := Ret m) (fun n s ⟨i, hH', hn⟩ =>
    (claim hp heq hpre s hH').mono fun s' h => h.elim (fun h => .inr ⟨eOf m - (i + 1), by have := hH'.ie; omega,
      i + 1, h, rfl⟩) .inl) ⟨sOf m, hH, rfl⟩

end

end

end X86.Pilot.NC36Model

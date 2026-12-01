module

public import X86.Pilot.NC36RgC

/-!
# The claim blocks task keeping the registry's invariant: the contract

`NC36Model.spec` with every cut also carrying `RegInv` (when the entry had it): `specRg`, the contract with `PostRg`.
-/

namespace X86.Pilot.NC36Model

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.New_call_260288c3

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **Claim `i`**, `RegInv` carried. -/
theorem claimRg {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqPL) BasisEq.Pre BasisEq.PostRg)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hH : H18 k m i st)
    (hri : RegInv m.dmem → RegInv st.data.dmem) :
    Eventually (stepX) (fun st' => (H18 k m (i + 1) st' ∨ Ret m st') ∧ (RegInv m.dmem → RegInv st'.data.dmem))
      st := by
  refine Eventually.bind (toCallRg hp heq hpre st hH hri) fun st1 ⟨p, c, ⟨hpc, hC⟩, r1⟩ => ?_
  refine Eventually.bind (toScanRg hp hpre st1 hpc hC r1) fun st2 ⟨hF, r2⟩ => ?_
  have fwd : Eventually (stepX) (fun s => Bk k m i p c (G m) 50 s ∧ (RegInv m.dmem → RegInv s.data.dmem)) st2 :=
    Sym.loop (I := fun n s => ∃ t, (F37 k m i p c t s ∧ (RegInv m.dmem → RegInv s.data.dmem)) ∧ n = G m - t)
      (fun n s ⟨t, ⟨hF', r⟩, hn⟩ => (turn37Rg hp hpre s hF' r).mono fun s' ⟨h, r'⟩ => h.elim
        (fun h => .inr ⟨G m - (t + 1), by have := h.tG; omega, t + 1, ⟨h, r'⟩, rfl⟩) fun h => .inl ⟨h, r'⟩)
      ⟨0, ⟨hF, r2⟩, rfl⟩
  refine Eventually.bind fwd fun st3 ⟨hB, r3⟩ => ?_
  exact Sym.loop (I := fun n s => Bk k m i p c n 50 s ∧ (RegInv m.dmem → RegInv s.data.dmem))
    (fun n s ⟨hB', r⟩ =>
    Eventually.bind (back50Rg hp hpre s hB' r) fun s' ⟨h, r'⟩ => h.elim (fun h => .done _ (.inl ⟨.inl h, r'⟩))
      (fun h => h.elim (fun h => .done _ (.inl ⟨.inr h, r'⟩)) fun ⟨hn, h53⟩ =>
        (back53Rg hp hpre s' h53 hn r').mono fun s'' ⟨h, r''⟩ => h.elim (fun h => .inl ⟨.inl h, r''⟩)
          (fun h => h.elim (fun h => .inl ⟨.inr h, r''⟩) fun h => .inr ⟨n - 1, by omega, h, r''⟩))) ⟨hB, r3⟩

/-- **The contract with the registry's invariant**: `spec`, `RegInv` kept. -/
theorem specRg {k : Nat} (hp : Placed code k) (heq : Spec (Labels.label eqPL) BasisEq.Pre BasisEq.PostRg) :
    Spec (Host.addrOf k) Pre PostRg := by
  intro m hpre
  refine Eventually.bind (toHeadRg hp hpre) fun st ⟨h, r⟩ => h.elim (fun hH => ?_)
    (fun hR => .done _ ⟨hR.1, hR.2.1, hR.2.2, r⟩)
  exact Sym.loop (I := fun n s => ∃ i, (H18 k m i s ∧ (RegInv m.dmem → RegInv s.data.dmem)) ∧ n = eOf m - i)
    (Q := RetRg m) (fun n s ⟨i, ⟨hH', r⟩, hn⟩ =>
    (claimRg hp heq hpre s hH' r).mono fun s' ⟨h, r'⟩ => h.elim (fun h => .inr ⟨eOf m - (i + 1),
      by have := hH'.ie; omega, i + 1, ⟨h, r'⟩, rfl⟩) fun h => .inl ⟨h.1, h.2.1, h.2.2, r'⟩)
    ⟨sOf m, ⟨hH, r⟩, rfl⟩

end

end

end X86.Pilot.NC36Model

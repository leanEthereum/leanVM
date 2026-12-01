module

public import X86.Pilot.SweepFCExit
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: the contract

The entry (`entry`), the bus loop (`busCall`, `busNext`, by `Sym.loop` on the claims left), the tables' columns
(`colTurn`, `colNext`, `tabNext`, `tabHead`, by `Sym.loop` on the columns left), `from_elem` (`feCall`), `pi_point`
(`piStart`), the two public-input claims (`piCall`, `piNext`) and the exit (`piExit`).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

variable [AllocModel] [XHostV]

/-- **After `from_elem`'s call**: `pi_point`, the two public-input claims, the exit. -/
theorem fromFE {k : Nat} (hp : Placed code k) (hspec : Spec (Labels.label pcL) PushClaim.Pre PostQ)
    (hfe : Spec (Labels.label feL) FromElemF128.Pre FromElemF128.PostLv)
    (hfree : Spec (Labels.label "free") FreePre FreePost) {m : MachineData} (hpre : Pre m) {st : MachineState}
    (hA : AtFE k m st) : Eventually (stepX) (Ret m) st :=
  Eventually.bind (feCall hfe hpre hA) fun _ h83 =>
    Eventually.bind (piStart hp hpre h83) fun _ h97 =>
      Eventually.bind (piCall (j := 0) hp hspec hpre w97a w97a_ok h97) fun _ h106 =>
        Eventually.bind (piNext hp hpre h106) fun _ h97' =>
          Eventually.bind (piCall (j := 1) hp hspec hpre w97b w97b_ok h97') fun _ h106' =>
            piExit hp hfree hpre h106'

/-- **A table's end**: the next table's first column, or `from_elem`'s call. -/
theorem after73 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {t : Nat} {st : MachineState}
    (hA : At73 k m t st) : Eventually (stepX) (fun s => AtFE k m s ∨ At56 k m (t + 1) 0 s) st :=
  Eventually.bind (tabNext hp hpre hA) fun _ h => h.elim (fun h50 => Eventually.mono (tabHead hp hpre h50)
    fun _ h56 => .inr h56) fun hfe => .done _ (.inl hfe)

omit [AllocModel] [XHostV] in
theorem width_lt {t : Nat} (ht : t < 6) : widthT t < 128 := by
  unfold widthT tableWidths
  rcases t with _ | _ | _ | _ | _ | _ | t <;> first | decide | omega

/-- **The tables' columns**: from a column, `from_elem`'s call. -/
theorem cols {k : Nat} (hp : Placed code k) (hspec : Spec (Labels.label pcL) PushClaim.Pre PostQ) {m : MachineData}
    (hpre : Pre m) {t i : Nat} {st : MachineState} (hA : At56 k m t i st) : Eventually (stepX) (AtFE k m) st := by
  refine Sym.loop (Q := AtFE k m) (fun n s => ∃ t i, n = (6 - t) * 128 + (128 - i) ∧ At56 k m t i s)
    (fun n s ⟨t, i, hn, h⟩ => ?_) ⟨t, i, rfl, hA⟩
  have ht := h.lt
  have hi := h.li
  have hw := width_lt ht
  have k73 : ∀ s, At73 k m t s → Eventually (stepX) (fun s' => AtFE k m s' ∨ ∃ n' < n,
      ∃ t i, n' = (6 - t) * 128 + (128 - i) ∧ At56 k m t i s') s := fun s h73 =>
    Eventually.mono (after73 hp hpre h73) fun s' h' => h'.elim .inl fun h56 =>
      .inr ⟨_, by omega, t + 1, 0, rfl, h56⟩
  refine Eventually.bind (colTurn hp hspec hpre h) fun s1 h1 => ?_
  rcases h1 with h56 | h73 | h69
  · exact .done _ (.inr ⟨_, by omega, t, i + 1, rfl, h56⟩)
  · exact k73 s1 h73
  · exact Eventually.bind (colNext hp hpre h69) fun s2 h2 => h2.elim
      (fun h56 => .done _ (.inr ⟨_, by omega, t, i + 1, rfl, h56⟩)) (k73 s2)

/-- **The contract of `cpu::finish_claims`**: placed anywhere, given `push_claim`'s (`PostQ`), `from_elem`'s
(the registry kept, `PostLv`) and `free`'s contracts, `out` is the vector of every claim with its point's copy. -/
theorem spec {k : Nat} (hp : Placed code k) (hspec : Spec (Labels.label pcL) PushClaim.Pre PostQ)
    (hfe : Spec (Labels.label feL) FromElemF128.Pre FromElemF128.PostLv)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  have tabs : ∀ st, At50 k m 0 st → Eventually (stepX) (Ret m) st := fun st h50 =>
    Eventually.bind (tabHead hp hpre h50) fun _ h56 =>
      Eventually.bind (cols hp hspec hpre h56) fun _ hfe' => fromFE hp hspec hfe hfree hpre hfe'
  refine Eventually.bind (entry hp hpre) fun st h => h.elim (fun h31 => ?_) (tabs st)
  refine Eventually.bind (Sym.loop (Q := At50 k m 0) (fun n s => ∃ j, n = bnOf m - j ∧ At31 k m j s)
    (fun n s ⟨j, hn, h⟩ => Eventually.bind (busCall hp hspec hpre h) fun _ h41 =>
      Eventually.mono (busNext hp hpre h41) fun _ h' => h'.elim
        (fun h31' => .inr ⟨bnOf m - (j + 1), by have := h.lt; omega, j + 1, rfl, h31'⟩) .inl)
    ⟨0, rfl, h31⟩) tabs

end

end X86.Pilot.SweepFC

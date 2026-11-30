module

public import X86.Pilot.ExecScalarsDerefA4

/-!
# `cpu::execute::execute_scalars`: `derefAddr`'s calls

`derefAddrOk`: `DerefAddrOk` from `d2` (the first `log_below`), `d3` (the fast cell, or `g_pow`'s call), `d4`, `d5`,
`d6` (the slow cell), under `log_below`'s and `g_pow`'s contracts and the laws `LogLaw`, `GPowLaw`, `MulKLaw`.
`derefAddr_fast`, `derefAddr_slow`, `derefSlow_ok`: the model's two ways.
-/

namespace X86.Pilot.ExecScalarsDerefA

open X86 X86.Cfg X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsJumpDefs
open X86.Pilot.ExecScalarsDerefStep1 X86.Pilot.ExecScalarsDec X86.Code.F.Execute_execute_scalars

@[expose] public section

variable {S : Sem}

theorem derefAddr_fast {g : S.G} {pa : BitVec 64} {o2 b : Nat} {p : W2}
    (hb : (S.logBelow g pa maxCells).1 = some b) (hlt : b + o2 < maxCells) :
    derefAddr S g pa o2 p = .ok (b + o2, (S.logBelow g pa maxCells).2) := by
  unfold derefAddr
  generalize S.logBelow g pa maxCells = l at hb ⊢
  obtain ⟨r, g'⟩ := l
  dsimp only at hb
  subst hb
  simp only [hlt, ↓reduceIte]

theorem derefAddr_slow {g : S.G} {pa : BitVec 64} {o2 : Nat} {p : W2}
    (h : ∀ b, (S.logBelow g pa maxCells).1 = some b → maxCells ≤ b + o2) :
    derefAddr S g pa o2 p = derefSlow S (S.logBelow g pa maxCells).2 pa o2 p := by
  unfold derefAddr
  generalize S.logBelow g pa maxCells = l at h ⊢
  obtain ⟨r, g'⟩ := l
  cases r with
  | none => rfl
  | some b =>
    have := h b rfl
    simp only [show ¬(b + o2 < maxCells) by omega, ↓reduceIte]

theorem derefSlow_ok {g g1 : S.G} {pa : BitVec 64} {o2 a2 : Nat} {p : W2}
    (h : derefSlow S g pa o2 p = .ok (a2, g1)) : S.logBelow g (S.mulK pa (S.gpow o2)) maxCells = (some a2, g1) := by
  unfold derefSlow at h
  split at h
  · rename_i c g' hc
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [hc, h.1, h.2]
  · cases h

variable [AllocModel] [XHost]

/-- **`derefAddr`'s calls**: from the pointer's read to the mode's dispatch. -/
theorem derefAddrOk (GR : GRep S) {k : Nat} (hp : Placed code k) (hlog : LogSpec GR) (hgp : GPowSpec)
    (hlaw : LogLaw S) (hgl : GPowLaw S) (hml : MulKLaw S) : DerefAddrOk GR k := by
  intro m s st a1 o2 o3 md m1 p a2 g1 hA ho2 hz hd
  have h8 := rec8 hA.bd hA.lt
  refine (d2 GR hp hlog hA hz).bind fun st1 hB => d3 GR hp hB ho2 h8
    (fun b hb => hlaw _ _ _ _ _ (Prod.ext hb rfl)) (fun b hb hlt st2 hM => ?_) (fun hge st2 hG => ?_)
  · rw [derefAddr_fast hb hlt] at hd
    simp only [Except.ok.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    exact .done _ hM
  · rw [derefAddr_slow hge] at hd
    have hl := derefSlow_ok hd
    rw [hml, hgl _ hG.o32] at hl
    refine (d4 GR hp hgp hG).bind fun st3 hH => (d5 GR hp hlog hH).bind fun st4 hI => ?_
    rw [hl] at hI
    exact d6 GR hp hI (hlaw _ _ _ _ _ hl)

end

end X86.Pilot.ExecScalarsDerefA

module

public import X86.Pilot.StackOpenBasis288
public import X86.Pilot.DispatchView
public import X86.Pilot.StackOpenBasisBase

/-!
# `stack_open::open`'s basis: the `Terms` (`b331`, cut 331 to 353)

Walk `w331b`: the `Terms` at frame 304 (the claims' blocks `Vec { n + 1, RBX, n + 1 }`, empty patterns and rings,
`lane_vars`), RBP the claims' `Vec<&StackClaim>`, frame 8 its end, RBX 0, R12 8 (the empty branch at 449 refuted by
`n + 1 ≠ 0`). The claims' blocks and each `gamma` kept (not stack bytes), so `TermsAt` of `tAt m 0 0` and
`TermsOwn`; the rest by `Fix281.moveC`, `FixB.of281`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenHead

@[expose] public section

theorem at2 (x : BitVec 64) (a b : Nat) : at' (at' x a) b = at' x (a + b) := by
  simp only [at']; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem getD_map_lt {α β : Type} {l : List α} {f : α → β} {c : Nat} (h : c < l.length) (d : β) (d' : α) :
    (l.map f).getD c d = f (l.getD c d') := by
  simp [List.getD_eq_getElem?_getD, h]

section
variable [XHostV] [AllocModel]

/-- **`FixB` from `Fix281`**, the powers and the program from `lambda`. -/
theorem FixB.of281 {C : Callees} {K : Nat} {m : MachineData} {lam : V} {phi : List V} {st : MachineState}
    (h : Fix281 K m phi st) (hl : Lam309 m lam st)
    (hc : Cont (whole C m) (psOf m.dmem (psP m)) (afterLam C m phi lam) (psOf st.data.dmem (psP m))) :
    FixB C K m lam phi st :=
  ⟨h.bd, h.cfg, h.clv, h.sep, fun p hp => h.fw p (by
      unfold basWs at hp
      unfold frameWs
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_of_mem_drop hp)),
    h.phiAt, hl.w624, hl.lams, hl.lamO, hl.w136, hc⟩

end

end

end X86.Pilot.StackOpenBasis

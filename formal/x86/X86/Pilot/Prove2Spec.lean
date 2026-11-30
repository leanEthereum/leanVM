module

public import X86.Pilot.Prove2Cuts
public import X86.Pilot.StackOpenSpec

/-!
# `StableProver::prove`: the contract from its steps

`spec`: given the eleven steps of `Prove2Cuts` (`Steps`), `prove` meets `Pre` and `Post` at any placement; the steps
run in a line, each error return ending the run. The transcript lemmas (`ContR.*`) carry a cut's `ContR` through a
move, as `StackOpenSpec`'s `Cont.*` do for `open`; `ContR.ofOk` closes the end, `runs_seed` starts it.
-/

namespace X86.Pilot.Prove2Spec

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.StackOpenSpec X86.Pilot.Prove2Model X86.Pilot.Prove2Defs
  X86.Pilot.Prove2Cuts
open X86.Pilot.StackOpenModel hiding Callees

@[expose] public section

/-! ## `ContR` -/

/-- **`ContR` through a prefix**: if the rest is `P` then `f`, and `P` runs from `σ` to `σ'` with result `a`, the cut
after it keeps `ContR` for `f a`. -/
theorem ContR.bind {whole : Mv Res} {s0 : PS} {α : Type} {P : Mv α} {f : α → Mv Res} {σ σ' : PS} {a : α}
    (hc : ContR whole s0 (P.bind f) σ) (hp : Runs P σ a σ') : ContR whole s0 (f a) σ' := by
  obtain ⟨⟨r, s', hs'⟩, hall⟩ := hc
  obtain ⟨a1, s1, h1, h2⟩ := Runs.bind hs'
  obtain ⟨rfl, rfl⟩ := Runs.det hp h1
  exact ⟨⟨r, s', h2⟩, fun r s'' h => hall r s'' (Runs.bind_of hp h)⟩

/-- A cut's `ContR` for a program equal to the rest. -/
theorem ContR.congr {whole : Mv Res} {s0 : PS} {P Q : Mv Res} {σ : PS} (hc : ContR whole s0 P σ) (h : P = Q) :
    ContR whole s0 Q σ := h ▸ hc

/-- **The end**: the rest returned `r`, the state is one of `whole`'s ends with result `r`. -/
theorem ContR.done {whole : Mv Res} {s0 σ : PS} {r : Res} (hc : ContR whole s0 (.ret r) σ) : Runs whole s0 r σ :=
  hc.2 r σ .ret

/-- The start: `whole` from `s0`, if it has a run. -/
theorem ContR.start {whole : Mv Res} {s0 : PS} (h : ∃ r s', Runs whole s0 r s') : ContR whole s0 whole s0 :=
  ⟨h, fun _ _ h => h⟩

/-! ## The whole program's shape -/

/-- **Past the checks**: once the run and the sizes are fixed, `whole` is the transcript from the witness on. -/
theorem whole_eq {C : Callees} {R : Rep C} {m : MachineData} {e : C.Ex} (hz : Sized C R m e) :
    whole C R m = restBuild C (xOf C R m) (wOf C R m e) (laOf C m e) (logMem C e) (rateOf m) (stOf C m e) := by
  obtain ⟨⟨hr, hex⟩, hu, hp, hmu⟩ := hz
  have hex' : C.exec (R.inOf m.dmem (progP m) (witP m) (witN m)) (piOf m) = some e := hex
  have hmu' : ¬30 < C.mu (C.layoutOf (Nat.log2 (progLenOf m)) (Nat.log2 (C.memLen e)) (rowCounts (C.rowLens e))) :=
    hmu
  simp only [whole, proveM, hex', hu, hp, hr, hmu', ne_eq, not_true_eq_false, and_self, ↓reduceIte]
  rfl

/-- An invalid rate: `InvalidRate`. -/
theorem whole_rate {C : Callees} {R : Rep C} {m : MachineData} (h : ¬(1 ≤ rateOf m ∧ rateOf m ≤ 4)) :
    whole C R m = .ret (.invalidRate (rateOf m)) := by
  simp only [whole, proveM, h, not_false_eq_true, ↓reduceIte]

/-- Unconstrained reads: `UnconstrainedReads`. -/
theorem whole_unread {C : Callees} {R : Rep C} {m : MachineData} {e : C.Ex} (hr : Ran C R m e)
    (h : C.unread e ≠ []) : whole C R m = .ret (.unread (C.unread e)) := by
  have hex' : C.exec (R.inOf m.dmem (progP m) (witP m) (witN m)) (piOf m) = some e := hr.ex
  simp only [whole, proveM, hex', hr.rate, eq_true h, and_self, not_true_eq_false, ↓reduceIte]

/-- A layout too large: `WitnessOutOfRange`. -/
theorem whole_mu {C : Callees} {R : Rep C} {m : MachineData} {e : C.Ex} (hr : Ran C R m e) (hu : C.unread e = [])
    (hp : IsPow2 (C.memLen e) ∧ IsPow2 (progLenOf m)) (h : 30 < C.mu (laOf C m e)) :
    whole C R m = .ret (.outOfRange (C.mu (laOf C m e))) := by
  have hex' : C.exec (R.inOf m.dmem (progP m) (witP m) (witN m)) (piOf m) = some e := hr.ex
  have h' : 30 < C.mu (C.layoutOf (Nat.log2 (progLenOf m)) (Nat.log2 (C.memLen e)) (rowCounts (C.rowLens e))) := h
  simp only [whole, proveM, hex', hr.rate, hu, hp, h', ne_eq, not_true_eq_false, and_self, ↓reduceIte]
  rfl

/-- The precondition's run, from the transcript's start. -/
theorem contR_start {C : Callees} {R : Rep C} {K : Nat} {m : MachineData} [XHost] [AllocModel]
    (h : Pre C R K m) : ContR (whole C R m) (ps0 m) (whole C R m) (ps0 m) :=
  ContR.start h.run

/-! ## The contract -/

section
variable [XHost] [AllocModel]

/-- **`prove`'s contract from its steps.** -/
theorem spec {C : Callees} {R : Rep C} {K k : Nat} (hs : Steps C R K k) :
    Spec (Host.addrOf k) (Pre C R K) (Post C R K) := by
  intro m hpre
  refine Eventually.bind (hs.exec m hpre) fun st h => ?_
  rcases h with ⟨e, h31⟩ | hret
  · refine Eventually.bind (hs.layout m hpre e st h31) fun st h => ?_
    rcases h with h150 | hret
    · refine Eventually.bind (hs.build m hpre e st h150) fun st h => ?_
      rcases h with h240 | hret
      · refine Eventually.bind (hs.commit m hpre e st h240) fun st ⟨cm, h361⟩ => ?_
        refine Eventually.bind (hs.balance m hpre e cm st h361) fun st ⟨bu, h518⟩ => ?_
        refine Eventually.bind (hs.xi m hpre e cm bu st h518) fun st ⟨xi, h545⟩ => ?_
        refine Eventually.bind (hs.table m hpre e cm bu xi st h545) fun st ⟨cl, h940⟩ => ?_
        refine Eventually.bind (hs.claims m hpre e cm bu cl st h940) fun st ⟨rpi, h952⟩ => ?_
        refine Eventually.bind (hs.keccak m hpre e cm bu cl rpi st h952) fun st ⟨o, h1085⟩ => ?_
        refine Eventually.bind (hs.open_ m hpre e cm bu cl rpi o st h1085) fun st h1156 => ?_
        exact hs.fin m hpre e st h1156
      · exact .done _ hret
    · exact .done _ hret
  · exact .done _ hret

end

end

end X86.Pilot.Prove2Spec

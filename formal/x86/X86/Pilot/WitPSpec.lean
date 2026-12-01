module

public import X86.Pilot.WitPCuts
public import X86.Pilot.StackOpenSpec

/-!
# `Witness::prove`: the contract from its steps

`spec`: given the five steps of `WitPCuts` (`Steps`), `Witness::prove` meets `Pre` and `Post` at any placement:
the challenges, the head, the layer loop by induction on the layers left (`loop`), the outputs' opening, the
inputs'. The transcript lemmas (`ContW.*`) carry a cut's `ContW` through a move, for the steps' proofs.
-/

namespace X86.Pilot.WitPSpec

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.StackOpenSpec X86.Pilot.WitPModel X86.Pilot.WitPDefs
  X86.Pilot.WitPCuts
open X86.Pilot.StackOpenModel (PS Runs Mv)
open X86.Pilot.Prove2Model (Openings)

@[expose] public section

/-! ## `ContW` -/

/-- **`ContW` through a prefix**: if the rest is `P` then `f`, and `P` runs from `σ` to `σ'` with result `a`, the cut
after it keeps `ContW` for `f a`. -/
theorem ContW.bind {whole : Mv Openings} {s0 : PS} {α : Type} {P : Mv α} {f : α → Mv Openings} {σ σ' : PS}
    {a : α} (hc : ContW whole s0 (P.bind f) σ) (hp : Runs P σ a σ') : ContW whole s0 (f a) σ' := by
  obtain ⟨⟨r, s', hs'⟩, hall⟩ := hc
  obtain ⟨a1, s1, h1, h2⟩ := Runs.bind hs'
  obtain ⟨rfl, rfl⟩ := Runs.det hp h1
  exact ⟨⟨r, s', h2⟩, fun r s'' h => hall r s'' (Runs.bind_of hp h)⟩

/-- A cut's `ContW` for a program equal to the rest. -/
theorem ContW.congr {whole : Mv Openings} {s0 : PS} {P Q : Mv Openings} {σ : PS} (hc : ContW whole s0 P σ)
    (h : P = Q) : ContW whole s0 Q σ := h ▸ hc

/-- **The end**: the rest returned `r`, the state is one of `whole`'s ends with result `r`. -/
theorem ContW.done {whole : Mv Openings} {s0 σ : PS} {r : Openings} (hc : ContW whole s0 (.ret r) σ) :
    Runs whole s0 r σ :=
  hc.2 r σ .ret

/-- The start: `whole` from `s0`, if it has a run. -/
theorem ContW.start {whole : Mv Openings} {s0 : PS} (h : ∃ r s', Runs whole s0 r s') : ContW whole s0 whole s0 :=
  ⟨h, fun _ _ h => h⟩

/-- **Past the assertions**: with the instance's length `n_log` and `committed`'s `2^stack_log`, `whole` is the
grind, the challenges and `fromFirst`. -/
theorem whole_eq {C : Callees} {R : Rep C} {m : MachineData} (hn : (instOf m).length = (shapeOf m).nLog)
    (hc : (cmOf m).length = 2 ^ (shapeOf m).stackLog) :
    whole C R m = (Mv.grindE (Prove2Model.grindBits ((shapeOf m).segLog + laneBits))).bind fun _ =>
      (Mv.sampleN (shapeOf m).segLog).bind fun seg => (Mv.sampleN laneBits).bind fun rl =>
        fromFirst C (wtE C R m) (shapeOf m) (cmOf m) (instOf m) seg rl := by
  simp only [whole, proveM, hn, hc, ne_eq, not_true_eq_false, or_self, ↓reduceIte]
  rfl

/-! ## The contract -/

section
variable [XHostV] [AllocModel]

/-- **The layer loop**: from the head at step `i`, `n = depth - i` layers left, the loop's exit. -/
theorem loop {C : Callees} {R : Rep C} {K k : Nat} (hs : Steps C R K k) {m : MachineData} (hpre : Pre C R K m)
    (words ws : List V) : ∀ n i c t st, (shapeOf m).depth - i = n → At423 C R K k m words ws i c t st →
      Eventually stepX (fun st' => ∃ c', At2624 C R K k m words ws c' st') st := by
  intro n
  induction n with
  | zero => intro i c t st hn h; have := h.step; omega
  | succ n ih =>
    intro i c t st hn h
    refine Eventually.bind (hs.layer m hpre words ws i c t st h) fun st' h' => ?_
    rcases h' with ⟨c', t', h1⟩ | h2
    · exact ih (i + 1) c' t' st' (by omega) h1
    · exact .done _ h2

/-- **`Witness::prove`'s contract from its steps.** -/
theorem spec {C : Callees} {R : Rep C} {K k : Nat} (hs : Steps C R K k) :
    Spec (Host.addrOf k) (Pre C R K) (Post C R K) := by
  intro m hpre
  refine Eventually.bind (hs.chal m hpre) fun st ⟨seg, rl, h84⟩ => ?_
  refine Eventually.bind (hs.head m hpre seg rl st h84) fun st ⟨words, ws, c, t, h423⟩ => ?_
  refine Eventually.bind (loop hs hpre words ws _ 0 c t st rfl h423) fun st ⟨c', h2624⟩ => ?_
  refine Eventually.bind (hs.out m hpre words ws c' st h2624) fun st ⟨o, h2734⟩ => ?_
  exact hs.inp m hpre o c' st h2734

end

end

end X86.Pilot.WitPSpec

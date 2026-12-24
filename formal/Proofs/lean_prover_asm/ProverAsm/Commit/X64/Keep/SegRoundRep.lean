module

public import ProverAsm.Commit.X64.Keep.SegOwn

/-!
# The model's steps of the claim's own task, against memory

Between two boundaries the claim steps the task it holds. On the model those are `cstep`s of a held task
(`held_step`: the run's configuration steps by `advStep`, the claim's place by the absorb's step on memory, and
memory changes only in the builder's nodes and counters). `held_rep2`: after two such steps, memory that holds
the new configuration's builder (`RepMem`) and the job's other bytes unchanged represents the model's state
(`sinkRep_own`, the run invariant kept by `mq_step`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {d0 : DataMem} {a : BitVec 64}

/-- **A step of a task the claim holds**: the run's configuration steps (`sim_some`), the claim's place is the
absorb's step on memory, memory changes only in the builder's nodes and counters (`memStep_get`). -/
theorem held_step (hL : Layout p base uptr N cut Arena Free) {s : DataMem × (Claim → MLoc)} {x : Conf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first0 s x) (h1 : HoldOne s.2) {c : Claim} {t : Nat}
    {pc : AbsorbPc} (hx : s.2 c t = some pc) :
    Rep cx p base uptr N cut d0 Arena Free first0
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) (cx.advStep t x) ∧
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).2 c t =
        some (memStep cx base uptr N cut pc s.1).2 ∧
      (∀ t', t' ≠ t → (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).2 c t' = s.2 c t') ∧
      ∀ q, ¬ InBuilder base uptr N cut q →
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).1.get? q = s.1.get? q := by
  obtain ⟨d, ls⟩ := s
  have hx' : ls c t = some pc := hx
  have hfree : ∀ c', c' ≠ c → ls c' t = none := fun c' hne ↦ by
    cases e : ls c' t with
    | none => rfl
    | some _ => exact absurd (h1 c' c t (by simp [held, e]) (by simp [held, hx'])) hne
  have e : liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls) =
      ((memStep cx base uptr N cut pc d).1,
        fun c' ↦ if c' = c then setAt (ls c) t (some (memStep cx base uptr N cut pc d).2) else ls c') := by
    simp [liftStep, cstep, hx']
  refine ⟨sim_some hL hR hx hfree, ?_, fun t' ht' ↦ ?_, fun q hq ↦ ?_⟩
  · rw [e]; simp
  · rw [e]; simp [setAt_ne _ _ ht']
  · rw [e]; exact memStep_get pc d hq

/-- **Two steps of a held task, against memory**: from memory `M` that represents `s` (`sinkRep`) and the run's
`Rep` of `s` at `x`, the claim holding task `t` at `pc` and then at its step's place, memory `M''` that holds the
builder of `x` stepped twice (`RepMem`), keeps `M`'s mapped memory and the job's bytes off the builder,
represents the model's state after the two steps, which `Rep` relates to `x` stepped twice; the claim's place is
the absorb's two steps on memory, its other tasks' places unchanged. -/
theorem held_rep2 (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    {c : Claim} (hc : c.stop ≤ wt) {t : Nat} (ht : t ∈ Ctx.claimBlocks first0 c) (hJ : ∀ q, Hdr p q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M M'' : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    {x : Conf} (hR : Rep cx p base uptr N cut d0 Arena Free first0 s x) {pc : AbsorbPc} (hx : s.2 c t = some pc)
    (hM : RepMem base uptr N cut d0 M'' (cx.advStep t (cx.advStep t x)).1) (hk : Kept M M'')
    (hout : ∀ q, JobByte J H M q → ¬ InBuilder base uptr N cut q → M''.get? q = M.get? q) :
    let f := liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t)
    sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M'' (f (f s)) ∧
      Rep cx p base uptr N cut d0 Arena Free first0 (f (f s)) (cx.advStep t (cx.advStep t x)) ∧
      (f (f s)).2 c t = some (memStep cx base uptr N cut (memStep cx base uptr N cut pc s.1).2 (f s).1).2 ∧
      ∀ t', t' ≠ t → (f (f s)).2 c t' = s.2 c t' := by
  intro f
  have hQ := h.1
  have h1 : HoldOne s.2 := by obtain ⟨-, -, -, -, -, h1⟩ := hQ; exact h1
  obtain ⟨hR1, hx1, ho1, hb1⟩ := held_step (a := a) hL hR h1 hx
  have hQ1 := mq_step hL hfa hw0 hw hc ht hQ
  have h1' : HoldOne (f s).2 := by obtain ⟨-, -, -, -, -, h1⟩ := hQ1; exact h1
  obtain ⟨hR2, hx2, ho2, hb2⟩ := held_step (a := a) hL hR1 h1' hx1
  have hQ2 := mq_step hL hfa hw0 hw hc ht hQ1
  refine ⟨sinkRep_own hL hJ hHr h hQ2 (fun q hq ↦ (hb2 q hq).trans (hb1 q hq)) (fun q hq ↦ hM.builder_eq hR2.1 hq)
    hk hout, hR2, hx2, fun t' ht' ↦ (ho2 t' ht').trans (ho1 t' ht')⟩

end

end

#guard_axioms held_step
#guard_axioms held_rep2

end ProverAsm.Commit.X64.Keep

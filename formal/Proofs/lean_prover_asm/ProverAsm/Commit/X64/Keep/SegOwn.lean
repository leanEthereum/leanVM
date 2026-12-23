module

public import ProverAsm.Commit.X64.Keep.SegFill
public import ProverAsm.Commit.X64.Keep.SinkAt

/-!
# The sink call's own writes, between its boundaries

At a boundary after a `lock xadd` that fills its unit, `complete`'s call is pinned again to the model's builder in
the memory there. That needs the call's machine precondition and the builder's flags at that memory, which the
call's own writes (its stack, the builder's nodes and counters) changed:

- `SinkCallAt.own`: the call's machine precondition survives a change of memory that keeps the rows, the
  runtime's memory and its GOT slots, and the job's heap (`SinkCallAt.drift` at the same runtime state);
- `RtFresh.kept`: the memory the runtime could hand out stays `Fresh` while mapped memory stays mapped;
- `onceDone_of_held`: once a claim holds a task of the tree, memory that represents the model has the flags
  allocated (`onceDone_iff`: a begun block).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {sink : Sink} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {f : Nat} {xs : List K}

/-- **The call's machine precondition survives its own writes**: memory `M'` that keeps mapped memory mapped,
the rows, the bytes the runtime owns, the runtime's GOT slots and the job's heap keeps `SinkCallAt` at the same
runtime state. -/
theorem SinkCallAt.own {σ : RtState} {m : MachineData} (hc : SinkCallAt rt S sink J H σ f xs m) {M' : DataMem}
    (hk : Kept m.dmem M') (hrow : ∀ q, InRange (reg m .rdx) (8 * xs.length) q → M'.get? q = m.dmem.get? q)
    (hown : ∀ q, σ.own q → M'.get? q = m.dmem.get? q) (hgot : GotSlots σ M') (hH : H M' = H m.dmem) :
    SinkCallAt rt S sink J H σ f xs { m with dmem := M' } := by
  obtain ⟨⟨-, hinv, ⟨hl1, hl2, hl3⟩, -, -, -⟩, -, -, -, -, -, -, -, -, hHl, -⟩ := id hc
  refine SinkCallAt.drift hc hk hrow ⟨rt.inv_frame _ _ _ hinv hown,
      ⟨hl1, hl2, fun b hb ↦ ⟨fun i hi ↦ hk _ ((hl3 b hb).1 i hi), (hl3 b hb).2⟩⟩, hgot⟩
    (by rw [hH]; exact hHl) (fun q h ↦ .inl h) fun b hb ↦ .inl (by rwa [hH] at hb)

end

/-- **The memory the runtime could hand out stays `Fresh`** while mapped memory stays mapped: a byte unmapped
at `M'` was unmapped at `M`. -/
theorem RtFresh.kept {j : SinkJob} {σ : RtState} {M M' : DataMem} (h : RtFresh j σ M) (hk : Kept M M') :
    RtFresh j σ M' := by
  intro q hq
  refine h q ?_
  rcases hq with ho | hu | ⟨i, hi, -⟩
  · exact .inl ho
  · refine .inr (.inl ?_)
    cases e : M.get? q with
    | none => rfl
    | some v =>
      have := hk q (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none.mp hu] at this
      cases this
  · exact absurd hi (Nat.not_lt_zero _)

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- **Once a claim holds a task of the tree, the flags are allocated** in memory that represents the model
(`sinkRep`): the task is begun in the run (`Loc`), so the model's `Once` word is complete (`onceDone_iff`), and
memory agrees with the model's renaming on the header, the job's (`hJ`), which keeps the `Once` word. -/
theorem onceDone_of_held (hL : Layout p base uptr N cut Arena Free) (hJ : ∀ q, Hdr p q → J q) {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    {c : Claim} {t : Nat} {pc : AbsorbPc} (hc : s.2 c t = some pc) (ht : t < cx.G0) : OnceDone p M := by
  obtain ⟨⟨-, d0, x, hR, -⟩, d, hd, -, ha⟩ := h
  obtain ⟨-, hx, hns⟩ := hR.2.2.2.2.1.1 c t pc hc
  have ho : OnceDone p s.1 := (onceDone_iff hL.hdr hR).mpr ⟨t, ht, by rw [hx]; exact hns⟩
  unfold OnceDone at ho ⊢
  rw [← ho]
  refine wordOf_congr fun i hi ↦ ?_
  have hi' : mbOnce + i < mbBytes := by unfold mbOnce mbBytes; omega
  rw [add_ofNat_add, ha _ (.inl (hJ _ ⟨mbOnce + i, hi', rfl⟩)),
    hd.header _ hi' (by unfold mbOnce mbFlagsPtr; omega)]

/-- **Memory represents the model's configuration itself** (`sinkRep_merkle`'s representation, for a given
configuration `x` of the model's run): from a representation and the run's `Rep` of the model's state at `x`,
memory represents `x` from itself as start memory (`rep_of_same`, `rep_reanchor`). -/
theorem sinkRep_rep (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hJ : ∀ q, Hdr p q ∨ InBuilder base uptr N cut q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    {d0 : DataMem} {x : Conf} (hR0 : Rep cx p base uptr N cut d0 Arena Free first0 s x) :
    Rep cx p base uptr N cut M Arena Free first0 (M, s.2) x := by
  obtain ⟨e, ls⟩ := s
  obtain ⟨-, d, hd, -, ha⟩ := h
  have hR := rep_of_same hL hF hd.symm hR0
  have hhdr : ∀ q, Hdr p q → M.get? q = d.get? q := fun q hq ↦ ha q (.inl (hJ q (.inl hq)))
  have hHM : H M = H d := hHr d M hhdr
  refine rep_reanchor hR (fun i hi ↦ hhdr _ ⟨i, hi, rfl⟩) (fun q hq ↦ ha q (.inl (hJ q (.inr hq)))) ?_
  intro ho i hi
  have hmem : (flagsPtr p d, flagsLen p d) ∈ H M := by rw [hHM]; exact hH d ho
  exact ha _ (.inr ⟨_, hmem, Runtime.inRange_add hi⟩)

/-- **Once a claim holds a task of the tree, the flags count the tree's blocks** in memory that represents the
model (`len_word`), memory agreeing with the model's renaming on the header but the flags' pointer. -/
theorem flagsLen_of_held (hL : Layout p base uptr N cut Arena Free) (hJ : ∀ q, Hdr p q → J q) {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    {c : Claim} {t : Nat} {pc : AbsorbPc} (hc : s.2 c t = some pc) (ht : t < cx.G0) : flagsLen p M = cx.G0 := by
  obtain ⟨⟨-, d0, x, hR, -⟩, d, hd, -, ha⟩ := h
  obtain ⟨-, hx, hns⟩ := hR.2.2.2.2.1.1 c t pc hc
  have hw := (len_word hL.hdr hR ⟨t, ht, by rw [hx]; exact hns⟩).2
  unfold flagsLen
  rw [← hw]
  refine wordOf_congr fun i hi ↦ ?_
  have hi' : mbFlagsLen + i < mbBytes := by unfold mbFlagsLen mbBytes; omega
  rw [add_ofNat_add, ha _ (.inl (hJ _ ⟨mbFlagsLen + i, hi', rfl⟩)),
    hd.header _ hi' (by unfold mbFlagsLen mbFlagsPtr; omega)]

end

end

#guard_axioms flagsLen_of_held
#guard_axioms sinkRep_rep
#guard_axioms SinkCallAt.own
#guard_axioms RtFresh.kept
#guard_axioms onceDone_of_held

end ProverAsm.Commit.X64.Keep

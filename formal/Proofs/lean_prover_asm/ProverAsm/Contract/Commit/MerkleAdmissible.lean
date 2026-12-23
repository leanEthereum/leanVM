module

public import ProverAsm.Contract.Commit.MerklePre

/-!
# The Merkle sink's calls are admissible for the pool's contract

`merkle_sinkAdmissible`: `transform`'s window of `wt` blocks of `2^b` rows from task `first0`, the Merkle
job (`merkleJob` with the claims' effect `merkleEff` and `MerklePre`), meets `SinkAdmissible` on its
linearizable branch, from what only the fragment's `J` instance knows (the job's bytes `J` hold the
builder's header words and nodes and counters, off the runtime and off the regions `rs`; the heap `H`
lists the flags' block; the worker's cell and the scratch cells `Free` off the header, the nodes and
counters and `Arena`):

- `UpToBlocks` with the blocks `B` the flags' block (`FlagsBlk`) and `P` the memory the allocator manages
  during the dispatch (`Arena`), the scratch cells and the flags' pointer: a real run and the model differ
  there beyond the block (the allocator's own bookkeeping); `congr` is `eff_same`;
- `ConfinedB` with the footprints `W` the header words and the nodes and counters (`eff_footB`) and the
  reads `R` all but the worker's cell (`eff_agree`);
- `InvFrame`, `InvSame`, `ReadySame`, `FreeFrame`;
- `Linearizable` from the window's readiness: every block at its first step and the rest quiet, a dispatch's
  start (`mpre_of_window`), as `merkle_obligations` gives it;
- `ReadySteps` with the run invariant `MQ`: `Inv`, a representation from the window's first task with every
  task outside the window quiet, each task held by one claim at most. A claim's step either skips (another
  claim holds its task) or represents the model's step (`simulates`); the other claims' blocks stay at their
  first step, so their readiness stays.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

/-- Each task held by one claim at most. -/
def HoldOne (ls : Claim → MLoc) : Prop := ∀ c c' t, held (ls c) t → held (ls c') t → c = c'

/-- **The run invariant of a window's dispatch** (`ReadySteps`'s `Q`), the window the `wt` tasks from
`first0`: the sink's invariant, and a representation, from some start memory, with the claims' states, in
which every task outside the window is at its first step or done and each task held by one claim at most. -/
def MQ (cx : Ctx) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (first0 wt : Nat)
    (s : DataMem × (Claim → MLoc)) : Prop :=
  MerkleInv p base units uptr N cut lh tabs Arena Free s.1 ∧
    ∃ d0 x, Rep cx p base uptr N cut d0 Arena Free first0 s x ∧
      (∀ t, t / wt ≠ first0 / wt → AtStart (x.2 t) ∨ x.2 t = .done) ∧ HoldOne s.2

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop}
  {a : BitVec 64}

/-! ## The block effect is the claims' -/

/-- A one-task claim's steps: its task's `130` steps. -/
theorem mStepsL_one (first i w : Nat) :
    Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first ⟨i, i + 1, w⟩ =
      List.replicate 130 (cstep cx p base uptr N cut Arena (fun _ ↦ a) ⟨0, 0, 0⟩ (first + i)) := by
  simp [Ctx.mStepsL, claimLabels, claimTasks]
  rfl

/-- **The window's block effect is the claims' steps**: block `i` of the window from task `first0`. -/
theorem claimEff_eq (aT : TransformArgs) {first0 wt : Nat} {blk : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (c : Claim) (d : DataMem) :
    claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free
        (merkleEff cx p base uptr N cut Arena a) (MerklePre cx p base uptr N cut Arena Free wt blk))
        cx.sh.b) c d =
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first0 c) (d, l0 c)).1 := by
  rw [eff_blocks]
  unfold claimEff claimTasks
  refine congrArg (fun g ↦ List.foldl g d _) (funext₂ fun d i ↦ ?_)
  have e : (aT.firstRow + i * 2 ^ cx.sh.b) / 2 ^ cx.sh.b = first0 + i := by
    rw [hfirst, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  unfold TransformArgs.blockEff
  dsimp only [merkleJob]
  unfold merkleEff
  rw [e, show blockClaim (first0 + i) = ⟨first0 + i, first0 + i + 1, 0⟩ from rfl, mStepsL_one, mStepsL_one,
    Nat.zero_add]
  rfl

/-! ## Facts of the invariant -/

theorem hdr_of_F {q : BitVec 64} (h : MerkleInst.F p q) : Hdr p q :=
  hdr_of_sub (o := mbFlagsLen) (n := 12) (by decide) h

theorem hdr_of_hdrW {q : BitVec 64} (h : HdrW p q) : Hdr p q :=
  h.elim hdr_of_ptrWord hdr_of_F

/-- **The bytes the sink's invariant reads are no header word a claim writes.** -/
theorem merkleRead_not_hdrW {d : DataMem} {q : BitVec 64}
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) (hq : MerkleRead p units N tabs q)
    (hw : HdrW p q) : False := by
  obtain ⟨i, hi', e⟩ := hdr_of_hdrW hw
  have hiW : 288 ≤ i ∧ i < 308 := by
    rcases hw with hw | hw
    · have := (ptrWord_hdr p hi').mp (e ▸ hw); unfold mbFlagsPtr at this; omega
    · have h12 : (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 12 := hw
      rw [e] at h12
      have := p.isLt
      simp only [mbFlagsLen, mbBytes, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h12 hi' ⊢
      omega
  obtain ⟨-, -, -, -, hnw, hap⟩ := hi
  unfold merkleRegions at hnw hap
  have hw0 := hnw _ List.mem_cons_self
  have hw2 := hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hmT : ∀ t ∈ tabs, (t.1, t.2.length) ∈ tabs.map fun t ↦ (t.1, t.2.length) :=
    fun t ht ↦ List.mem_map.mpr ⟨t, ht, rfl⟩
  have hwt : ∀ t ∈ tabs, NoWrap t.1 t.2.length := fun t ht ↦
    hnw _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (hmT t ht)))))
  obtain ⟨h0r, -⟩ := List.pairwise_cons.mp hap
  have hq0 : InRange p mbBytes q := e ▸ inRange_add hi'
  rcases hq with ⟨i', hi'', hn, rfl⟩ | ⟨j, hj, hr⟩ | ⟨t, ht, hr⟩
  · have := p.isLt
    have hii : i' = i := by
      have e' := congrArg BitVec.toNat e
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e'
      unfold mbBytes at hi' hi''
      omega
    subst hii
    exact hn ⟨by unfold mbFlagsPtr; omega, by unfold mbOnce; omega⟩
  · exact not_inRange_both (h0r _ (List.mem_cons_of_mem _ List.mem_cons_self)) hw0 hw2 hq0
      (inRange_sub hw2 (by omega) hr)
  · exact not_inRange_both (h0r _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (hmT t ht))))) hw0 (hwt t ht) hq0 hr

/-- **The invariant survives a change that keeps the bytes it reads**, memory kept mapped. -/
theorem inv_of_read {d d' : DataMem} (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d)
    (hk : Kept d d') (h : ∀ q, MerkleRead p units N tabs q → d'.get? q = d.get? q) :
    MerkleInv p base units uptr N cut lh tabs Arena Free d' :=
  merkle_invFrame (W := fun _ q ↦ ¬ MerkleRead p units N tabs q) base units uptr N cut lh tabs
    (fun _ _ h ↦ h) d d' hi hk fun q hq ↦ h q (Classical.byContradiction fun h ↦ hq ⟨⟨0, 0, 0⟩, h⟩)

/-! ## A step of the window's claims -/

/-- A claim's step changes its state only at its task. -/
theorem cstep_snd_ne (c : Claim) {t t' : Nat} (h : t' ≠ t) (s : DataMem × MLoc) :
    (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).2 t' = s.2 t' := by
  unfold cstep
  split
  · simp [setAt, h]
  · split
    · rfl
    · simp [setAt, h]

/-- **A step of the window's claims from the run invariant**: it skips, when another claim holds its task,
or represents the model's step, no other claim holding the task, each task held by one claim at most. -/
theorem step_cases (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {first0 : Nat} {c : Claim} {t : Nat}
    (ht : t ∈ Ctx.claimBlocks first0 c) {d d0 : DataMem} {ls : Claim → MLoc} {x : Conf}
    (hR : Rep cx p base uptr N cut d0 Arena Free first0 (d, ls) x) (h1 : HoldOne ls) :
    liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls) = (d, ls) ∨
      (Rep cx p base uptr N cut d0 Arena Free first0
          (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls)) (cx.advStep t x) ∧
        HoldOne (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls)).2) := by
  by_cases hother : ∃ c', c' ≠ c ∧ held (ls c') t
  · left
    obtain ⟨c', hne, hh⟩ := hother
    have hc : ls c t = none := by
      cases e : ls c t with
      | none => rfl
      | some _ => exact absurd (h1 c c' t (by simp [held, e]) hh) (Ne.symm hne)
    obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp hh
    obtain ⟨-, hx, hns⟩ := hR.2.2.2.2.1.1 c' t pc hpc
    have hskip : Skip cx p Arena d t := by
      by_cases hG : cx.G0 ≤ t
      · exact .inl hG
      · have hlt : t < cx.G0 := Nat.lt_of_not_le hG
        have hb : Begun cx x.2 := ⟨t, hlt, by rw [hx]; exact hns⟩
        have ho := (onceDone_iff hL.hdr hR).mpr hb
        have hlen : flagsLen p d = cx.G0 := (len_word hL.hdr hR hb).2
        refine .inr ⟨ho, .inl fun h0 ↦ ?_⟩
        unfold flagByte at h0
        rw [(hR.2.2.2.1 ho).2.2 t (by rw [hlen]; exact hlt)] at h0
        simp [OutFlags, hx, hns] at h0
    have e : cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, ls c) = (d, ls c) := by
      unfold cstep; simp only [hc]; rw [ite_eq_left hskip]
    show ((cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, ls c)).1,
        fun c' ↦ if c' = c then (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (d, ls c)).2 else ls c') = (d, ls)
    rw [e]
    exact Prod.ext rfl (funext fun c' ↦ by by_cases h : c' = c <;> simp [h])
  · right
    have hfree : ∀ c', c' ≠ c → ¬ held (ls c') t := fun c' hne hh ↦ hother ⟨c', hne, hh⟩
    have hs := simulates (d0 := d0) (first := first0) hL (fa := fun _ ↦ a) fun _ ↦ hfa
    refine ⟨hs c t ht d ls x hR hfree, fun c1 c2 t1 hh1 hh2 ↦ ?_⟩
    have hent : ∀ c' t1, held ((liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) (d, ls)).2 c') t1 →
        (t1 ≠ t → held (ls c') t1) ∧ (c' ≠ c → held (ls c') t1) := fun c' t1 h ↦ by
      unfold held at h ⊢
      simp only [liftStep] at h
      split at h
      · rename_i e
        subst e
        exact ⟨fun hne ↦ by rwa [cstep_snd_ne c' hne] at h, fun hne ↦ absurd rfl hne⟩
      · exact ⟨fun _ ↦ h, fun _ ↦ h⟩
    by_cases e : t1 = t
    · subst e
      have hc : ∀ c', held ((liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t1) (d, ls)).2 c') t1 →
          c' = c := fun c' h ↦ Classical.byContradiction fun hne ↦ hfree c' hne ((hent c' t1 h).2 hne)
      rw [hc c1 hh1, hc c2 hh2]
    · exact h1 c1 c2 t1 ((hent c1 t1 hh1).1 e) ((hent c2 t1 hh2).1 e)

end

end

end ProverAsm.Contract.Commit.Merkle

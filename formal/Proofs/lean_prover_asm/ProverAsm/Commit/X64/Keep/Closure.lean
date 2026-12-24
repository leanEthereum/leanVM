module

public import ProverAsm.Commit.X64.Keep.MerklePost
public import ProverAsm.Commit.X64.Keep.SegAbsorb
public import ProverAsm.Commit.X64.Absorb.ASpec

/-!
# The Merkle sink closure's call, run to its return

A call of `commit_keeping`'s sink closure on a block, on the sequential route: the closure's tail jump to `absorb`
(`closure_to_xchg`, with `absorb`'s precondition from the model's representation, `apreW_of_call`), the swap of
the block's flag (`Absorb.cX_step`), the leaves and the call of `complete` (`Absorb.cS_into`, safe by
`hashedOk_of_start`), `complete`'s contract, `absorb`'s return with the model (`absorb_exit_m`), and the sink's
postcondition of the Merkle job's effect (`merkle_post_of_ret`). One segment of the block's `131` steps is the
whole call (`closureSegs_of_run`): the steps run one after the other are the effect (`merkleEff_steps`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
  ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn absorbSt HashedOk)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {sink : Sink} {cx : Ctx} {p np up : BitVec 64}
  {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher} {tabs : List (BitVec 64 × List UInt8)}
  {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {wt : Nat} {blk : Nat → List K} {J : BitVec 64 → Prop}
  {σ : RtState} {k first : Nat} {xs : List K} {m : MachineData} {ups : List (BitVec 64)}

/-- **One segment, the whole call**: a call's run from the sink's entry to a stop or its return in the sink's
postcondition of the steps' result is a cut of the call into one segment of all its steps (`ClosureSegs`). -/
theorem closureSegs_of_run {L : Type} {j : SinkJob} {H : DataMem → List (BitVec 64 × Nat)}
    {steps : List (DataMem × L → DataMem × L)} {s0 : DataMem × L}
    (h : Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Sink.SinkCallPost rt S σ j J H (runSteps steps s0).1 m st.data) ⟨m, sink.entry⟩) :
    Sink.ClosureSegs rt S sink j J H σ steps s0 m := by
  refine ⟨[steps], fun i st s ↦ (i = 0 ∧ st = ⟨m, sink.entry⟩ ∧ s = s0) ∨
    (i = 1 ∧ s = runSteps steps s0 ∧ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      Sink.SinkCallPost rt S σ j J H s.1 m st.data), by simp, .inl ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro i hi st s hA
    obtain rfl : i = 0 := by simpa using hi
    rcases hA with ⟨-, rfl, rfl⟩ | ⟨h1, -⟩
    · exact h.mono fun st' h' ↦ h'.elim .inr fun h' ↦ .inl (.inr ⟨rfl, rfl, h'⟩)
    · exact absurd h1 (by decide)
  · intro st s hA
    rcases hA with ⟨h0, -⟩ | ⟨-, -, h1⟩
    · exact absurd h0 (by simp)
    · exact h1

/-- **A closure whose every call runs to its postcondition matches its steps** (`ClosureMatchesSteps`), one
segment a call. -/
theorem closureMatches_of_run {L : Type} {j : SinkJob} {H : DataMem → List (BitVec 64 × Nat)}
    {cstep : Claim → Nat → DataMem × L → DataMem × L} {l0 : Claim → L} {b : Nat}
    {MemPre : Nat → List K → DataMem → Prop}
    (h : ∀ σ k first xs m, Sink.SinkCallPre rt S sink j J H σ k first xs m → MemPre first xs m.dmem →
      Eventually (step1 Host.exe) (fun st ↦ AtStop st ∨ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        Sink.SinkCallPost rt S σ j J H (runSteps (Ctx.mStepsL cstep 0 (blockClaim (first / 2 ^ b)))
          (m.dmem, l0 (blockClaim (first / 2 ^ b)))).1 m st.data) ⟨m, sink.entry⟩) :
    Sink.ClosureMatchesSteps rt S sink j J H cstep l0 b MemPre :=
  fun σ k first xs m hp hM ↦ closureSegs_of_run (h σ k first xs m hp hM)

/-- The Merkle job of the closure's calls. -/
noncomputable abbrev mJob (cx : Ctx) (p np up : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (a : BitVec 64) (wt : Nat)
    (blk : Nat → List K) : SinkJob :=
  merkleJob p np up uptr N cut lh tabs Arena Free (merkleEff cx p np uptr N cut Arena a)
    (MerklePre cx p np uptr N cut Arena Free wt blk)

/-- **A sink call's run, to its return in the sink's postcondition** of the Merkle job's effect, from the sink's
precondition (`SinkCallPre`), given: the code placed (the closure at `kc`, `absorb` at `ka`); the callees'
contracts, each with its stack below `absorb`'s frame; the closure's environment word the builder `p`; and, for
the call's memory and every representation `MerklePre` gives, the facts `apreW_of_call` and
`merkle_post_of_ret` take beyond the sink's precondition (`hfacts`). -/
theorem closure_run {kc ka : Nat} (hpc : Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hkc : Kraken.label! Sink.closureLabel = Host.addrOf kc)
    (hpa : Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hentry : sink.entry = Kraken.label! Sink.closureLabel)
    (hS : Absorb.fsz ≤ S) {Sr Sl Sh Sm Sc : Nat} (honce : OnceInitSpec rt Sr) (hSr : Sr + Absorb.fsz ≤ S)
    (hleaf : LeafHashSpec Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hhm : HashManySpec Sh)
    (hSh : hashManyStack Sh + Absorb.fsz ≤ S) (hmc : MemcpySpec Sm) (hSm : Sm + Absorb.fsz ≤ S)
    (hcomp : CompleteSpec Sc cx.sh.lanes) (hSc : Sc + Absorb.fsz ≤ S) (hπ : cx.π = keccakF1600)
    (hpre : Sink.SinkCallPre rt S sink (mJob cx p np up uptr N cut lh tabs Arena Free a wt blk) J (merkleHeap p)
      σ k first xs m)
    (hrm : Mapped m.dmem (rspOf m) 8) (hrnw : NoWrap (rspOf m) 8) (hdm : Mapped m.dmem (reg m .rdi) 8)
    (hdnw : NoWrap (reg m .rdi) 8) (hw : word m.dmem (reg m .rdi) = p)
    (hfacts : ∀ d0 x, Rep cx p np uptr N cut d0 Arena Free 0 (m.dmem, canonLs x.2) x →
      AtStart (x.2 (first / 2 ^ cx.sh.b)) →
      (∀ m1, Sink.Tail m m1 →
        AbsorbPreW rt S cx.sh.lanes σ x.1 np up ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs m1 ∧
        (∀ q, InRange p mbBytes q ∨ InBuilder np uptr N cut q ∨ Xn m1 x.1 np up ups q → J q)) ∧
      Layout p np uptr N cut Arena Free ∧ (NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) ∧
      (∀ q, J q → (m.dmem.get? q).isSome) ∧ 2 ^ cx.sh.b ∣ first ∧
      cx.rows (first / 2 ^ cx.sh.b) = rowsOf x.1.leaves.rowBytes xs ∧
      (∀ j (hj : j < ups.length), uptr j = ups[j]) ∧ x.1.cut ≤ cx.sh.b ∧ x.1.cut ≤ 8) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
      Sink.SinkCallPost rt S σ (mJob cx p np up uptr N cut lh tabs Arena Free a wt blk) J (merkleHeap p)
        (merkleEff cx p np uptr N cut Arena a first xs m.dmem) m s.data) ⟨m, sink.entry⟩ := by
  obtain ⟨-, d0, x, hR, hβ, -⟩ := hpre.2.2.2.2.2.2.1
  obtain ⟨hpost, hL, hfa, hJm, hdvd, hrows, huptr, hcb, hc8⟩ := hfacts d0 x hR hβ
  obtain ⟨B0, C, B, φ, hrun⟩ := hR.2.2.2.2.2
  -- the block at its first step, safe
  have hβ0 : x.2 (first / 2 ^ cx.sh.b) = .start first (rowsOf x.1.leaves.rowBytes xs) := by
    rw [fresh_of_run hrun (lt_of_atStart hR hβ) hβ, Nat.div_mul_cancel hdvd, hrows]
  have hC : HashedOk x.1 first xs := hashedOk_of_start hrun hπ hβ0
  have hlenr : (rowsOf x.1.leaves.rowBytes xs).length = 2 ^ cx.sh.b := by rw [← hrows]; exact cx.rows_len _
  have hg : Grows x.1 (absorbSt x.1 first xs) := grows_absorbSt hC hlenr hdvd hcb hc8
  have hpre' : ∀ m1, Sink.Tail m m1 →
      AbsorbPreW rt S cx.sh.lanes σ x.1 np up ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs m1 :=
    fun m1 ht ↦ (hpost m1 ht).1
  -- the block fits and is not done: the job's `Fits` and `Done` are `MerkleFits` and `MerkleDone`
  have hfit : ∀ m1, Sink.Tail m m1 → ∃ kb, MerkleFits (reg m1 .rdi) kb first xs.length m1.dmem :=
    fun m1 ht ↦ ⟨k, by rw [ht.2.2.1, hw, ht.1]; exact hpre.2.2.2.2.2.2.2.2.1⟩
  rw [hentry]
  refine (closure_to_xchg hpc hkc hpa hrm hrnw hdm hdnw hpre' hS honce hSr hfit).bind fun s hs ↦ ?_
  rcases hs with hs | ⟨m1, ht, g, hA⟩
  · exact .done _ (.inl hs)
  have h1 := hpre' m1 ht
  have hp1 : reg m1 .rdi = p := ht.2.2.1.trans hw
  subst hp1
  have hfit1 : MerkleFits (reg m1 .rdi) k first xs.length m1.dmem := by
    rw [ht.1]; exact hpre.2.2.2.2.2.2.2.2.1
  have hnd1 : ¬ MerkleDone (reg m1 .rdi) m1.dmem first := by
    rw [ht.1]; exact hpre.2.2.2.2.2.2.2.1
  refine (Absorb.cX_step hpa h1 hS hA hfit1 hnd1).bind fun s ⟨g, hA⟩ ↦ ?_
  refine (Absorb.cS_into hpa h1 hC hS hleaf hSl hhm hSh hmc hSm hSc hA).bind fun s hs ↦ ?_
  rcases hs with hs | hs
  · exact .done _ (.inl hs)
  refine (hs.run hcomp).bind fun s ⟨g, hA⟩ ↦ ?_
  exact (absorb_exit_m hpa h1 hS hA).mono fun s hret ↦
    .inr (merkle_post_of_ret hpre ht rfl hL hfa (hpost m1 ht).2 hJm hR hβ hdvd hπ hrows h1 huptr hg hret)

end

end

#guard_axioms closureSegs_of_run
#guard_axioms closureMatches_of_run
#guard_axioms closure_run

end ProverAsm.Commit.X64.Keep

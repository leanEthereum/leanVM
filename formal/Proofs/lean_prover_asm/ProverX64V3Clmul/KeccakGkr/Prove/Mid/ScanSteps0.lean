module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanWalks0

/-!
# `Witness::prove`'s scan of table `0` (`committed_weights`): the steps (x86-64)

From `slot_weights`' return (`c267`) through table `0`'s scan: each cut's step over the walks of
`ScanWalks0`, with `ScanKit`'s lemmas.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

public section

variable [Host] {k : Nat} {c : Call}

/-- Where table `0`'s scan leaves: a stop, table `1`'s first slot, table `0`'s groups, or the
groups built. -/
def Exit0 (c : Call) (k : Nat) (st : MachineState) : Prop :=
  AtStop st ∨ ∃ g', At2 k c.m0 2008 (Out c) NoH c457 (P457 c) g' st ∨
    At2 k c.m0 2008 (Out c) NoH c616 (P616 c) g' st ∨ At2 k c.m0 2008 (Out c) NoH c702 (P702 c) g' st

/-- **From `c289`**, phase `a`'s slot `s`: the bound's panic, or the inner loop at offset `0`. -/
theorem c289_step (hp : Placed WitnessProve.code k) (he : Entry c) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 2008 (Out c) NoH c289 (P289 c) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ g', At2 k c.m0 2008 (Out c) NoH c298 (P298 c) g' st' ∧ g' 64 = g 64 ∧ g' 66 = 0) st := by
  have hP := hA.p
  obtain ⟨r0, wm1⟩ := w289_ok
  refine At2.walk hp hA w289s ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ (stop_leaf hp hA rfl hm r0 (by decide) hpc).mono fun _ h ↦ .inl h,
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := c289.envAt k g st.data
  have hb0 := region0 hA (A := c289) rfl
  have hs := hm.sameOutside_within hA.wf wm1
  have e64 : ∀ i < 64, gOf [(66, .lit 0)] env i = g i := fun i hi ↦ gOf_lt64 (by decide) hi
  have eT : TblG (gOf [(66, .lit 0)] env) g := tblG_of (by decide)
  refine .done _ (.inr ⟨gOf [(66, .lit 0)] env, edge_stepX (B := c298) (σ := [(66, .lit 0)]) he hA
    hm hpc (writesWithin_of_edgeOkF e289_298) e289_298 e289_298_cov (by decide) rfl
    (fresh2_none (by decide)) (fun q hq ↦ ?_) rfl (fun q hq ↦ ?_) fun hk _ hdf ↦ ?_,
    gOf_off (by decide), rfl⟩)
  · simp only [c298, scanCut, List.mem_singleton] at hq
    subst hq
    refine reAlias_ok ?_
    refine Env.base_eq (n := 8) ?_
    show (c298.regions _)[8]? = _
    rw [Cut.regions_get]
    show some (gOf [(66, .lit 0)] env 76, 8) = _
    rw [gOf_off (by decide), show env.vars 76 = g 76 from rfl, g76_eq hA rfl rfl]
  · simp only [List.mem_singleton] at hq
    subst hq
    show (gOf [(66, .lit 0)] env 66).toNat < 1489
    show (BitVec.ofNat 64 0).toNat < 1489
    decide
  · exact ⟨(hP.walk he (by decide) hb0 hk hs hdf).congr e64 eT (gOf_off (by decide))
      (gOf_off (by decide)), 0, by decide, rfl, fun z hz ↦ absurd hz (by omega)⟩

end

end ProverX64V3Clmul.KeccakGkr.Prove

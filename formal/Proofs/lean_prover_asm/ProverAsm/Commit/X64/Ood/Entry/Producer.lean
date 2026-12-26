module

public import ProverAsm.Commit.X64.Ood.Entry.Pre
public import ProverAsm.Commit.X64.Ood.Entry.Root
public import ProverAsm.Commit.X64.Ood.Entry.Walk
public import ProverAsm.Commit.X64.Ood.Placed
import ProverAsm.Transcript.X64Tier.AddRoot.Store
import ProverAsm.Heavy

/-!
# `ood_sample`'s entry in `cpu::prove_execution` (`OodPre` at 3677)

`ood_entry`: from `commit_keeping`'s stop (3673) with its postcondition, the direction flag clear, and what
`prove_execution` knows at `commit_keeping`'s start (`CommitPre`, `OodEntry`), the machine reaches 3677 with `OodPre`, or
stops (`add_root`'s growth of the proof may fail). The sponge there has observed the commitment's root, and the root's
bytes end the proof.

`entry_ood`: these four directives and `ood_sample` (`ood_spec_libc`), from 3673 to 3748, under the same premises. No
clause of `OodPre` is a hypothesis: `CommitPre` and `OodEntry` speak of 3267 only.
-/

namespace ProverAsm.Commit.X64.Ood.Entry

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Ood
open ProverAsm.Statement.TranscriptTier (VecHdr AddRootSpec addRootStack rootObserved duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack)
open LeanVM.Protocol (Digest256)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The commitment's root, as `CommitPost` states it from the start `m0`. -/
def commitRoot (m0 : MachineData) (msg : List K) : Digest256 :=
  treeRoot (proveCommitLoc.logN m0 - 6 + proveCommitLoc.rate m0)
    (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg)

/-- **At 3677**: `OodPre`, the runtime at some `σ'`, the scratches with some lines, the proof in some block. -/
def AtOod [Kraken.Labels] (rt : Runtime) (S T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (msg : List K)
    (sponge : Sponge) (proof : List UInt8) (m0 m : MachineData) : Prop :=
  ∃ σ' lines buf cap, OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
    (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m

/-- Observing a root leaves no challenge waiting. -/
theorem rootObserved_ground {sponge : Sponge} (h : sponge.ground = none) (root : Digest256) :
    (rootObserved sponge root).ground = none :=
  (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans
    ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans h)

section
variable [Host] {rt : Runtime} {S Sx : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {sponge : Sponge} {proof : List UInt8} {pv : VecHdr} {p : BitVec 64}
  {m0 m1 : MachineData} {k : Nat}

/-- **The producer of `OodPre`**: from `commit_keeping`'s stop to `ood_sample`'s start. -/
theorem ood_entry (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hAR : AddRootSpec rt Sx)
    (hSx : addRootStack Sx + 8 ≤ S) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3677) ∧
      AtOod rt S T pool wp cell sc msg sponge proof m0 s.data) ∨ AtStop s) ⟨m1, Host.addrOf (k + 3673)⟩ := by
  have hS : 8 ≤ S := by omega
  have hRt := h.2.2.2.1
  obtain ⟨σ1, lines, c, ⟨hbp, h13, h14⟩, ⟨w120, w160⟩, hroot⟩ := left_of_post hq
  have hfb : Fragment.fragBase m1 = Fragment.fragBase m0 := by
    show rspOf m1 - BitVec.ofNat 64 8 = rspOf m0 - BitVec.ofNat 64 8
    rw [c.rsp]
  have hfa : ∀ o, frameAt m1 o = frameAt m0 o := fun o => by unfold frameAt; rw [c.rsp]
  refine call_at hp (by rw [c.rsp]; exact e.frame.1) (by rw [c.rsp]; exact e.frame.2.1) (fun i hi => ?_)
    fun m2 hrsp hret hrdi hrsi hbp2 h132 h142 hdf2 hk hs => ?_
  · rw [hfb]
    exact (c.byte fun hr => (held_frag hRt hS e
      (ProverAsm.Transcript.X64Tier.inRange_add _ hi : Fragment.InFrag m0 2888 _)).1 (.inl hr)).1
  have a : AtCall m0 m1 m2 := ⟨hrsp.trans hfb, hrdi.trans (hfa _), hrsi.trans (hfa _), hdf2.trans hdf, hk,
    by rwa [hfb] at hs⟩
  refine (hAR σ1 sponge proof [] ⟨pv, ⟨0, p⟩, []⟩ (commitRoot m0 msg) m2 (root_pre h hSx e c a hroot)).mono
    fun s hs => hs.imp_left fun ⟨hpc, hrsp3, hpost⟩ => ⟨hpc.trans hret, ?_⟩
  obtain ⟨σ2, pv', haft, hps, hdf3, hcs, hframe⟩ := root_after h hSx e c a hrsp3 hpost
  -- a frame word that neither the commitment nor `add_root` writes, and one that the commitment leaves
  have hword : ∀ o v, o + 8 ≤ 2888 → (o + 8 ≤ 960 ∨ 1248 ≤ o) → WordAt m1.dmem (frameAt m0 o) 8 v →
      frameWord s.data o = v := fun o v h1 h2 hw => by
    have hw' : WordAt s.data.dmem (frameAt m0 o) 8 v := hw.of_agree fun i hi =>
      hframe o 8 h1 h2 _ (ProverAsm.Transcript.X64Tier.inRange_add _ hi)
    show wordOf s.data.dmem (off (rspOf s.data) o) 8 = v
    rw [haft.rsp]
    exact hw'.2
  have hkeep : ∀ o, o + 8 ≤ 2888 → (o + 8 ≤ 960 ∨ 1248 ≤ o) →
      (∀ s ∈ commitSlots, s.1 + s.2 ≤ o ∨ o + 8 ≤ s.1) → frameWord s.data o = frameWord m0 o := fun o h1 h2 h3 => by
    have hw0 : WordAt m0.dmem (frameAt m0 o) 8 (frameWord m0 o) :=
      ⟨e.frame.2.2.1.shift (o := o) (n' := 8) h1, rfl⟩
    exact hword o _ h1 h2 (hw0.of_agree fun i hi =>
      c.get_slot hRt hS e h1 h3 (ProverAsm.Transcript.X64Tier.inRange_add _ hi))
  exact ⟨σ2, lines, pv'.ptr, pv'.cap.toNat, oodPre_of_after haft hS h e hdf3
    ((hcs .rbp rfl).trans (hbp2.trans hbp)) ((hcs .r13 rfl).trans (h132.trans h13))
    ((hcs .r14 rfl).trans (h142.trans h14))
    (hkeep 1696 (by decide) (by decide) fun s hs => (commitSlots_ok s hs).2.2.2)
    (hkeep 136 (by decide) (by decide) fun s hs => (commitSlots_ok s hs).2.2.1)
    (hword 120 _ (by decide) (by decide) w120) (hword 160 _ (by decide) (by decide) w160)
    (rootObserved_ground e.ground _) hps (root_inTask h hSx e c a hpost (c.inTask hS h e))⟩

/-- **From `commit_keeping`'s stop to `ood_sample`'s** (3673 to 3748), under `ood_entry`'s premises, `add_root`'s contract
among them, and those of `ood_spec_libc`: the placed code of `ood_sample`'s callees, the C library's contracts and
`drain`'s. The end is `ood_sample`'s postcondition from a state `m` with `OodPre`, or a stop. -/
theorem entry_ood {kv kx kg kh km kt kr ke kp kl kf kd kj : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hpv : Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code kv)
    (hpx : Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code kx)
    (hpg : Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code kg)
    (hph : Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code kh)
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj)
    {S0 Sr : Nat} {tb : BitVec 64} {off : Nat}
    (hfit : rt.budget ≤ S0) (hmal : MallocSpec rt S0) (hrea : ReallocSpec rt S0) (hpma : PosixMemalignSpec rt S0)
    (hfree : FreeSpec rt S0) (htls : TlsGetAddrSpec rt S0 tb) (hplt : PltJmp "__tls_get_addr")
    (hdr : DrainSpec rt (claimStack S0) cell off) (hS0 : closedStack S0 ≤ Sr)
    (hSd : duplexStack + frameSize ≤ Sr) (hSr : Sr + 8 ≤ S) (htb : sc.tbs 0 = tb) (hoff : sc.off = off)
    (hAR : AddRootSpec rt Sx) (hSx : addRootStack Sx + 8 ≤ S)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (e : OodEntry S σ0 T pool wp cell sc msg sponge proof pv p m0)
    (hq : CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 m1) (hdf : m1.df = false) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3748) ∧ ∃ σ' lines buf cap m,
      OodPre rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m ∧
      OodPost rt S σ' T pool wp cell { sc with lines := lines } proveOodLoc
        (rootObserved sponge (commitRoot m0 msg)) (proof ++ digestBytes (commitRoot m0 msg)) buf cap msg m s.data) ∨
      AtStop s) ⟨m1, Host.addrOf (k + 3673)⟩ := by
  refine (ood_entry hp hAR hSx h e hq hdf).bind fun s hs => ?_
  rcases hs with ⟨hpc, σ', lines, buf, cap, hpre⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  exact (ood_spec_libc hp hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hfit hmal hrea hpma hfree htls hplt hdr
    hS0 hSd hSr σ' T pool wp { sc with lines := lines } _ _ buf cap msg htb hoff m hpre).mono
    fun s hs => hs.imp_left fun ⟨h1, h2⟩ => ⟨h1, σ', lines, buf, cap, m, hpre, h2⟩

end

end

#guard_axioms ood_entry
#guard_axioms entry_ood

end ProverAsm.Commit.X64.Ood.Entry

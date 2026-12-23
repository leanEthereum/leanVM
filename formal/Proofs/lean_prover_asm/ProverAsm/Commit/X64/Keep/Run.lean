module

public import ProverAsm.Commit.X64.Keep.Post
public import ProverAsm.Commit.X64.Keep.Model
public import ProverAsm.Commit.X64.Keep.JMerkle
public import ProverAsm.Commit.X64.Keep.SinkMerkle

/-!
# `commit_keeping` from its start to its stop

`windows_run` is the loop over the windows: strong induction on the windows left (ghost 48), which `cL_step`
drops by one and `cT_step` keeps back at `cL`, until `cT` leaves for `cFr` (the plan keeps nothing) or `cC` (the
window copied). `keep_run` chains the cuts: `c0` (`start_at`) to `new`'s call (`c0_step`, `new_call`), `cN` to
`standard`'s (`cN_step`, `std_call`), `cS`, `cQ`, `cR`, `cD` to `cP`, `malloc` to `cM`, `cM` to `cL` with the
pins `J` is taken at, the windows, then `free` and `memcpy` (`cFr`, `cF`) or `cC`, `finish` (`cC`, `cC2`), the
root (`cX`, `cX2`) and the results (`cY`, `cY2`) to the stop 3673 with `CommitPost`.

`keep_spec` is `CommitSpec` with `J := fun pin => JInst … (keepModel … pin) pin` (`jStart`, `jFrame`, `jFree`,
`jFinish`; the model's part `keepModel_frame`, `keepModel_zero`, `keepModel_finish`), under the callees' contracts,
the batch width in `1..512`, and the hypotheses it leaves open at each start (`KeepOpen`): for each pin the Merkle
sink's job (`keepJob`), its contract and `Steps` from the closure's cut into its claims' steps (`merkleJob_spec`),
its footprint from `sinkFoot`, with `SinkReady` and `SinkStep` open.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle LeanVM.Parameters
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData}

/-- **The windows**: from `cL` with `n` windows left, `cFr` (the plan keeps nothing), `cC` (the window copied), or
a stop. -/
theorem windows_run (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {Sr Sm Ss : Nat} (hSr : Sr + 8 ≤ S) (hSm : Sm + 8 ≤ S) {tb0 : BitVec 64} {off0 : Nat}
    (htr : TransformSpec rt Sr Ss cell tb0 off0) (htb : sc.tbs 0 = tb0) (hoff : sc.off = off0)
    (hmc : MemcpySpec Sm)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (hsink : SinkSpec rt Ss (keepSink m0) j Jb H) (hsteps : j.Steps) (hJF : JFrame σ0 T sc m0 J)
    (hJR : SinkReady rt Sr σ0 T pool wp cell sc m0 msg j Jb H J) (hJT : SinkFoot σ0 T sc m0 msg j J)
    (hJS : SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H J) (n : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 48).toNat = n →
      At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 J) g st →
      Eventually (step1 Host.exe) (fun s =>
        (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr rt σ0 T pool wp cell sc m0 J) g' s) ∨
        (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC
          (PC rt σ0 T pool wp cell sc m0 msg J) g' s) ∨ AtStop s) st := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g st hn hA
  refine (cL_step hp h hSr htr htb hoff hsink hsteps hJF hJR hJT hJS hA).bind fun s hs => ?_
  rcases hs with ⟨g', hT, hg'⟩ | hs
  · refine (cT_step hp h hSm hmc hJF hT).bind fun s' hs' => ?_
    rcases hs' with ⟨g'', hL, he⟩ | hr | hr | hr
    · exact ih _ (by rw [he]; omega) rfl hL
    · exact .done _ (.inl hr)
    · exact .done _ (.inr (.inl hr))
    · exact .done _ (.inr (.inr hr))
  · exact .done _ (.inr (.inr hs))

/-- **`commit_keeping` from its start to its stop**: from `CommitPre` at directive 3267, under the callees'
contracts (each with `8` bytes of stack less than the fragment's), `CommitPost` at 3673 or a stop. `J` is the
builder's state through the windows, at the pins `cM` fixes (`JStart`, `JFrame`, `JFree`, `JFinish`), with a sink
job for each pin (`SinkReady`, `SinkFoot`, `SinkStep`). -/
theorem keep_run (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat} {tb0 : BitVec 64} {off0 : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpec rt Sx lanes)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpec rt Sr Ss cell tb0 off0) (htb : sc.tbs 0 = tb0) (hoff : sc.off = off0)
    {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J)
    (hJF : ∀ pin, JFrame σ0 T sc m0 (J pin)) (hJE : ∀ pin, JFree rt Sf σ0 T sc m0 (J pin))
    (hJX : ∀ pin, JFinish σ0 T sc lanes m0 msg (J pin))
    (hsk : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → ∃ j Jb H,
      SinkSpec rt Ss (keepSink m0) j Jb H ∧ j.Steps ∧
      SinkReady rt Sr σ0 T pool wp cell sc m0 msg j Jb H (J pin) ∧ SinkFoot σ0 T sc m0 msg j (J pin) ∧
      SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H (J pin)) :
    Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data) ∨ AtStop s)
      ⟨m0, Host.addrOf (k + 3267)⟩ := by
  have hS : 8 ≤ S := by omega
  have stop : ∀ s, AtStop s → Eventually (step1 Host.exe) (fun s => (s.pc = Host.addrOf (k + 3673) ∧
      CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data) ∨ AtStop s) s :=
    fun s hs => .done _ (.inr hs)
  -- `cX`/`cX2` to the stop
  have rX : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX
      (PXC rt S σ0 T pool wp cell sc m0 msg) g st → Eventually (step1 Host.exe) (fun s =>
        (s.pc = Host.addrOf (k + 3673) ∧ CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data) ∨
          AtStop s) st := fun g st hA =>
    (cX_step hp h hS hA).bind fun s hs => hs.elim
      (fun ⟨_, hY⟩ => (cY_step hp h hS hY).mono fun _ => .inl) (stop s)
  have rX2 : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cX2
      (PX2 rt S σ0 T pool wp cell sc m0 msg) g st → Eventually (step1 Host.exe) (fun s =>
        (s.pc = Host.addrOf (k + 3673) ∧ CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data) ∨
          AtStop s) st := fun g st hA =>
    (cX2_step hp h hS hA).bind fun s hs => hs.elim
      (fun ⟨_, hY⟩ => (cY2_step hp h hS hY).mono fun _ => .inl) (stop s)
  -- `cP` to the stop, through `malloc`, the pins and the windows
  have rP : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cP
      (PP rt σ0 T pool wp cell sc lanes m0) g st → Eventually (step1 Host.exe) (fun s =>
        (s.pc = Host.addrOf (k + 3673) ∧ CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data) ∨
          AtStop s) st := fun g st hA => by
    refine (cP_step hp h hSa hmal hA).bind fun s hs => hs.elim (fun ⟨_, hM⟩ => ?_) (stop s)
    refine (cM_step hp h hS hJ hM).bind fun s hs => hs.elim (fun ⟨pin, hps, _, hL⟩ => ?_) (stop s)
    obtain ⟨j, Jb, H, hsink, hsteps, hJR, hJT, hJS⟩ := hsk pin hps
    refine (windows_run hp h hSr hSm htr htb hoff hmc hsink hsteps (hJF pin) hJR hJT hJS _ rfl hL).bind
      fun s hs => ?_
    rcases hs with ⟨_, hFr⟩ | ⟨_, hC⟩ | hs
    · refine (cFr_step hp h hSf hfree (hJF pin) (hJE pin) hFr).bind fun s ⟨_, hF⟩ => ?_
      refine (cF_step hp h hSm hmc (hJF pin) hF).bind fun s ⟨_, hC2⟩ => ?_
      exact (cC2_step hp h hSx hfn (hJF pin) (hJX pin) hC2).bind fun s hs =>
        hs.elim (fun ⟨_, hX⟩ => rX2 _ _ hX) (stop s)
    · exact (cC_step hp h hSx hfn (hJF pin) (hJX pin) hC).bind fun s hs =>
        hs.elim (fun ⟨_, hX⟩ => rX _ _ hX) (stop s)
    · exact stop s hs
  -- `cS` to `cP`: the shape and the plan
  have rS : ∀ g st, At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cS
      (PS rt σ0 T pool wp cell sc lanes m0) g st → Eventually (step1 Host.exe) (fun s =>
        (s.pc = Host.addrOf (k + 3673) ∧ CommitPost rt S σ0 T pool wp cell sc proveCommitLoc msg m0 s.data) ∨
          AtStop s) st := fun g st hA => by
    refine (cS_step hp h hS hA).bind fun s hs => hs.elim (fun ⟨_, hQ⟩ => ?_) (stop s)
    refine (cQ_step hp h hS hQ).bind fun s hs => ?_
    rcases hs with ⟨_, hR⟩ | ⟨_, hP⟩ | hs
    · refine (cR_step hp h hS hR).bind fun s hs => ?_
      rcases hs with ⟨_, hD⟩ | ⟨_, hP⟩ | hs
      · exact (cD_step hp h hS hD).bind fun s hs => hs.elim (fun ⟨_, hP⟩ => rP _ _ hP) (stop s)
      · exact rP _ _ hP
      · exact stop s hs
    · exact rP _ _ hP
    · exact stop s hs
  -- the start, `new` and `standard`
  have hA0 := start_at (k := k) h hS (Out := OutK S σ0 pool wp T sc m0) (H := fun _ _ => False) (P := P0 m0)
    (fun _ hp => hp.2) rfl
  refine c0_step hp hA0 (fun s hs => .inr hs) fun st1 hm hpc hret => ?_
  refine (new_call h hSn hnew hA0 hm hpc hret).bind fun s hs => hs.elim (fun hN => ?_) (stop s)
  refine cN_step hp hN fun st2 hm2 hpc2 hret2 => ?_
  exact (std_call h hSd hstd hN hm2 hpc2 hret2).bind fun s hs => hs.elim (rS _ _) (stop s)

#guard_axioms windows_run
#guard_axioms keep_run

end

/-! ## The contract -/

section
variable [Host]

/-- **The Merkle sink's job at the blocks `pin`**: the builder at `1344(%rsp)`, its nodes at `base` and counters at
`uptr`, the claims' effect with the model's flags at the window's buffer `pin.buf`, `Pre` `MerklePre`. -/
noncomputable abbrev keepJob (m0 : MachineData) (pin : JPins) (cx : Ctx) (base units : BitVec 64) (uptr : Nat → BitVec 64)
    (N cut wt : Nat) (lh : LeafHasher) (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop)
    (blk : Nat → List K) : SinkJob :=
  merkleJob (frameAt m0 1344) base units uptr N cut lh tabs Arena Free
    (merkleEff cx (frameAt m0 1344) base uptr N cut Arena pin.buf)
    (MerklePre cx (frameAt m0 1344) base uptr N cut Arena Free wt blk)

/-- **What `commit_keeping`'s proof leaves open** at a start `m0` (the runtime at `σ0`, `T` workers, the
scratches `sc`, the message `msg`), `lanes` the builder's batch width, `Sr`/`Ss` the stack of `transform` and of its
sink: for each pin, the Merkle sink's job (`keepJob`) with its job bytes `Jb` and heap `H`, the closure's calls cut
into its claims' steps (`ClosureMatchesSteps`); its layout, the thread-local memory `Free` among the scratch
cells, the flags' bytes at `pin.buf` in `Arena`, `Arena` of the memory the runtime could change at the start and
off the table's blocks, the builder's nodes and counters in its regions, `2^h` leaves, the bytes the invariant reads
off `F`, and `2^b` rows of `rowBytes` bytes a block (`merkleJob_spec`, `sinkFoot`); and the job's clauses at
`transform`'s calls (`SinkReady`) and step (`SinkStep`) of `JInst` with the model's part `keepModel`. -/
def KeepOpen (rt : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 : MachineData) : Prop :=
  ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
    ∃ (cx : Ctx) (base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut wt : Nat) (lh : LeafHasher)
      (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (blk : Nat → List K)
      (Jb : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)),
    Sink.ClosureMatchesSteps rt Ss (keepSink m0) (keepJob m0 pin cx base units uptr N cut wt lh tabs Arena Free blk)
      Jb H (MerkleInst.cstep cx (frameAt m0 1344) base uptr N cut Arena fun _ => pin.buf) MerkleInst.l0 cx.sh.b
      (fun _ _ => True) ∧
    MerkleInst.Layout (frameAt m0 1344) base uptr N cut Arena Free ∧
    (∀ q, Free q → ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) ∧
    NoWrap pin.buf cx.G0 ∧ (∀ i < cx.G0, Arena (pin.buf + BitVec.ofNat 64 i)) ∧
    (∀ q, Arena q → RtMem σ0 T sc.lines m0.dmem q ∧ ¬ InRegions (tableBlocks m0 pin.ev pin.tb) q) ∧
    (∀ i st done d fp, keepModel T lanes m0 msg pin i st fp done d →
      BuilderAt d (frameAt m0 1344) lanes st pin.np pin.up pin.ups fp → ∀ q, InBuilder base uptr N cut q →
        ∃ r ∈ (builderRegions (frameAt m0 1344) pin.np pin.up pin.ups fp st).tail, InRange r.1 r.2 q) ∧
    N = 2 ^ cx.sh.h ∧ (∀ q, MerkleInst.F (frameAt m0 1344) q → ¬ MerkleRead (frameAt m0 1344) units N tabs q) ∧
    (∀ f, 8 * (blk f).length = 2 ^ cx.sh.b * lh.rowBytes) ∧ 0 < lh.rowBytes ∧
    SinkReady rt Sr σ0 T pool wp cell sc m0 msg (keepJob m0 pin cx base units uptr N cut wt lh tabs Arena Free blk)
      Jb H (JInst σ0 T sc lanes m0 (keepModel T lanes m0 msg pin) pin) ∧
    SinkStep rt Sr σ0 T pool wp cell sc m0 msg (keepJob m0 pin cx base units uptr N cut wt lh tabs Arena Free blk) H
      (JInst σ0 T sc lanes m0 (keepModel T lanes m0 msg pin) pin)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`commit_keeping`'s contract** (`CommitSpec`) from 3267 to 3673 of `code` placed at `k`: under the callees'
contracts, each with `8` bytes of stack less than the fragment's `S`, the batch width `lanes` in `1..512`, and what
the proof leaves open at each start (`KeepOpen`). -/
theorem keep_spec (hp : Placed code k) {cell tb : BitVec 64} {off : Nat}
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpec rt Sx lanes)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpec rt Sr Ss cell tb off) (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (hopen : ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
      KeepOpen rt Sr Ss lanes σ0 T pool wp cell sc msg m0) :
    CommitSpec rt S cell tb off (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673)) proveCommitLoc := by
  intro σ0 T pool wp sc msg htb hoff m0 h
  have hS : 8 ≤ S := by omega
  refine keep_run hp h hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr htr htb hoff
    (J := fun pin => JInst σ0 T sc lanes m0 (keepModel T lanes m0 msg pin) pin)
    (jStart fun _ => keepModel_zero) (fun _ => jFrame keepModel_frame)
    (fun _ => jFree keepModel_frame fun _ ha =>
      prot_frame h hS (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) ha))
    (fun _ => jFinish (keepModel_finish h hl0 hl)) fun pin hps => ?_
  obtain ⟨cx, base, units, uptr, N, cut, wt, lh, tabs, Arena, Free, blk, Jb, H, hm, hL, hFree, hnw, hfa, hA, hIB,
    hN, hFR, hlen, hrb, hR, hJS⟩ := hopen σ0 T pool wp sc msg m0 h pin hps
  obtain ⟨hsink, hsteps⟩ := merkleJob_spec hm hL ⟨hnw, hfa⟩ hN hFR hlen hrb
  exact ⟨_, Jb, H, hsink, hsteps, hR, sinkFoot hL hFree hfa hA hIB, hJS⟩

#guard_axioms keep_spec

end

end

end ProverAsm.Commit.X64.Keep

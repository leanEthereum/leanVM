module

public import ProverAsm.Commit.X64.Keep.Post
public import ProverAsm.Commit.X64.Keep.MerkleModel
public import ProverAsm.Commit.X64.Keep.JMerkle
public import ProverAsm.Commit.X64.Keep.SinkMerkle
public import ProverAsm.Commit.X64.Keep.JReady

/-!
# `commit_keeping` from its start to its stop

`windows_run` is the loop over the windows: strong induction on the windows left (ghost 48), which `cL_step`
drops by one and `cT_step` keeps back at `cL`, until `cT` leaves for `cFr` (the plan keeps nothing) or `cC` (the
window copied). `keep_run` chains the cuts: `c0` (`start_at`) to `new`'s call (`c0_step`, `new_call`), `cN` to
`standard`'s (`cN_step`, `std_call`), `cS`, `cQ`, `cR`, `cD` to `cP`, `malloc` to `cM`, `cM` to `cL` with the
pins `J` is taken at, the windows, then `free` and `memcpy` (`cFr`, `cF`) or `cC`, `finish` (`cC`, `cC2`), the
root (`cX`, `cX2`) and the results (`cY`, `cY2`) to the stop 3673 with `CommitPost`.

`keep_spec` is `CommitSpec` with `J := fun pin => JInst … (keepModel cx … pin) pin` at the Merkle sink's context
`cx` (`jStart`, `jFrame`, `jFree`, `jFinish`; the model's part `keepModel_start`, `keepModel_frame`,
`keepX_finish`), under the callees' contracts, the batch width in `1..512`, and the hypotheses it leaves open at
each start (`KeepOpen`): for each pin a gap of unmapped bytes for the model's flags (`FlagsGap`), and the
closure's calls cut into the claims' steps of the Merkle sink's job with its flags at any such gap (`keepJob`, its
bytes `keepJ`), which gives its contract and `Steps` (`merkleJob_spec`), and the sink's code realizing those
steps on each window (`WinRealized`). The job composes (`merkle_composes`); its clauses at `transform`'s calls
are `sinkReady`'s, its footprint `sinkFoot`'s, its step `sinkStep`'s.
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
    (htr : TransformSpec rt Sr Ss cell tb0 off0) (hfit : TransformFits Sr Ss)
    (htb : sc.tbs 0 = tb0) (hoff : sc.off = off0)
    (hmc : MemcpySpec Sm)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (hsink : SinkSpec rt Ss (keepSink m0) j Jb H) (hsteps : j.Steps) (hJF : JFrame σ0 T sc m0 J)
    (hcomp : j.Composes Jb H) (hJR : SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H J)
    (hJT : SinkFoot σ0 T sc m0 msg j J) (hJS : SinkStep rt Sr σ0 T pool wp cell sc m0 msg j H J) (n : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 48).toNat = n →
      At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 J) g st →
      Eventually (step1 Host.exe) (fun s =>
        (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr rt σ0 T pool wp cell sc m0 J) g' s) ∨
        (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC
          (PC rt σ0 T pool wp cell sc m0 msg J) g' s) ∨ AtStop s) st := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g st hn hA
  refine (cL_step hp h hSr htr hfit htb hoff hsink hsteps hJF hcomp hJR hJT hJS hA).bind fun s hs => ?_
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
builder's state through the windows, at the pins `cM` fixes (`JStart`; `JFrame`, `JFree`, `JFinish` at pins with
an entry), with a sink job for each pin whose calls compose (`SinkJob.Composes`) and whose clauses `J` gives
(`SinkReady`, `SinkFoot`, `SinkStep`). -/
theorem keep_run (hp : Placed code k) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat} {tb0 : BitVec 64} {off0 : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpec rt Sx lanes)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpec rt Sr Ss cell tb0 off0) (hfit : TransformFits Sr Ss)
    (htb : sc.tbs 0 = tb0) (hoff : sc.off = off0)
    {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J)
    (hJF : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → JFrame σ0 T sc m0 (J pin))
    (hJE : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → JFree rt Sf σ0 T sc m0 (J pin))
    (hJX : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) →
      JFinish σ0 T sc lanes m0 msg (J pin))
    (hsk : ∀ pin, (∃ σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d) → ∃ j Jb H,
      SinkSpec rt Ss (keepSink m0) j Jb H ∧ j.Steps ∧ j.Composes Jb H ∧
      SinkReady rt Sr Ss σ0 T pool wp cell sc m0 msg j Jb H (J pin) ∧ SinkFoot σ0 T sc m0 msg j (J pin) ∧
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
    obtain ⟨j, Jb, H, hsink, hsteps, hcomp, hJR, hJT, hJS⟩ := hsk pin hps
    refine (windows_run hp h hSr hSm htr hfit htb hoff hmc hsink hsteps (hJF pin hps) hcomp hJR hJT hJS _ rfl hL).bind
      fun s hs => ?_
    rcases hs with ⟨_, hFr⟩ | ⟨_, hC⟩ | hs
    · refine (cFr_step hp h hSf hfree (hJF pin hps) (hJE pin hps) hFr).bind fun s ⟨_, hF⟩ => ?_
      refine (cF_step hp h hSm hmc (hJF pin hps) hF).bind fun s ⟨_, hC2⟩ => ?_
      exact (cC2_step hp h hSx hfn (hJF pin hps) (hJX pin hps) hC2).bind fun s hs =>
        hs.elim (fun ⟨_, hX⟩ => rX2 _ _ hX) (stop s)
    · exact (cC_step hp h hSx hfn (hJF pin hps) (hJX pin hps) hC).bind fun s hs =>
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

/-- The finished rows of the block from row `f` of `2^k` rows, `k` the block log (`blockRows` of `keepArgs`). -/
def keepBlk (T : Nat) (m0 : MachineData) (msg : List K) : Nat → List K :=
  blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) (keepLog T m0)
    (laneMsg msg (nLanesOf m0) (rwOf m0) (2 ^ (codeLogOf m0 - proveCommitLoc.rate m0)))

/-- **The Merkle sink's job at the blocks `pin`**: the builder at `1344(%rsp)`, its nodes at `pin.np` and
counters at `pin.ups`, its tables `keepTabs` (`absorb`'s and the sink's environment holding the builder's address),
the flags' bytes `keepArena`, the claims' effect with the model's flags at `a`, `Pre` `MerklePre` with the windows'
tasks and the blocks' finished rows. -/
noncomputable abbrev keepJob (cx : Ctx) (σ0 : RtState) (T : Nat) (sc : Scratches) (lanes : Nat) (m0 : MachineData)
    (msg : List K) (pin : JPins) (a : BitVec 64) : SinkJob :=
  merkleJob (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (builder0 lanes m0).leaves (keepTabs m0) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc)
    (merkleEff cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) a)
    (MerklePre cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepBlk T m0 msg))

/-- **The Merkle sink's job's bytes at the blocks `pin`** (`merkleJ`): the builder's own memory at `1344(%rsp)`,
its nodes at `pin.np`, its units' slices at `pin.up` and its counters at `pin.ups`, its tables `keepTabs`, and the
header words the claims write. -/
abbrev keepJ (m0 : MachineData) (lanes : Nat) (pin : JPins) : BitVec 64 → Prop :=
  merkleJ (frameAt m0 1344) pin.np pin.up (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
    (keepTabs m0)

/-- **What `commit_keeping`'s proof leaves open** at a start `m0` (the runtime at `σ0`, `T` workers, the
scratches `sc`, the message `msg`), `lanes` the builder's batch width, `Ss` the stack of `transform`'s sink: for
each pin's entry `d` and the Merkle sink's context `cx`,
- for each gap `a` of `G0` unmapped bytes in `d` for the model's flags (`FlagsGap`), the closure's calls cut into the claims' steps of its job with the flags at `a`
  (`keepJob`, its bytes `keepJ`, its heap `merkleHeap`; `ClosureMatchesSteps`), and on each window the sink's
  code realizing those steps (`WinRealized`, decision 10's obligation).

The obligations quantify over every gap `a` on purpose (B's ruling): the closure's steps are to be proved from
`FlagsGap`'s properties alone, uniformly in `a`. Some gap exists (decision 11): the hole is unmapped at the start
(`CommitPre`) and at each pin's entry (`PinStart`'s `HoleKept`), so `2^62` is one (`flagsGap_of_hole`). -/
def KeepOpen (rt : Runtime) (Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 : MachineData) : Prop :=
  ∀ pin σ d, PinStart rt σ0 T pool wp cell lanes sc m0 pin σ d → ∀ cx, KeepCtx cx T lanes m0 msg →
    ∀ a, FlagsGap cx.G0 d.dmem a →
      Sink.ClosureMatchesSteps rt Ss (keepSink m0) (keepJob cx σ0 T sc lanes m0 msg pin a) (keepJ m0 lanes pin)
        (merkleHeap (frameAt m0 1344))
        (MerkleInst.cstep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
          (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) fun _ => a) MerkleInst.l0 cx.sh.b
        (fun _ _ _ => True) ∧
      ∀ w, 0 < w → w ≤ 2 ^ pin.b → WinRealized rt Ss T sc m0 msg cx pin (keepJob cx σ0 T sc lanes m0 msg pin a)
        (keepJ m0 lanes pin) (merkleHeap (frameAt m0 1344)) (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
        (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin) a w

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`commit_keeping`'s contract** (`CommitSpec`) from 3267 to 3673 of `code` placed at `k`: under the callees'
contracts, each with `8` bytes of stack less than the fragment's `S`, the batch width `lanes` in `1..512`, and what
the proof leaves open at each start (`KeepOpen`). `J` is `JInst` with the model's part `keepModel` at the Merkle
sink's context (`exists_keepCtx`): at the pins' entry (`keepModel_start`), reading only the builder
(`keepModel_frame`), giving `finish`'s tree after the windows (`keepX_finish`); the sink's contract and `Steps`
(`merkleJob_spec`), its calls composing (`merkle_composes`), its clauses with the window's buffer off the flags'
bytes (`sinkReady`, `window_not_keepArena`), footprint (`sinkFoot`) and step (`sinkStep`, `keepX_step`). -/
theorem keep_spec (hp : Placed code k) {cell tb : BitVec 64} {off : Nat}
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpec rt Sx lanes)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpec rt Sr Ss cell tb off) (hfit : TransformFits Sr Ss)
    (hl0 : 0 < lanes) (hl : lanes ≤ 512)
    (hopen : ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
      KeepOpen rt Ss lanes σ0 T pool wp cell sc msg m0) :
    CommitSpec rt S cell tb off (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673)) proveCommitLoc := by
  intro σ0 T pool wp sc msg htb hoff m0 h
  have hS : 8 ≤ S := by omega
  obtain ⟨cx, hcx⟩ := exists_keepCtx h hl0 hl
  refine keep_run hp h hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr htr hfit htb hoff
    (J := fun pin => JInst σ0 T sc lanes m0 (keepModel cx σ0 T sc lanes m0 msg pin) pin)
    (jStart fun _ _ _ hps => keepModel_start h hS hcx hps) (fun _ ⟨_, _, hps⟩ => jFrame (keepModel_frame hps))
    (fun _ ⟨_, _, hps⟩ => jFree (keepModel_frame hps) fun _ ha =>
      prot_frame h hS (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) ha))
    (fun _ ⟨_, _, hps⟩ => jFinish fun b st _ done _ hb hw hM =>
      keepX_finish h hl0 hl (b_of_pin h hps).2 (keepLog_cut h) b st done hb hw hM.2)
    fun pin ⟨σ, d, hps⟩ => ?_
  -- The flags' gap at `2^62`: the hole unmapped at the start (`CommitPre`), left alone to the pin's entry.
  have hg : FlagsGap cx.G0 d.dmem (BitVec.ofNat 64 (2 ^ 62)) :=
    flagsGap_of_hole ((commit_holeUnmapped h).of_kept hps.2.2.2.2.2.2.2.2.2.2.1) (MerkleInst.G0_le cx)
  obtain ⟨hm, hSR⟩ := hopen σ0 T pool wp sc msg m0 h pin σ d hps cx hcx _ hg
  have hL := layout_of_pin h hS hps
  have hI := inv_of_pin h hS hps
  have hfa := flags_of_pin hps hg
  have hN : 2 ^ codeLogOf m0 = 2 ^ cx.sh.h := by rw [hcx.hh]
  have hrw := (log_rw_pos h).2
  obtain ⟨hsink, hsteps⟩ := merkleJob_spec hm hL hfa hN (read_off_F hI)
    (fun f => by
      rw [hcx.hb]
      show 8 * ((List.range (2 ^ keepLog T m0 * rwOf m0)).map _).length = 2 ^ keepLog T m0 * (8 * rwOf m0)
      rw [List.length_map, List.length_range, Nat.mul_left_comm])
    (by show 0 < 8 * rwOf m0; omega)
  have hbb := (b_of_pin h hps).2
  have hF : ∀ q, InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut q →
      ¬ keepFree T sc q := fun q hq => (hI.1 q (.inr (.inr (.inr (.inl hq))))).2.1
  refine ⟨_, _, merkleHeap (frameAt m0 1344), hsink, hsteps, merkle_composes hL hF hfa _ _,
    sinkReady h hSr hL hfa (fun _ hq => hq.1) (fun _ hq => hq) (fun _ ha hq => window_not_keepArena hq ha)
      ⟨rfl, rfl⟩ rfl hcx.hh.symm hN (hcx.hh ▸ (log_rw_pos h).1)
      hrw (fun _ _ _ => hcx.hb.symm) (by rw [hcx.hb, hcx.hh]; exact hbb) (b_of_pin h hps).1 (ups_of_pin hps).1
      (ups_of_pin hps).2 (fun f => by rw [hcx.hb]; rfl) hSR,
    sinkFoot hL (fun _ hq => hq) hfa.2 keepArena_rt (keepModel_regions hps),
    sinkStep h hSr hL hF hfa keepArena_rt
      (read_off_F (MerkleInv.of_sublist (List.nil_sublist _) hI)) (fun _ ho => mem_merkleHeap ho) hcx.hl hcx.hlh hcx.hh.symm hN
      (hcx.hh ▸ (log_rw_pos h).1) hrw (fun _ _ _ => hcx.hb.symm) (by rw [hcx.hb, hcx.hh]; exact hbb)
      (b_of_pin h hps).1 (ups_of_pin hps).1 (ups_of_pin hps).2 (keepX_step hcx hbb)⟩

#guard_axioms keep_spec

end

end

end ProverAsm.Commit.X64.Keep

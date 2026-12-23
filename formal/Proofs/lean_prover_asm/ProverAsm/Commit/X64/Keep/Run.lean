module

public import ProverAsm.Commit.X64.Keep.Post
public import ProverAsm.Commit.X64.Keep.JInst

/-!
# `commit_keeping` from its start to its stop

`windows_run` is the loop over the windows: strong induction on the windows left (ghost 48), which `cL_step`
drops by one and `cT_step` keeps back at `cL`, until `cT` leaves for `cFr` (the plan keeps nothing) or `cC` (the
window copied). `keep_run` chains the cuts: `c0` (`start_at`) to `new`'s call (`c0_step`, `new_call`), `cN` to
`standard`'s (`cN_step`, `std_call`), `cS`, `cQ`, `cR`, `cD` to `cP`, `malloc` to `cM`, `cM` to `cL` with the
pins `J` is taken at, the windows, then `free` and `memcpy` (`cFr`, `cF`) or `cC`, `finish` (`cC`, `cC2`), the
root (`cX`, `cX2`) and the results (`cY`, `cY2`) to the stop 3673 with `CommitPost`.

`keep_spec` is `CommitSpec` with `J := fun _ => JInst … Model` (`jStart`, `jFrame`, `jFree`, `jFinish`), under
the callees' contracts and the hypotheses it leaves open at each start (`KeepOpen`): `LivePos`, the model's part
of `J` (`ModelFrame`, at `new`'s builder, giving `finish`'s tree after the windows), and for each pin a sink job
with `SinkReady`, `SinkFoot` and `SinkStep`.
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
    (hmc : MemcpySpec Sm) (hpos : LivePos σ0)
    {j : SinkJob} {Jb : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {J : JRel}
    (hsink : SinkSpec rt Ss (keepSink m0) j Jb H) (hsteps : j.Steps) (hJF : JFrame σ0 T sc m0 J)
    (hJR : SinkReady rt Sr σ0 T pool wp cell sc m0 msg j Jb H J) (hJT : SinkFoot σ0 T sc m0 msg j J)
    (hJS : SinkStep rt Sr T pool wp cell sc m0 msg j J) (n : Nat) :
    ∀ {g : Nat → BitVec 64} {st : MachineState}, (g 48).toNat = n →
      At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cL (PL rt σ0 T pool wp cell sc m0 J) g st →
      Eventually (step1 Host.exe) (fun s =>
        (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cFr (PFr rt σ0 T pool wp cell sc m0 J) g' s) ∨
        (∃ g', At2 k m0 8 (OutK S σ0 pool wp T sc m0) (fun _ _ => False) cC
          (PC rt σ0 T pool wp cell sc m0 msg J) g' s) ∨ AtStop s) st := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g st hn hA
  refine (cL_step hp h hSr htr htb hoff hpos hsink hsteps hJF hJR hJT hJS hA).bind fun s hs => ?_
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
    (hpos : LivePos σ0) {J : JPins → JRel} (hJ : JStart rt σ0 T pool wp cell lanes sc m0 J)
    (hJF : ∀ pin, JFrame σ0 T sc m0 (J pin)) (hJE : ∀ pin, JFree rt Sf σ0 T sc m0 (J pin))
    (hJX : ∀ pin, JFinish σ0 T sc lanes m0 msg (J pin))
    (hsk : ∀ pin, ∃ j Jb H, SinkSpec rt Ss (keepSink m0) j Jb H ∧ j.Steps ∧
      SinkReady rt Sr σ0 T pool wp cell sc m0 msg j Jb H (J pin) ∧ SinkFoot σ0 T sc m0 msg j (J pin) ∧
      SinkStep rt Sr T pool wp cell sc m0 msg j (J pin)) :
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
    refine (cM_step hp h hS hJ hM).bind fun s hs => hs.elim (fun ⟨pin, _, hL⟩ => ?_) (stop s)
    obtain ⟨j, Jb, H, hsink, hsteps, hJR, hJT, hJS⟩ := hsk pin
    refine (windows_run hp h hSr hSm htr htb hoff hmc hpos hsink hsteps (hJF pin) hJR hJT hJS _ rfl hL).bind
      fun s hs => ?_
    rcases hs with ⟨_, hFr⟩ | ⟨_, hC⟩ | hs
    · refine (cFr_step hp h hSf hfree (hJF pin) (hJE pin) hFr).bind fun s ⟨_, hF⟩ => ?_
      refine (cF_step hp h hSm hmc (hJF pin) hF).bind fun s ⟨_, hC2⟩ => ?_
      exact (cC2_step hp h hSx hfn hpos (hJF pin) (hJX pin) hC2).bind fun s hs =>
        hs.elim (fun ⟨_, hX⟩ => rX2 _ _ hX) (stop s)
    · exact (cC_step hp h hSx hfn hpos (hJF pin) (hJX pin) hC).bind fun s hs =>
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

/-- **What `commit_keeping`'s proof leaves open** at a start `m0` (the runtime at `σ0`, `T` workers, the
scratches `sc`, the message `msg`), `lanes` the builder's batch width, `Sr`/`Ss` the stack of `transform` and of its
sink: the start's live blocks each of a byte or more (`LivePos`); a model's part of `J` that reads only the
builder (`ModelFrame`), holds of `new`'s builder before the windows and, after all `2^b` windows, gives the tree
`finish` returns with the committed word's nodes; for each pin, a sink job whose contract holds (`SinkSpec`,
`Steps`), and whose clauses at `transform`'s calls (`SinkReady`), footprint (`SinkFoot`) and step (`SinkStep`)
hold of `JInst`. -/
def KeepOpen (rt : Runtime) (Sr Ss lanes : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (msg : List K) (m0 : MachineData) : Prop :=
  LivePos σ0 ∧ ∃ Model : Nat → Builder → (Nat → Bool) → DataMem → Prop, ModelFrame Model ∧
    (∀ d, Model 0 (builder0 lanes m0) (fun _ => false) d) ∧
    (∀ b st done d, b ≤ 1 → Model (2 ^ b) st done d → ∃ t, st.finish = some t ∧
      t.numLeaves = 2 ^ codeLogOf m0 ∧ t.cut = cutOf (codeLogOf m0) ∧
      ∀ j i, t.cut ≤ j → j ≤ codeLogOf m0 → i < 2 ^ (codeLogOf m0 - j) →
        t.node j i = treeNode (codeLogOf m0)
          (committedWord (proveCommitLoc.logN m0) (proveCommitLoc.rate m0) msg) j i) ∧
    ∀ _ : JPins, ∃ j Jb H, SinkSpec rt Ss (keepSink m0) j Jb H ∧ j.Steps ∧
      SinkReady rt Sr σ0 T pool wp cell sc m0 msg j Jb H (JInst σ0 T sc lanes m0 Model) ∧
      SinkFoot σ0 T sc m0 msg j (JInst σ0 T sc lanes m0 Model) ∧
      SinkStep rt Sr T pool wp cell sc m0 msg j (JInst σ0 T sc lanes m0 Model)

end

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat}

/-- **`commit_keeping`'s contract** (`CommitSpec`) from 3267 to 3673 of `code` placed at `k`: under the callees'
contracts, each with `8` bytes of stack less than the fragment's `S`, and what the proof leaves open at each start
(`KeepOpen`). -/
theorem keep_spec (hp : Placed code k) {cell tb : BitVec 64} {off : Nat}
    {lanes Sn Sd Sa Sf Sm Sx Sr Ss : Nat}
    (hSn : Sn + 8 ≤ S) (hnew : NewSpec rt Sn lanes) (hSd : Sd + 8 ≤ S) (hstd : StandardSpec rt Sd)
    (hSa : Sa + 8 ≤ S) (hmal : MallocSpec rt Sa) (hSf : Sf + 8 ≤ S) (hfree : FreeSpec rt Sf)
    (hSm : Sm + 8 ≤ S) (hmc : MemcpySpec Sm) (hSx : Sx + 8 ≤ S) (hfn : FinishSpec rt Sx lanes)
    (hSr : Sr + 8 ≤ S) (htr : TransformSpec rt Sr Ss cell tb off)
    (hopen : ∀ σ0 T pool wp sc msg m0, CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0 →
      KeepOpen rt Sr Ss lanes σ0 T pool wp cell sc msg m0) :
    CommitSpec rt S cell tb off (Host.addrOf (k + 3267)) (Host.addrOf (k + 3673)) proveCommitLoc := by
  intro σ0 T pool wp sc msg htb hoff m0 h
  obtain ⟨hpos, Model, hMF, hM0, hMX, hsk⟩ := hopen σ0 T pool wp sc msg m0 h
  have hS : 8 ≤ S := by omega
  exact keep_run hp h hSn hnew hSd hstd hSa hmal hSf hfree hSm hmc hSx hfn hSr htr htb hoff hpos
    (J := fun _ => JInst σ0 T sc lanes m0 Model) (jStart hM0) (fun _ => jFrame hMF)
    (fun _ => jFree hMF fun _ ha => prot_frame h hS (h.2.2.1.inFrag_slot (show 1344 + 328 ≤ 2888 by decide) ha))
    (fun _ => jFinish hMX) hsk

#guard_axioms keep_spec

end

end

end ProverAsm.Commit.X64.Keep

module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverX64V3Clmul.Runtime.StepsKit.Layout

/-!
# The `CodeSteps` of a trampoline that calls the sink once a block

A trampoline (a closure that `drain` runs on each claim, as `hand_over`'s and the deep pass's) runs a
claim's blocks `c.start, …, c.stop - 1` in turn. For each block its own code runs up to the sink's call,
then the call runs; after the last call its own code runs to the claim's return. The sink's code realizes
its claims' steps call by call (`SinkCodeSteps`). This module builds the pool's `CodeSteps` for the
trampoline from it (`TrampSteps.codeSteps`, `TrampSteps.stepsRealized`).

The claim's segments (`segsFrom`, `Layout`): for each block, a segment of the trampoline's own code with no
model step, then the call's segments; at the end the own code to the return, with no model step. Run one
after the other, they are the claim's steps (`SinkCodeSteps.split`, `flat`). A boundary is a point `Pt`:
the start of block `i`'s own code (`own i`; `own c.stop` is the start of the code after the last call),
boundary `b` of block `i`'s call (`call i b`, `b` below the call's segment count), or the claim's return
(`ret`). `posOf` gives its index; distinct valid points have distinct indices (`posOf_inj`).

The trampoline's own code is given by its boundaries `Mid`, its access sets, its private bytes `Priv`,
the context `Call` it keeps across a call (the call's entry and runtime state) and the facts `Kf` about
memory it needs at the call's return (its frame). The representation is the sink's, with an envelope `E`
on memory: the facts `CodeSteps.final` needs (the runtime's state from `drain`'s entry, the bytes off the
job's), which no sink-level field gives.

`TrampSteps` collects the hypotheses. Two of them are proof-side hypotheses that the present text of
`SinkCodeSteps` does not give, pending a decision (`drafts/sinkcodesteps-segrt.diff`):
- `carry`: each sink segment keeps `E` and the trampoline's `Kf`, and changes no private byte of a
  concurrent claim (the sink's `seg`, strengthened);
- `stableCall`: a call's boundary and `Kf` survive another claim's step under `CodeSteps.stable`'s
  premises. `SinkCodeSteps.stable` gives the boundary only with `RtFresh` and the heap's growth off the
  call's stack and rows, which `CodeSteps.stable`'s premises do not give.
Their owner is the sink's provider (AbsorbSegs for the Merkle sink).

The call's access sets are the sink's at the call's entry, which `Call` must fix (`callSets`): sets that
read the call's runtime state (as `absorbWr`'s `σ0.own`, before decision 21's narrowing) do not meet it.
-/

namespace ProverX64V3Clmul.Runtime.StepsKit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## Monotonicity of the confined steps -/

section
variable {Rd Wr Rd' Wr' : BitVec 64 → Prop}

theorem allIn_mono (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q) {post : MachineState → Prop}
    {e : Effects} (h : AllIn Rd Wr post e) : AllIn Rd' Wr' post e := by
  induction e with
  | done a => exact h
  | @undefined _ _ cont ih => exact fun v ↦ ih v (h v)
  | require_read_access sp cont ih => exact ⟨fun a h1 h2 ↦ hRd a (h.1 a h1 h2), ih () h.2⟩
  | require_write_access sp cont ih => exact ⟨fun a h1 h2 ↦ hWr a (h.1 a h1 h2), ih () h.2⟩
  | require_exec_access p cont ih => exact ih () h
  | _ => exact h.elim

theorem all_mono {p q : MachineState → Prop} (h : ∀ s, p s → q s) {e : Effects} : e.All p → e.All q := by
  induction e with
  | done a => exact h a
  | undefined _ ih => exact fun hp v ↦ ih v (hp v)
  | require_read_access _ _ ih => exact ih ()
  | require_write_access _ _ ih => exact ih ()
  | require_exec_access _ _ ih => exact ih ()
  | _ => exact id

variable [Kraken.Labels]

/-- A step of `SegStepIn` within `Rd` and `Wr` is one within any larger sets. -/
theorem segStepIn_mono {rt : Runtime} (hRd : ∀ q, Rd q → Rd' q) (hWr : ∀ q, Wr q → Wr' q)
    {exe : Executable} {st : MachineState} {post : MachineState → Prop}
    (h : SegStepIn exe rt Rd Wr st post) : SegStepIn exe rt Rd' Wr' st post := by
  rcases h with (h | ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ | ⟨S, h1, h2, h3, h4, h5, h6, h7⟩ |
    ⟨S, σ, h1, h2, h3, h4, h5, h6⟩) | ⟨S, σ, f, Rc, Wc, Q, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (.inl (allIn_mono hRd hWr h))
  · exact .inl (.inr (.inl ⟨S, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq), h7⟩))
  · exact .inl (.inr (.inr (.inl ⟨S, h1, h2, h3, h4, fun q hq ↦ hRd q (h5 q hq), fun q hq ↦ hWr q (h6 q hq),
      h7⟩)))
  · exact .inl (.inr (.inr (.inr ⟨S, σ, h1, h2, h3, h4, fun q hq ↦ ⟨hRd q (h5 q hq).1, hWr q (h5 q hq).2⟩,
      h6⟩)))
  · exact .inr ⟨S, σ, f, Rc, Wc, Q, h1, h2, fun q hq ↦ hRd q (h3 q hq), fun q hq ↦ hWr q (h4 q hq), h5, h6⟩

end

/-- Another claim's step keeps the claim's own local state. -/
theorem otherStep_loc {Loc : Type} {T n : Nat} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    {c : Claim} {s s' : DataMem × (Claim → Loc)} (h : OtherStep T n steps c s s') : s'.2 c = s.2 c := by
  rcases h with rfl | ⟨c', -, hcc, f, -, rfl⟩
  · rfl
  · have hne : c ≠ c' := fun e ↦ hcc.1 (by rw [e])
    simp [liftStep, hne]

/-! ## The sink's realization and the trampoline's own code -/

/-- **The sink's realization of its claims' steps** (`SinkStepsRealized`'s witnesses). -/
structure SinkW (Loc : Type) where
  bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)
  Rep : DataMem → DataMem × (Claim → Loc) → Prop
  Bl : Claim → Nat → Loc → Prop
  Rd : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))
  At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop

/-- **The trampoline's own code**, for a claim `c` entered from `m0`:
- `E`: the envelope on memory, kept by every segment (the runtime from `drain`'s entry, the bytes off the
  job's);
- `Mid c m0 i`: the start of block `i`'s own code (`i = c.stop`: the code after the last call);
- `Call c m0 i σ m1`: what the trampoline keeps across block `i`'s call, entered at `m1` with the runtime at
  `σ`; `Kf c m0 i m1 M`: what it needs of the memory `M` during the call (its frame);
- `Rd`, `Wr`: the own code's access sets from block `i`'s start;
- `Priv`: the claim's private bytes. -/
structure Own (Loc : Type) where
  E : DataMem → Prop
  Mid : Claim → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop
  Call : Claim → MachineData → Nat → RtState → MachineData → Prop
  Kf : Claim → MachineData → Nat → MachineData → DataMem → Prop
  Rd : Claim → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Wr : Claim → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Priv : Claim → MachineData → BitVec 64 → Prop

/-- A boundary of a claim: the start of block `i`'s own code, boundary `b` of block `i`'s call, or the
return. -/
inductive Pt where
  | own (i : Nat)
  | call (i b : Nat)
  | ret

section
variable {Loc : Type} (w : SinkW Loc) (o : Own Loc)

/-- The claim's segments (`segsFrom`). -/
def tsegs (c : Claim) : List (List (DataMem × Loc → DataMem × Loc)) :=
  segsFrom (w.segs c) c.start (c.stop - c.start)

/-- A point's index among the claim's boundaries. -/
def posOf (c : Claim) : Pt → Nat
  | .own i => pos (w.segs c) c.start i
  | .call i b => pos (w.segs c) c.start i + 1 + b
  | .ret => pos (w.segs c) c.start c.stop + 1

/-- The points of a claim. -/
def Valid (c : Claim) : Pt → Prop
  | .own i => c.start ≤ i ∧ i ≤ c.stop
  | .call i b => c.start ≤ i ∧ i < c.stop ∧ b < (w.segs c i).length
  | .ret => c.start ≤ c.stop

/-- The representation: the sink's, and the envelope. -/
def Rep (M : DataMem) (s : DataMem × (Claim → Loc)) : Prop := w.Rep M s ∧ o.E M

/-- The claim returned to `m0`'s return address, the representation holding. -/
def Ret (m0 : MachineData) (st : MachineState) (s : DataMem × (Claim → Loc)) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧ st.data.df = false ∧
    Rep w o st.data.dmem s

/-- The machine at a point. -/
def AtP (c : Claim) (m0 : MachineData) : Pt → MachineState → DataMem × (Claim → Loc) → Prop
  | .own i, st, s => o.Mid c m0 i st s ∧ w.Bl c i (s.2 c) ∧ Rep w o st.data.dmem s
  | .call i b, st, s => ∃ σ m1, o.Call c m0 i σ m1 ∧ w.At c i σ m1 b st s ∧ o.Kf c m0 i m1 st.data.dmem ∧
      o.E st.data.dmem
  | .ret, st, s => Ret w o m0 st s

/-- The bytes the claim may read at a point. -/
def RdP (c : Claim) (m0 : MachineData) : Pt → DataMem × (Claim → Loc) → BitVec 64 → Prop
  | .own i, s, q => o.Rd c m0 i s q
  | .call i b, s, q => ∃ σ m1, o.Call c m0 i σ m1 ∧ w.Rd c i σ m1 b s q
  | .ret, _, _ => False

/-- The bytes the claim may write at a point. -/
def WrP (c : Claim) (m0 : MachineData) : Pt → DataMem × (Claim → Loc) → BitVec 64 → Prop
  | .own i, s, q => o.Wr c m0 i s q
  | .call i b, s, q => ∃ σ m1, o.Call c m0 i σ m1 ∧ w.Wr c i σ m1 b s q
  | .ret, _, _ => False

/-- `CodeSteps.At`: the machine at the point of index `p`. -/
def At (c : Claim) (m0 : MachineData) (p : Nat) (st : MachineState) (s : DataMem × (Claim → Loc)) : Prop :=
  ∃ pt, Valid w c pt ∧ posOf w c pt = p ∧ AtP w o c m0 pt st s

/-- `CodeSteps.Rd`. -/
def Rd (c : Claim) (m0 : MachineData) (p : Nat) (s : DataMem × (Claim → Loc)) (q : BitVec 64) : Prop :=
  ∃ pt, Valid w c pt ∧ posOf w c pt = p ∧ RdP w o c m0 pt s q

/-- `CodeSteps.Wr`. -/
def Wr (c : Claim) (m0 : MachineData) (p : Nat) (s : DataMem × (Claim → Loc)) (q : BitVec 64) : Prop :=
  ∃ pt, Valid w c pt ∧ posOf w c pt = p ∧ WrP w o c m0 pt s q

/-- No private byte of a claim concurrent with `c` (from `m0`), its stack apart, changed from `st` to `st'`. -/
def Others (S : Nat) (c : Claim) (m0 : MachineData) (st st' : MachineState) : Prop :=
  ∀ c' m0', Concurrent c c' → StacksApart S m0 m0' → ∀ q, o.Priv c' m0' q →
    st'.data.dmem.get? q = st.data.dmem.get? q

theorem length_tsegs (c : Claim) (h : c.start ≤ c.stop) :
    (tsegs w c).length = pos (w.segs c) c.start c.stop + 1 := by
  rw [tsegs, length_segsFrom, Nat.add_sub_cancel' h]

/-- The call's boundaries lie before the next block's start. -/
theorem pos_call_lt {c : Claim} {i b : Nat} (h : c.start ≤ i) (hb : b < (w.segs c i).length) :
    pos (w.segs c) c.start i + 1 + b < pos (w.segs c) c.start (i + 1) := by
  rw [pos_succ _ h]
  omega

theorem pos_le {c : Claim} {i i' : Nat} (h : c.start ≤ i) (h' : i ≤ i') :
    pos (w.segs c) c.start i ≤ pos (w.segs c) c.start i' := by
  have := pos_mono (w.segs c) h (i' - i)
  rw [Nat.add_sub_cancel' h'] at this
  omega

theorem pos_lt {c : Claim} {i i' : Nat} (h : c.start ≤ i) (h' : i < i') :
    pos (w.segs c) c.start i < pos (w.segs c) c.start i' := by
  have := pos_mono (w.segs c) h (i' - i)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt h')] at this
  omega

/-- **Distinct points have distinct indices.** -/
theorem posOf_inj {c : Claim} : ∀ {p p' : Pt}, Valid w c p → Valid w c p' → posOf w c p = posOf w c p' → p = p'
  | .own i, .own i', ⟨h1, _⟩, ⟨h1', _⟩, he => by
    simp only [posOf] at he
    rcases Nat.lt_trichotomy i i' with hl | rfl | hl
    · exact absurd he (Nat.ne_of_lt (pos_lt w h1 hl))
    · rfl
    · exact absurd he.symm (Nat.ne_of_lt (pos_lt w h1' hl))
  | .own i, .call i' b', ⟨h1, _⟩, ⟨h1', _, hb'⟩, he => by
    simp only [posOf] at he
    rcases Nat.lt_or_ge i' i with hl | hl
    · have := pos_call_lt w h1' hb'
      have := pos_le w (c := c) (i := i' + 1) (by omega) hl
      omega
    · have := pos_le w h1 hl
      omega
  | .own i, .ret, ⟨h1, h2⟩, _, he => by
    simp only [posOf] at he
    have := pos_le w h1 h2
    omega
  | .call i b, .own i', ⟨h1, _, hb⟩, ⟨h1', _⟩, he => by
    simp only [posOf] at he
    rcases Nat.lt_or_ge i i' with hl | hl
    · have := pos_call_lt w h1 hb
      have := pos_le w (c := c) (i := i + 1) (by omega) hl
      omega
    · have := pos_le w h1' hl
      omega
  | .call i b, .call i' b', ⟨h1, _, hb⟩, ⟨h1', _, hb'⟩, he => by
    simp only [posOf] at he
    rcases Nat.lt_trichotomy i i' with hl | rfl | hl
    · have := pos_call_lt w h1 hb
      have := pos_le w (c := c) (i := i + 1) (by omega) hl
      omega
    · rw [Nat.add_left_cancel he]
    · have := pos_call_lt w h1' hb'
      have := pos_le w (c := c) (i := i' + 1) (by omega) hl
      omega
  | .call i b, .ret, ⟨h1, h2, hb⟩, _, he => by
    simp only [posOf] at he
    have := pos_call_lt w h1 hb
    have := pos_le w (c := c) (i := i + 1) (by omega) h2
    omega
  | .ret, .own i', _, ⟨h1', h2'⟩, he => by
    simp only [posOf] at he
    have := pos_le w h1' h2'
    omega
  | .ret, .call i' b', _, ⟨h1', h2', hb'⟩, he => by
    simp only [posOf] at he
    have := pos_call_lt w h1' hb'
    have := pos_le w (c := c) (i := i' + 1) (by omega) h2'
    omega
  | .ret, .ret, _, _, _ => rfl

end

/-! ## The hypotheses -/

section
variable [Host]

/-- **A trampoline that calls the sink once a block realizes its claims' steps**: the hypotheses from
which `codeSteps` builds `CodeSteps` for the job `job` (with `S` bytes of stack for the claims, the
sink's `Ss` for its calls) in the dispatch entered from `m`, the sink's code realizing its claims'
steps (`sink`, with the witnesses `w`) and the trampoline's own code `o`:

- `init`, `final`, `poolE`, `poolJ`, `privPool`: the representation (the sink's and `E`) at `drain`'s
  entry, `CodeSteps.final` from it, `E` kept by the pool's own writes, which are off the job's bytes and
  the claims' private bytes;
- `start`: a claim entered as the pool enters it is at the start of its first block's own code;
- `own`: from the start of block `i`'s own code, the trampoline's code within its sets reaches a stop
  entry, or, changing no private byte of a concurrent claim, keeping mapped memory mapped and the job's
  bytes, with `E`: the sink's entry for block `i` (`i < c.stop`) as `SinkCodeSteps.start` takes it, with
  `Call` and `Kf`; or the claim's return (`i = c.stop`);
- `carry` (PENDING, see the module doc): a sink segment from a boundary of the call keeps `Kf`, `E` and
  the concurrent claims' private bytes;
- `ret`: at the call's return (its last boundary) with `Kf` and `E`, the trampoline is at the start of the
  next block's own code;
- `stableOwn`, `stableCall` (the second PENDING): the boundaries survive another claim's step or the
  pool's write (`CodeSteps.stable`'s premises);
- `callSets`: the call's access sets are fixed by `Call`;
- `exclOwn`, `keepOwn`, `atomicOwn`, `accPool`: `CodeSteps`' access facts at the own code's points (and,
  for `exclOwn`, every pair but two calls on a byte of the sink's job, which `SinkCodeSteps.excl` gives). -/
structure TrampSteps (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Same : DataMem → DataMem → Prop) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData)
    (Ss : Nat) (sink : Sink) (j : SinkJob) (Js : BitVec 64 → Prop) (first k : Nat) (blk : Nat → List K)
    (Pre : DataMem → Prop) (w : SinkW Loc) (o : Own Loc) : Prop where
  sk : SinkCodeSteps Host.exe rt Ss sink j Js H T job.tasks first k blk L O steps w.bsteps l0 Pre Same w.Rep
    w.Bl w.Rd w.Wr w.segs w.At
  init : Pre m.dmem ∧ o.E m.dmem
  final : ∀ M s, w.Rep M s → o.E M → ∃ d σ' lines', Same d s.1 ∧
    SameOutside d M (fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    RtStep rt T tbs off σ lines σ' lines' m { m with dmem := M } ∧ JobHeap σ' T tbs off lines' H M
  poolE : ∀ M M', o.E M → Kept M M' →
    SameOutside M M' (fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q) → o.E M'
  poolJ : ∀ M q, JobByte Js H M q →
    ¬ (scratch m (S + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q)
  privPool : ∀ c m0 q, o.Priv c m0 q → ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q
  start : ∀ c m0 s, ClaimOf T job.tasks c → ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m0 →
    (∀ q, scratchRet m0 S q → OffRt σ T tbs off lines q) →
    (∀ b ∈ H m0.dmem, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m0 S q) →
    Rep w o m0.dmem s → s.2 c = l0 c → Inv s.1 → Ready c s.1 → o.Mid c m0 c.start ⟨m0, job.entry⟩ s
  own : ∀ c m0 i st s, c.start ≤ i → i ≤ c.stop → o.Mid c m0 i st s →
    w.Bl c i (s.2 c) → Rep w o st.data.dmem s →
    Eventually (SegStepIn Host.exe rt (o.Rd c m0 i s) (o.Wr c m0 i s))
      (fun st₁ ↦ AtStop st₁ ∨ (Others o S c m0 st st₁ ∧ Kept st.data.dmem st₁.data.dmem ∧
        (∀ q, JobByte Js H st.data.dmem q → st₁.data.dmem.get? q = st.data.dmem.get? q) ∧
        o.E st₁.data.dmem ∧
        ((i < c.stop ∧ ClaimOf T job.tasks c ∧ st₁.pc = sink.entry ∧ ∃ σc, o.Call c m0 i σc st₁.data ∧
            o.Kf c m0 i st₁.data st₁.data.dmem ∧
            SinkCallAt rt Ss sink Js H σc (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) st₁.data ∧
            RtFresh j σc st₁.data.dmem ∧ j.Inv s.1 ∧ j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1 ∧
            ¬ j.Done s.1 (first + i * 2 ^ k) ∧
            j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1) ∨
          (i = c.stop ∧ st₁.pc = retOf m0 ∧ rspOf st₁.data = rspOf m0 + 8#64 ∧ Saved m0 st₁.data ∧
            st₁.data.df = false)))) st
  carry : ∀ c m0 i σc m1 b st s, c.start ≤ i → i < c.stop →
    b < (w.segs c i).length → o.Call c m0 i σc m1 → w.At c i σc m1 b st s → o.Kf c m0 i m1 st.data.dmem →
    o.E st.data.dmem →
    let s' := runSteps (((w.segs c i).getD b []).map (liftStep c)) s
    let Q := fun st₂ : MachineState ↦ w.At c i σc m1 (b + 1) st₂ s' ∧ o.Kf c m0 i m1 st₂.data.dmem ∧
      o.E st₂.data.dmem ∧ Others o S c m0 st st₂
    Eventually (SegStepIn Host.exe rt (w.Rd c i σc m1 b s) (w.Wr c i σc m1 b s))
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < (w.segs c i).length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧ step1 Host.exe st₁ Q) ∨
        Q st₁) st
  ret : ∀ c m0 i σc m1 st s, c.start ≤ i → i < c.stop → o.Call c m0 i σc m1 →
    w.At c i σc m1 (w.segs c i).length st s → o.Kf c m0 i m1 st.data.dmem → o.E st.data.dmem →
    o.Mid c m0 (i + 1) st s
  stableOwn : ∀ c m0 i st s s' M', c.start ≤ i → i ≤ c.stop → o.Mid c m0 i st s → w.Bl c i (s.2 c) →
    Rep w o st.data.dmem s → OtherStep T job.tasks steps c s s' → Rep w o M' s' →
    Kept st.data.dmem M' → (∀ q, o.Priv c m0 q → M'.get? q = st.data.dmem.get? q) →
    (∀ σ, RtAt rt σ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ.live) →
      ∃ σ', RtAt rt σ' M' ∧ (∀ b ∈ H M', b ∈ σ'.live) ∧
        ∀ q, σ'.own q → σ.own q ∨ ¬ (o.Priv c m0 q ∨ J q ∨ ∃ b ∈ H st.data.dmem, InRange b.1 b.2 q)) →
    o.Mid c m0 i ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  stableCall : ∀ c m0 i σc m1 b st s s' M', c.start ≤ i → i < c.stop → b < (w.segs c i).length →
    o.Call c m0 i σc m1 → w.At c i σc m1 b st s → o.Kf c m0 i m1 st.data.dmem → o.E st.data.dmem →
    OtherStep T job.tasks steps c s s' → Rep w o M' s' →
    Kept st.data.dmem M' → (∀ q, o.Priv c m0 q → M'.get? q = st.data.dmem.get? q) →
    (∀ σ, RtAt rt σ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ.live) →
      ∃ σ', RtAt rt σ' M' ∧ (∀ b ∈ H M', b ∈ σ'.live) ∧
        ∀ q, σ'.own q → σ.own q ∨ ¬ (o.Priv c m0 q ∨ J q ∨ ∃ b ∈ H st.data.dmem, InRange b.1 b.2 q)) →
    o.Kf c m0 i m1 M' ∧ w.At c i σc m1 b ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  callSets : ∀ c m0 i σ₁ m1 σ₂ m2, o.Call c m0 i σ₁ m1 → o.Call c m0 i σ₂ m2 → ∀ b s q,
    (w.Rd c i σ₁ m1 b s q → w.Rd c i σ₂ m2 b s q) ∧ (w.Wr c i σ₁ m1 b s q → w.Wr c i σ₂ m2 b s q)
  exclOwn : ∀ c c' m0 m0' p p' st st' s q, Concurrent c c' → StacksApart S m0 m0' →
    Valid w c p → Valid w c' p' → AtP w o c m0 p st s → AtP w o c' m0' p' st' s → WrP w o c m0 p s q →
    ¬ RtMem σ T lines m.dmem q → ¬ Free q → ¬ InWords O q →
    ¬ ((∃ i b, p = .call i b) ∧ (∃ i b, p' = .call i b) ∧ JobByte Js H s.1 q) →
    ¬ RdP w o c' m0' p' s q ∧ ¬ WrP w o c' m0' p' s q
  keepOwn : ∀ c m0 i st s s' q, c.start ≤ i → i ≤ c.stop → o.Mid c m0 i st s →
    OtherStep T job.tasks steps c s s' →
    (o.Rd c m0 i s q → o.Rd c m0 i s' q) ∧ (o.Wr c m0 i s q → o.Wr c m0 i s' q)
  atomicOwn : ∀ c m0 i st s q, c.start ≤ i → i ≤ c.stop → o.Mid c m0 i st s → o.Rd c m0 i s q ∨ o.Wr c m0 i s q →
    ¬ InWords (L st.data.dmem) q
  accPool : ∀ c m0 p s q, Valid w c p → RdP w o c m0 p s q ∨ WrP w o c m0 p s q →
    ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q

end


/-! ## The kit -/

theorem eventually_mono_trans {P P' : MachineState → (MachineState → Prop) → Prop}
    (hP : ∀ st post, P st post → P' st post) {Q : MachineState → Prop} {st : MachineState}
    (h : Eventually P Q st) : Eventually P' Q st := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hm _ ih => exact .step s mid (hP _ _ hm) ih

section
variable {Loc : Type} {w : SinkW Loc} {o : Own Loc}

theorem rdP_of_rd {c : Claim} {m0 : MachineData} {pt : Pt} {s : DataMem × (Claim → Loc)} {q : BitVec 64}
    (hv : Valid w c pt) (h : Rd w o c m0 (posOf w c pt) s q) : RdP w o c m0 pt s q := by
  obtain ⟨pt', hv', hp, hr⟩ := h
  rwa [posOf_inj w hv' hv hp] at hr

theorem wrP_of_wr {c : Claim} {m0 : MachineData} {pt : Pt} {s : DataMem × (Claim → Loc)} {q : BitVec 64}
    (hv : Valid w c pt) (h : Wr w o c m0 (posOf w c pt) s q) : WrP w o c m0 pt s q := by
  obtain ⟨pt', hv', hp, hr⟩ := h
  rwa [posOf_inj w hv' hv hp] at hr

theorem valid_ret {c : Claim} : ∀ {pt : Pt}, Valid w c pt → Valid w c .ret
  | .own _, ⟨h1, h2⟩ => Nat.le_trans h1 h2
  | .call _ _, ⟨h1, h2, _⟩ => by simp only [Valid]; omega
  | .ret, h => h

end

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}
  {Same : DataMem → DataMem → Prop} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
  {Ready : Claim → DataMem → Prop} {Free : BitVec 64 → Prop} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData}
  {Ss : Nat} {sink : Sink} {j : SinkJob} {Js : BitVec 64 → Prop} {first k : Nat} {blk : Nat → List K}
  {Pre : DataMem → Prop} {w : SinkW Loc} {o : Own Loc}

/-- The boundary at the start of block `i + 1`'s own code from the return of block `i`'s call. -/
theorem TrampSteps.at_next (h : TrampSteps rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m
      Ss sink j Js first k blk Pre w o)
    {c : Claim} {m0 : MachineData} {i : Nat} {σc : RtState} {m1 : MachineData} {st : MachineState}
    {s : DataMem × (Claim → Loc)} (hi : c.start ≤ i) (hi' : i < c.stop) (hcall : o.Call c m0 i σc m1)
    (hat : w.At c i σc m1 (w.segs c i).length st s) (hkf : o.Kf c m0 i m1 st.data.dmem)
    (he : o.E st.data.dmem) :
    At w o c m0 (pos (w.segs c) c.start i + 1 + (w.segs c i).length) st s :=
  ⟨.own (i + 1), ⟨by omega, hi'⟩, by simp only [posOf]; exact pos_succ _ hi,
    h.ret c m0 i σc m1 st s hi hi' hcall hat hkf he, (h.sk.done c i σc m1 st s hat).2.2.2.2.1,
    h.sk.rep c i σc m1 _ st s hat, he⟩

/-- **The kit**: the trampoline's `CodeSteps`, from the sink's (`TrampSteps`). -/
theorem TrampSteps.codeSteps (h : TrampSteps rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m
      Ss sink j Js first k blk Pre w o) :
    CodeSteps rt S T tbs off job cell L steps l0 Same Inv J Ready Free σ lines H m O (Rep w o) o.Priv
      (Rd w o) (Wr w o) (tsegs w) (At w o) where
  init := ⟨h.sk.init _ h.init.1, h.init.2⟩
  final := fun M s hr ↦ h.final M s hr.1 hr.2
  pool := ⟨fun M M' s hr hk hso ↦ ⟨h.sk.reads M M' s hr.1 hk fun q hq ↦ hso q (h.poolJ M q hq),
    h.poolE M M' hr.2 hk hso⟩, h.privPool⟩
  flat := fun c ↦ by
    rw [tsegs, flatten_segsFrom, h.sk.split c,
      show (fun i ↦ (w.segs c i).flatten) = w.bsteps c from funext fun i ↦ h.sk.flat c i]
  start := fun c m0 s hc hcp hoff hheap hr hl hinv hrdy ↦
    ⟨.own c.start, ⟨Nat.le_refl _, Nat.le_of_lt hc.1⟩, pos_self _ _,
      h.start c m0 s hc hcp hoff hheap hr hl hinv hrdy, by rw [hl]; exact h.sk.bl0 c, hr⟩
  rep := fun c m0 p st s ⟨pt, _, _, ha⟩ ↦ by
    cases pt with
    | own i => exact ha.2.2
    | call i b =>
      obtain ⟨σc, m1, -, hat, -, he⟩ := ha
      exact ⟨h.sk.rep c i σc m1 b st s hat, he⟩
    | ret => exact ha.2.2.2.2
  seg := fun c m0 p st s hp ⟨pt, hv, hpos, ha⟩ ↦ by
    subst hpos
    cases pt with
    | own i =>
      obtain ⟨hmid, hbl, hrep⟩ := ha
      have hg : (tsegs w c).getD (posOf w c (.own i)) [] = [] := getD_pos _ hv.1 (by have := hv.1; have := hv.2; omega)
      dsimp only
      rw [hg]
      simp only [List.map_nil, runSteps]
      refine eventually_weaken _ _ _ _ ?_ (eventually_mono_trans (fun st post ↦
        segStepIn_mono (Rd' := Rd w o c m0 (posOf w c (.own i)) s) (Wr' := Wr w o c m0 (posOf w c (.own i)) s)
          (fun q hq ↦ ⟨.own i, hv, rfl, hq⟩) (fun q hq ↦ ⟨.own i, hv, rfl, hq⟩))
        (h.own c m0 i st s hv.1 hv.2 hmid hbl hrep))
      rintro st₁ (hstop | ⟨hoth, hk, hj, he, hend⟩)
      · exact .inl hstop
      refine .inr (.inr ⟨?_, hoth⟩)
      have hR : Rep w o st₁.data.dmem s := ⟨h.sk.reads _ _ s hrep.1 hk hj, he⟩
      rcases hend with ⟨hi, hc, hpc, σc, hcall, hkf, hsc, hfr, hinv, hpre, hnd, hfits⟩ |
        ⟨rfl, hpc, hrsp, hsv, hdf⟩
      · obtain ⟨d, pc⟩ := st₁
        simp only at hpc
        subst hpc
        have hat := h.sk.start c i σc d s hc hv.1 hi hsc hfr hR.1 hbl hinv hpre hnd hfits
        rcases Nat.eq_zero_or_pos (w.segs c i).length with hz | hz
        · have := h.at_next hv.1 hi hcall (hz ▸ hat) hkf he
          rwa [hz] at this
        · exact ⟨.call i 0, ⟨hv.1, hi, hz⟩, rfl, σc, d, hcall, hat, hkf, he⟩
      · exact ⟨.ret, hv.1, rfl, hpc, hrsp, hsv, hdf, hR⟩
    | call i b =>
      obtain ⟨σc, m1, hcall, hat, hkf, he⟩ := ha
      have hg : (tsegs w c).getD (posOf w c (.call i b)) [] = (w.segs c i).getD b [] :=
        getD_call _ hv.1 (by have := hv.1; have := hv.2.1; omega) hv.2.2
      dsimp only
      rw [hg]
      refine eventually_weaken _ _ _ _ ?_ (eventually_mono_trans (fun st post ↦
        segStepIn_mono (Rd' := Rd w o c m0 (posOf w c (.call i b)) s)
          (Wr' := Wr w o c m0 (posOf w c (.call i b)) s)
          (fun q hq ↦ ⟨.call i b, hv, rfl, σc, m1, hcall, hq⟩) (fun q hq ↦ ⟨.call i b, hv, rfl, σc, m1, hcall, hq⟩))
        (h.carry c m0 i σc m1 b st s hv.1 hv.2.1 hv.2.2 hcall hat hkf he))
      have hlt := pos_call_lt w hv.1 hv.2.2
      have hle := pos_le w (c := c) (i := i + 1) (by have := hv.1; omega) hv.2.1
      have hlen := length_tsegs w c (by have := hv.2.1; have := hv.1; omega)
      have hQ : ∀ st₂, (w.At c i σc m1 (b + 1) st₂ (runSteps (((w.segs c i).getD b []).map (liftStep c)) s) ∧
          o.Kf c m0 i m1 st₂.data.dmem ∧ o.E st₂.data.dmem ∧ Others o S c m0 st st₂) →
          At w o c m0 (posOf w c (.call i b) + 1) st₂ (runSteps (((w.segs c i).getD b []).map (liftStep c)) s) ∧
            Others o S c m0 st st₂ := by
        rintro st₂ ⟨hat', hkf', he', hoth⟩
        refine ⟨?_, hoth⟩
        rcases Nat.lt_or_ge (b + 1) (w.segs c i).length with hb | hb
        · exact ⟨.call i (b + 1), ⟨hv.1, hv.2.1, hb⟩, by simp only [posOf]; omega, σc, m1, hcall, hat', hkf', he'⟩
        · have hb' : b + 1 = (w.segs c i).length := by have := hv.2.2; omega
          have := h.at_next hv.1 hv.2.1 hcall (hb' ▸ hat') hkf' he'
          simp only [posOf]
          rwa [← hb', ← Nat.add_assoc] at this
      rintro st₁ (hstop | ⟨hb, hatom, hst⟩ | hq)
      · exact .inl hstop
      · refine .inr (.inl ⟨?_, hatom, all_mono hQ hst⟩)
        have := pos_call_lt w hv.1 hb
        simp only [posOf]
        omega
      · exact .inr (.inr (hQ st₁ hq))
    | ret =>
      exfalso
      rw [length_tsegs w c hv] at hp
      simp only [posOf] at hp
      omega
  excl := fun c c' m0 m0' p p' st st' s q hcc hsa ⟨pt, hv, hp, ha⟩ ⟨pt', hv', hp', ha'⟩ hw hrt hfr hO ↦ by
    subst hp hp'
    have hw := wrP_of_wr hv hw
    by_cases hj : (∃ i b, pt = .call i b) ∧ (∃ i b, pt' = .call i b) ∧ JobByte Js H s.1 q
    · obtain ⟨⟨i, b, rfl⟩, ⟨i', b', rfl⟩, hjb⟩ := hj
      obtain ⟨σc, m1, hcall, hat, -⟩ := ha
      obtain ⟨σc', m1', hcall', hat', -⟩ := ha'
      obtain ⟨σ2, m2, hc2, hw2⟩ := hw
      have hn := h.sk.excl c c' i i' σc σc' m1 m1' b b' st st' s q hcc hat hat'
        ((h.callSets c m0 i σ2 m2 σc m1 hc2 hcall b s q).2 hw2) hjb hO
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · obtain ⟨σ3, m3, hc3, hr3⟩ := rdP_of_rd hv' hr
        exact hn.1 ((h.callSets c' m0' i' σ3 m3 σc' m1' hc3 hcall' b' s q).1 hr3)
      · obtain ⟨σ3, m3, hc3, hr3⟩ := wrP_of_wr hv' hr
        exact hn.2 ((h.callSets c' m0' i' σ3 m3 σc' m1' hc3 hcall' b' s q).2 hr3)
    · have hn := h.exclOwn c c' m0 m0' pt pt' st st' s q hcc hsa hv hv' ha ha' hw hrt hfr hO hj
      exact ⟨fun hr ↦ hn.1 (rdP_of_rd hv' hr), fun hr ↦ hn.2 (wrP_of_wr hv' hr)⟩
  keep := fun c m0 p st s s' q ⟨pt, hv, hp, ha⟩ ho ↦ by
    subst hp
    cases pt with
    | own i =>
      have hk := h.keepOwn c m0 i st s s' q hv.1 hv.2 ha.1 ho
      exact ⟨fun hr ↦ ⟨.own i, hv, rfl, hk.1 (rdP_of_rd hv hr)⟩,
        fun hr ↦ ⟨.own i, hv, rfl, hk.2 (wrP_of_wr hv hr)⟩⟩
    | call i b =>
      obtain ⟨σc, m1, hcall, hat, -⟩ := ha
      have hk := h.sk.keep c i σc m1 b st s s' q hat ho
      refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
      · obtain ⟨σ2, m2, hc2, hr2⟩ := rdP_of_rd hv hr
        exact ⟨.call i b, hv, rfl, σc, m1, hcall, hk.1 ((h.callSets c m0 i σ2 m2 σc m1 hc2 hcall b s q).1 hr2)⟩
      · obtain ⟨σ2, m2, hc2, hr2⟩ := wrP_of_wr hv hr
        exact ⟨.call i b, hv, rfl, σc, m1, hcall, hk.2 ((h.callSets c m0 i σ2 m2 σc m1 hc2 hcall b s q).2 hr2)⟩
    | ret => exact ⟨fun hr ↦ (rdP_of_rd hv hr).elim, fun hr ↦ (wrP_of_wr hv hr).elim⟩
  atomicOnly := fun c m0 p st s q ⟨pt, hv, hp, ha⟩ hq ↦ by
    subst hp
    cases pt with
    | own i => exact h.atomicOwn c m0 i st s q hv.1 hv.2 ha.1 (Or.imp (rdP_of_rd hv) (wrP_of_wr hv) hq)
    | call i b =>
      obtain ⟨σc, m1, hcall, hat, -⟩ := ha
      refine h.sk.atomicOnly c i σc m1 b st s q hat ?_
      rcases hq with hr | hr
      · obtain ⟨σ2, m2, hc2, hr2⟩ := rdP_of_rd hv hr
        exact .inl ((h.callSets c m0 i σ2 m2 σc m1 hc2 hcall b s q).1 hr2)
      · obtain ⟨σ2, m2, hc2, hr2⟩ := wrP_of_wr hv hr
        exact .inr ((h.callSets c m0 i σ2 m2 σc m1 hc2 hcall b s q).2 hr2)
    | ret => exact hq.elim (fun hr ↦ (rdP_of_rd hv hr).elim) (fun hr ↦ (wrP_of_wr hv hr).elim)
  accPool := fun c m0 p s q hq ↦ by
    rcases hq with ⟨pt, hv, -, hr⟩ | ⟨pt, hv, -, hr⟩
    · exact h.accPool c m0 pt s q hv (.inl hr)
    · exact h.accPool c m0 pt s q hv (.inr hr)
  stable := fun c m0 p st s s' M' ⟨pt, hv, hp, ha⟩ ho hR hk hpv hrt ↦ by
    subst hp
    cases pt with
    | own i =>
      obtain ⟨hmid, hbl, hrep⟩ := ha
      exact ⟨.own i, hv, rfl, h.stableOwn c m0 i st s s' M' hv.1 hv.2 hmid hbl hrep ho hR hk hpv hrt,
        by rw [otherStep_loc ho]; exact hbl, hR⟩
    | call i b =>
      obtain ⟨σc, m1, hcall, hat, hkf, he⟩ := ha
      obtain ⟨hkf', hat'⟩ := h.stableCall c m0 i σc m1 b st s s' M' hv.1 hv.2.1 hv.2.2 hcall hat hkf he ho
        hR hk hpv hrt
      exact ⟨.call i b, hv, rfl, σc, m1, hcall, hat', hkf', hR.2⟩
    | ret =>
      obtain ⟨hpc, hrsp, hsv, hdf, -⟩ := ha
      exact ⟨.ret, hv, rfl, hpc, hrsp, ⟨hsv.1, fun q hq ↦ hk q (hsv.2 q hq)⟩, hdf, hR⟩
  done := fun c m0 st s ⟨pt, hv, hp, ha⟩ ↦ by
    have hvr := valid_ret hv
    rw [length_tsegs w c hvr] at hp
    obtain rfl := posOf_inj w hv hvr hp
    exact ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1⟩

/-- **The kit, as the pool's premise**: `StepsRealized` from `TrampSteps`. -/
theorem TrampSteps.stepsRealized (h : TrampSteps rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ
      lines H m Ss sink j Js first k blk Pre w o) :
    StepsRealized rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m :=
  ⟨_, _, _, _, _, _, h.codeSteps⟩

end

end

end ProverX64V3Clmul.Runtime.StepsKit

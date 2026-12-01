module

public import X86.Cfg.TsoBuf
public import X86.Cfg.ConcFrame

/-!
# The ownership discipline, the disciplined SC machine, and the reduction from x86-TSO

Cohen and Schirmer ("From Total Store Order to Sequential Consistency: A Practical Reduction Theorem", ITP 2010)
prove that a program whose every sequentially consistent execution follows an ownership discipline has, on x86-TSO,
only the behaviours of its SC executions. This module states the discipline as part of an SC machine (`dstep`): a
step that breaks it is a fault, so a proof by `DEventually` is a proof about disciplined SC executions only, and
cannot rely on an atomicity the hardware lacks (a plain read-modify-write of a byte another thread writes, a vector
access to such a byte). `TsoReduction` states the transfer to `TsoState`'s machine.

**Ghost ownership** (`Ghost`): every byte is owned by one thread, `shared` (racing, written by locked instructions
and by plain `mov` stores), `ro` (read by anyone, written by no one) or `free` (no thread's: libc's, or unmapped).
`dirty i`: thread `i` made a plain store to a shared byte and has not since run a locked instruction or an external
function (whose buffer drain makes that store visible).

**The discipline of a step of thread `i`** (`dexec`, `dext`): Kraken's step runs on the thread's view, memory
restricted to `accOf` (a byte outside it is a fault, as Kraken faults on bytes that are not data memory):
* its own bytes and `ro` bytes, always;
* `shared` bytes, for a locked instruction, and for a general-purpose (not vector) unlocked instruction of a thread
  that is not dirty (racing plain loads; Cohen and Schirmer's rule that no volatile read follows a volatile write
  before a fence);
* the shared bytes a plain `mov` store names as its destination (a volatile write).
An unlocked instruction writes only its own bytes, or a shared word by a `mov` whose entry is atomic (one aligned
store of at most 8 bytes); a locked instruction writes its own and shared bytes. Ownership moves only at locked
instructions and external functions, between the thread, `shared` and `ro` (`Movable`; `ownFrame` adds the bytes a
call maps or unmaps, and a new thread's bytes). An external call may change only the caller's bytes and bytes that
were not data memory: the check is on the call's actual outcome and the actual ownership (a frame rule, not a
quantification over views).

**The coupling** (`Coupled`, Cohen and Schirmer's simulation): a TSO state and an SC state agree but for each
thread's buffer. Entries on the thread's own bytes are already in SC memory (no other thread can tell). A thread whose
buffer holds a store to a shared byte lags in SC: it is still before that store, and a local run (`LocalRun`) from
its SC state yields that store and the entries after it and ends at its TSO state.
-/

namespace X86.Conc

open Std

@[expose] public section

/-- Who may access a byte. -/
inductive Owner where
  | thread (i : Nat)
  | shared
  | ro
  | free
  deriving DecidableEq

/-- Ghost state: each byte's owner, and which threads have a plain store to a shared byte not yet drained. -/
structure Ghost where
  own : BitVec 64 → Owner
  dirty : Nat → Bool

/-- `m` restricted to `A`. -/
noncomputable def restrictTo (m : DataMem) (A : BitVec 64 → Prop) : DataMem :=
  m.filter fun p _ ↦ @decide (A p) (Classical.propDecidable _)

theorem getElem?_restrictTo_of {m : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : A p) :
    (restrictTo m A)[p]? = m[p]? := by
  unfold restrictTo
  rw [ExtHashMap.getElem?_filter']
  cases m[p]? <;> simp [h]

theorem getElem?_restrictTo_of_not {m : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : ¬ A p) :
    (restrictTo m A)[p]? = none := by
  unfold restrictTo
  rw [ExtHashMap.getElem?_filter']
  cases m[p]? <;> simp [h]

/-- The memory after a step on the view `A` reached `d'`: `d'` on `A`, `m` elsewhere. -/
noncomputable def liftView (m : DataMem) (A : BitVec 64 → Prop) (d' : DataMem) : DataMem :=
  restrictTo m (fun p ↦ ¬ A p) ∪ d'

variable [Host]

/-- The instruction at `pc` is a vector instruction. -/
def avxAt (pc : Int64) : Bool := match instrAt pc with
  | some (.avx .., _) => true
  | _ => false

/-- The instruction at `pc` is a plain `mov` to memory. -/
def movStoreAt (pc : Int64) : Bool := match instrAt pc with
  | some (.regular _ _ (.mov (.mem _) _), _) => true
  | _ => false

/-- The bytes thread `t`'s instruction names as stored to (`instrStores`). -/
def storesAt (t : Thread) (p : BitVec 64) : Prop := match instrAt t.pc with
  | some (i, n) => ∃ r ∈ instrStores i t.cpu.regs t.cpu.df ⟨t.pc, t.pc + Int64.ofNat n⟩, InRange r.1 r.2 p
  | none => False

/-- **Thread `i`'s view for its next step**, `t` its state. -/
def accOf (g : Ghost) (i : Nat) (t : Thread) (p : BitVec 64) : Prop :=
  g.own p = .thread i ∨ g.own p = .ro ∨
    (g.own p = .shared ∧ (lockedAt t.pc = true ∨ (avxAt t.pc = false ∧ g.dirty i = false) ∨
      (movStoreAt t.pc = true ∧ storesAt t p)))

/-- An entry stores only to thread `i`'s bytes. -/
def OwnedEntry (g : Ghost) (i : Nat) (e : Entry) : Prop := ∀ p, p ∈ e.bytes → g.own p = .thread i

/-- **An unlocked step's writes are allowed**: its entry stores to the thread's bytes, or it is an atomic `mov` store
whose bytes are the thread's or shared. -/
def UnlockedOk (g : Ghost) (i : Nat) (t : Thread) (e : Entry) : Prop :=
  OwnedEntry g i e ∨
    (movStoreAt t.pc = true ∧ e.atomic ∧ ∀ p, p ∈ e.bytes → g.own p = .thread i ∨ g.own p = .shared)

/-- The owners thread `i` may move a byte between at a locked instruction or an external call: itself, `shared`,
`ro`. A release (own to `shared` or `ro`) happens with the thread's buffer drained; an acquire (`shared` or `ro` to
own) is sound because every SC schedule is checked: a pending store of another thread to the byte would, replayed in
SC, breach the discipline. -/
def Movable (i : Nat) (o : Owner) : Prop := o = .thread i ∨ o = .shared ∨ o = .ro

/-- Ownership after a locked instruction of thread `i`: only bytes movable by the thread change owner, among the
movable owners; the thread is no longer dirty. -/
def LockedGhost (g g' : Ghost) (i : Nat) : Prop :=
  (∀ p, g'.own p ≠ g.own p → Movable i (g.own p) ∧ Movable i (g'.own p)) ∧
  g'.dirty i = false ∧ ∀ j, j ≠ i → g'.dirty j = g.dirty j

/-- Ownership after an external call of thread `i` from `σ`: as at a locked instruction, and bytes that were not data
memory may become the thread's, the thread's or movable bytes `free`, and either kind a thread's that did not exist
(`pthread_create` gives the new thread its stack and TLS). -/
def ownFrame (σ : CState) (g g' : Ghost) (i : Nat) : Prop :=
  (∀ p, g'.own p ≠ g.own p → (Movable i (g.own p) ∨ (g.own p = .free ∧ σ.mem[p]? = none)) ∧
    (Movable i (g'.own p) ∨ g'.own p = .free ∨ ∃ k, g'.own p = .thread k ∧ σ.threads k = none)) ∧
  g'.dirty i = false ∧ ∀ j, j ≠ i → g'.dirty j = g.dirty j

/-- **A disciplined step of thread `i`**, every outcome in `P` with a ghost update the proof picks: at an external
function's entry, the oracle's outcomes; else Kraken's step on the thread's view `accOf`, its writes allowed. -/
noncomputable def dexec (O : Oracle) (σ : CState) (g : Ghost) (i : Nat) (P : CState × Ghost → Prop) : Prop :=
  ∀ t, σ.threads i = some t → t.status = .run →
    (O.isExt t.pc → (∃ σ', O.call t.pc i σ σ') ∧ ∀ σ', O.call t.pc i σ σ' →
      (∀ p, σ'.mem[p]? ≠ σ.mem[p]? → g.own p = .thread i ∨ σ.mem[p]? = none) ∧
      ∃ g', ownFrame σ g g' i ∧ P (σ', g')) ∧
    (¬ O.isExt t.pc → lockedAt t.pc = true →
      step1 Host.exe (t.view (restrictTo σ.mem (accOf g i t))) fun s' ↦
        (∀ p, s'.data.dmem[p]? ≠ (restrictTo σ.mem (accOf g i t))[p]? →
          g.own p = .thread i ∨ g.own p = .shared) ∧
        ∃ g', LockedGhost g g' i ∧
          P (σ.after i t ⟨{ s'.data with dmem := liftView σ.mem (accOf g i t) s'.data.dmem }, s'.pc⟩, g')) ∧
    (¬ O.isExt t.pc → lockedAt t.pc = false →
      step1 Host.exe (t.view (restrictTo σ.mem (accOf g i t))) fun s' ↦
        UnlockedOk g i t (entryOf t (restrictTo σ.mem (accOf g i t)) s'.data.dmem) ∧
        P (σ.after i t ⟨{ s'.data with dmem := liftView σ.mem (accOf g i t) s'.data.dmem }, s'.pc⟩,
          { g with dirty := setDirty g i t (entryOf t (restrictTo σ.mem (accOf g i t)) s'.data.dmem) }))
where
  /-- An unlocked step dirties the thread when it stores to a shared byte. -/
  setDirty (g : Ghost) (i : Nat) (_t : Thread) (e : Entry) : Nat → Bool := fun j ↦
    if j = i then g.dirty i || @decide (∃ p, p ∈ e.bytes ∧ g.own p = .shared) (Classical.propDecidable _)
    else g.dirty j

/-- **One step of the disciplined SC machine**: as `cstep`, every thread's step disciplined. -/
noncomputable def dstep (O : Oracle) (x : CState × Ghost) (P : CState × Ghost → Prop) : Prop :=
  (∃ i, Enabled x.1 i) ∧ ∀ i, Enabled x.1 i → dexec O x.1 x.2 i P

/-- Under every schedule the disciplined SC machine inevitably reaches `Q`, with no fault and no breach of the
discipline. -/
abbrev DEventually (O : Oracle) (Q : CState × Ghost → Prop) (x : CState × Ghost) : Prop := Eventually (dstep O) Q x

/-! ## The coupling and the reduction -/

/-- `s'` is a possible outcome of Kraken's step from `s`, which does not fault. -/
def Outcome (s s' : MachineState) : Prop := step1 Host.exe s (fun _ ↦ True) ∧ ∀ P, step1 Host.exe s P → P s'

/-- **A local run of thread `i`** from `t` over view `d`: unlocked instructions that read only the thread's own and
`ro` bytes, appending the entries `es`, ending at `t1`. -/
inductive LocalRun (O : Oracle) (g : Ghost) (i : Nat) : Thread → DataMem → List Entry → Thread → Prop
  | nil (t : Thread) (d : DataMem) : LocalRun O g i t d [] t
  | cons (t : Thread) (d : DataMem) (s' : MachineState) (es : List Entry) (t1 : Thread) :
      ¬ O.isExt t.pc → lockedAt t.pc = false →
      Outcome (t.view (restrictTo d fun p ↦ g.own p = .thread i ∨ g.own p = .ro ∨ storesAt t p)) s' →
      Kept d (liftView d (fun p ↦ g.own p = .thread i ∨ g.own p = .ro ∨ storesAt t p) s'.data.dmem) →
      LocalRun O g i { t with cpu := s'.data, pc := s'.pc } (d ∪ (entryOf t d s'.data.dmem).bytes) es t1 →
      LocalRun O g i t d (pushEntry [] (entryOf t d s'.data.dmem) ++ es) t1

/-- The part of a buffer before its first entry that stores outside the thread's bytes. -/
noncomputable def ownedPrefix (g : Ghost) (i : Nat) (b : List Entry) : List Entry :=
  b.takeWhile fun e ↦ @decide (OwnedEntry g i e) (Classical.propDecidable _)

/-- **Cohen and Schirmer's coupling** of a TSO state `τ` with a disciplined SC state `(σ, g)`. -/
structure Coupled (O : Oracle) (τ : TState) (σ : CState) (g : Ghost) : Prop where
  live : σ.live = τ.c.live
  /-- Each buffer's owned prefix is in SC memory; buffers store only to their thread's bytes and shared bytes. -/
  mem : ∀ p, σ.mem[p]? = (match g.own p with
    | .thread j => bufGet (ownedPrefix g j (τ.buf j)) p
    | _ => none).or τ.c.mem[p]?
  /-- A thread with only owned entries is in step; one with a shared store lags by a local run. -/
  thread : ∀ i, (ownedPrefix g i (τ.buf i) = τ.buf i ∧ σ.threads i = τ.c.threads i) ∨
    ∃ t0 t1 rest, σ.threads i = some t0 ∧ τ.c.threads i = some t1 ∧
      τ.buf i = ownedPrefix g i (τ.buf i) ++ rest ∧ rest ≠ [] ∧ LocalRun O g i t0 σ.mem rest t1
  /-- A dirty thread is one whose buffer holds a shared store. -/
  dirty : ∀ i, g.dirty i = false → ownedPrefix g i (τ.buf i) = τ.buf i

/-- SUPERSEDED: this statement is false (flushes may be delayed forever, the dirty flag cannot be set when a lag
starts, a goal reading the ghost, a non-local oracle); `TsoReduction2` in `X86/Cfg/TsoRed2.lean` replaces it.

**The reduction theorem** (stated): for a disciplined program, every x86-TSO execution is coupled to a
disciplined SC one; so what the SC machine inevitably reaches, the TSO machine inevitably reaches up to the coupling.
Its hypotheses: Kraken's frame property and Kraken never unmapping a byte (`KrakenKeeps`), both theorems about
Kraken's definitions to prove. -/
def TsoReduction (O : Oracle) : Prop :=
  KrakenFrame → KrakenKeeps →
    ∀ (Q : CState × Ghost → Prop) (σ : CState) (g : Ghost), (∀ i, g.dirty i = false) →
      DEventually O Q (σ, g) →
      TEventually O (fun τ ↦ ∃ σ' g', Coupled O τ σ' g' ∧ Q (σ', g')) σ.toT
where
  /-- Kraken's step keeps every byte of data memory. -/
  KrakenKeeps : Prop :=
    ∀ s P, step1 Host.exe s P → step1 Host.exe s fun s' ↦ Kept s.data.dmem s'.data.dmem ∧ P s'

/-! ## What is proved -/

/-- **At the start the machines are coupled**: no buffer, no lag. -/
theorem coupled_toT (O : Oracle) (σ : CState) (g : Ghost) :
    Coupled O σ.toT σ g where
  live := rfl
  mem p := by cases g.own p <;> simp [CState.toT, ownedPrefix, bufGet]
  thread i := .inl ⟨by simp [CState.toT, ownedPrefix], rfl⟩
  dirty i _ := by simp [CState.toT, ownedPrefix]

/-- **With every buffer drained the coupling is equality**: at such a state the TSO machine's memory and threads are
the SC machine's, so observations there are SC observations. -/
theorem coupled_drained {O : Oracle} {τ : TState} {σ : CState} {g : Ghost} (h : Coupled O τ σ g)
    (hb : ∀ i, τ.buf i = []) : σ.mem = τ.c.mem ∧ σ.threads = τ.c.threads ∧ σ.live = τ.c.live := by
  refine ⟨ExtHashMap.ext_getElem? fun p ↦ ?_, funext fun i ↦ ?_, h.live⟩
  · rw [h.mem p]
    cases g.own p <;> simp [hb, ownedPrefix, bufGet]
  · rcases h.thread i with ⟨_, he⟩ | ⟨_, _, rest, _, _, hbuf, hne, _⟩
    · exact he
    · rw [hb i] at hbuf
      exact absurd (List.append_eq_nil_iff.mp hbuf.symm).2 hne

/-- **A flush of thread `i`'s owned entry is invisible to every other thread's view** (Cohen and Schirmer's
commutation of an owned store): no byte of the view `accOf g j t` of thread `j ≠ i` is in the entry, so the view's
memory is the same before and after, and `j`'s disciplined step has the same outcomes. -/
theorem restrict_flush_owned {g : Ghost} {i j : Nat} (hij : i ≠ j) (t : Thread) {e : Entry} (he : OwnedEntry g i e)
    (m : DataMem) : restrictTo (m ∪ e.bytes) (accOf g j t) = restrictTo m (accOf g j t) := by
  apply ExtHashMap.ext_getElem?
  intro p
  by_cases hp : p ∈ e.bytes
  · have : ¬ accOf g j t p := by
      unfold accOf
      rw [he p hp]
      simp [hij]
    rw [getElem?_restrictTo_of_not this, getElem?_restrictTo_of_not this]
  · by_cases ha : accOf g j t p
    · rw [getElem?_restrictTo_of ha, getElem?_restrictTo_of ha, getElem?_union_of_not_mem hp]
    · rw [getElem?_restrictTo_of_not ha, getElem?_restrictTo_of_not ha]

/-- The same for one byte of an owned entry, flushed alone. -/
theorem restrict_flush_byte {g : Ghost} {i j : Nat} (hij : i ≠ j) (t : Thread) {p : BitVec 64} {b : UInt8}
    (ho : g.own p = .thread i) (m : DataMem) :
    restrictTo (m.insert p b) (accOf g j t) = restrictTo m (accOf g j t) := by
  apply ExtHashMap.ext_getElem?
  intro q
  by_cases hq : p = q
  · subst hq
    have : ¬ accOf g j t p := by
      unfold accOf
      rw [ho]
      simp [hij]
    rw [getElem?_restrictTo_of_not this, getElem?_restrictTo_of_not this]
  · by_cases ha : accOf g j t q
    · rw [getElem?_restrictTo_of ha, getElem?_restrictTo_of ha, getElem?_insert_ne hq]
    · rw [getElem?_restrictTo_of_not ha, getElem?_restrictTo_of_not ha]

/-- **A flush of an owned entry moves past any disciplined step of another thread**: that step's outcomes from the
memory before the flush and after it are the same Kraken outcomes, on the same view. So the flush can be delayed to the
owner's next locked instruction or external call (which needs its buffer empty), the order Cohen and Schirmer's
proof puts it in. -/
theorem dexec_flush_owned {σ : CState} {g : Ghost} {i j : Nat} (hij : i ≠ j) {e : Entry}
    (he : OwnedEntry g i e) (t : Thread) :
    t.view (restrictTo (σ.mem ∪ e.bytes) (accOf g j t)) = t.view (restrictTo σ.mem (accOf g j t)) := by
  rw [restrict_flush_owned hij t he]

end

end X86.Conc

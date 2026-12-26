module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.Drain
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.GPowersSite

/-!
# The contracts' hypotheses can hold, and their conclusions are not empty

Checks of `formal-statements`' section 3 on the runtime's contracts, on small concrete states:

- A runtime exists (`trivialRuntime`), and one state meets the preconditions of the memory
  functions (`memPre`), of a call into the runtime with a live block (`rtPre`, `reallocPre`) and of
  `drain` with a published job, `TOPOLOGY` and `WORKER_ID` (`drainPre`), and of the pool's setup
  with `POOL` not initialized and no thread panicking (`poolInitPre`: the predicates that
  `PoolInitSpec`'s precondition shares with the earlier contract), and one worker's scratch as
  `.tdata` holds it meets `TlsScratch` (`tlsScratch`). A job's hypotheses (`JobSpec` aside) hold
  together (`jobHyps`).
- The postconditions reject: a `bcmp` that reports equal strings that differ (`bcmpPost_rejects`),
  a block handed out from the caller's memory (`handed_rejects`), and a dispatch that changes a byte
  that no claim writes (`drainPost_rejects`).

`JobSpec` and the `Spec` contracts themselves need a host whose code meets them; such witnesses are
the C library's code and, for `drain`, its own code under Kraken's semantics. The pool's setup has its
witness on a host that runs it (`LibcWitness/SetupRun.lean`). OPEN: a dispatch
that `drain`'s contract on the pool's machine rejects, as the earlier contracts had one here.
-/

namespace ProverAsm.Runtime.Witness

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The runtime whose invariant says only where the threads' blocks (`t`) and records (`r`) are**, and what `Runtime.inv_rec` asks
of each worker, with `CURRENT` at the offset `cur` in a thread's block. -/
def trivialRuntimeAt (cur : BitVec 64) (t r : Nat → BitVec 64) : Runtime where
  budget := 0
  current := cur
  pre _ := True
  Inv σ d := σ.tls = t ∧ σ.thr = r ∧ ∀ i, 0 < i → σ.tls i ≠ 0 → ThreadRec cur σ d i
  inv_frame _ _ _ := fun ⟨h1, h2, h3⟩ he ↦ ⟨h1, h2, fun i h0 ht ↦ by
    have in8 : ∀ (a : BitVec 64) (j : Nat), j < 8 → InRange a 8 (a + BitVec.ofNat 64 j) := fun a j hj ↦ by
      unfold InRange
      bv_omega
    obtain ⟨o, v, hw, hv, hz⟩ := h3 i h0 ht
    exact ⟨o, v, hw.of_agree fun j hj ↦ he _ (o _ (in8 _ j hj)), hv, fun h ↦ ⟨(hz h).1,
      (hz h).2.of_agree fun j hj ↦ he _ ((hz h).1 _ (in8 _ j hj))⟩⟩⟩
  inv_rec _ _ := fun ⟨_, _, h⟩ ↦ h
  inv_tls _ _ _ := fun ⟨h1, h2, _⟩ ⟨h1', h2', _⟩ i _ _ ↦ ⟨by rw [h1, h1'], by rw [h2, h2']⟩

/-- The blocks of a process with one thread: the dispatcher's at `tb`, no worker. -/
def oneTls (tb : BitVec 64) (i : Nat) : BitVec 64 := if i = 0 then tb else 0

/-- `trivialRuntimeAt` with one thread, its block at `tb`. -/
abbrev oneRuntime (tb : BitVec 64) : Runtime := trivialRuntimeAt 0 (oneTls tb) fun _ ↦ 0

/-- `trivialRuntimeAt`, every block at `0`. -/
abbrev trivialRuntime : Runtime := trivialRuntimeAt 0 (fun _ ↦ 0) fun _ ↦ 0

/-- `oneRuntime`'s invariant holds of each state with one thread at `tb`. -/
theorem one_inv {tb : BitVec 64} {own : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {arg : Nat → BitVec 64} {d : DataMem} :
    (oneRuntime tb).Inv ⟨own, live, oneTls tb, fun _ ↦ 0, arg⟩ d :=
  ⟨rfl, rfl, fun _ h0 h ↦ absurd (ite_eq_right (Nat.pos_iff_ne_zero.mp h0)) h⟩

/-- `trivialRuntime`'s invariant holds of each state that names no block. -/
theorem trivial_inv {own : BitVec 64 → Prop} {live : List (BitVec 64 × Nat)} {arg : Nat → BitVec 64} {d : DataMem} :
    trivialRuntime.Inv ⟨own, live, fun _ ↦ 0, fun _ ↦ 0, arg⟩ d :=
  ⟨rfl, rfl, fun _ _ h ↦ absurd rfl h⟩

/-- `n` bytes of `v` stored little-endian at `a`. -/
def store (d : DataMem) (a : BitVec 64) (v : Nat) (n : Nat) : DataMem :=
  writeBytes d a (fun i ↦ UInt8.ofNat (v / 256 ^ i)) n

theorem get?_store (d : DataMem) (a p : BitVec 64) (v : Nat) (n : Nat) (hn : n ≤ 2 ^ 64) :
    (store d a v n).get? p =
      if (p - a).toNat < n then some (UInt8.ofNat (v / 256 ^ (p - a).toNat)) else d.get? p :=
  get?_writeBytes d a p _ n hn

theorem get?_store_in {d : DataMem} {a p : BitVec 64} {v n : Nat} (hn : n ≤ 2 ^ 64)
    (h : (p - a).toNat < n) :
    (store d a v n).get? p = some (UInt8.ofNat (v / 256 ^ (p - a).toNat)) := by
  rw [get?_store _ _ _ _ _ hn, ite_eq_left h]

theorem get?_store_out {d : DataMem} {a p : BitVec 64} {v n : Nat} (hn : n ≤ 2 ^ 64)
    (h : ¬ (p - a).toNat < n) : (store d a v n).get? p = d.get? p := by
  rw [get?_store _ _ _ _ _ hn, ite_eq_right h]

/-- A byte is mapped after a store if the store covers it or it was mapped. -/
theorem isSome_store_iff {d : DataMem} {a p : BitVec 64} {v n : Nat} (hn : n ≤ 2 ^ 64) :
    ((store d a v n).get? p).isSome ↔ (p - a).toNat < n ∨ (d.get? p).isSome := by
  rw [get?_store _ _ _ _ _ hn]
  by_cases h : (p - a).toNat < n
  · rw [ite_eq_left h]
    exact ⟨fun _ ↦ .inl h, fun _ ↦ rfl⟩
  · rw [ite_eq_right h]
    exact ⟨.inr, fun h' ↦ h'.resolve_left h⟩

/-- Maps a byte through the stores over it. -/
macro "mapped_byte" : tactic => `(tactic| repeat (first
  | (refine (isSome_store_iff (by decide)).2 (Or.inl ?_); bv_omega)
  | refine (isSome_store_iff (by decide)).2 (Or.inr ?_)))

/-- A store holds its word. -/
theorem wordAt_store_self (d : DataMem) (a : BitVec 64) {v n : Nat} (hn : n < 2 ^ 64)
    (hv : v < 256 ^ n) : WordAt (store d a v n) a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have : (a + BitVec.ofNat 64 i - a).toNat = i := by bv_omega
    rw [get?_store_in (by omega) (by omega), this]

/-- A store elsewhere keeps a word. -/
theorem wordAt_store_other {d : DataMem} {a b : BitVec 64} {n m v w : Nat} (hm : m ≤ 2 ^ 64)
    (hab : ∀ i < n, ¬ (a + BitVec.ofNat 64 i - b).toNat < m) (h : WordAt d a n w) :
    WordAt (store d b v m) a n w := by
  have e : ∀ i < n, (store d b v m).get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) :=
    fun i hi ↦ get?_store_out hm (hab i hi)
  exact ⟨fun i hi ↦ by rw [e i hi]; exact h.1 i hi, (wordOf_congr e).trans h.2⟩

/-- Reads a word through the stores around its own. -/
macro "word_at" : tactic => `(tactic| repeat (first
  | exact wordAt_store_self _ _ (by decide) (by decide)
  | refine wordAt_store_other (by decide) (by decide) ?_))

/-- Every label at `0x3000`, `TOPOLOGY` and `POOL` there, but the runtime's GOT slots: the `j`-th
at `8 j`. -/
def labelAddr (l : Label) : Int64 :=
  if l ∈ gotLabels then Int64.ofNat (8 * gotLabels.idxOf l) else 0x3000

instance labels : Kraken.Labels := ⟨fun l ↦ some (labelAddr l)⟩

/-- No runtime function's label is a GOT slot's. -/
theorem syms_not_got : ∀ l ∈ runtimeSyms, l ∉ gotLabels := by decide

theorem label!_eq {l : Label} (h : l ∉ gotLabels) : Kraken.label! l = 0x3000 :=
  (Kraken.Labels.label!_of_label? (a := labelAddr l) rfl).trans (ite_eq_right h)

theorem addrOf_eq (l : Label) (h : l ∉ gotLabels) : addrOf l = 0x3000#64 := by
  rw [addrOf, label!_eq h]; rfl

theorem got_labels : ∀ l ∈ runtimeSyms,
    (labelAddr (gotLabel l)).toBitVec = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) ∧
      runtimeSyms.idxOf l < 13 := by
  decide

theorem gotAddr_eq {l : Label} (h : l ∈ runtimeSyms) :
    gotAddr l = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l) := by
  rw [gotAddr, Kraken.Labels.label!_of_label? (a := labelAddr (gotLabel l)) rfl]
  exact (got_labels l h).1

/-- Byte `i` of a slot is byte `8 j + i` of the GOT. -/
theorem gotAddr_add {l : Label} (h : l ∈ runtimeSyms) (i : Nat) :
    gotAddr l + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 * runtimeSyms.idxOf l + i) := by
  have := (got_labels l h).2
  rw [gotAddr_eq h]
  bv_omega

theorem got_pairwise : runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) :=
  gotPairwise_of (base := 0) fun l hl ↦ by
    have := (got_labels l hl).2
    rw [gotAddr_eq hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The GOT's 13 words, each `0x3000`. -/
def gotV : Nat := (List.range 13).foldl (fun a j ↦ a + 0x3000 * 256 ^ (8 * j)) 0

/-- The GOT: the 13 slots from `0`, each holding every label's address, `0x3000`. -/
def got : DataMem := store ∅ 0#64 gotV 104

/-- The runtime's GOT slots hold its functions where the 8 bytes at `0` hold `0x3000`, none the
runtime's. -/
theorem gotSlots_of {σ : RtState} {d : DataMem}
    (h : ∀ k < 104, d.get? (BitVec.ofNat 64 k) = some (UInt8.ofNat (0x3000 / 256 ^ (k % 8))))
    (hown : ∀ k < 104, ¬ σ.own (BitVec.ofNat 64 k))
    (hlive : ∀ b ∈ σ.live, ∀ k < 104, ¬ InRange b.1 b.2 (BitVec.ofNat 64 k)) : GotSlots σ d := by
  refine ⟨fun l hl ↦ ?_, fun b hb l hl i hi ↦ ?_, got_pairwise⟩
  · have := (got_labels l hl).2
    rw [label!_eq (syms_not_got l hl)]
    refine ⟨wordAt_of_digits (by decide) fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
    · rw [gotAddr_add hl i, h _ (by omega), show (8 * runtimeSyms.idxOf l + i) % 8 = i by omega]
      rfl
    · unfold NoWrap
      rw [gotAddr_eq hl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [gotAddr_add hl i]
      exact hown _ (by omega)
  · have := (got_labels l hl).2
    rw [gotAddr_add hl i]
    exact hlive b hb _ (by omega)

theorem got_get {k : Nat} (hk : k < 104) :
    got.get? (BitVec.ofNat 64 k) = some (UInt8.ofNat (0x3000 / 256 ^ (k % 8))) := by
  have e : (BitVec.ofNat 64 k - 0#64).toNat = k := by bv_omega
  rw [got, get?_store_in (by decide) (by rw [e]; omega), e]
  have hv : ∀ k < 104, UInt8.ofNat (gotV / 256 ^ k) = UInt8.ofNat (0x3000 / 256 ^ (k % 8)) := by
    decide
  rw [hv k hk]

/-- Reads the GOT's bytes through the stores on top of it. -/
macro "got_byte" : tactic => `(tactic| (
  repeat rw [get?_store_out (by decide) (by bv_omega)]
  exact got_get (by omega)))

/-- The GOT is off a stack below `0x1100` or `0x1108`. -/
theorem gotOffStack {m : MachineData} {S : Nat} (hS : S ≤ 0x1000)
    (hr : m.regs.get64 .rsp = 0x1100#64 ∨ m.regs.get64 .rsp = 0x1108#64) :
    GotOffStack m S := fun _ hl i hi hp ↦ by
  have := (got_labels _ hl).2
  rw [gotAddr_add hl i] at hp
  change ((BitVec.ofNat 64 _) - (m.regs.get64 .rsp - BitVec.ofNat 64 S)).toNat < S + 8 at hp
  rcases hr with hr | hr <;> rw [hr] at hp <;> bv_omega

/-- The GOT and a thread's scratch as `.tdata` holds it, at `0x1800`: not borrowed, no lines (the
dangling `0x40`), its state byte `1`, its padding `0`. -/
def scratchMem : DataMem :=
  store (store (store (store (store (store got 0x1821#64 0 7) 0x1800#64 0 8) 0x1808#64 0 8)
    0x1810#64 0x40 8) 0x1818#64 0 8) 0x1820#64 1 1

/-- The memory: the GOT, two 8-byte buffers at `0x1000` (holding `1`) and `0x1008` (holding `0`),
and a stack of 152 bytes below RSP (`0x1100`) with its return address. -/
def mem : DataMem :=
  store (store (store got 0x1000#64 1 8) 0x1008#64 0 8) (0x1100#64 - 152#64) 0 160

/-- RDI and RSI point to the two buffers, RDX is `4`. -/
def m0 : MachineData where
  regs := { rsp := 0x1100, rdi := 0x1000, rsi := 0x1008, rdx := 4 }
  dmem := mem

theorem rsp0 : m0.regs.get64 .rsp = 0x1100#64 := rfl
theorem rdi0 : m0.regs.get64 .rdi = 0x1000#64 := rfl
theorem rsi0 : m0.regs.get64 .rsi = 0x1008#64 := rfl
theorem rdx0 : (m0.regs.get64 .rdx).toNat = 4 := rfl

theorem mem_stack (p : BitVec 64) (h : (p - (0x1100#64 - 152#64)).toNat < 160) :
    (mem.get? p).isSome := by
  rw [mem, get?_store_in (by decide) h]
  rfl

theorem stackOk0 {S : Nat} (hS : S ≤ 152) : StackOk m0 S := by
  refine ⟨?_, ?_, fun i hi ↦ mem_stack _ ?_⟩ <;> simp only [rspOf, rsp0] <;> bv_omega

theorem mapped0 : Mapped m0.dmem 0x1000#64 4 ∧ Mapped m0.dmem 0x1008#64 4 := by
  have h0 : WordAt mem 0x1000#64 8 1 := by unfold mem; word_at
  have h1 : WordAt mem 0x1008#64 8 0 := by unfold mem; word_at
  exact ⟨fun i hi ↦ h0.1 i (by omega), fun i hi ↦ h1.1 i (by omega)⟩

/-- The memory functions' preconditions hold together on `m0`. -/
theorem memPre : (MemcpyPre m0 ∧ StackOk m0 16) ∧ (MemsetPre m0 ∧ StackOk m0 16) ∧
    MemmovePre 16 m0 ∧ BcmpPre 16 m0 := by
  have s0 := stackOk0 (S := 0) (by decide)
  have s16 := stackOk0 (S := 16) (by decide)
  obtain ⟨h0, h1⟩ := mapped0
  simp only [MemcpyPre, MemsetPre, MemmovePre, BcmpPre, reg, rdi0, rsi0, rdx0]
  refine ⟨⟨⟨s0, h0, h1, ?_, ?_, ?_, ?_⟩, s16⟩, ⟨⟨s0, h0, ?_, ?_⟩, s16⟩, ⟨s16, h0, h1, ?_, ?_, ?_⟩,
    ⟨s16, h0, h1, ?_, ?_⟩⟩ <;>
    first | (unfold NoWrap; decide) | (unfold Apart; decide) | (unfold Apart rspOf; rw [rsp0]; decide)

/-- The runtime owns its own area, `0xA000` to `0xB000`, and nothing else: not the GOT, the pool,
the job, the stacks or the scratches. -/
def σ0 : RtState := ⟨fun p ↦ 0xA000 ≤ p.toNat ∧ p.toNat < 0xB000, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

theorem scratch_lt {p : BitVec 64} (hp : scratchRet m0 16 p) : p.toNat < 0x2000 := by
  change (p - (m0.regs.get64 .rsp - BitVec.ofNat 64 16)).toNat < 16 + 8 at hp
  rw [rsp0] at hp
  bv_omega

theorem gotSlots0 : GotSlots σ0 m0.dmem :=
  gotSlots_of (fun i hi ↦ by change mem.get? _ = _; rw [mem]; got_byte)
    (fun i hi ↦ by simp only [σ0]; bv_omega) fun _ h ↦ by simp [σ0] at h

/-- A call into the runtime from `m0` meets `RtPre`. -/
theorem rtPre : RtPre trivialRuntime 16 σ0 m0 :=
  ⟨stackOk0 (by decide), trivial_inv,
    ⟨fun _ h ↦ by simp [σ0] at h, .nil, fun _ h ↦ by simp [σ0] at h⟩,
    fun _ hp ↦ by have := scratch_lt hp; simp only [σ0]; omega, gotSlots0,
    gotOffStack (by decide) (.inl rsp0)⟩

/-- `realloc`'s precondition holds with the first buffer a live block, mapped. -/
theorem reallocPre :
    let σ : RtState := ⟨fun p ↦ 0x2000 ≤ p.toNat, [(0x1000#64, 4)], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩
    RtPre trivialRuntime 16 σ m0 ∧ (reg m0 .rdi, 4) ∈ σ.live ∧ Mapped m0.dmem (reg m0 .rdi) 4 ∧
      NoWrap (reg m0 .rdi) 4 ∧ 0 < (reg m0 .rsi).toNat := by
  refine ⟨⟨stackOk0 (by decide), trivial_inv, ⟨?_, List.pairwise_singleton _ _, fun b hb ↦ ?_⟩,
    fun _ hp ↦ ?_, gotSlots_of (fun i hi ↦ by change mem.get? _ = _; rw [mem]; got_byte)
      (fun i hi ↦ by simp only; bv_omega) (fun b hb i hi ↦ by
        simp only [List.mem_singleton] at hb; subst hb; unfold InRange; bv_omega),
      gotOffStack (by decide) (.inl rsp0)⟩,
    by decide, mapped0.1, by unfold NoWrap; decide, by decide⟩
  · intro b hb i hi
    simp only [List.mem_singleton] at hb
    subst hb
    simp only at hi ⊢
    bv_omega
  · simp only [List.mem_singleton] at hb
    subst hb
    exact ⟨mapped0.1, by unfold NoWrap; decide, by decide⟩
  · have := scratch_lt hp
    simp only
    omega

/-- A published job: environment `0x5000`, vtable `0x6000` whose `call` slot holds `0x7000`, four
tasks. -/
def job : Job := ⟨0x5000#64, 0x6000#64, 4, 0x7000⟩

/-- The GOT, a scratch at `0x1800`, `TOPOLOGY` with one performance worker, the pool at `0x4000`
with its counter at `0` and the job published, `WORKER_ID` at `0x8000` holding `0`, and the stack
below `0x1108`. -/
def poolMem : DataMem :=
  store (store (store (store (store (store (store (store (store (store scratchMem
    0x3000#64 1 8) 0x3008#64 0 8) 0x3010#64 0 4) 0x4080#64 0 8) 0x4200#64 0x5000 8)
    0x4208#64 0x6000 8) 0x4210#64 4 8) 0x6028#64 0x7000 8) 0x8000#64 0 8)
    (0x1108#64 - 152#64) 0 160

def m1 : MachineData where
  regs := { rsp := 0x1108, rdi := 0x4000 }
  dmem := poolMem

theorem rdi1 : m1.regs.get64 .rdi = 0x4000#64 := rfl

theorem rsp1 : m1.regs.get64 .rsp = 0x1108#64 := rfl

theorem poolMem_stack (p : BitVec 64) (h : (p - (0x1108#64 - 152#64)).toNat < 160) :
    (poolMem.get? p).isSome := by
  rw [poolMem, get?_store_in (by decide) h]
  rfl

theorem stackOk1 : StackOk m1 144 := by
  refine ⟨?_, ?_, fun i hi ↦ poolMem_stack _ ?_⟩ <;> simp only [rspOf, rsp1] <;> bv_omega

/-- `drain`'s precondition holds, with a stack and return address apart from the job's environment word. -/
theorem drainPre : DrainPre 16 1 job 0x8000#64 0 0 m1 ∧ Mapped m1.dmem 0x4200#64 8 ∧
    ∀ p, scratchRet m1 (16 + drainFrame) p → ¬ InRange 0x4200#64 8 p := by
  refine ⟨?_, ?_, fun p hp ↦ ?_⟩
  · refine ⟨stackOk1, by simp only [rspOf, rsp1]; decide, ⟨1, 0, ?_, ?_, ?_, rfl, by decide⟩, by unfold NoWrap; decide, ?_,
      ⟨by decide, ?_, ?_, ?_, ?_, by unfold NoWrap; decide⟩, ?_, by decide, rfl⟩ <;>
      (try simp (disch := decide) only [addrOf_eq, reg, rdi1, job, poolCounter, poolJob, vtableCall]) <;>
      (change WordAt poolMem _ _ _; unfold poolMem; word_at)
  · have h : WordAt poolMem 0x4200#64 8 0x5000 := by unfold poolMem; word_at
    exact h.1
  · simp only [scratchRet, InRange, rspOf, rsp1, drainFrame] at hp ⊢
    bv_omega

/-- `0x1800` is the dispatcher's `SCRATCH` at `SCRATCH`'s `@DTPOFF` `0x1800` in a block at `0`. -/
theorem cell0 : scratchCell 0 0x1800 = 0x1800#64 := by decide

/-- The dispatcher's block of thread-local storage at `0` has its `WORKER_ID` word at `0x3000` (every
label's address) and, where that word is mapped, `TlsScratch`'s clause on the thread's words holds:
the word is mapped, not the runtime's, and apart from the cell at `0x1800`. -/
theorem threadWord0_range {p : BitVec 64} (hp : ThreadWord (fun _ ↦ 0) 0 p) : InRange 0x3000#64 8 p := by
  rcases hp with hp | ⟨h0, -⟩
  · change InRange (0 + addrOf workerIdDtpoffLabel) 8 p at hp
    rw [addrOf_eq workerIdDtpoffLabel (by decide),
      show (0 : BitVec 64) + 0x3000#64 = 0x3000#64 by decide] at hp
    exact hp
  · exact absurd h0 (Nat.lt_irrefl 0)

theorem threadWord0 {d : DataMem} (hd : ∀ p, InRange 0x3000#64 8 p → (d.get? p).isSome) {p : BitVec 64}
    (hp : ThreadWord (fun _ ↦ 0) 0 p) :
    (d.get? p).isSome ∧ ¬ σ0.own p ∧ ∀ j < 1, ¬ InRange 0x1800#64 scratchCellBytes p := by
  have h := threadWord0_range hp
  refine ⟨hd p h, ?_, fun j hj hc ↦ ?_⟩
  · simp only [σ0]
    unfold InRange at h
    bv_omega
  · simp only [scratchCellBytes, InRange] at hc h
    bv_omega

/-- **`drain`'s precondition with the runtime's state and the workers' scratches**: one state meets
`DrainPre`, `RtAt` and `TlsScratch` together, one worker with its block of thread-local storage at `0`
and its scratch at `0x1800` (`SCRATCH`'s `@DTPOFF`), and the job's bytes (its environment word) and
`drain`'s stack are off the runtime's state (`OffRt`). The same `σ0` rejects a dispatch that changes
the environment word (`drainPost_rejects`). -/
theorem drainState :
    DrainPre 16 1 job 0x8000#64 0 0 m1 ∧ RtAt trivialRuntime σ0 m1.dmem ∧
      TlsScratch σ0 1 (fun _ ↦ 0) 0x1800 (fun _ ↦ scratchEmpty) m1.dmem ∧
      ∀ p, InRange 0x4200#64 8 p ∨ scratchRet m1 (16 + drainFrame) p →
        OffRt σ0 1 (fun _ ↦ 0) 0x1800 (fun _ ↦ scratchEmpty) p := by
  refine ⟨drainPre.1, ⟨trivial_inv, ⟨fun _ h ↦ by simp [σ0] at h, .nil, fun _ h ↦ by simp [σ0] at h⟩,
    gotSlots_of (fun i hi ↦ by change poolMem.get? _ = _; unfold poolMem scratchMem; got_byte)
      (fun i hi ↦ by simp only [σ0]; bv_omega) (fun _ h ↦ by simp [σ0] at h)⟩, fun i hi ↦ ?_,
    fun p hp ↦ ?_⟩
  rotate_left
  · have hr : (0x4200 ≤ p.toNat ∧ p.toNat < 0x4208) ∨ (0x1078 ≤ p.toNat ∧ p.toNat < 0x1110) := by
      rcases hp with h | h
      · simp only [InRange] at h; left; bv_omega
      · change (p - (m1.regs.get64 .rsp - BitVec.ofNat 64 (16 + drainFrame))).toNat <
          16 + drainFrame + 8 at h
        rw [rsp1] at h
        simp only [drainFrame] at h
        right; bv_omega
    refine ⟨by simp only [σ0]; omega, fun l hl i hi h ↦ ?_, fun i hi h ↦ ?_⟩
    · have := (got_labels _ hl).2
      rw [gotAddr_add hl i] at h
      simp only [InRange] at h
      bv_omega
    · rcases h with h | h
      · simp only [scratchCell, InRange, scratchCellBytes] at h
        bv_omega
      · simp [lineBlock, scratchEmpty, InRange, lineBytes] at h
  obtain rfl : i = 0 := by omega
  dsimp only
  rw [cell0]
  refine ⟨⟨?_, ?_, ?_, ⟨0, ?_, Nat.le_refl _⟩, ⟨1, ?_, .inr rfl⟩, by decide,
    by unfold NoWrap; decide, fun _ h ↦ absurd h (by simp [lineBytes, scratchEmpty]),
    fun k hk ↦ by
      simp only [scratchCellBytes] at hk ⊢
      change (poolMem.get? _).isSome
      unfold poolMem scratchMem
      have : k < 8 ∨ 8 ≤ k ∧ k < 16 ∨ 16 ≤ k ∧ k < 24 ∨ 24 ≤ k ∧ k < 32 ∨ k = 32 ∨ 32 < k := by
        omega
      rcases this with h | h | h | h | h | h <;> mapped_byte,
    by unfold NoWrap scratchCellBytes; decide⟩,
    fun h ↦ absurd h (by decide), fun j hj hij ↦ absurd (by omega) hij, fun p hp ↦ ⟨by
      simp only [InRange, σ0, scratchCellBytes] at hp ⊢
      bv_omega, by simp [lineBlock, scratchEmpty, InRange, lineBytes]⟩, rfl,
    fun p hp ↦ threadWord0 (d := m1.dmem) (fun q hq ↦ by
      change (poolMem.get? q).isSome
      unfold InRange at hq
      unfold poolMem
      mapped_byte) hp, fun _ _ _ hb ↦ absurd hb List.not_mem_nil⟩ <;>
    (change WordAt poolMem _ _ _; unfold poolMem scratchMem; word_at)

/-- `σ0` with one live block, the job's environment word at `0x4200`, which the job keeps as its
heap. -/
def σH : RtState := { σ0 with live := [(0x4200#64, 8)] }

/-- **A job's heap with one block**: `drain`'s state of `drainState` with the environment word
live meets `RtAt` and `TlsScratch` with the job's heap `[(0x4200, 8)]` in place and off `drain`'s
stack (`HeapPre`), which reads nothing (`HeapReads`). -/
theorem heapState :
    RtAt trivialRuntime σH m1.dmem ∧
      TlsScratch σH 1 (fun _ ↦ 0) 0x1800 (fun _ ↦ scratchEmpty) m1.dmem ∧
      HeapPre (16 + drainFrame) σH 1 (fun _ ↦ 0) 0x1800 (fun _ ↦ scratchEmpty)
        (fun _ ↦ [(0x4200#64, 8)]) m1 ∧
      HeapReads (InRange 0x4200#64 8) (fun _ ↦ [(0x4200#64, 8)]) := by
  obtain ⟨-, ⟨-, -, hg⟩, htls, hoff⟩ := drainState
  have hb : ∀ b ∈ σH.live, b = (0x4200#64, 8) := fun b hb ↦ List.mem_singleton.1 hb
  refine ⟨⟨trivial_inv, ⟨fun b hb' i hi ↦ ?_, List.pairwise_singleton _ _, fun b hb' ↦ ?_⟩,
      hg.1, fun b hb' l hl i hi h ↦ ?_, hg.2.2⟩,
    fun i hi ↦ ?_,
    ⟨fun b hb' ↦ ⟨hb', fun p hp ↦ ?_⟩, fun b hb' p hp hs ↦ ?_⟩, fun _ _ _ ↦ rfl⟩
  · obtain rfl := hb b hb'
    simp only [σH, σ0]
    bv_omega
  · obtain rfl := hb b hb'
    exact ⟨drainPre.2.1, by unfold NoWrap; decide, by decide, by decide, by decide, by decide⟩
  · obtain rfl := hb b hb'
    have := (got_labels l hl).2
    rw [gotAddr_add hl i] at h
    simp only [InRange] at h
    bv_omega
  · obtain rfl : i = 0 := by omega
    obtain ⟨h1, -, h3, h4, h5, h6, -⟩ := htls 0 hi
    refine ⟨h1, fun h ↦ absurd h (by simp [scratchEmpty]), h3, h4, h5, h6, fun p hp b hb' hr ↦ ?_⟩
    obtain rfl := hb b hb'
    rcases hp with hp | hp
    · simp only [scratchCell, scratchCellBytes, InRange] at hp hr
      bv_omega
    · have h := threadWord0_range hp
      simp only [InRange] at hr h
      bv_omega
  · obtain rfl := hb b hb'
    exact hoff p (.inl hp)
  · obtain rfl := hb b hb'
    exact drainPre.2.2 p hs hp

/-- The memory of `m1` with `TOPOLOGY`'s performance workers `0` and efficiency workers `3`: with
every label at `0x3000`, `GLOBAL_PANIC_COUNT` is then `0` and the 4 bytes at `POOL + 8` (its `Once`
word) `3`, the image's value: not initialized. The word is `TOPOLOGY`'s efficiency count, so
`num_threads()` is `3`. -/
def poolMem2 : DataMem := store (store poolMem 0x3008#64 3 8) 0x3000#64 0 8

def m2 : MachineData where
  regs := { rsp := 0x1108, rdi := 0x4000 }
  dmem := poolMem2

theorem rsp2 : m2.regs.get64 .rsp = 0x1108#64 := rfl

theorem poolOnce2 : WordAt poolMem2 (addrOf poolLabel + 8#64) 4 3 := by
  refine wordAt_of_digits (by decide) fun i hi ↦ ?_
  have e : (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i - 0x3008#64).toNat = i := by
    rw [addrOf_eq poolLabel (by decide)]; bv_omega
  rw [poolMem2, get?_store_out (by decide) (by rw [addrOf_eq poolLabel (by decide)]; bv_omega),
    get?_store_in (by decide) (by rw [e]; omega), e]

/-- The pool's setup's precondition holds: a call into the runtime, `num_threads()` `3` (`POOL`'s `Once`
word is `TOPOLOGY`'s second count, so a pool not initialized fixes it), `POOL`
not initialized, mapped, not wrapping and off the call's stack, and no thread panicking. These are the
predicates that `PoolInitSpec`'s precondition shares with the earlier contract; the rest of it (the image's
constants, `PoolInitSep`, std's statics) is the setup's host's (`LibcWitness/SetupRun.lean`). -/
theorem poolInitPre :
    RtPre trivialRuntime 16 σ0 m2 ∧ TopologyAt 3 m2.dmem ∧ PoolUninit m2.dmem ∧
      NoPanic m2.dmem ∧ Mapped m2.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
      (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m2 16 p) ∧
      GotApart (addrOf poolLabel) 16 := by
  have hp0 := addrOf_eq poolLabel (by decide)
  refine ⟨⟨?_, trivial_inv, ⟨fun _ h ↦ by simp [σ0] at h, .nil, fun _ h ↦ by simp [σ0] at h⟩,
    fun p hp ↦ ?_, gotSlots_of (fun i hi ↦ by
      change poolMem2.get? _ = _; unfold poolMem2 poolMem scratchMem; got_byte)
      (fun i hi ↦ by simp only [σ0]; bv_omega) (fun _ h ↦ by simp [σ0] at h),
      gotOffStack (by decide) (.inr rsp2)⟩,
    ⟨0, 3, ?_, ?_, ?_, rfl, by decide⟩, poolOnce2, ?_,
    fun i hi ↦ by
      rw [hp0]; change (poolMem2.get? _).isSome; unfold poolMem2
      by_cases h : i < 8
      · rw [get?_store_in (by decide) (by bv_omega)]; rfl
      · rw [get?_store_out (by decide) (by bv_omega), get?_store_in (by decide) (by bv_omega)]; rfl,
    by rw [hp0]; unfold NoWrap; decide,
    fun p hp h ↦ by
      rw [hp0] at hp
      unfold scratchRet InRange at h
      unfold InRange at hp
      simp only [rspOf, rsp2] at h
      bv_omega,
    fun _ hl i hi h ↦ by
      have := (got_labels _ hl).2
      rw [gotAddr_add hl i, hp0] at h
      change ((BitVec.ofNat 64 _) - 0x3000#64).toNat < 16 at h
      bv_omega⟩
  · refine ⟨?_, ?_, fun i hi ↦ ?_⟩ <;> simp only [rspOf, rsp2] <;> try bv_omega
    change (poolMem2.get? _).isSome
    rw [poolMem2, get?_store_out (by decide) (by bv_omega),
      get?_store_out (by decide) (by bv_omega)]
    exact poolMem_stack _ (by bv_omega)
  · change (p - (m2.regs.get64 .rsp - BitVec.ofNat 64 16)).toNat < 16 + 8 at hp
    rw [rsp2] at hp
    simp only [σ0]
    bv_omega
  all_goals simp (disch := decide) only [NoPanic, addrOf_eq]; change WordAt poolMem2 _ _ _; unfold poolMem2 poolMem
  all_goals word_at

/-- A thread's scratch as `.tdata` holds it, at `0x1800`: not borrowed, no lines (the dangling
`0x40`), its state byte `1`, its padding `0`; and its `WORKER_ID` word at `0x3000` (every label's address),
holding `0`. -/
def tlsMem : DataMem :=
  store (store (store (store (store (store (store ∅ 0x1821#64 0 7) 0x1800#64 0 8) 0x1808#64 0 8)
    0x1810#64 0x40 8) 0x1818#64 0 8) 0x1820#64 1 1) 0x3000#64 0 8

/-- One worker's scratch: `TlsScratch` holds, with its block of thread-local storage at `0`, `SCRATCH`
at offset `0x1800` and its `WORKER_ID` at `0x3000`. -/
theorem tlsScratch :
    TlsScratch σ0 1 (fun _ ↦ 0) 0x1800 (fun _ ↦ (0x40#64, 0)) tlsMem := by
  intro i hi
  obtain rfl : i = 0 := by omega
  dsimp only
  rw [cell0]
  refine ⟨⟨?_, ?_, ?_, ⟨0, ?_, Nat.le_refl _⟩, ⟨1, ?_, .inr rfl⟩, by decide,
    by unfold NoWrap; decide, fun _ h ↦ absurd h (by simp [lineBytes]),
    fun k hk ↦ by
      simp only [scratchCellBytes] at hk ⊢
      unfold tlsMem
      have : k < 8 ∨ 8 ≤ k ∧ k < 16 ∨ 16 ≤ k ∧ k < 24 ∨ 24 ≤ k ∧ k < 32 ∨ k = 32 ∨ 32 < k := by
        omega
      rcases this with h | h | h | h | h | h <;> mapped_byte,
    by unfold NoWrap scratchCellBytes; decide⟩,
    fun h ↦ absurd h (by decide), fun j hj hij ↦ absurd (by omega) hij, fun p hp ↦ ⟨by
      simp only [InRange, σ0, scratchCellBytes] at hp ⊢
      bv_omega, by simp [lineBlock, InRange, lineBytes]⟩, rfl,
    fun p hp ↦ threadWord0 (d := tlsMem) (fun q hq ↦ by
      unfold InRange at hq
      unfold tlsMem
      mapped_byte) hp, fun _ _ _ hb ↦ absurd hb List.not_mem_nil⟩ <;>
    (unfold tlsMem; word_at)

/-- A job's hypotheses hold together: the effect that writes nothing, with equality as the
renaming, as its invariant that the job's environment word is mapped, and no readiness or
thread-local memory. -/
theorem jobHyps :
    UpToBlocks (fun _ d ↦ d) Eq (fun _ _ ↦ False) (fun _ ↦ False) ∧
      Confined (fun _ d ↦ d) (fun _ _ ↦ False) (fun _ _ ↦ False) 0x8000#64 ∧
      InvFrame (fun d ↦ Mapped d 0x4200#64 8) (fun _ _ ↦ False) ∧
      ReadyFrame (fun _ _ ↦ True) (fun _ _ ↦ False) ∧
      InvSame Eq (fun d ↦ Mapped d 0x4200#64 8) ∧ ReadySame Eq (fun _ _ ↦ True) ∧
      FreeFrame (fun _ d ↦ d) (fun d ↦ Mapped d 0x4200#64 8) (fun _ _ ↦ True) (fun _ ↦ False) ∧
      RaceFree (fun _ _ ↦ False) (fun _ _ ↦ False) (fun _ ↦ False) ∧
      AtomicWords (fun _ ↦ False) ∧ CommuteUpTo (σ := DataMem) Eq (fun _ d ↦ d) :=
  ⟨upToBlocks_eq _, ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ h ↦ h.elim, fun _ _ _ ↦ ⟨id, id⟩⟩,
    fun _ _ h hk _ i hi ↦ hk _ (h i hi), readyFrame_true _, invSame_eq _, readySame_eq _,
    freeFrame_none _ _ _,
    fun _ _ _ _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ _ _ _ ↦ rfl⟩

/-- A renaming of one allocated block: two states are the same when they agree outside the 8 bytes
at `0x9000` and `0xA000`, the two places where the allocator can put the claim's block. The claims
of the effect that writes nothing respect it, and it is not equality. -/
def sameBlock (d d' : DataMem) : Prop :=
  ∀ p, ¬ InRange 0x9000#64 8 p → ¬ InRange 0xA000#64 8 p → d.get? p = d'.get? p

theorem upToBlock :
    UpToBlocks (fun _ d ↦ d) sameBlock (fun _ p ↦ InRange 0x9000#64 8 p ∨ InRange 0xA000#64 8 p)
      (fun _ ↦ False) :=
  ⟨fun _ _ _ _ ↦ rfl, fun _ _ h p h1 h2 ↦ (h p h1 h2).symm,
    fun _ _ _ h h' p h1 h2 ↦ (h p h1 h2).trans (h' p h1 h2), fun _ _ _ h ↦ h,
    fun _ _ h p h1 _ _ ↦ h p (fun h' ↦ h1 (.inl h')) (fun h' ↦ h1 (.inr h'))⟩

/-- The renaming keeps an invariant that reads no byte of the two places: the job's environment
word mapped. -/
theorem invSame_block : InvSame sameBlock (fun d ↦ Mapped d 0x4200#64 8) :=
  fun d d' h hm i hi ↦ by
    rw [← h _ (by unfold InRange; bv_omega) (by unfold InRange; bv_omega)]
    exact hm i hi

theorem sameBlock_ne : ¬ ∀ d d', sameBlock d d' → d = d' := by
  intro h
  have := congrArg (·.get? 0x9000#64) (h (store ∅ 0x9000#64 1 1) ∅ (fun p h1 _ ↦ by
    rw [get?_store_out (n := 1) (by decide)
      (fun h' ↦ h1 (by simp only [InRange] at h' ⊢; omega))]))
  rw [get?_store_in (by decide) (by decide), Std.ExtHashMap.get?_eq_getElem?,
    Std.ExtHashMap.getElem?_empty] at this
  exact absurd this (by decide)

/-- The linearizable route's hypotheses hold together: the effect that writes nothing, one step per
claim, on one worker, with one aligned atomic word, from every state; `drain`'s precondition then
holds with `Pre` (`drainPre`). -/
theorem linearizableHyps :
    UpToBlocks (fun _ d ↦ d) Eq (fun _ _ ↦ False) (fun _ ↦ False) ∧
      Confined (fun _ d ↦ d) (fun _ _ ↦ False) (fun _ _ ↦ False) 0x8000#64 ∧
      ReadySteps (L := Unit) (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ ()) (fun _ _ ↦ True) (fun _ ↦ [id]) 1 ∧
      InvSame Eq (fun _ ↦ True) ∧ ReadySame Eq (fun _ _ ↦ True) ∧
      (∀ _ : DataMem, AlignedWords [(0x4080#64, 8)]) ∧
      Linearizable (σ := DataMem) (L := Unit) (fun _ ↦ True) Eq (fun _ ↦ [id]) (fun _ ↦ ())
        (fun _ d ↦ d) 1 :=
  ⟨upToBlocks_eq _, ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ _ h ↦ h.elim, fun _ _ _ ↦ ⟨id, id⟩⟩,
    readySteps_true _ _ _ _, invSame_eq _, readySame_eq _,
    fun _ a ha ↦ by rw [List.mem_singleton.mp ha]; decide,
    linearizable_one fun _ _ ↦ rfl⟩

/-! ### A job that is not linearizable

Each claim adds one to a shared counter, then copies the counter to its worker's output. Run
whole, the first claim reads `1` and the second `2`; interleaved, both read `2`. The claims keep no
local state. -/

/-- The counter and the two workers' outputs. -/
abbrev St := Nat × Nat × Nat

def bump : St → St := fun x ↦ (x.1 + 1, x.2)

def copyOut (w : Nat) : St → St := fun x ↦
  if w = 0 then (x.1, x.1, x.2.2) else (x.1, x.2.1, x.1)

def twoSteps (c : Claim) : List (St × Unit → St × Unit) :=
  [fun s ↦ (bump s.1, ()), fun s ↦ (copyOut c.worker s.1, ())]

def twoEff (c : Claim) (x : St) : St := (runSteps (twoSteps c) (x, ())).1

def ca : Claim := ⟨0, 1, 0⟩
def cb : Claim := ⟨1, 2, 1⟩

theorem perm_two {π : List Claim} (h : π.Perm [ca, cb]) : π = [ca, cb] ∨ π = [cb, ca] := by
  have hl := h.length_eq
  have hn : π.Nodup := h.nodup_iff.mpr (by simp [ca, cb])
  match π, hl with
  | [x, y], _ =>
    have hx : x ∈ [ca, cb] := h.subset (by simp)
    have hy : y ∈ [ca, cb] := h.subset (by simp)
    have hxy : x ≠ y := by simpa using hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact .inl rfl
    · exact .inr rfl
    · exact absurd rfl hxy

/-- **`Linearizable` rejects a job whose claims see each other's steps**, from every state. -/
theorem not_linearizable : ¬ Linearizable (fun _ ↦ True) Eq twoSteps (fun _ ↦ ()) twoEff 2 := by
  intro ⟨_, h⟩
  have ht : Tiles 2 0 2 [ca, cb] := by simp [Tiles, ca, cb]
  let lift (c : Claim) (i : Nat) := liftStep (L := Unit) c ((twoSteps c).getD i id)
  have hw : workerSteps twoSteps 2 [ca, cb] = [[lift ca 0, lift ca 1], [lift cb 0, lift cb 1]] :=
    rfl
  have hi : Interleaving (workerSteps twoSteps 2 [ca, cb])
      [lift ca 0, lift cb 0, lift ca 1, lift cb 1] := by
    rw [hw]
    exact .step 0 rfl (.step 1 rfl (.step 0 rfl (.step 1 rfl (.nil (by simp)))))
  obtain ⟨π, hp, he⟩ := h 0 2 _ ht _ hi (0, 0, 0) trivial
  rcases perm_two hp with rfl | rfl <;> revert he <;> decide

/-- `g_powers`'s site hypotheses hold together: one word at `0x10000`, the `WORKER_ID` word at
`0x8000`. -/
theorem gPowersHyps :
    (0x10000#64).toNat + 8 * 1 < 2 ^ 64 ∧
      ∀ i < 8, ¬ InRange 0x10000#64 (8 * 1) (0x8000#64 + BitVec.ofNat 64 i) := by
  refine ⟨by decide, fun i hi ↦ ?_⟩
  simp only [InRange]
  bv_omega

/-- `g_powers`'s postcondition rejects a dispatch that leaves the buffer unwritten: the word at
`0x1000`, mapped and not the runtime's, holds `1` where the words `gw j = 0` were due. -/
theorem gPowersPost_rejects :
    ¬ GPowersPost (fun _ ↦ 0) 0x1000#64 1 16 σ0 1 (fun _ ↦ scratchEmpty) m0 m0 := by
  intro ⟨h, _⟩
  have hf : ¬ DrainFrame 16 σ0 1 (fun _ ↦ scratchEmpty) m0 0x1000#64 := by
    simp only [DrainFrame, RtMem, Counts, scratch, InRange, reg, rsp0, rspOf, drainFrame, poolCounter,
      poolEntry, poolExited, rdi0, σ0, lineBlock, scratchEmpty]
    refine fun h ↦ ?_
    rcases h with h | ((h | h | h) | h | h | ⟨_, _, h⟩)
    · revert h; decide
    · revert h; decide
    · revert h; decide
    · revert h; decide
    · revert h; decide
    · revert h
      change ¬ (mem.get? 0x1000#64).isNone
      rw [mem, get?_store_out (by decide) (by decide), get?_store_out (by decide) (by decide),
        get?_store_in (by decide) (by decide)]
      decide
    · revert h; decide
  have e := h _ hf
  rw [ite_eq_left (by simp only [InRange]; decide)] at e
  revert e
  change ¬ (mem.get? 0x1000#64 = _)
  rw [mem, get?_store_out (by decide) (by decide), get?_store_out (by decide) (by decide),
    get?_store_in (by decide) (by decide)]
  decide

/-- `bcmp` rejects a return of `0` on two strings that differ. -/
theorem bcmpPost_rejects : ¬ BcmpPost 16 m0 { m0 with regs := { rax := 0 } } := by
  intro ⟨h, _⟩
  have e := congrArg List.head? (h.mp (by decide))
  simp only [bytesOf, reg, show (m0.regs.get64 .rdx).toNat = 0 + 1 + 3 from rfl,
    List.range_succ_eq_map, List.map_cons, List.head?_cons] at e
  change some ((mem.get? _).getD 0) = some ((mem.get? _).getD 0) at e
  rw [mem, get?_store_out, get?_store_out, get?_store_in, get?_store_out, get?_store_in] at e
  · revert e
    decide
  all_goals decide

/-- A block handed out never holds the caller's memory: the runtime does not own the first buffer,
which is mapped. -/
theorem handed_rejects : ¬ Handed 16 σ0 σ0 (fun _ ↦ False) m0 m0 0x1000#64 4 := by
  intro ⟨_, _, h⟩
  rcases (h 0 (by decide)).1 with h | h | h
  · simp [σ0] at h
  · change (mem.get? _).isNone at h
    rw [mem, get?_store_out, get?_store_out, get?_store_in] at h
    · revert h
      decide
    all_goals decide
  · exact h

theorem runClaims_id {σ : Type} (π : List Claim) (d : σ) : runClaims (fun _ d ↦ d) π d = d := by
  induction π generalizing d with
  | nil => rfl
  | cons _ _ ih => exact ih d

/-- `drain`'s postcondition rejects a dispatch that changes a byte that no claim writes (the job's
environment word, mapped and not the runtime's), outside the stack, the counter and the memory the
runtime may change, with the runtime at `drainState`'s `σ0`. -/
theorem drainPost_rejects :
    ¬ DrainPost 16 1 job 0 (fun _ d ↦ d) Eq (fun _ ↦ False) trivialRuntime σ0
      (fun _ ↦ 0) 0x1800 (fun _ ↦ scratchEmpty) (fun _ ↦ []) False m1
      { m1 with dmem := store poolMem 0x4200#64 7 1 } := by
  intro ⟨⟨cs, π, d, _, _, _, _, hd, hs, _⟩, _⟩
  subst hd
  have hm : (poolMem.get? 0x4200#64).isSome := drainPre.2.1 0 (by decide)
  have e := hs 0x4200#64 (by
    rintro (h | (h | h | h) | h | ⟨h | h | ⟨_, _, h⟩, -⟩)
    · revert h
      change ¬ ((0x4200#64 - (m1.regs.get64 .rsp - BitVec.ofNat 64 (16 + drainFrame))).toNat <
        16 + drainFrame)
      decide
    · revert h
      change ¬ ((0x4200#64 - (m1.regs.get64 .rdi + BitVec.ofNat 64 poolCounter)).toNat < 8)
      decide
    · revert h
      change ¬ ((0x4200#64 - (m1.regs.get64 .rdi + BitVec.ofNat 64 poolEntry)).toNat < 8)
      decide
    · revert h
      change ¬ ((0x4200#64 - (m1.regs.get64 .rdi + BitVec.ofNat 64 poolExited)).toNat < 8)
      decide
    · exact h
    · revert h
      simp only [σ0]
      decide
    · change (poolMem.get? 0x4200#64).isNone at h
      rw [Option.isNone_iff_eq_none] at h
      rw [h] at hm
      cases hm
    · revert h
      simp only [lineBlock, scratchEmpty, InRange]
      decide)
  rw [runClaims_id] at e
  change (store poolMem 0x4200#64 7 1).get? 0x4200#64 = poolMem.get? 0x4200#64 at e
  rw [get?_store_in (by decide) (by decide)] at e
  unfold poolMem at e
  rw [get?_store_out (by decide) (by decide), get?_store_out (by decide) (by decide),
    get?_store_out (by decide) (by decide), get?_store_out (by decide) (by decide),
    get?_store_out (by decide) (by decide), get?_store_in (by decide) (by decide)] at e
  exact absurd e (by decide)

end

end ProverAsm.Runtime.Witness

module

public import ProverAsm.Heavy
public import ProverAsm.Runtime.Bytes
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Runtime.Machine

/-! # The pool's bytes at a dispatch, from the entry of the call that dispatches

The contract of a dispatch asks (`EntryAt.bar`, `.fix`, `Disp.SlotsOk`) that the bytes which the pool's code uses be off `drain`'s stack,
the memory that the runtime could hand out and the workers' scratches, in the memory of `drain`'s call. A dispatching
function's precondition says so of the memory of ITS entry (`EntryOk`). Between the two the function has written its frame and called the
runtime, perhaps dispatched before, and has published the job, so the pool is not `PoolReady` there (its dispatch lock is taken).

`CallSince` relates the two memories: what the runtime could change later (`RtMem`), it could change at the entry, or it is in a block `rs` that
the function may give back. It is reflexive (`CallSince.refl`) and transitive (`CallSince.trans`), so a site gets it call by call.
`barFix_of_since` is the result. -/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Statement.Commit.X64

@[expose] public section

/-- What the runtime could hand out, or the function may give it: the bytes of the blocks `rs`. -/
def Loose (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat) (rs : List (BitVec 64 × Nat)) (d : DataMem) (q : BitVec 64) : Prop :=
  RtMem σ T lines d q ∨ InRegions rs q

/-- **From one memory of a call to a later one**, with the runtime's states and the workers' lines there: nothing is unmapped, owned by the
runtime or a worker's line that was not `Loose`; the threads and the workers' array's place are the same; a worker started since has
the record that the runtime's state names. -/
structure CallSince (T : Nat) (pool wp : BitVec 64) (rs : List (BitVec 64 × Nat)) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (d : DataMem)
    (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (d' : DataMem) : Prop where
  kept : KeptOff (Loose σ T lines rs d) d d'
  own : ∀ q, σ'.own q → Loose σ T lines rs d q
  lines : ∀ w < T, ∀ q, InRange (lineBlock (lines' w)).1 (lineBlock (lines' w)).2 q → Loose σ T lines rs d q
  threads : SameThreads σ σ'
  workers : wordOf d' (pool + BitVec.ofNat 64 poolWorkers) 8 = wordOf d (pool + BitVec.ofNat 64 poolWorkers) 8
  started : ∀ i < T, WordAt d' (onceAddr wp i) 4 0 →
    (WordAt d (onceAddr wp i) 4 0 ∧ threadOf d' wp i = threadOf d wp i) ∨ (0 < i ∧ threadOf d' wp i = σ.thr i)

section
variable {T : Nat} {pool wp : BitVec 64} {rs : List (BitVec 64 × Nat)} {σ σ1 σ2 : RtState} {l l1 l2 : Nat → BitVec 64 × Nat}
  {d d1 d2 : DataMem}

theorem CallSince.refl : CallSince T pool wp rs σ l d σ l d where
  kept _ _ h := h
  own _ h := .inl (.inl h)
  lines w hw _ h := .inl (.inr (.inr ⟨w, hw, h⟩))
  threads := ⟨rfl, rfl⟩
  workers := rfl
  started _ _ h := .inl ⟨h, rfl⟩

/-- What is loose later was loose. -/
theorem CallSince.loose (h : CallSince T pool wp rs σ l d σ1 l1 d1) {q : BitVec 64} (hq : Loose σ1 T l1 rs d1 q) : Loose σ T l rs d q := by
  rcases hq with (hq | hq | ⟨w, hw, hq⟩) | hq
  · exact h.own q hq
  · refine Classical.byContradiction fun hn ↦ ?_
    have hm : (d.get? q).isSome := by
      cases hd : d.get? q with
      | some _ => rfl
      | none => exact absurd (.inl (.inr (.inl (by rw [hd]; rfl)))) hn
    have := h.kept q hn hm
    rw [← Option.not_isSome, this] at hq
    cases hq
  · exact h.lines w hw q hq
  · exact .inr hq

theorem CallSince.trans (h : CallSince T pool wp rs σ l d σ1 l1 d1) (h' : CallSince T pool wp rs σ1 l1 d1 σ2 l2 d2) :
    CallSince T pool wp rs σ l d σ2 l2 d2 where
  kept q hn hm := h'.kept q (fun hq ↦ hn (h.loose hq)) (h.kept q hn hm)
  own q hq := h.loose (h'.own q hq)
  lines w hw q hq := h.loose (h'.lines w hw q hq)
  threads := ⟨h'.threads.1.trans h.threads.1, h'.threads.2.trans h.threads.2⟩
  workers := h'.workers.trans h.workers
  started i hi hs := by
    rcases h'.started i hi hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h.started i hi h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact .inl ⟨h3, h2.trans h4⟩
      · exact .inr ⟨h3, h2.trans h4⟩
    · exact .inr ⟨h1, h2.trans (congrFun h.threads.2 i)⟩

/-- `CallSince`, where the workers' array and its pointer are as they were. -/
theorem CallSince.of_agree (hk : KeptOff (Loose σ T l rs d) d d1) (ho : ∀ q, σ1.own q → Loose σ T l rs d q)
    (hl : ∀ w < T, ∀ q, InRange (lineBlock (l1 w)).1 (lineBlock (l1 w)).2 q → Loose σ T l rs d q) (ht : SameThreads σ σ1)
    (hnw : NoWrap wp (workerBytes * T))
    (ha : ∀ q, InRange (pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange wp (workerBytes * T) q → d1.get? q = d.get? q) :
    CallSince T pool wp rs σ l d σ1 l1 d1 := by
  have hin : ∀ i < T, ∀ o n, o + n ≤ workerBytes → ∀ j < n,
      InRange wp (workerBytes * T) (wp + BitVec.ofNat 64 (workerBytes * i + o) + BitVec.ofNat 64 j) := by
    intro i hi o n ho j hj
    have h1 : workerBytes * i + workerBytes ≤ workerBytes * T := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    unfold NoWrap at hnw
    unfold InRange
    rw [add_ofNat_add, toNat_add_ofNat_sub wp (by omega)]
    omega
  refine ⟨hk, ho, hl, ht, wordOf_congr fun j hj ↦ ha _ (.inl ?_), fun i hi hs ↦ .inl ⟨hs.of_agree fun j hj ↦ (ha _ (.inr ?_)).symm, ?_⟩⟩
  · unfold InRange
    rw [toNat_add_ofNat_sub _ (by omega)]
    exact hj
  · exact hin i hi workerOnce 4 (by decide) j hj
  · unfold threadOf
    congr 1
    exact wordOf_congr fun j hj ↦ ha _ (.inr (hin i hi 0 8 (by decide) j hj))

/-- **Own writes**: the runtime's state and the lines are the same, and all that was mapped still is. -/
theorem CallSince.write (hk : Kept d d1) (hnw : NoWrap wp (workerBytes * T))
    (ha : ∀ q, InRange (pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange wp (workerBytes * T) q → d1.get? q = d.get? q) :
    CallSince T pool wp rs σ l d σ l d1 :=
  .of_agree (fun q _ hm ↦ hk q hm) (fun _ h ↦ .inl (.inl h)) (fun w hw _ h ↦ .inl (.inr (.inr ⟨w, hw, h⟩))) ⟨rfl, rfl⟩ hnw ha

/-- **A call of the runtime** that may take the blocks `G` and unmap `Rel`, both among `rs`: from the clauses of its post (`RtPost`, or
`RtPostRel` in the text that has it) on what stays mapped, what the runtime owns and the threads. -/
theorem CallSince.call {G Rel : BitVec 64 → Prop} (hk : KeptOff (fun q ↦ σ.own q ∨ Rel q) d d1)
    (ho : ∀ q, σ1.own q → σ.own q ∨ (d.get? q).isNone ∨ G q) (ht : SameThreads σ σ1) (hG : ∀ q, G q → InRegions rs q)
    (hRel : ∀ q, Rel q → InRegions rs q) (hnw : NoWrap wp (workerBytes * T))
    (ha : ∀ q, InRange (pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange wp (workerBytes * T) q → d1.get? q = d.get? q) :
    CallSince T pool wp rs σ l d σ1 l d1 := by
  refine .of_agree (fun q hn hm ↦ hk q (fun h ↦ hn ?_) hm) (fun q hq ↦ ?_) (fun w hw _ h ↦ .inl (.inr (.inr ⟨w, hw, h⟩))) ht hnw ha
  · exact h.elim (fun h ↦ .inl (.inl h)) fun h ↦ .inr (hRel q h)
  · rcases ho q hq with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr (hG q h)

/-- **An earlier dispatch**, or a claim run in place: the runtime's step (`RtStep`), with the workers that started in it. -/
theorem CallSince.dispatch [Kraken.Labels] {rt : Runtime} {tbs : Nat → BitVec 64} {off : Nat} {m m' : MachineData}
    (h : RtStep rt T tbs off σ l σ1 l1 m m') (hk : KeptOff (RtMem σ T l m.dmem) m.dmem m'.dmem)
    (hw : wordOf m'.dmem (pool + BitVec.ofNat 64 poolWorkers) 8 = wordOf m.dmem (pool + BitVec.ofNat 64 poolWorkers) 8)
    (hs : ∀ i < T, WordAt m'.dmem (onceAddr wp i) 4 0 →
      (WordAt m.dmem (onceAddr wp i) 4 0 ∧ threadOf m'.dmem wp i = threadOf m.dmem wp i) ∨
        (0 < i ∧ threadOf m'.dmem wp i = σ.thr i)) :
    CallSince T pool wp rs σ l m.dmem σ1 l1 m'.dmem := by
  obtain ⟨-, -, hl, -, ho, -, ht⟩ := h
  exact ⟨fun q hn hm ↦ hk q (fun h ↦ hn (.inl h)) hm, fun q hq ↦ .inl (ho q hq), fun w hw q hq ↦ .inl (hl w hw q hq), ht, hw, hs⟩

end

/-- **What the entry `m` of a function that dispatches says of the pool's bytes**: the runtime, the pool and its threads in place
(`RtPre`, `PoolReady`, `SharedApart`); the workers' scratches off the stack; the blocks `rs` that the function may give back off the stack,
the GOT and the words that only the threads' code reads (a contract that lists a read-only region on one of them has it not in `rs`: `SharedApart.of_sub`); and the `call` slot of the job's vtable `vt` mapped and off all of these. -/
structure EntryOk [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (rs : List (BitVec 64 × Nat)) (vt : BitVec 64) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  ready : PoolReady σ T pool wp cell sc m.dmem
  shared : SharedApart σ S pool wp T cell sc rs m
  scr : ∀ q, InRegions (sc.regions T) q → ¬ scratchRet m S q
  given : ∀ q, InRegions rs q → ¬ scratchRet m S q ∧ GotApart q 1
  ro : 2 ≤ T → ∀ q, ThreadRo q → ¬ InRegions rs q
  vt : ∀ q, InRange (vt + BitVec.ofNat 64 vtableCall) 8 q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m S q ∧
    ¬ InRegions (sc.regions T ++ rs) q

/-- `SharedApart` for fewer regions, none of the read-only ones `ro` among them. -/
theorem SharedApart.of_sub [Kraken.Labels] {σ : RtState} {S : Nat} {pool wp : BitVec 64} {T : Nat} {cell : BitVec 64} {sc : Scratches}
    {rs rs' : List (BitVec 64 × Nat)} {m : MachineData} {ro : List (BitVec 64 × Nat)} (h : SharedApart σ S pool wp T cell sc rs m ro) (hs : ∀ r ∈ rs', r ∈ rs)
    (hro : ∀ r ∈ rs', r ∉ ro) :
    SharedApart σ S pool wp T cell sc rs' m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, fun q hq ↦ ?_, fun hT q hq ↦ ?_, h6⟩
  · obtain ⟨a, b, c, d⟩ := h4 q hq
    refine ⟨a, b, c, fun ⟨r, hr, hin⟩ ↦ d ⟨r, ?_, hin⟩⟩
    exact (List.mem_append.1 hr).elim (List.mem_append_left _) fun hr ↦ List.mem_append_right _ (hs r hr)
  · obtain ⟨a, b, c, d, e⟩ := h5 hT q hq
    exact ⟨a, b, c, d, fun r hr hin ↦ absurd (e r (hs r hr) hin) (hro r hr)⟩

/-- **A dispatch at `md` on the stack of a call entered at `m`**: `drain`'s stack is part of the call's, and the slots that the
site reads (`slot`) or keeps for itself (`priv`) are above it. -/
structure SiteOn (m md : MachineData) (S S' : Nat) (pool : BitVec 64) (slot priv : BitVec 64 → Prop) : Prop where
  rdi : reg md .rdi = pool
  stack : StackOk md (S' + drainFrame)
  sub : ∀ q, scratchRet md (S' + drainFrame) q → scratchRet m S q
  slot : ∀ q, slot q ∨ priv q → scratchRet m S q ∧ ¬ scratchRet md (S' + drainFrame) q

/-- `EntryAt`'s clauses `bar` and `fix`; and no other GOT slot of the runtime than `__tls_get_addr`'s is barred. -/
structure BarFix [Kraken.Labels] (D : Disp) : Prop where
  bar : ∀ q, D.Barred q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  fix : ∀ q, D.Fixed q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ RtMem D.σ D.T D.lines D.m.dmem q ∧
    ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q
  got : ∀ l ∈ runtimeSyms, l ≠ "__tls_get_addr" → ∀ q, InRange (gotAddr l) 8 q → ¬ D.Barred q

namespace BarFix

theorem at_off (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

theorem mapped {d : DataMem} {a q : BitVec 64} {n : Nat} (h : Mapped d a n) (hq : InRange a n q) : (d.get? q).isSome := by
  have := h _ hq
  rwa [at_off] at this

theorem one {q a : BitVec 64} (h : InRange q 1 a) : a = q := by
  unfold InRange at h
  bv_omega

theorem self (q : BitVec 64) : InRange q 1 q := by simp [InRange]

theorem sub {a q : BitVec 64} {k n N : Nat} (h : InRange (a + BitVec.ofNat 64 k) n q) (hk : k + n ≤ N) (hN : N ≤ 2 ^ 32) :
    InRange a N q := by
  unfold InRange at *
  bv_omega

theorem toRet {m : MachineData} {n : Nat} {q : BitVec 64} (h : scratch m n q) : scratchRet m n q := by
  unfold scratch scratchRet InRange at *
  omega

/-- The return address is on the stack with it, not below RSP. -/
theorem ret {m : MachineData} {n : Nat} (hst : StackOk m n) {q : BitVec 64} (hq : InRange (rspOf m) 8 q) :
    scratchRet m n q ∧ ¬ scratch m n q := by
  have h1 := hst.1
  have h2 := hst.2.1
  have h3 := (rspOf m).isLt
  have h4 := q.isLt
  unfold InRange at hq
  unfold scratchRet scratch InRange
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at hq ⊢
  omega

/-- Two GOT slots of the runtime share no byte. -/
theorem got_disjoint [Kraken.Labels] {σ : RtState} {d : DataMem} (hg : GotSlots σ d) {l l' : Label} (hl : l ∈ runtimeSyms)
    (hl' : l' ∈ runtimeSyms) (hne : l ≠ l') {q : BitVec 64} (h1 : InRange (gotAddr l) 8 q) (h2 : InRange (gotAddr l') 8 q) : False := by
  have hap : Apart (gotAddr l) 8 (gotAddr l') 8 ∨ Apart (gotAddr l') 8 (gotAddr l) 8 := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl'
    rcases Nat.lt_trichotomy i j with h | h | h
    · exact .inl (List.pairwise_iff_getElem.1 hg.2.2 i j hi hj h)
    · subst h; exact absurd rfl hne
    · exact .inr (List.pairwise_iff_getElem.1 hg.2.2 j i hj hi h)
  have hn1 := (hg.1 _ hl).2.1
  have hn2 := (hg.1 _ hl').2.1
  generalize gotAddr l = a at *
  generalize gotAddr l' = b at *
  have := q.isLt
  have := a.isLt
  have := b.isLt
  unfold Apart at hap
  unfold NoWrap at hn1 hn2
  unfold InRange at h1 h2
  simp only [BitVec.toNat_sub] at h1 h2
  omega

end BarFix

/-- The dispatch as `DrainSpecMachine` describes it. -/
abbrev dispOf [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (c0 : Nat) (m : MachineData) (slot priv : BitVec 64 → Prop) (stop : MachineState → Prop)
    (stk : Nat → BitVec 64) (mem : DataMem) : Disp :=
  ⟨rt, S, T, tbs, off, job, cell, σ, lines, c0, m, stk, mem, fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
    WorkerIdsOk S T tbs off cell σ lines m, slot, priv, stop⟩

/-- The pool's bytes and its threads', in the memory of the call's entry. -/
abbrev PoolBytes [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (tbs : Nat → BitVec 64) (d : DataMem) (q : BitVec 64) : Prop :=
  DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T tbs d q

section
variable [Kraken.Labels] {rt : Runtime} {S S' T : Nat} {σ0 σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {rs : List (BitVec 64 × Nat)} {m md : MachineData} {job : Job} {lines : Nat → BitVec 64 × Nat} {c0 : Nat} {stk : Nat → BitVec 64}
  {mem : DataMem} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} {q : BitVec 64}

open BarFix

/-- **The pool's bytes, which no claim may touch, in the entry's terms**: the pool's and its threads' (each in a live block, or what a worker's
start writes), and the GOT slot of `__tls_get_addr`. -/
theorem barred_entry (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) (hrdi : reg md .rdi = pool)
    (hq : Disp.PoolBar (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q) :
    (∃ b ∈ σ0.live, InRange b.1 b.2 q ∧ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q) ∨
      InRange (gotAddr "__tls_get_addr") 8 q ∨ StartMem σ0 T sc.tbs q := by
  obtain ⟨-, hpp, -, -, -, -, hlv, -, -⟩ := E.ready.1
  obtain ⟨hpl1, hpl2, hpl3, hpl4⟩ := hlv hT2
  have hwp := (hpp hT2).pool.2.2.2.2.2.2.2.1
  have hwpe : BitVec.ofNat 64 (wordOf md.dmem (pool + BitVec.ofNat 64 poolWorkers) 8) = wp := by
    rw [L.workers, hwp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpark : ∀ i < T, WordAt md.dmem (onceAddr wp i) 4 0 → ∀ q,
      InRange (threadOf md.dmem wp i + BitVec.ofNat 64 threadParker) 4 q →
      ∃ b ∈ σ0.live, InRange b.1 b.2 q ∧ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q := by
    intro i hi hs q hq
    have hb := sub hq (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide)
    rcases L.started i hi hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hq hb
      exact ⟨_, (hpl3 i hi h1).1, hb, .inl (.inl ⟨hT2, .inr (.inr ⟨i, hi, h1, hq⟩)⟩)⟩
    · rw [h2] at hb
      exact ⟨_, (hpl4 i h1 hi).1, hb, .inr (.inr ⟨hT2, .inl ⟨i, h1, hi, .inl hb⟩⟩)⟩
  have hthr : ∀ i < T, 0 < i → WordAt md.dmem (onceAddr wp i) 4 0 → ∀ q, InRange (threadOf md.dmem wp i) threadBytes q →
      ∃ b ∈ σ0.live, InRange b.1 b.2 q ∧ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q := by
    intro i hi h0 hs q hq
    rcases L.started i hi hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hq
      exact ⟨_, (hpl3 i hi h1).1, hq, .inr (.inl ⟨i, hi, .inl ⟨hT2, h0, h1, hq⟩⟩)⟩
    · rw [h2] at hq
      exact ⟨_, (hpl4 i h1 hi).1, hq, .inr (.inr ⟨hT2, .inl ⟨i, h1, hi, .inl hq⟩⟩)⟩
  have hwD : Disp.wp (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) = wp := by
    show BitVec.ofNat 64 (wordOf md.dmem (reg md .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp
    rw [hrdi]
    exact hwpe
  unfold Disp.PoolBar at hq
  simp only [hwD, hrdi] at hq
  rcases hq with hq | ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩ | ⟨i, hi, h0, ho, hq⟩ | hq | ⟨-, hq⟩
  · exact .inl ⟨_, hpl1, hq, .inl (.inl ⟨hT2, .inl hq⟩)⟩
  · exact .inl ⟨_, hpl1, hq, .inl (.inl ⟨hT2, .inl hq⟩)⟩
  · exact .inl ⟨_, hpl2, hq, .inl (.inl ⟨hT2, .inr (.inl hq)⟩)⟩
  · exact .inl (hpark i hi ho q hq)
  · exact .inl (hthr i hi h0 ho q hq)
  · exact .inr (.inl hq)
  · refine .inr (.inr ?_)
    unfold StartMem at hq ⊢
    rwa [L.threads.2] at hq

theorem gotTls_not_apart (hq : InRange (gotAddr "__tls_get_addr") 8 q) : ¬ GotApart q 1 := fun h ↦ by
  refine h "__tls_get_addr" (by simp [runtimeSyms]) (q - gotAddr "__tls_get_addr").toNat hq ?_
  rw [at_off]
  exact self q

/-- **A byte that is none of the pool's, in no GOT slot and none that the site keeps for itself** is one that a claim may touch, and no
worker's number. -/
theorem free_byte (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) (hrdi : reg md .rdi = pool)
    (h1 : ¬ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q) (h2 : GotApart q 1) (h3 : ¬ priv q) :
    ¬ Disp.Barred (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q ∧
      ¬ Disp.Id (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q := by
  refine ⟨fun h ↦ h.elim (fun h ↦ ?_) h3, ?_⟩
  · rcases barred_entry hT2 E L hrdi h with ⟨_, _, _, h⟩ | h | h
    · exact h1 h
    · exact gotTls_not_apart h h2
    · exact h1 (.inr (.inr ⟨hT2, h⟩))
  · rintro (h | ⟨-, w, hw, h⟩)
    · exact h1 (.inl (.inr (.inr (.inr (.inl h)))))
    · exact h1 (.inr (.inl ⟨w, hw, .inr h⟩))

omit [Kraken.Labels] in
/-- A claim may write it too, if it is not of the job's vtable, `drain`'s return address, the site's slots or a word that only the threads' code reads. -/
theorem free_write [Kraken.Labels] (h1 : ¬ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q) (h2 : GotApart q 1)
    (h3 : ¬ InRange (job.vtable + BitVec.ofNat 64 vtableCall) 8 q) (h4 : ¬ InRange (rspOf md) 8 q) (h5 : ¬ slot q)
    (h6 : ¬ ThreadRo q) :
    ¬ Disp.Fixed (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q := by
  rintro ((h | h | h) | h | h | ⟨w, hw, h⟩ | h | h | ⟨-, h⟩ | h)
  · exact h1 (.inl (.inr (.inl h)))
  · exact h1 (.inl (.inr (.inr (.inl h))))
  · exact h1 (.inl (.inr (.inr (.inr (.inl h)))))
  · exact h3 h
  · exact h1 (.inl (.inr (.inr (.inr (.inr h)))))
  · exact h1 (.inr (.inl ⟨w, hw, .inr h⟩))
  · exact h4 h
  · exact h h2
  · exact h6 h
  · exact h5 h

end

open BarFix in
/-- **The pool's bytes at a dispatch**, from the entry of the call that dispatches (`EntryOk`), the way to the dispatch (`CallSince`) and the
site's place on the call's stack (`SiteOn`). -/
theorem barFix_of_since [Kraken.Labels] {rt : Runtime} {S S' T : Nat} {σ0 σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
    {rs : List (BitVec 64 × Nat)} {m md : MachineData} {job : Job} {lines : Nat → BitVec 64 × Nat} {c0 : Nat} {stk : Nat → BitVec 64}
    {mem : DataMem} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} (hT2 : 2 ≤ T)
    (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m) (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem)
    (A : SiteOn m md S S' pool slot priv) :
    BarFix (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) := by
  obtain ⟨hsS, -, hla, hso, hgs, hgo⟩ := E.rt
  have hT1 : 0 < T := Nat.lt_of_lt_of_le (by decide) hT2
  obtain ⟨⟨_, _, ht0, ht8, ht16, -⟩, hpp, hcw, htls, hcell, -, -, -, -⟩ := E.ready.1
  have hcg := E.ready.2.1
  obtain ⟨hp0, hp8, -, -, -, -, -, -, -, -, -, -, hnp⟩ := (hpp hT2).pool
  obtain ⟨-, -, -, hsh, hwi, hsr⟩ := E.shared
  obtain ⟨hsm, hsa, -⟩ := hsr hT2
  have hcellR : ∀ w < T, ∀ q, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q → InRegions (sc.regions T) q := fun w hw q hq ↦
    ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_self⟩, hq⟩
  have hlineR : ∀ w < T, ∀ q, InRange (lineBlock (sc.lines w)).1 (lineBlock (sc.lines w)).2 q → InRegions (sc.regions T) q :=
    fun w hw q hq ↦ ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩
  -- What was mapped and not loose at the entry is not the runtime's to hand out at the dispatch.
  have firm : ∀ q, (m.dmem.get? q).isSome → ¬ Loose σ0 T sc.lines rs m.dmem q → ¬ RtMem σ T lines md.dmem q := by
    rintro q hm hl (h | h | ⟨w, hw, h⟩)
    · exact hl (L.own q h)
    · rw [← Option.not_isSome, L.kept q hl hm] at h; cases h
    · exact hl (L.lines w hw q h)
  have clean : ∀ q, ¬ scratchRet m S q → ¬ σ0.own q → (m.dmem.get? q).isSome → ¬ InRegions (sc.regions T ++ rs) q →
      ¬ scratch md (S' + drainFrame) q ∧ ¬ RtMem σ T lines md.dmem q ∧
        ∀ w < T, ¬ InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q := by
    intro q h1 h2 h3 h4
    have hl : ∀ {p}, InRegions (sc.regions T) p → InRegions (sc.regions T ++ rs) p := fun ⟨r, hr, h⟩ ↦ ⟨r, List.mem_append_left _ hr, h⟩
    refine ⟨fun h ↦ h1 (A.sub q (toRet h)), firm q h3 ?_, fun w hw h ↦ h4 (hl (hcellR w hw q h))⟩
    rintro ((h | h | ⟨w, hw, h⟩) | ⟨r, hr, h⟩)
    · exact h2 h
    · rw [← Option.not_isSome, h3] at h; cases h
    · exact h4 (hl (hlineR w hw q h))
    · exact h4 ⟨r, List.mem_append_right _ hr, h⟩
  have shared : ∀ q, DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ0 wp T sc.tbs m.dmem q → (m.dmem.get? q).isSome →
      ¬ scratch md (S' + drainFrame) q ∧ ¬ RtMem σ T lines md.dmem q ∧
        ∀ w < T, ¬ InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q := fun q hq hm ↦
    let h := hsh q hq
    clean q h.1 h.2.1 hm h.2.2.2
  -- The call's stack above `drain`'s.
  have onStk : ∀ q, scratchRet m S q → ¬ scratch md (S' + drainFrame) q →
      ¬ scratch md (S' + drainFrame) q ∧ ¬ RtMem σ T lines md.dmem q ∧
        ∀ w < T, ¬ InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q := by
    intro q hr hn
    have hm := mapped hsS.2.2 hr
    refine ⟨hn, firm q hm ?_, fun w hw h ↦ E.scr q (hcellR w hw q h) hr⟩
    rintro ((h | h | ⟨w, hw, h⟩) | h)
    · exact hso q hr h
    · rw [← Option.not_isSome, hm] at h; cases h
    · exact E.scr q (hlineR w hw q h) hr
    · exact (E.given q h).1 hr
  have got : ∀ q, ¬ GotApart q 1 → ¬ scratch md (S' + drainFrame) q ∧ ¬ RtMem σ T lines md.dmem q ∧
      ∀ w < T, ¬ InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q := by
    intro q hq
    have hq0 := hq
    unfold GotApart at hq
    simp only [Classical.not_forall, Classical.not_not] at hq
    obtain ⟨l, hl, i, hi, h⟩ := hq
    obtain rfl := one h
    refine ⟨fun h ↦ hgo l hl i hi (A.sub _ (toRet h)), firm _ ((hgs.1 l hl).1.1 i hi) ?_,
      fun w hw h ↦ (hcg w hw).1 l hl i hi h⟩
    rintro ((h | h | ⟨w, hw, h⟩) | h)
    · exact (hgs.1 l hl).2.2 i hi h
    · rw [← Option.not_isSome, (hgs.1 l hl).1.1 i hi] at h; cases h
    · have hpos : 0 < (sc.lines w).2 := by
        rcases Nat.eq_zero_or_pos (sc.lines w).2 with h0 | h0
        · unfold InRange lineBlock at h
          rw [h0] at h
          omega
        · exact h0
      exact hgs.2.1 _ ((htls w hw).2.1 hpos) l hl i hi h
    · exact hq0 (E.given _ h).2
  have hids : ∀ w < T, ∀ q, InRange (sc.tbs w + addrOf workerIdDtpoffLabel) 8 q →
      (m.dmem.get? q).isSome ∧ GotApart q 1 ∧ ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q := fun w hw q hq ↦
    let h := (htls w hw).2.2.2.2.2.1 q (.inl hq)
    ⟨h.1, (hcg w hw).2 q (.inl hq), (htls w hw).2.2.2.2.2.2 q (.inr (.inl hq))⟩
  have hrdi := A.rdi
  have barred := fun q ↦ barred_entry (q := q) (S' := S') (c0 := c0) (stk := stk) (mem := mem) (slot := slot) (priv := priv) (stop := stop) hT2 E L hrdi
  have tlsGot : ∀ q, InRange (gotAddr "__tls_get_addr") 8 q → ¬ GotApart q 1 := fun q hq ↦ gotTls_not_apart hq
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun l hl hne q hq hb ↦ ?_⟩
  · have hId : ∀ (P : Prop), (∀ w < T, InRange (sc.tbs w + addrOf workerIdDtpoffLabel) 8 q → P) →
        Disp.Id (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q → P := by
      rintro P hP (h | ⟨-, w, hw, h⟩)
      · have h : InRange cell 8 q := h
        rw [hcell] at h
        exact hP 0 hT1 h
      · exact hP w hw h
    rcases hq with hq | hq
    rotate_left
    · obtain ⟨hr, hn⟩ := A.slot q (.inr hq)
      obtain ⟨h1, h2, h3⟩ := onStk q hr fun h ↦ hn (toRet h)
      exact ⟨h1, hId _ fun w hw h ↦ (hsh q (.inr (.inl ⟨w, hw, .inr h⟩))).1 hr, h2, h3⟩
    rcases barred q hq with ⟨b, hb, hin, hr⟩ | hq | hq
    · obtain ⟨h1, h2, h3⟩ := shared q hr (mapped (hla.2.2 b hb).1 hin)
      exact ⟨h1, hId _ fun w hw h ↦ (hids w hw q h).2.2 b hb hin, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := got q (tlsGot q hq)
      exact ⟨h1, hId _ fun w hw h ↦ tlsGot q hq (hids w hw q h).2.1, h2, h3⟩
    · obtain ⟨h1, h2, h3⟩ := shared q (.inr (.inr ⟨hT2, hq⟩)) (hsm q (.inl hq))
      exact ⟨h1, hId _ fun w hw h ↦ hsa.1 q hq w hw h, h2, h3⟩
  · rcases hq with (hq | hq | hq) | hq | hq | ⟨w, hw, hq⟩ | hq | hq | ⟨-, hq⟩ | hq
    · refine shared q (.inl (.inr (.inl hq))) ?_
      have h : InRange (addrOf topologyLabel) 8 q ∨ InRange (addrOf topologyLabel + 8#64) 8 q ∨
          InRange (addrOf topologyLabel + 16#64) 4 q := by
        unfold InRange topoBytes at *
        bv_omega
      rcases h with h | h | h
      · exact mapped ht0.1 h
      · exact mapped ht8.1 h
      · exact mapped ht16.1 h
    · refine shared q (.inl (.inr (.inr (.inl hq)))) ?_
      have h : InRange (addrOf poolLabel) 8 q ∨ InRange (addrOf poolLabel + 8#64) 4 q := by
        unfold InRange poolStaticBytes at *
        bv_omega
      rcases h with h | h
      · exact mapped hp0.1 h
      · exact mapped hp8.1 h
    · exact shared q (.inl (.inr (.inr (.inr (.inl hq))))) (mapped hcw.1 hq)
    · obtain ⟨h1, h2, h3, h4⟩ := E.vt q hq
      exact clean q h3 h2 h1 h4
    · exact shared q (.inl (.inr (.inr (.inr (.inr hq))))) (mapped hnp.1 hq)
    · exact shared q (.inr (.inl ⟨w, hw, .inr hq⟩)) (hids w hw q hq).1
    · obtain ⟨hr, hn⟩ := ret A.stack hq
      exact onStk q (A.sub q hr) hn
    · exact got q hq
    · have h := hwi hT2 q hq
      refine clean q h.1 h.2.1 (hsm q (.inr hq)) ?_
      rintro ⟨r, hr, hin⟩
      rcases List.mem_append.1 hr with hr | hr
      · exact h.2.2.2.1 ⟨r, hr, hin⟩
      · exact E.ro hT2 q hq ⟨r, hr, hin⟩
    · obtain ⟨hr, hn⟩ := A.slot q (.inl hq)
      exact onStk q hr fun h ↦ hn (toRet h)
  · have hng : ¬ GotApart q 1 := fun h ↦ by
      refine h l hl (q - gotAddr l).toNat hq ?_
      rw [at_off]
      exact self q
    rcases hb with hb | hb
    rotate_left
    · refine hgo l hl (q - gotAddr l).toNat hq ?_
      rw [at_off]
      exact (A.slot q (.inr hb)).1
    rcases barred q hb with ⟨b, -, -, hr⟩ | h | h
    · exact hng (hsh q hr).2.2.1
    · exact got_disjoint hgs hl (by simp [runtimeSyms]) hne hq h
    · exact hng (hsh q (.inr (.inr ⟨hT2, h⟩))).2.2.1

/-- **The site's slots stay as they are during the dispatch** (`Disp.SlotsOk`): they are the call's stack above `drain`'s. -/
theorem slotsOk_of_since [Kraken.Labels] {rt : Runtime} {S S' T : Nat} {σ0 σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
    {rs : List (BitVec 64 × Nat)} {m md : MachineData} {job : Job} {lines : Nat → BitVec 64 × Nat} {c0 : Nat} {stk : Nat → BitVec 64}
    {mem : DataMem} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} (hT2 : 2 ≤ T)
    (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m) (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem)
    (A : SiteOn m md S S' pool slot priv) (hk : Kept m.dmem md.dmem) :
    (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem).SlotsOk := by
  obtain ⟨hsS, -, -, hso, -, hgo⟩ := E.rt
  have hsh := E.shared.2.2.2.1
  have hcellR : ∀ w < T, ∀ q, InRange (scratchCell (sc.tbs w) sc.off) scratchCellBytes q → InRegions (sc.regions T) q := fun w hw q hq ↦
    ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_self⟩, hq⟩
  have hlineR : ∀ w < T, ∀ q, InRange (lineBlock (sc.lines w)).1 (lineBlock (sc.lines w)).2 q → InRegions (sc.regions T) q :=
    fun w hw q hq ↦ ⟨_, List.mem_flatMap.2 ⟨w, List.mem_range.2 hw, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩
  intro q hq
  obtain ⟨hr, hn⟩ := A.slot q hq
  have hm := BarFix.mapped hsS.2.2 hr
  have hl : ¬ Loose σ0 T sc.lines rs m.dmem q := by
    rintro ((h | h | ⟨w, hw, h⟩) | h)
    · exact hso q hr h
    · rw [← Option.not_isSome, hm] at h; cases h
    · exact E.scr q (hlineR w hw q h) hr
    · exact (E.given q h).1 hr
  have hg : GotApart q 1 := fun l hsym i hi h ↦ by
    obtain rfl := BarFix.one h
    exact hgo l hsym i hi hr
  have hpb : ¬ PoolBytes σ0 T pool wp cell sc.tbs m.dmem q := fun h ↦ (hsh q h).1 hr
  obtain ⟨h1, h2⟩ := free_byte (S' := S') (c0 := c0) (stk := stk) (mem := mem) (slot := slot) (priv := fun _ ↦ False) (stop := stop)
    hT2 E L A.rdi hpb hg not_false
  refine ⟨hk q hm, hn, h2, fun h ↦ h1 (.inl h), ⟨fun h ↦ hl (L.own q h), hg, fun w hw h ↦ ?_⟩, ?_, fun h ↦ (E.vt q h).2.2.1 hr,
    fun h ↦ hpb (.inl (.inr (.inr (.inr (.inr h))))),
    fun h ↦ (E.shared.2.2.2.2.1 hT2 q h).1 hr⟩
  · exact h.elim (fun h ↦ E.scr q (hcellR w hw q h) hr) fun h ↦ hl (L.lines w hw q h)
  · rintro (h | h | h)
    · exact hpb (.inl (.inr (.inl h)))
    · exact hpb (.inl (.inr (.inr (.inl h))))
    · exact hpb (.inl (.inr (.inr (.inr (.inl h)))))

#guard_axioms CallSince.trans
#guard_axioms CallSince.write
#guard_axioms CallSince.call
#guard_axioms CallSince.dispatch
#guard_axioms barFix_of_since
#guard_axioms slotsOk_of_since
#guard_axioms free_byte
#guard_axioms free_write

end

end ProverAsm.Runtime

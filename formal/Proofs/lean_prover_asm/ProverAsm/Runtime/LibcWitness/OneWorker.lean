module

public import Bridge.ProverAsm.Statement.Runtime.Machine
public import ProverAsm.Runtime.LibcWitness.Common
public import ProverAsm.Runtime.LibcWitness.Confine
public import ProverAsm.Runtime.LibcWitness.Steps
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.Hole
public import Elf.X64.Frame

/-!
# A host that runs one worker runs the pool's machine

`claim_run`: a job that is safe on the pool's machine (`Safe`), for any invariant, any end and any number of workers,
runs on a host with one worker that makes one claim of all the tasks: the host's own steps reach the claim's return, in a
memory that meets the job's end, or a stop entry. Each move of the machine is a run of the host (`segEnd_run`): an
instruction is the host's instruction, and a library call taken as one step is the host's library's run (`LibOk`).

What the machine's text leaves to the reader is proved here for such a host: the bytes that no claim may write (each
worker's number, `drain`'s return address) are as at the entry when the claim returns. Two facts give it: a confined
instruction changes only its write set (`step1In_frame`), and memory says what the runtime owns (`LibOk.own`), so no
state of the runtime that a proof names at a library call can own such a byte (`Tr`).
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 ProverAsm.Runtime

public section

/-- **What the host's library gives**, for the runtime `rt` and the dispatcher's block of thread-local storage `tb`: each
function's contract at every stack, a runtime whose memory says what it owns, and a program of plain instructions. -/
structure LibOk [Host] (rt : Runtime) (tb : BitVec 64) (Op : MachineData → MachineData → Prop) : Prop where
  prog : Host.prog.all plain = true
  df : DfKept
  own : ∀ σ σ' d, rt.Inv σ d → rt.Inv σ' d → ∀ q, σ.own q → σ'.own q
  memcpy : ∀ S, MemcpySpec S
  memmove : ∀ S, MemmoveSpec S
  memset : ∀ S, MemsetSpec S
  bcmp : ∀ S, BcmpSpec S
  calloc : ∀ S, CallocSpec rt S
  tls : ∀ S, TlsGetAddrSpec rt S tb
  plt : PltJmp "__tls_get_addr"
  cxa : ∀ S, CxaThreadAtexitSpec rt S
  memalign : ∀ S, PosixMemalignSpec rt S
  malloc : ∀ S, MallocSpec rt S
  free : ∀ S, FreeSpec rt S
  realloc : ∀ S, ReallocSpec rt S
  futexWake : ∀ S, FutexWakeSpec S
  /-- `Once::call` on the word INCOMPLETE runs to the closure's entry, the word RUNNING; `Op` is what the open call needs. -/
  onceBegin : ∀ (S : Nat) (σ : RtState) (f : Int64) (m : MachineData), OncePre rt S σ f m → WordAt m.dmem (reg m .rdi) 4 3 →
    Eventually (step1 Host.exe) (fun st ↦ ∃ m1, st = ⟨m1, f⟩ ∧ OnceCallback rt S σ m m1 ∧ WordAt m1.dmem (reg m .rdi) 4 1 ∧ Op m m1)
      ⟨m, Kraken.label! onceCallLabel⟩
  /-- The closure's return in an open call runs to `Once::call`'s, the word COMPLETE. -/
  onceEnd : ∀ m m1 m2 : MachineData, Op m m1 → rspOf m2 = rspOf m1 + 8#64 →
    (∀ g, calleeSaved g = true → m2.regs.get64 g = m1.regs.get64 g) →
    (∀ p, InRange (rspOf m1) ((rspOf m - rspOf m1).toNat + 8) p → m2.dmem.get? p = m1.dmem.get? p) →
    Mapped m2.dmem (reg m .rdi) 4 →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      (∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g) ∧ st.data.df = m2.df ∧
      st.data.dmem = put4 m2.dmem (reg m .rdi) 0) ⟨m2, retOf m1⟩
  onceDone : ∀ (S : Nat) (σ : RtState) (f : Int64) (m : MachineData), OncePre rt S σ f m → WordAt m.dmem (reg m .rdi) 4 0 →
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ st.data.dmem = m.dmem ∧
      Saved m st.data) ⟨m, Kraken.label! onceCallLabel⟩

/-- The library is the same whatever states a claim's calls may start from. -/
theorem LibOk.at [Host] {rt : Runtime} {tb : BitVec 64} {Op : MachineData → MachineData → Prop} (L : LibOk rt tb Op) (σ₀ : RtState) :
    LibOk (rt.at σ₀) tb Op where
  prog := L.prog
  df := L.df
  own := L.own
  memcpy := L.memcpy
  memmove := L.memmove
  memset := L.memset
  bcmp := L.bcmp
  calloc := L.calloc
  tls := L.tls
  plt := L.plt
  cxa := L.cxa
  memalign := L.memalign
  malloc := L.malloc
  free := L.free
  realloc := L.realloc
  futexWake := L.futexWake
  onceBegin := L.onceBegin
  onceEnd := L.onceEnd
  onceDone := L.onceDone

/-- **What a segment keeps**, from its start's memory `d0`: the runtime is in place and owns no byte of `Q`, `Q` is mapped,
and the bytes `K` are as they were. -/
structure Tr (rt : Runtime) (Q K : BitVec 64 → Prop) (d0 d : DataMem) : Prop where
  inv : ∃ σ, rt.Inv σ d ∧ ∀ q, Q q → ¬ σ.own q
  map : ∀ q, Q q → (d.get? q).isSome
  keep : ∀ q, K q → d.get? q = d0.get? q

section
variable {rt : Runtime} {Q K W : BitVec 64 → Prop} {d0 d d' : DataMem}

theorem not_none_of_some {o : Option UInt8} (h : o.isSome) : ¬ o.isNone := by
  cases o <;> simp at h ⊢

/-- The program's own writes, into bytes of `Q` that are not in `K`. -/
theorem Tr.fr (hW : ∀ q, W q → Q q ∧ ¬ K q) (h : Tr rt Q K d0 d) (hf : Fr W d d') : Tr rt Q K d0 d' := by
  obtain ⟨σ, hi, ho⟩ := h.inv
  exact ⟨⟨σ, rt.inv_frame σ _ _ hi fun p hp => hf.1 p fun hw => ho p (hW p hw).1 hp, ho⟩,
    fun q hq => hf.2 q (h.map q hq), fun q hq => (hf.1 q fun hw => (hW q hw).2 hq).trans (h.keep q hq)⟩

section
variable [Host] {tb : BitVec 64} {Op : MachineData → MachineData → Prop} {S : Nat} {σ σ' : RtState} {m m' : MachineData} {G Rel : BitVec 64 → Prop}

theorem LibOk.not_own (L : LibOk rt tb Op) (h : Tr rt Q K d0 d) (hi : rt.Inv σ d) {q : BitVec 64} (hq : Q q) :
    ¬ σ.own q := fun ho =>
  let ⟨σ₁, h1, h2⟩ := h.inv
  h2 q hq (L.own σ σ₁ d hi h1 q ho)

/-- A runtime call changes no byte of `K`. -/
theorem LibOk.keep_call (L : LibOk rt tb Op) (hW : ∀ q, W q → Q q ∧ ¬ K q) (hK : ∀ q, K q → Q q) (h : Tr rt Q K d0 m.dmem)
    (hi : rt.Inv σ m.dmem) (hp : RtPostRel rt S σ σ' G Rel m m') (hs : ∀ q, scratch m S q → W q) (hG : ∀ q, G q → W q)
    {q : BitVec 64} (hq : K q) : m'.dmem.get? q = d0.get? q := by
  refine (hp.2.2.2.1 q ?_).trans (h.keep q hq)
  rintro (ho | ho | ho | ho)
  · exact L.not_own h hi (hK q hq) ho
  · exact (hW q (hs q ho)).2 hq
  · exact (hW q (hG q ho)).2 hq
  · exact not_none_of_some (h.map q (hK q hq)) ho

/-- A runtime call that releases nothing and is given nothing. -/
theorem LibOk.call (L : LibOk rt tb Op) (hW : ∀ q, W q → Q q ∧ ¬ K q) (hK : ∀ q, K q → Q q) (h : Tr rt Q K d0 m.dmem)
    (hi : rt.Inv σ m.dmem) (hp : RtPost rt S σ σ' G m m') (hs : ∀ q, scratch m S q → W q) (hG : ∀ q, G q → W q)
    (hn : NoGift σ σ' m) : Tr rt Q K d0 m'.dmem := by
  refine ⟨⟨σ', hp.2.1, fun q hq ho => ?_⟩, fun q hq => ?_, fun q hq => L.keep_call hW hK h hi hp hs hG hq⟩
  · exact (hn q ho).elim (L.not_own h hi hq) (not_none_of_some (h.map q hq))
  · exact hp.1.2 q (fun hr => hr.elim (L.not_own h hi hq) id) (h.map q hq)

/-- A call with no bytes given gives nothing. -/
theorem noGift_of_post (hp : RtPost rt S σ σ' (fun _ ↦ False) m m') : NoGift σ σ' m :=
  fun p ho => (hp.2.2.2.2.1 p ho).imp_right fun h => h.elim id False.elim

variable {Rd Wr : BitVec 64 → Prop} {st : MachineState} {post : MachineState → Prop}

omit [Host] in
/-- Memory after a function that writes `D` and its stack. -/
theorem fr_upToScratch {D : BitVec 64 → Prop} {d₁ : DataMem} (h1 : SameOutside m.dmem d₁ D)
    (h2 : SameOutside d₁ m'.dmem (scratch m S)) (hk : Kept m.dmem m'.dmem) (hD : ∀ q, D q ∨ scratch m S q → W q) :
    Fr W m.dmem m'.dmem :=
  ⟨fun p hp => (h2 p fun hs => hp (hD p (.inr hs))).trans (h1 p fun hs => hp (hD p (.inl hs))), hk⟩

/-- A call of `memcpy`, `memmove`, `memset` or `bcmp` is the library's run. -/
theorem LibOk.mem (L : LibOk rt tb Op) (hW : ∀ q, W q → Q q ∧ ¬ K q) (hWr : ∀ q, Wr q → W q)
    (h : MemCallIn rt Rd Wr st post) (t : Tr rt Q K d0 st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ post st' ∧ Tr rt Q K d0 st'.data.dmem) st := by
  rcases h with ⟨S, -, hpc, hpre, hstk, hdf, -, hw, hpost⟩ | ⟨S, -, hpc, hpre, hdf, -, hw, hpost⟩ |
    ⟨S, -, hpc, hpre, hstk, hdf, -, hw, hpost⟩ | ⟨S, -, hpc, hpre, hdf, -, hw, hpost⟩
  · refine (Spec.apply (L.memcpy S) hpc ⟨hpre, hstk, hdf⟩).mono fun st' h => ⟨hpost st' h, ?_⟩
    obtain ⟨-, -, ⟨⟨d₁, hq, hs⟩, hk⟩, -⟩ := h
    exact t.fr hW (fr_upToScratch hq.2.2.1 hs hk fun q hq => hWr q (hw q hq))
  · refine (Spec.apply (L.memmove S) hpc ⟨hpre, hdf⟩).mono fun st' h => ⟨hpost st' h, ?_⟩
    obtain ⟨-, -, ⟨⟨d₁, hq, hs⟩, hk⟩, -⟩ := h
    exact t.fr hW (fr_upToScratch hq.2.2.1 hs hk fun q hq => hWr q (hw q hq))
  · refine (Spec.apply (L.memset S) hpc ⟨hpre, hstk, hdf⟩).mono fun st' h => ⟨hpost st' h, ?_⟩
    obtain ⟨-, -, ⟨⟨d₁, hq, hs⟩, hk⟩, -⟩ := h
    exact t.fr hW (fr_upToScratch hq.2.2.1 hs hk fun q hq => hWr q (hw q hq))
  · refine ((Spec.apply (L.bcmp S) hpc hpre).dfKept L.df).mono fun st' ⟨⟨h1, h2, h3⟩, h4⟩ =>
      ⟨hpost st' ⟨h1, h2, h3, h4.trans hdf⟩, t.fr hW ⟨fun p hp => h3.2.1 p fun hs => hp (hWr p (hw p hs)), h3.2.2.2⟩⟩

/-- A step inside a segment. -/
theorem LibOk.step0 (L : LibOk rt tb Op) (hW : ∀ q, W q → Q q ∧ ¬ K q) (hWr : ∀ q, Wr q → W q)
    (h : RunStepIn Host.exe rt Rd Wr st post) (t : Tr rt Q K d0 st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ post st' ∧ Tr rt Q K d0 st'.data.dmem) st := by
  rcases h with h | h
  · refine .step _ _ (step1In_frame L.prog h) fun st' ⟨h1, h2⟩ => .done _ ⟨h1, t.fr hW ⟨fun p hp => h2.1 p fun hw => hp (hWr p hw), h2.2⟩⟩
  · exact L.mem hW hWr h t

/-- A call of the runtime taken as one step is the library's run. -/
theorem LibOk.rtStep (L : LibOk rt tb Op) (hW : ∀ q, W q → Q q ∧ ¬ K q) (hK : ∀ q, K q → Q q) (hWr : ∀ q, Wr q → W q)
    (h : RtCallIn rt tb Rd Wr st post) (t : Tr rt Q K d0 st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ post st' ∧ Tr rt Q K d0 st'.data.dmem) st := by
  rcases h with ⟨S, σ, -, hpc, hpre, hmap, hnw, hdf, -, hw, hpost⟩ | ⟨S, σ, -, hpc, hpre, hdf, hrw, hpost⟩ |
    ⟨S, σ, -, hpc, hpre, hdf, hrw, hout, hpost⟩ | ⟨S, σ, -, hpc, hpre, hpos, hdf, hrw, hpost⟩ |
    ⟨S, σ, -, hpc, hpre, hpos, hdf, hrw, hpost⟩
  · obtain ⟨m, pc⟩ := st
    dsimp only at hpc hpre hmap hnw hdf hw hpost t
    subst hpc
    refine Eventually.bind (L.plt m (hpre.2.2.2.2.1.1 _ (by simp [runtimeSyms])).1) fun st e => ?_
    subst e
    refine (L.tls S σ m ⟨hpre, hmap, hnw, hdf⟩).mono fun st' h => ⟨hpost st' h, ?_⟩
    obtain ⟨-, -, ⟨σ', hp, -⟩, -⟩ := h
    exact L.call hW hK t hpre.2.1 hp (fun q hq => hWr q (hw q (scratch_scratchRet hq))) (fun _ h => h.elim)
      (noGift_of_post hp)
  · refine (Spec.apply (L.cxa S σ) hpc ⟨hpre, hdf⟩).mono fun st' h => ⟨hpost st' h, ?_⟩
    obtain ⟨-, -, ⟨σ', hp, -⟩, -⟩ := h
    exact L.call hW hK t hpre.2.1 hp (fun q hq => hWr q (hrw q (scratch_scratchRet hq)).2) (fun _ h => h.elim)
      (noGift_of_post hp)
  · refine (Spec.apply (L.memalign S σ) hpc ⟨hpre, hdf⟩).mono fun st' h => ⟨hpost st' h, ?_⟩
    obtain ⟨-, -, ⟨σ', hc, -⟩, -⟩ := h
    have hs : ∀ q, scratch st.data S q → W q := fun q hq => hWr q (hrw q (scratch_scratchRet hq)).2
    rcases hc with ⟨-, q, hp, hn, -⟩ | ⟨-, hp, -⟩
    · exact L.call hW hK t hpre.1.2.1 hp hs (fun q hq => hWr q (hout q hq)) hn
    · exact L.call hW hK t hpre.1.2.1 hp hs (fun _ h => h.elim) (noGift_of_post hp)
  · refine (Spec.apply (L.malloc S σ) hpc ⟨hpre, hpos, hdf⟩).mono fun st' h => ⟨hpost st' h, ?_⟩
    obtain ⟨-, -, ⟨σ', hp, -⟩, -⟩ := h
    exact L.call hW hK t hpre.2.1 hp (fun q hq => hWr q (hrw q (scratch_scratchRet hq)).2) (fun _ h => h.elim)
      (noGift_of_post hp)
  · refine (Spec.apply (L.calloc S σ) hpc ⟨hpre, hpos, hdf⟩).mono fun st' h => ⟨hpost st' h, ?_⟩
    obtain ⟨-, -, ⟨σ', ⟨hp, -⟩, -⟩, -⟩ := h
    exact L.call hW hK t hpre.2.1 hp (fun q hq => hWr q (hrw q (scratch_scratchRet hq)).2) (fun _ h => h.elim)
      (noGift_of_post hp)

/-- A run inside a segment. -/
theorem LibOk.run (L : LibOk rt tb Op) (hW : ∀ q, Wr q → Q q ∧ ¬ K q)
    (h : Eventually (RunStepIn Host.exe rt Rd Wr) post st) (t : Tr rt Q K d0 st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ post st' ∧ Tr rt Q K d0 st'.data.dmem) st := by
  induction h with
  | done _ h => exact .done _ ⟨h, t⟩
  | step _ mid h _ ih => exact (L.step0 hW (fun _ h => h) h t).bind fun st' ⟨h1, h2⟩ => ih st' h1 h2

/-- **The end of a segment is a run of the host** that changes no byte of `K`, for a claim that has no other one to wait
for (`hno`). -/
theorem LibOk.segEnd (L : LibOk rt tb Op) (hW : ∀ q, Wr q → Q q ∧ ¬ K q) (hK : ∀ q, K q → Q q) {oR oW held Sh : BitVec 64 → Prop}
    (hSh : ∀ q, Sh q → Q q ∧ ¬ K q) (hno : ∀ a, ¬ held a) {on : Option OnceRun} (hop : ∀ o, on = some o → Op o.m o.m1)
    {G : (BitVec 64 → Prop) → Option OnceRun → MachineState → Prop}
    (h : SegEnd Host.exe rt tb on Rd Wr oR oW held Sh st G) (t : Tr rt Q K d0 st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ fr on', G fr on' st' ∧ (∀ o, on' = some o → Op o.m o.m1) ∧
      ∀ q, K q → st'.data.dmem.get? q = d0.get? q) st := by
  rcases h with h | ⟨a, -, haS, hat, ⟨-, h⟩ | h⟩ | h | h | h | ⟨-, hwd, -, h⟩ | ⟨o, ho, hwd, -, h⟩ | ⟨-, h⟩ | ⟨-, h, -⟩
  · exact .done _ ⟨_, _, h, hop, t.keep⟩
  · refine .step _ _ (atomicAt_frame L.prog hat h) fun st' ⟨h1, b, hb, h2⟩ => .done _ ⟨_, _, h1, hop, fun q hq => ?_⟩
    obtain rfl := List.mem_singleton.mp hb
    exact (h2 q fun hr => (hSh q (haS q hr).1).2 hq).trans (t.keep q hq)
  · exact .step _ _ (step1In_frame L.prog h) fun st' ⟨h1, h2⟩ => .done _ ⟨_, _, h1, hop, (t.fr hW h2).keep⟩
  · obtain ⟨S, σ, n, -, hpc, hpre, hdf, hrw, hpost⟩ := h
    have hs : ∀ q, scratch st.data S q → Wr q := fun q hq => (hrw q (.inl (scratch_scratchRet hq))).2
    refine (Spec.apply (L.free S σ n) hpc ⟨hpre, hdf⟩).mono fun st' h => ⟨_, _, hpost st' h, hop, fun q hq => ?_⟩
    obtain ⟨-, -, ⟨σ', hc, -⟩, -⟩ := h
    rcases hc with ⟨-, hp, -⟩ | ⟨h0, hp, -⟩
    · exact L.keep_call hW hK t hpre.1.2.1 hp hs (fun _ h => h.elim) hq
    · exact L.keep_call hW hK t hpre.1.2.1 hp hs (fun q hq => (hrw q (.inr ⟨h0, hq⟩)).2) hq
  · obtain ⟨S, σ, n0, -, hpc, hpre, hl, hmp, hnw, hns, hpos, hdf, hrw, hpost⟩ := h
    have hs : ∀ q, scratch st.data S q → Wr q := fun q hq => (hrw q (.inl (scratch_scratchRet hq))).2
    refine (Spec.apply (L.realloc S σ n0) hpc ⟨hpre, hl, hmp, hnw, hns, hpos, hdf⟩).mono fun st' h =>
      ⟨_, _, hpost st' h, hop, fun q hq => ?_⟩
    obtain ⟨-, -, ⟨σ', hc, -⟩, -⟩ := h
    rcases hc with ⟨-, hp, -⟩ | ⟨-, hp, -⟩
    · exact L.keep_call hW hK t hpre.2.1 hp hs (fun _ h => h.elim) hq
    · exact L.keep_call hW hK t hpre.2.1 hp hs (fun q hq => (hrw q (.inr hq)).2) hq

  · exact (L.rtStep hW hK (fun _ h => h) h t).mono fun st' ⟨h1, h2⟩ => ⟨_, _, h1, hop, h2.keep⟩
  · obtain ⟨S, σ, f, hpc, ⟨-, hpre⟩, h3, -, hw, hpost⟩ := h
    obtain ⟨m, pc⟩ := st
    dsimp only at hpc hpre h3 hw hpost hwd t
    subst hpc
    refine (L.onceBegin S σ f m hpre h3).mono ?_
    rintro _ ⟨m1, rfl, hcb, h1, hO⟩
    refine ⟨_, _, hpost m1 hcb (.inl h1), fun o e => by obtain rfl := Option.some.inj e; exact hO, fun q hq => ?_⟩
    refine (hcb.2.2.2.2.2.1 q fun hr => ?_).trans (t.keep q hq)
    rcases hr with hr | hr
    · exact (hW q (hw q (scratch_mono' hpre.1.1 (Nat.le_add_left _ _) hr))).2 hq
    · exact (hSh q (hwd q hr).1).2 hq
  · obtain ⟨hpc, hr, hs, hdf, hf, hw, -, -, hpost⟩ := h
    obtain ⟨m2, pc⟩ := st
    dsimp only at hpc hr hs hdf hf hw hpost t
    subst hpc
    have hwm : Mapped m2.dmem (reg o.m .rdi) 4 := hw.elim (fun h => h.1) fun h => h.1
    refine (L.onceEnd o.m o.m1 m2 (hop o ho) hr hs hf hwm).mono fun st' ⟨e1, e2, e3, e4, e5⟩ => ⟨_, _, hpost st' e1 e2 e3 (e4.trans hdf) ?_ ?_ ?_ ?_,
      (fun _ e => nomatch e), fun q hq => ?_⟩
    · rw [e5]; exact put4_kept _ _ _
    · exact HoleKept.of_sameOutside (R := InRange (reg o.m .rdi) 4) (fun p h => by rw [e5]; exact put4_out h) fun p h => hwm.isSome_of_inRange h
    · rw [e5]; exact put4_word _ _ (by decide)
    · intro p h
      rw [e5]; exact put4_out fun h' => h (.inl h')
    · rw [e5]
      exact (put4_out fun h => (hSh q (hwd q h).1).2 hq).trans (t.keep q hq)
  · obtain ⟨S, σ, f, hpc, ⟨-, hpre⟩, h0, -, -, hpost⟩ := h
    obtain ⟨m, pc⟩ := st
    dsimp only at hpc hpre h0 hpost t
    subst hpc
    refine ((L.onceDone S σ f m hpre h0).dfKept L.df).mono fun st' ⟨⟨e1, e2, e3, e4⟩, e5⟩ => ⟨_, _, hpost st' ⟨e1, e2, e4.1, e5.trans hpre.2.1,
      fun p hp => by rw [e3]; exact hp, fun p _ => by rw [e3], fun _ _ hn => by rwa [e3]⟩, hop, fun q hq => by rw [e3]; exact t.keep q hq⟩
  · exact (hno _ h).elim

end

end

/-! ## The machine with one worker -/

/-- The bytes that a claim leaves as they were: the workers' numbers, `drain`'s return address, the dispatch site's slots and the
pool's counts. -/
@[expose] def Kp (D : Disp) (q : BitVec 64) : Prop := 
  D.Id q ∨ InRange (rspOf D.m) 8 q ∨ D.slot q ∨ Counts (reg D.m .rdi) q

/-- The machine at `C` runs worker `0`'s claim `r` and nothing else. -/
structure One (Op : MachineData → MachineData → Prop) (D : Disp) (C : Conf) (r : Running) : Prop where
  thr : C.thr 0 = some r
  opn : ∀ o, r.once = some o → Op o.m o.m1
  oth : ∀ v, v ≠ 0 → C.thr v = none
  mem : r.st.data.dmem = C.mem
  loc : ∀ q, D.Local q ∨ Kp D q → (C.mem.get? q).isSome ∧ ¬ C.gh.rt.own q ∧ ¬ InWords (C.gh.tok 0) q
  keep : ∀ q, Kp D q → C.mem.get? q = D.mem.get? q

/-- The pool's counts are in the `Pool`. -/
theorem counts_in {p q : BitVec 64} (h : Counts p q) : InRange p poolBytes q := by
  unfold Counts poolEntry poolExited at h
  unfold poolBytes
  unfold InRange at *
  bv_omega

/-- `drain`'s caller sees no byte of `Kp` that a claim may write or share. -/
theorem fixed_of_kp [Kraken.Labels] {D : Disp} {q : BitVec 64} (h : Kp D q) : D.Fixed q ∨ D.Barred q := by
  rcases h with (h | ⟨-, w, hw, h⟩) | h | h | h
  · exact .inl (.inl (.inr (.inr h)))
  · exact .inl (.inr (.inr (.inr (.inl ⟨w, hw, h⟩))))
  · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
  · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
  · exact .inr (.inl (.inl (counts_in h)))

/-- The state after worker `0` moved, when no other worker runs. -/
theorem exists_moved {D : Disp} {C : Conf} (ho : ∀ v, v ≠ 0 → C.thr v = none) (x : Option Running) {d d' : DataMem}
    (γ : Ghost) (n : Nat) (hv : D.View d d') : ∃ C' : Conf, C.Moved D 0 x d γ n C' ∧ C'.mem = d' ∧ C'.gh = γ ∧
      C'.next = n ∧ C'.thr 0 = x ∧ ∀ v, v ≠ 0 → C'.thr v = none :=
  ⟨⟨d', γ, n, fun v ↦ if v = 0 then x else none⟩, ⟨rfl, rfl, hv, by simp, fun v hv' =>
    ⟨fun _ => by simp [hv'], fun r hr => by rw [ho v hv'] at hr; cases hr⟩⟩, rfl, rfl, rfl, by simp,
    fun _ hv' => by simp [hv']⟩

/-- What the claim of worker `0`, entered at `m0`, leaves at its return. -/
structure Ended [Kraken.Labels] (D : Disp) (Post : Ghost → DataMem → Prop) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  saved : ∀ g, calleeSaved g = true → st.data.regs.get64 g = m0.regs.get64 g
  df : st.data.df = false
  post : ∃ γ, Post γ st.data.dmem ∧ RtAt D.rt γ.rt st.data.dmem ∧ ∀ q, Kp D q → ¬ γ.rt.own q
  keep : ∀ q, Kp D q → st.data.dmem.get? q = D.mem.get? q
  loc : ∀ q, D.Local q → (st.data.dmem.get? q).isSome

section
variable [Host] {tb : BitVec 64} {Op : MachineData → MachineData → Prop} {D : Disp} {Post : Ghost → DataMem → Prop} {X : Type} {Inv : X → Conf → Prop}
  {fp : X → Conf → Nat → Foot}

/-- **A safe job's claim of all the tasks left runs on the host** to a memory that meets the job's end, or stops. -/
theorem claim_run (L : LibOk D.rt tb Op) (hT : 0 < D.T) (htb : D.tbs 0 = tb) (hs : Safe D Post Inv fp) :
    ∀ (n : Nat) (x : X) (C : Conf) (r : Running), Inv x C → One Op D C r → r.left = n → D.job.tasks ≤ C.next →
      Eventually (step1 Host.exe) (fun st ↦ Ended D Post r.m0 st ∨ D.stop st) r.st := by
  intro n
  induction n with
  | zero =>
    intro x C r hI o hn ht
    obtain ⟨⟨-, h1, h2, h3, h4, -⟩, hC⟩ := hs.ret x C 0 r hI o.thr hn
    have hv : D.View C.mem C.mem := fun q => ⟨fun _ => rfl, fun hq => (o.loc q (.inl hq)).1⟩
    obtain ⟨C', hmv, hm, hgh, hnx, h0, hoth⟩ := exists_moved o.oth none C.gh C.next hv
    obtain ⟨x', hI', -⟩ := hC C' hmv
    have hP := hs.fin x' C' hI' (fun w => by
      by_cases hw : w = 0
      · rw [hw]; exact h0
      · exact hoth w hw) (by rw [hnx]; exact ht) C.mem (by rw [hm]; exact hv) fun q hq => o.keep q (.inl hq)
    exact .done _ (.inl ⟨h1, h2, h3, h4, ⟨_, by rw [o.mem]; exact hP, by rw [o.mem, hgh]; exact (hs.good x C hI).1.1, fun q hq => by rw [hgh]; exact (o.loc q (.inr hq)).2.1⟩, fun q hq => by rw [o.mem]; exact o.keep q hq,
      fun q hq => by rw [o.mem]; exact (o.loc q (.inl hq)).1⟩)
  | succ n ih =>
    intro x C r hI o hn ht
    obtain ⟨hgo, hgt⟩ := hs.good x C hI
    obtain ⟨hmap, hfix, -⟩ := hgt 0 r o.thr
    have hKW : ∀ q, (fp x C 0).wr q → ¬ Kp D q := fun q hq hk =>
      (fixed_of_kp hk).elim (hfix q hq) (hmap q (.inr hq)).2.2.2.1
    have hKS : ∀ q, C.Shared D q → ¬ Kp D q := fun q hq hk => (fixed_of_kp hk).elim hq.2.2.2.2.2 hq.2.2.2.2.1
    let Q : BitVec 64 → Prop := fun q ↦ (fp x C 0).wr q ∨ C.Shared D q ∨ Kp D q
    have hQ : ∀ q, Q q → (C.mem.get? q).isSome ∧ ¬ C.gh.rt.own q := by
      rintro q (hq | hq | hq)
      · have := hmap q (.inr hq)
        exact ⟨by rw [← o.mem]; exact this.1, this.2.1⟩
      · exact ⟨hq.2.1, hq.2.2.1⟩
      · exact ⟨(o.loc q (.inr hq)).1, (o.loc q (.inr hq)).2.1⟩
    have t : Tr D.rt Q (Kp D) r.st.data.dmem r.st.data.dmem :=
      ⟨⟨C.gh.rt, by rw [o.mem]; exact hgo.1.1, fun q hq => (hQ q hq).2⟩, fun q hq => by rw [o.mem]; exact (hQ q hq).1,
        fun _ _ => rfl⟩
    have hmv := hs.move x C 0 r n hI o.thr hn
    rw [htb] at hmv
    refine (L.run (fun q hq => ⟨.inl hq, hKW q hq⟩) hmv t).bind fun st1 h1 => ?_
    rcases h1 with ⟨h1 | h1, t1⟩
    · exact .done _ (.inr h1)
    · refine ((L.at C.gh.rt).segEnd (fun q hq => ⟨.inl hq, hKW q hq⟩) (fun q hq => .inr (.inr hq))
        (fun q hq => ⟨.inr (.inl hq), hKS q hq⟩) (fun a ⟨v, r', o', hv, hr', _⟩ => by rw [o.oth v hv] at hr'; cases hr') o.opn h1 ⟨t1.inv, t1.map, t1.keep⟩).bind fun st2 h2 => ?_
      obtain ⟨fr, on, ⟨γ, hg, -, hC⟩, hop, hk⟩ := h2
      obtain ⟨g1, -, -, g4, g5, g6, -, -⟩ := hg
      have hmp : ∀ q, D.Local q ∨ Kp D q → (st2.data.dmem.get? q).isSome := fun q hq =>
        g1 q (fun h => h.elim (o.loc q hq).2.1 (o.loc q hq).2.2) (by rw [o.mem]; exact (o.loc q hq).1)
      obtain ⟨C', hmv, hm, hgh, hnx, h0, hoth⟩ := exists_moved (D := D) o.oth (some { r with left := n, st := st2, once := on }) γ C.next
        (d := st2.data.dmem) (d' := st2.data.dmem) fun q => ⟨fun _ => rfl, fun hq => hmp q (.inl hq)⟩
      obtain ⟨x', hI', -⟩ := hC C' hmv
      have hsrc : ∀ q, D.Local q ∨ Kp D q →
          ¬ (C.gh.rt.own q ∨ (r.st.data.dmem.get? q).isNone ∨ InWords (C.gh.tok 0) q) := by
        rintro q hq (h | h | h)
        · exact (o.loc q hq).2.1 h
        · exact not_none_of_some (o.loc q hq).1 (by rw [← o.mem]; exact h)
        · exact (o.loc q hq).2.2 h
      refine ih x' C' { r with left := n, st := st2, once := on } hI' ⟨h0, hop, hoth, hm.symm, fun q hq => ?_, fun q hq => ?_⟩ rfl
        (by rw [hnx]; exact ht)
      · rw [hm, hgh]
        refine ⟨hmp q hq, fun h => hsrc q hq (g4 q h), fun ⟨b, hb, hq'⟩ => ?_⟩
        rcases g6 b hb with h | h
        · exact (o.loc q hq).2.2 ⟨b, h, hq'⟩
        · have hl := (hs.good x' C' hI').1.2.1 0 hT b (by rw [hgh]; exact hb)
          rw [hgh] at hl
          exact hsrc q hq (g5 b hl h q hq')
      · rw [hm, hk q hq, o.mem]
        exact o.keep q hq

/-- **The machine from `drain`'s entry, one claim**: the claim of all the tasks by worker `0`, entered at `m0`. -/
theorem machine_run (L : LibOk D.rt tb Op) (hT : 0 < D.T) (htb : D.tbs 0 = tb) (hs : Safe D Post Inv fp)
    (hlt : D.first < D.job.tasks) {m0 : MachineData}
    (hc : ClaimPre D.S D.job D.cell (fun _ ↦ True) (fun _ ↦ False) (fun _ _ ↦ True) ⟨D.first, D.job.tasks, 0⟩ m0)
    (hst : rspOf m0 = D.stk 0) (hid : D.idsOk → WordAt m0.dmem (D.idAt 0) 8 0)
    (hloc : ∀ q, D.Local q ∨ Kp D q → (D.mem.get? q).isSome ∧ ¬ D.σ.own q ∧ ¬ InWords (lineTok (D.lines 0)) q)
    (hm : SameOutside D.mem m0.dmem D.Local) (hk : Kept D.mem m0.dmem)
    (hkp : ∀ q, Kp D q → m0.dmem.get? q = D.mem.get? q) :
    Eventually (step1 Host.exe) (fun st ↦ Ended D Post m0 st ∨ D.stop st) ⟨m0, D.job.entry⟩ := by
  obtain ⟨x, hI⟩ := hs.init ⟨D.mem, ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩, D.first, fun _ ↦ none⟩ rfl rfl rfl
    fun _ => rfl
  have hv : D.View D.mem m0.dmem := fun q => ⟨fun hq => hm q hq, fun hq => hk q (hloc q (.inl hq)).1⟩
  obtain ⟨n, hC⟩ := hs.start x _ ⟨D.first, D.job.tasks, 0⟩ m0 hI rfl ⟨hlt, Nat.le_refl _, hT⟩ rfl hc hst hid hv
  obtain ⟨C', hmv, hm', hgh, hnx, h0, hoth⟩ := exists_moved (D := D)
    (C := ⟨D.mem, ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩, D.first, fun _ ↦ none⟩) (fun _ _ => rfl)
    (some ⟨⟨D.first, D.job.tasks, 0⟩, m0, n, ⟨m0, D.job.entry⟩, none⟩) ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩ D.job.tasks hv
  obtain ⟨x', hI', -⟩ := hC C' hmv
  exact claim_run L hT htb hs n x' C' _ hI' ⟨h0, (fun _ e => nomatch e), hoth, hm'.symm, fun q hq => by
    rw [hm', hgh]; exact ⟨hk q (hloc q hq).1, (hloc q hq).2⟩, fun q hq => by rw [hm']; exact hkp q hq⟩ rfl (by rw [hnx]; exact Nat.le_refl _)

/-- The machine with no task left: the end holds of each view of the entry's memory. -/
theorem machine_none (hs : Safe D Post Inv fp) (hge : D.job.tasks ≤ D.first)
    {M : DataMem} (hv : D.View D.mem M) (hid : ∀ q, D.Id q → M.get? q = D.mem.get? q) : ∃ γ, γ.rt = D.σ ∧ Post γ M := by
  obtain ⟨x, hI⟩ := hs.init ⟨D.mem, ⟨D.σ, fun w ↦ lineTok (D.lines w), fun _ ↦ False⟩, D.first, fun _ ↦ none⟩ rfl rfl rfl
    fun _ => rfl
  exact ⟨_, rfl, hs.fin x _ hI (fun _ => rfl) hge M hv hid⟩

end

end

end ProverAsm.Runtime.LibcWitness

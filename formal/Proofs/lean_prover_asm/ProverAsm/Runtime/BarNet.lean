module

public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.DispatchRt

/-!
# What a job must not read (x86-64)

`free_byte` (`BarFix`) asks that a byte is none of `PoolBytes`, which has the pool's statics too. A claim may read
those: only the pool's memory, the threads' records and the workers' numbers (`PoolNet`) are barred or a worker's own.

- `barred_net`: a barred byte is in the pool's memory or in a thread's record. `free_net`: a byte that is none of
`PoolNet` is not barred and no worker's number.
- `live_net`: a byte of a live block that holds none of the pool's memory is none of `PoolNet`.
-/

namespace ProverAsm.Runtime.BarFix

open NativeRustcX64
open ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- The pool's memory, worker 0's number, the threads' records and the workers' numbers: `PoolBytes` without the
statics. -/
def PoolNet [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (tbs : Nat → BitVec 64) (d : DataMem)
    (q : BitVec 64) : Prop :=
  PoolMem pool wp T d q ∨ InRange cell 8 q ∨ WorkerMem σ wp T tbs d q

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S S' T : Nat} {σ0 σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {rs : List (BitVec 64 × Nat)} {m md : MachineData} {job : Job} {lines : Nat → BitVec 64 × Nat} {c0 : Nat}
      {stk : Nat → BitVec 64}
  {mem : DataMem} {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} {q : BitVec 64} {d : DataMem}

theorem PoolNet.bytes {tbs : Nat → BitVec 64} (h : PoolNet σ T pool wp cell tbs d q) : PoolBytes σ T pool wp cell tbs d
    q :=
  h.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inr (.inr (.inl h))))) .inr

/-- A byte that a dispatch bars is in a block of the pool's, in `__tls_get_addr`'s slot or of a thread's start. -/
theorem barred_net (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) (hrdi : reg md .rdi = pool)
    (hq : Disp.PoolBar (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q) :
    (∃ b ∈ σ0.live, InRange b.1 b.2 q ∧ PoolNet σ0 T pool wp cell sc.tbs m.dmem q) ∨
      InRange (gotAddr "__tls_get_addr") 8 q ∨ StartMem σ0 T sc.tbs q := by
  obtain ⟨-, hpp, -, -, -, -, hlv, -, -⟩ := E.ready.1
  obtain ⟨hpl1, hpl2, hpl3, hpl4⟩ := hlv hT2
  have hwp := (hpp hT2).pool.2.2.2.2.2.2.2.1
  have hwpe : BitVec.ofNat 64 (wordOf md.dmem (pool + BitVec.ofNat 64 poolWorkers) 8) = wp := by
    rw [L.workers, hwp.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hpark : ∀ i < T, WordAt md.dmem (onceAddr wp i) 4 0 → ∀ q,
      InRange (threadOf md.dmem wp i + BitVec.ofNat 64 threadParker) 4 q →
      ∃ b ∈ σ0.live, InRange b.1 b.2 q ∧ PoolNet σ0 T pool wp cell sc.tbs m.dmem q := by
    intro i hi hs q hq
    have hb := sub hq (show threadParker + 4 ≤ threadBytes by decide) (show threadBytes ≤ 2 ^ 32 by decide)
    rcases L.started i hi hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hq hb
      exact ⟨_, (hpl3 i hi h1).1, hb, .inl ⟨hT2, .inr (.inr ⟨i, hi, h1, hq⟩)⟩⟩
    · rw [h2] at hb
      exact ⟨_, (hpl4 i h1 hi).1, hb, .inr (.inr (.inr ⟨hT2, .inl ⟨i, h1, hi, .inl hb⟩⟩))⟩
  have hthr : ∀ i < T, 0 < i → WordAt md.dmem (onceAddr wp i) 4 0 → ∀ q, InRange (threadOf md.dmem wp i) threadBytes q →
      ∃ b ∈ σ0.live, InRange b.1 b.2 q ∧ PoolNet σ0 T pool wp cell sc.tbs m.dmem q := by
    intro i hi h0 hs q hq
    rcases L.started i hi hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2] at hq
      exact ⟨_, (hpl3 i hi h1).1, hq, .inr (.inr (.inl ⟨i, hi, .inl ⟨hT2, h0, h1, hq⟩⟩))⟩
    · rw [h2] at hq
      exact ⟨_, (hpl4 i h1 hi).1, hq, .inr (.inr (.inr ⟨hT2, .inl ⟨i, h1, hi, .inl hq⟩⟩))⟩
  have hwD : Disp.wp (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) = wp := by
    show BitVec.ofNat 64 (wordOf md.dmem (reg md .rdi + BitVec.ofNat 64 poolWorkers) 8) = wp
    rw [hrdi]
    exact hwpe
  unfold Disp.PoolBar at hq
  simp only [hwD, hrdi] at hq
  rcases hq with hq | ⟨-, hq | hq | ⟨i, hi, ho, hq⟩⟩ | ⟨i, hi, h0, ho, hq⟩ | hq | ⟨-, hq⟩
  · exact .inl ⟨_, hpl1, hq, .inl ⟨hT2, .inl hq⟩⟩
  · exact .inl ⟨_, hpl1, hq, .inl ⟨hT2, .inl hq⟩⟩
  · exact .inl ⟨_, hpl2, hq, .inl ⟨hT2, .inr (.inl hq)⟩⟩
  · exact .inl (hpark i hi ho q hq)
  · exact .inl (hthr i hi h0 ho q hq)
  · exact .inr (.inl hq)
  · refine .inr (.inr ?_)
    unfold StartMem at hq ⊢
    rwa [L.threads.2] at hq

/-- **A byte none of `PoolNet`** is not barred, and no worker's number. -/
theorem free_net (hT2 : 2 ≤ T) (E : EntryOk rt S σ0 T pool wp cell sc rs job.vtable m)
    (L : CallSince T pool wp rs σ0 sc.lines m.dmem σ lines md.dmem) (hrdi : reg md .rdi = pool)
    (h1 : ¬ PoolNet σ0 T pool wp cell sc.tbs m.dmem q) (h2 : GotApart q 1) (h3 : ¬ priv q) :
    ¬ Disp.Barred (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q ∧
      ¬ Disp.Id (dispOf rt S' T sc.tbs sc.off job cell σ lines c0 md slot priv stop stk mem) q := by
  refine ⟨fun h ↦ h.elim (fun h ↦ ?_) h3, ?_⟩
  · rcases barred_net hT2 E L hrdi h with ⟨_, _, _, h⟩ | h | h
    · exact h1 h
    · exact gotTls_not_apart h h2
    · exact h1 (.inr (.inr (.inr ⟨hT2, h⟩)))
  · rintro (h | ⟨-, w, hw, h⟩)
    · exact h1 (.inr (.inl h))
    · exact h1 (.inr (.inr (.inl ⟨w, hw, .inr h⟩)))

/-- **A live block that holds none of the pool's memory** and of what a thread's start writes holds none of `PoolNet`.
-/
theorem live_net (hR : PoolReady σ T pool wp cell sc d) (hla : LiveApart σ d) (hT : 0 < T) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live)
    (hp : ∀ q, InRange b.1 b.2 q → ¬ PoolMem pool wp T d q ∧ ¬ (2 ≤ T ∧ LateMem σ T sc.tbs q)) (hq : InRange b.1 b.2 q)
    :
    ¬ PoolNet σ T pool wp cell sc.tbs d q := by
  obtain ⟨-, -, -, htls, hcell, -, hlv, -⟩ := hR.1
  have word : ∀ i < T, ¬ InRange (sc.tbs i + addrOf workerIdDtpoffLabel) 8 q := fun i hi hx ↦
    (htls i hi).2.2.2.2.2.2 _ (.inr (.inl hx)) b hb hq
  rintro (h | h | ⟨i, hi, ⟨hT2, h0, h1, h⟩ | h⟩ | ⟨hT2, h⟩)
  · exact (hp q hq).1 h
  · exact word 0 hT (hcell ▸ h)
  · have hr := ((hlv hT2).2.2.1 i hi h1).1
    have hpk : InRange (threadOf d wp i) threadBytes (threadOf d wp i + BitVec.ofNat 64 threadParker) :=
      sub (k := threadParker) (n := 4) (by simp [InRange]) (by decide) (by decide)
    by_cases he : b = (threadOf d wp i, threadBytes)
    · exact (hp _ (by rw [he]; exact hpk)).1 ⟨hT2, .inr (.inr ⟨i, hi, h1, by simp [InRange, threadOf]⟩)⟩
    · exact live_not_both hla hb hr he hq h
  · exact word i hi h
  · exact (hp q hq).2 ⟨hT2, .inl h⟩

end

end

end ProverAsm.Runtime.BarFix

#guard_axioms ProverAsm.Runtime.BarFix.free_net
#guard_axioms ProverAsm.Runtime.BarFix.live_net

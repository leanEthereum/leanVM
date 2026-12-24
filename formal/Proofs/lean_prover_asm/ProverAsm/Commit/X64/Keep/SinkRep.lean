module

public import ProverAsm.Contract.Commit.MerkleAdmissible
public import ProverAsm.Contract.Commit.MerkleBuilderRep

/-!
# The Merkle sink's representation of the machine's memory

`SinkCodeSteps` relates the machine's memory `M` to the model's state `s` (memory and the claims' states) by
a `Rep` that reads only the job's bytes (`JobByte`). For the Merkle sink (`sinkRep`): the model's state meets
the window's run invariant (`MQ`), and `M` keeps the model's memory mapped and agrees with it on the job's
bytes, up to the model's renaming of the flags' block (`MerkleSame`: the model's steps place it at a fixed
address, the machine's `calloc` anywhere in `Arena`). Given that the job's bytes `J` hold the builder's
header, nodes and counters and the bytes the invariant reads, and that the job's heap `H` holds the flags'
block and reads only the header:

- `sinkRep_init`, `sinkRep_reads`, `sinkRep_final`: `SinkCodeSteps`' `init`, `reads` and `final`;
- `sinkRep_merkle`: the machine's memory itself meets the sink's invariant and represents the model's
  configuration, from the machine's memory as start (`rep_reanchor`), as `apreW_of_call` takes it.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Contract.Commit.Merkle

@[expose] public section

/-- **The Merkle sink's representation**, the window the `wt` tasks from `first0`: the model's state meets
the run invariant (`MQ`), and the machine's memory `M` keeps mapped and agrees on the job's bytes
(`JobByte J H`) with some renaming `d` of the model's memory (`MerkleSame`). -/
def sinkRep (cx : Ctx) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (first0 wt : Nat)
    (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (M : DataMem)
    (s : DataMem × (Claim → MLoc)) : Prop :=
  MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s ∧ ∃ d, MerkleSame p Arena Free d s.1 ∧
    Kept d M ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat}
  {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

/-- `init`: a run invariant's memory represents itself. -/
theorem sinkRep_init {s : DataMem × (Claim → MLoc)}
    (h : MQ cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H s.1 s :=
  ⟨h, s.1, MerkleSame.refl _, kept_refl _, fun _ _ ↦ rfl⟩

/-- `final`: the renaming of the model's memory agrees with the machine's on the job's bytes. -/
theorem sinkRep_final {M : DataMem} {s : DataMem × (Claim → MLoc)}
    (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) :
    ∃ d, MerkleSame p Arena Free d s.1 ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q :=
  let ⟨_, d, hd, _, ha⟩ := h
  ⟨d, hd, ha⟩

/-- **`reads`**: a change outside the job's bytes that keeps memory mapped keeps the representation, the
heap `H` reading only the header (`hHr`), which is the job's (`hJ`). -/
theorem sinkRep_reads (hJ : ∀ q, Hdr p q → J q)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M M' : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s)
    (hk : Kept M M') (hs : ∀ q, JobByte J H M q → M'.get? q = M.get? q) :
    sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M' s := by
  obtain ⟨hq, d, hd, hk0, ha⟩ := h
  have hH : H M' = H M := hHr M M' fun q hq' ↦ hs q (.inl (hJ q hq'))
  refine ⟨hq, d, hd, kept_trans hk0 hk, fun q hb ↦ ?_⟩
  have hb' : JobByte J H M q := by
    rcases hb with hb | ⟨b, hbH, hin⟩
    · exact .inl hb
    · exact .inr ⟨b, hH ▸ hbH, hin⟩
  rw [hs q hb', ha q hb']

/-- **The machine's memory represents the model's configuration**: from a representation, the machine's
memory meets the sink's invariant and represents, from itself as start memory, the configuration the run
invariant gives, every task outside the window at its first step or done and each held by one claim at
most; the job's bytes holding the header, the nodes and counters and the bytes the invariant reads (`hJ`),
the job's heap the flags' block once allocated (`hH`); the builder's layout `hL`, its nodes and counters
off `Free` (`hF`), so that the renaming keeps both (`merkle_invSame`, `rep_of_same`). -/
theorem sinkRep_merkle (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hJ : ∀ q, Hdr p q ∨ InBuilder base uptr N cut q ∨ MerkleRead p units N tabs q → J q)
    (hH : ∀ d, OnceDone p d → (flagsPtr p d, flagsLen p d) ∈ H d)
    (hHr : ∀ d d', (∀ q, Hdr p q → d'.get? q = d.get? q) → H d' = H d) {M : DataMem}
    {s : DataMem × (Claim → MLoc)} (h : sinkRep cx p base units uptr N cut lh tabs Arena Free first0 wt J H M s) :
    MerkleInv p base units uptr N cut lh tabs Arena Free M ∧ ∃ x,
      Rep cx p base uptr N cut M Arena Free first0 (M, s.2) x ∧
      (∀ t, t / wt ≠ first0 / wt → AtStart (x.2 t) ∨ x.2 t = .done) ∧ HoldOne s.2 := by
  obtain ⟨e, ls⟩ := s
  obtain ⟨⟨hi0, d0, x, hR0, hout, h1⟩, d, hd, hk, ha⟩ := h
  have hi : MerkleInv p base units uptr N cut lh tabs Arena Free d :=
    merkle_invSame base units uptr N cut lh tabs e d hd.symm hi0
  have hR := rep_of_same hL hF hd.symm hR0
  have hhdr : ∀ q, Hdr p q → M.get? q = d.get? q := fun q hq ↦ ha q (.inl (hJ q (.inl hq)))
  have hHM : H M = H d := hHr d M hhdr
  have hinv : MerkleInv p base units uptr N cut lh tabs Arena Free M :=
    inv_of_read hi hk fun q hq ↦ ha q (.inl (hJ q (.inr (.inr hq))))
  have hs : ∀ i < mbBytes, M.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ hhdr _ ⟨i, hi, rfl⟩
  have hb : ∀ q, InBuilder base uptr N cut q → M.get? q = d.get? q :=
    fun q hq ↦ ha q (.inl (hJ q (.inr (.inl hq))))
  have hf : OnceDone p d → ∀ i < flagsLen p d,
      M.get? (flagsPtr p d + BitVec.ofNat 64 i) = d.get? (flagsPtr p d + BitVec.ofNat 64 i) := by
    intro ho i hi
    have hmem : (flagsPtr p d, flagsLen p d) ∈ H M := by rw [hHM]; exact hH d ho
    exact ha _ (.inr ⟨_, hmem, Runtime.inRange_add hi⟩)
  exact ⟨hinv, x, rep_reanchor hR hs hb hf, hout, h1⟩

end

end

#guard_axioms sinkRep_reads
#guard_axioms sinkRep_merkle

end ProverAsm.Commit.X64.Keep

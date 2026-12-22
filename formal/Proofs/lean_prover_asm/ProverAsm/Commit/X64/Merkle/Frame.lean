module

public import ProverAsm.Commit.X64.Merkle.Cuts
public import ProverAsm.Commit.X64.Merkle.Run

/-!
# `MerkleBuilder::new`'s frame and entry

The run's outer memory (`Out`): the runtime's memory at the entry and the callees' stack below the frame,
`Sc` bytes, the larger of the runtime's and `keccak_f`'s; its heap part (`Hp`): the outer memory and what was
not data memory at the entry, where the blocks the run allocates lie. `Geo`: the entry's addresses as
numbers. `entry_at`: the entry state is at the entry cut. `stop_leaf`: a walk's leaf at a call of a stop entry
reaches it.

The callees' contracts with the direction flag (`MallocSpecDf`, `CallocSpecDf`): lane B's `MallocSpec` and
`CallocSpec` on `prover-fv/a` (af39fcbd11) state them; on this base they are hypotheses of the end theorem.
-/

namespace ProverAsm.Commit.X64.Merkle

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.Merkle
open ProverX64V3Clmul.Commit.MerkleBuilderNew

@[expose] public section

/-- `malloc(n)` (RDI) with the direction flag clear on entry and return (lane B's `MallocSpec`). -/
def MallocSpecDf [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "malloc") (fun m ↦ RtPre rt S σ m ∧ m.df = false)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)

/-- `calloc(k, n)` (RDI, RSI) with the direction flag clear on entry and return (lane B's `CallocSpec`). -/
def CallocSpecDf [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "calloc") (fun m ↦ RtPre rt S σ m ∧ m.df = false)
    (fun m m' ↦ (let n := (reg m .rdi).toNat * (reg m .rsi).toNat; let p := reg m' .rax
      ∃ σ', Allocated rt S σ σ' m m' p n (MallocAligned n) ∧
        (p ≠ 0 → n < 2 ^ 64 ∧ BytesAt m'.dmem p (List.replicate n 0))) ∧ m'.df = false)

/-- The callees' stack below the frame: the runtime's `Srt` bytes or `keccak_f`'s. -/
def Sc (Srt : Nat) : Nat := max Srt ProverAsm.Statement.Keccak.keccakFStack

/-- The outer memory: the runtime's memory at the entry, the callees' stack below the frame. -/
def Out (Srt : Nat) (σ0 : RtState) (m0 : MachineData) (a : BitVec 64) : Prop :=
  σ0.own a ∨ InRange (rspOf m0 - BitVec.ofNat 64 (608 + Sc Srt)) (Sc Srt) a

/-- The heap part of the frame: the outer memory, and what was not data memory at the entry. -/
def Hp (Srt : Nat) (σ0 : RtState) (m0 : MachineData) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  Out Srt σ0 m0 a ∨ Unm m0 a

/-- The end: `new`'s return, or a stop entry. -/
def Done [Host] (rt : Runtime) (S lanes nl rw dw lw : Nat) (σ0 : RtState) (m0 : MachineData)
    (st : MachineState) : Prop :=
  (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ NewPost rt S σ0 lanes nl rw dw lw m0 st.data) ∨
    AtStop st

end

public section

/-- **A stop leaf**: a walk's leaf at a call of a stop entry, RSP 8 into region 0, reaches the entry. -/
theorem stop_leaf [Host] {k : Nat} (hp : Placed code k) {m0 : MachineData} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 608 Out H c P g st) {S : SState}
    (hm : Match (c.envAt k g st.data) S st'.data) (hrsp : S.reg .rsp = some (.ptr 0 8))
    (h0 : c.rs[0]? = some (17, 616)) {i : Nat} (hpc : st'.pc = Host.addrOf (k + i))
    {cs : List (SBool × Bool)} {S' : SState} {l : Label}
    (hw : run code (jumpTable code) [] i stopS = some [⟨cs, S', .call l (i + 1)⟩])
    (hl : l ∈ stopEntries) : Eventually (step1 Host.exe) AtStop st' := by
  have hb : (c.regions g)[0]? = some (g 17, 616) := by rw [Cut.regions_get, h0]; rfl
  have hbE : (c.envAt k g st.data).regions[0]? = some (g 17, 616) := hb
  have hr : rspOf st'.data = g 17 + 8#64 := by
    rw [rspOf, hm.regs .rsp _ hrsp]
    show (c.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq hbE]
    rfl
  have hnw := hA.wf.noWrap 0 _ _ hbE
  have hk := hm.kept_ro hA.wf
  refine stop_of_run hp hw hl hpc ?_ ?_
  · intro j hj
    rw [hr, BitVec.add_sub_cancel]
    exact hk _ (hA.wf.mapped 0 _ _ hbE j (by omega))
  · rw [hr, BitVec.toNat_add_of_lt (by simp; omega)]
    simp

end

public section

/-- The entry's regions. -/
theorem entry_regions [Host] {k : Nat} {m0 : MachineData} :
    (entry.envAt k (entryG m0 608 gotLabs) m0).regions =
      [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 328), (gotAddr "malloc", 8),
        (gotAddr "calloc", 8), (gotAddr "realloc", 8), (gotAddr "free", 8)] := by
  rfl

/-- `Apart` from the stack, as numbers. -/
theorem apart_stack {m : MachineData} {S : Nat} (hS : S ≤ (rspOf m).toNat) {a : BitVec 64} {n : Nat} :
    Apart a n (rspOf m - BitVec.ofNat 64 S) (S + 8) ↔
      a.toNat + n ≤ (rspOf m).toNat - S ∨ (rspOf m).toNat + 8 ≤ a.toNat := by
  unfold Apart
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega),
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := (rspOf m).isLt; omega)]
  omega

/-- The frame's base, as a number. -/
theorem toNat_base {m : MachineData} (h : 608 ≤ (rspOf m).toNat) :
    (rspOf m - BitVec.ofNat 64 608).toNat = (rspOf m).toNat - 608 := by
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h)]
  rfl

end

end ProverAsm.Commit.X64.Merkle

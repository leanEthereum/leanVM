module

public import ProverAsm.Runtime.MerkleInst

/-!
# The Merkle instance's claim step

The claims' states (`MLoc`, `held`, `l0`), one atomic step of an absorb on memory (`memStep`), the
flags' allocation and claim (`initFlags`, `setFlag`, `claimMem`), a claim's step (`cstep`), the claims'
states the places fix (`Loc`) and the builder's layout the steps need (`Layout`). `Simulates.lean`
proves that `cstep` simulates the model's steps under `Rep`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder LeanVM.Parameters
  LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Commit.X64

@[expose] public section

namespace MerkleInst

open Classical

/-- A claim's state: the place it holds each task at, `none` before it began it. -/
abbrev MLoc := Nat → Option AbsorbPc

/-- A claim holds task `t`. -/
def held (l : MLoc) (t : Nat) : Prop := (l t).isSome

/-- Every claim's first state: no task held. -/
def l0 : Claim → MLoc := fun _ _ ↦ none

/-- The nodes of level `j` from `lo` to `hi`. -/
def levelNodes (j lo hi : Nat) : List (Nat × Nat) := (List.range (hi - lo)).map fun k ↦ (j, lo + k)

/-- The band a climb of `n` nodes of `level` from `first`, `height` levels, writes (`climb_frame`). -/
def climbNodes (level first n height : Nat) : List (Nat × Nat) :=
  (List.range height).flatMap fun e ↦
    levelNodes (level + (e + 1)) (first / 2 ^ (e + 1)) ((first + n) / 2 ^ (e + 1))

/-- Byte `k` of node `(j, i)`: the specification's digest's. -/
def nodeByte (cx : Ctx) (j i k : Nat) : UInt8 := (digestBytes (specNode cx.π cx.word j i)).getD k 0

/-- A node of the tree that memory holds, written with the specification's digest. -/
noncomputable def putNode (cx : Ctx) (base : BitVec 64) (N cut : Nat) (d : DataMem) (ji : Nat × Nat) : DataMem :=
  if InTree N cut ji.1 ji.2 then
    writeBytes d (nodeAddr base N cut ji.1 ji.2) (nodeByte cx ji.1 ji.2) 32
  else d

/-- The nodes of `l` that memory holds, written. -/
noncomputable def putNodes (cx : Ctx) (base : BitVec 64) (N cut : Nat) (d : DataMem) (l : List (Nat × Nat)) :
    DataMem :=
  l.foldl (putNode cx base N cut) d

/-- Unit `u`'s counter of level `j` set to `v` (`lock xadd`'s write). -/
def putUnit (uptr : Nat → BitVec 64) (d : DataMem) (j u v : Nat) : DataMem :=
  writeBytes d (unitAddr uptr j u) (fun k ↦ UInt8.ofNat (v / 256 ^ k)) 8

/-- A climb's first node and height (`complete`): a whole level climbs to the root, else while it
fills batches of `lanes`. -/
def climbArgs (cx : Ctx) (N level first n : Nat) : Nat × Nat :=
  if n = N >>> level then (0, Nat.log2 n) else (first, Nat.log2 (max (n / cx.sh.lanes) 1))

/-- **One atomic step of an absorb, on memory** (`absorbStep`'s shape): the memory after it and where
the absorb is then. The first step (the claim, whose flag `cstep` sets) writes nothing of the builder;
the claimed block's step writes its nodes of the cut (the levels below are the task's scratch), a climb
its band, an arrival its unit's counter, read from memory (a counter memory holds: `InUnits`, so that on
any memory the step writes only the builder's nodes and counters). -/
noncomputable def memStep (cx : Ctx) (base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) :
    AbsorbPc → DataMem → DataMem × AbsorbPc
  | .start first rows, d => (d, .claimed first rows)
  | .claimed first rows, d =>
    (putNodes cx base N cut d (levelNodes cut (first / 2 ^ cut) ((first + rows.length) / 2 ^ cut)),
      if cut = 0 then .node 64 0 first rows.length
      else .node 64 cut (first >>> cut) (rows.length >>> cut))
  | .node 0 _ _ _, d => (d, .done)
  | .node (fuel + 1) level first n, d =>
    (putNodes cx base N cut d (climbNodes level (climbArgs cx N level first n).1 n
        (climbArgs cx N level first n).2),
      if n = N >>> level then .done
      else .arrive fuel (level + (climbArgs cx N level first n).2)
        (first >>> (climbArgs cx N level first n).2) (n >>> (climbArgs cx N level first n).2))
  | .arrive fuel level first n, d =>
    (if InUnits N level (first / min unitNodes (N >>> level)) then
        putUnit uptr d level (first / min unitNodes (N >>> level))
          (wordOf d (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 + n)
      else d,
      if InUnits N level (first / min unitNodes (N >>> level)) ∧
          wordOf d (unitAddr uptr level (first / min unitNodes (N >>> level))) 8 + n =
            min unitNodes (N >>> level) then
        .node fuel level (first - first % min unitNodes (N >>> level)) (min unitNodes (N >>> level))
      else .done)
  | .done, d => (d, .done)

/-- **The flags' allocation** (`OnceLock::get_or_init`'s `initialize`, one step): `G0` zero bytes at
`fa d` (`alloc_zeroed`; the address a function of memory, which the site's `Same` renames), their
address and count in the builder, the `Once` word complete. -/
def initFlags (cx : Ctx) (p : BitVec 64) (fa : DataMem → BitVec 64) (d : DataMem) : DataMem :=
  writeBytes (writeBytes (writeBytes (writeBytes d (fa d) (fun _ ↦ 0) cx.G0)
    (p + BitVec.ofNat 64 mbFlagsPtr) (fun k ↦ UInt8.ofNat ((fa d).toNat / 256 ^ k)) 8)
    (p + BitVec.ofNat 64 mbFlagsLen) (fun k ↦ UInt8.ofNat (cx.G0 / 256 ^ k)) 8)
    (p + BitVec.ofNat 64 mbOnce) (fun _ ↦ 0) 4

/-- Flag `t`'s byte. -/
def flagByte (p : BitVec 64) (d : DataMem) (t : Nat) : UInt8 :=
  (d.get? (flagsPtr p d + BitVec.ofNat 64 t)).getD 0

/-- Flag `t` set (the claim's `xchg`). -/
def setFlag (p : BitVec 64) (d : DataMem) (t : Nat) : DataMem :=
  writeBytes d (flagsPtr p d + BitVec.ofNat 64 t) (fun _ ↦ 1) 1

/-- The claim's memory: the flags allocated unless their `Once` is complete, then flag `t` set. -/
noncomputable def claimMem (cx : Ctx) (p : BitVec 64) (fa : DataMem → BitVec 64) (d : DataMem) (t : Nat) : DataMem :=
  setFlag p (if OnceDone p d then d else initFlags cx p fa d) t

/-- **A claim skips task `t`**: past the tree's blocks, or the flags allocated and the block's flag set, or
the flags allocated but not `G0` bytes of `Arena` (memory that no dispatch reaches: `absorb` asserts the count,
and a block not in `Arena` was not handed out by the dispatch's allocator). The last case keeps the step from
reading or writing a byte outside `Arena` through the flags' pointer, whatever the memory. -/
abbrev Skip (cx : Ctx) (p : BitVec 64) (Arena : BitVec 64 → Prop) (d : DataMem) (t : Nat) : Prop :=
  cx.G0 ≤ t ∨ (OnceDone p d ∧ (flagByte p d t ≠ 0 ∨ ¬ (FlagsIn p Arena d ∧ flagsLen p d = cx.G0)))

/-- **A claim's step of its task `t`**, the same for every claim. Holding `t` at `pc`, `pc`'s step on
memory (`memStep`). Holding nothing: when it skips (`Skip`: past the tree's blocks, or its flag set,
the block done), nothing; else the claim (`claimMem`: the flags allocated if needed, flag `t` set), the
block's first step, after which the claim holds the task `claimed` (`memStep` of `.start` writes nothing).
The claimed block's step (its nodes of the cut) is the next: the `xchg` is an atomic access, after which
other claims step.

The claim is one step although the machine's `get_or_init` and `xchg` are several atomic accesses:
no other claim's step reads or writes flag `t` (a claim steps only its own blocks, `SimulatesL`, and
a tiling gives each block one claim), and while the `Once` word is not complete no block is begun
(`Out`), so no step reads a flag. `MerkleInst/Simulates.lean`'s module doc cites the assembly's
directives. -/
noncomputable def cstep (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (_ : Claim) (t : Nat) (s : DataMem × MLoc) :
    DataMem × MLoc :=
  match s.2 t with
  | some pc =>
    ((memStep cx base uptr N cut pc s.1).1, setLoc s.2 t (some (memStep cx base uptr N cut pc s.1).2))
  | none =>
    if Skip cx p Arena s.1 t then s
    else
      ((memStep cx base uptr N cut (.start (t * 2 ^ cx.sh.b) (cx.rows t)) (claimMem cx p fa s.1 t)).1,
        setLoc s.2 t
          (some (memStep cx base uptr N cut (.start (t * 2 ^ cx.sh.b) (cx.rows t))
            (claimMem cx p fa s.1 t)).2))

/-- **The claims' states the places fix**: a claim holds only its own blocks (from `first`), each at
its place, never at a first step; a task no claim holds stands at a first step or is done. -/
def Loc (first : Nat) (ls : Claim → MLoc) (pcs : Nat → AbsorbPc) : Prop :=
  (∀ c t pc, ls c t = some pc → t ∈ Ctx.claimBlocks first c ∧ pcs t = pc ∧ ¬ AtStart pc) ∧
    ∀ t, (∀ c, ls c t = none) → AtStart (pcs t) ∨ pcs t = .done

/-- **The builder's layout, as the steps need it**: its nodes and counters apart from each other; its
header off them, `Arena` and `Free`; `Arena` (where the flags go) off them. -/
structure Layout (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena Free : BitVec 64 → Prop) : Prop where
  node_apart : ∀ j i j' i', InTree N cut j i → InTree N cut j' i' → (j, i) ≠ (j', i') →
    ∀ k < 32, ¬ InRange (nodeAddr base N cut j' i') 32 (nodeAddr base N cut j i + BitVec.ofNat 64 k)
  unit_apart : ∀ j u j' u', InUnits N j u → InUnits N j' u' → (j, u) ≠ (j', u') →
    ∀ k < 8, ¬ InRange (unitAddr uptr j' u') 8 (unitAddr uptr j u + BitVec.ofNat 64 k)
  node_unit : ∀ j i j' u, InTree N cut j i → InUnits N j' u →
    ∀ k < 32, ¬ InRange (unitAddr uptr j' u) 8 (nodeAddr base N cut j i + BitVec.ofNat 64 k)
  unit_node : ∀ j i j' u, InTree N cut j i → InUnits N j' u →
    ∀ k < 8, ¬ InRange (nodeAddr base N cut j i) 32 (unitAddr uptr j' u + BitVec.ofNat 64 k)
  hdr : ∀ i < mbBytes, ¬ InBuilder base uptr N cut (p + BitVec.ofNat 64 i) ∧
    ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i)
  arena : ∀ q, Arena q → ¬ InBuilder base uptr N cut q

/-- An `if` on a byte's offset that `InRange` rules out. -/
theorem ite_not_inRange {α : Type} {a q : BitVec 64} {n : Nat} (h : ¬ InRange a n q) (x y : α) :
    (if (q - a).toNat < n then x else y) = y := ite_eq_right h

/-- The instance's representation. -/
abbrev Rep (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem)
    (Arena Free : BitVec 64 → Prop) (first : Nat) :=
  RepL cx p base uptr N cut d0 Arena Free (Out cx p d0) OutFlags (Loc first)

/-! ## Addresses -/

theorem off_sub (a : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) : (a + BitVec.ofNat 64 k - a).toNat = k := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem off_off_sub (a : BitVec 64) {g t : Nat} (hg : g < 2 ^ 62) (ht : t < 2 ^ 62) :
    (a + BitVec.ofNat 64 g - (a + BitVec.ofNat 64 t)).toNat < 1 ↔ g = t := by
  have := a.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem G0_le (cx : Ctx) : cx.G0 ≤ 2 ^ 62 := by
  show 2 ^ (cx.sh.h - cx.sh.b) ≤ 2 ^ 62
  have := cx.sh.h_le
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem G0_lt (cx : Ctx) : cx.G0 < 256 ^ 8 := Nat.lt_of_le_of_lt (G0_le cx) (by decide)

/-- A byte `k < n` into the `n` bytes from offset `o` of the header is a byte of the header. -/
theorem eq_hdr {p q : BitVec 64} {o n : Nat} (h : (q - (p + BitVec.ofNat 64 o)).toNat < n) :
    q = p + BitVec.ofNat 64 (o + (q - (p + BitVec.ofNat 64 o)).toNat) := by
  rw [← add_ofNat_add]; exact eq_add_of_inRange h

end MerkleInst

end

end ProverAsm.Runtime

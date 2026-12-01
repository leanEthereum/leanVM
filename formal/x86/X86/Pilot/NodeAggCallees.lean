module

public import X86.Pilot.NodeAggModel
public import X86.Pilot.RHintDefs
public import X86.Pilot.PushKit
public import X86.Pilot.MallocKit
public import X86.Pilot.Drop4
public import X86.Pilot.NewCall0SModel

/-!
# `Node::__aggregate_with`'s unproved callees: their contracts

The callees no program theorem covers yet, stated over the model's `Fns` (`NodeAggModel`), each model a function of
everything its callee reads (as a value without addresses: the guest through `progV`, a proof through `proofOf`, a
raw signer through its element's bytes), `none` where the callee does not return normally. Each contract but the
task's has one shape: from an entry with `K` bytes of stack, DF clear, the loaded image apart from its writes, the
stack and the registry, every label below `2 ^ 32`, whose arguments decode with the model a value (`A`), the ranges
it reads and writes data memory, the written ones apart from each other, the registry and the stack (`CPre`), it
returns with its result as the model's value (`R`), every byte outside its writes, the registry, its stack and bytes
not data memory as it was, data memory outside the blocks it frees kept with its registry entries (`CPost`).

- `PlanH`: `Region::plan(scheme, raw, children, None)` (`Plan`): RDI the result (96 bytes, four vectors), RSI the
  scheme, RDX:RCX the raw claims, R8:R9 the children's claim lists (48-byte `[Vec<Claim>; 2]`).
- `BSumsH`: `bytecode_sums(table, point)` (`Deferred_bytecode_sums`): RDI a fresh vector (of 1024
  elements), RSI:RDX the table, RCX:R8 the point.
- `FromSumsH`: `DeferredBytecodeClaim::from_sums(point, sums)` (`From_sums`): RDI the claim (40 bytes), RSI the
  point's header (moved), RDX:RCX the sums.
- `CellsH`: `DeferredBytecodeClaim::cells` (`Cells`): RDI a fresh vector, RSI the claim.
- `SdH`: `statement_digest(guest, lists, da, defer)` (`Statement_statement_digest`): RDI two elements, RSI the guest
  (its IV at 128), RDX the lists, RCX the commitment (a tag byte, 32 bytes), R8 the claim.
- `DaH`: `verifier::da::digest` (`Da_digest`).
- `PushCountH`, `ExtendH`: `Hints::push_count`, `Hints::extend` (`Push_count`, `Extend`), over `ADCallees.HintsAt`.
- `TaskH`: the pool's task (`New_call`, closure of `P::map_collect`), in `NewCall0Model`'s shape: each slot of the
  range `F.witC`, `F.witX` or `F.witS` of the inputs its arm reads (`resW`), given those inputs readable and every
  slot's model a value (`TaskP`).
- `BatchH`: `aggregate_deferred_claims` (`Deferred_aggregate_deferred_claims`): the hints and the reduced claim.
- `ProveH`: `StableProver::prove` (`Prove_2`): the proof, `F.prove` of the guest (`progV`), the hints, the statement,
  the rate.

The argument layouts are the binary's at the calls in `Node_aggregate_with`; the results' layouts (the region's field
order) are drafts to be checked against each callee's proof.
-/

namespace X86.Pilot.NodeAggCallees

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel

@[expose] public section

section
variable [XHostV] [AllocModel]

/-! ## Decoders -/

/-- The `n` claims of 64 bytes at `p`. -/
def claimsB (d : DataMem) (p : BitVec 64) (n : Nat) : List Claim :=
  (List.range n).map fun i => bytesAt d (p + BitVec.ofNat 64 (64 * i)) 64

/-- A vector of claims. -/
def claimsV (d : DataMem) (v : BitVec 64) : List Claim := claimsB d (ptrAt d v) (lenAt d v)

/-- A vector of words, as numbers. -/
def natsV (d : DataMem) (v : BitVec 64) : List Nat :=
  (List.range (lenAt d v)).map fun i => (word d (ptrAt d v + BitVec.ofNat 64 (8 * i))).toNat

/-- **A region at `o`**: its four vectors. -/
def RegionAt (d : DataMem) (o : BitVec 64) (r : Region) : Prop :=
  VecAt d o 64 ∧ claimsV d o = r.signers ∧ VecAt d (o + 24#64) 64 ∧ claimsV d (o + 24#64) = r.dups ∧
    VecAt d (o + 48#64) 8 ∧ natsV d (o + 48#64) = r.rawOrder ∧ VecAt d (o + 72#64) 8 ∧
    natsV d (o + 72#64) = r.slots

/-- A deferred claim at `o`: its point's vector, its value. -/
def DeferAt (d : DataMem) (o : BitVec 64) (c : Defer) : Prop :=
  VecAt d o 16 ∧ vecV d o = c.1 ∧ word128 d (o + 24#64) = c.2

/-- The DA commitment at `p`: a tag byte, then the root. -/
def daAt (d : DataMem) (p : BitVec 64) : Option Root :=
  if (d.get? p).getD 0 = 1 then some (bytesAt d (p + 1#64) 32) else none

/-- The streams' word pairs at `p`. -/
def pairsAt (d : DataMem) (p : BitVec 64) (n : Nat) : List (BitVec 64 × BitVec 64) :=
  (List.range n).map fun i => (word d (p + BitVec.ofNat 64 (16 * i)), word d (p + BitVec.ofNat 64 (16 * i + 8)))

/-- **A proof at `o`** (`verifier::Proof`): the stream (pointer at 8, length at 16), the phases (pointer at 32,
length at 56, 24-byte headers of 56-byte Merkle paths, `ToBytes.pathAt`). -/
def ProofAt (d : DataMem) (o : BitVec 64) (p : ProofV) : Prop :=
  pairsAt d (word d (o + 8#64)) (word d (o + 16#64)).toNat = p.stream ∧
    ((List.range (word d (o + 40#64)).toNat).map fun k =>
      let ph := word d (o + 32#64) + BitVec.ofNat 64 (24 * k)
      (List.range (word d (ph + 16#64)).toNat).map fun j =>
        ToBytes.pathAt d (word d (ph + 8#64) + BitVec.ofNat 64 (56 * j))) = p.phases

/-- **The proof at `o`** (`verifier::Proof`), the value `ProofAt` states. -/
def proofOf (d : DataMem) (o : BitVec 64) : ProofV :=
  ⟨pairsAt d (word d (o + 8#64)) (word d (o + 16#64)).toNat,
    (List.range (word d (o + 40#64)).toNat).map fun k =>
      let ph := word d (o + 32#64) + BitVec.ofNat 64 (24 * k)
      (List.range (word d (ph + 16#64)).toNat).map fun j =>
        ToBytes.pathAt d (word d (ph + 8#64) + BitVec.ofNat 64 (56 * j))⟩

/-- The bytes `proofOf` reads: the record, the stream, the phases' headers, each phase's paths, their leaves and
siblings. -/
def proofFoot (d : DataMem) (o : BitVec 64) : List (BitVec 64 × Nat) :=
  (o, 48) :: (word d (o + 8#64), 16 * (word d (o + 16#64)).toNat) ::
    (word d (o + 32#64), 24 * (word d (o + 40#64)).toNat) ::
    (List.range (word d (o + 40#64)).toNat).flatMap fun k =>
      let ph := word d (o + 32#64) + BitVec.ofNat 64 (24 * k)
      (word d (ph + 8#64), 56 * (word d (ph + 16#64)).toNat) ::
        (List.range (word d (ph + 16#64)).toNat).flatMap fun j =>
          let a := word d (ph + 8#64) + BitVec.ofNat 64 (56 * j)
          [(word d (a + 8#64), 8 * (word d (a + 16#64)).toNat), (word d (a + 32#64), 32 * (word d (a + 40#64)).toNat)]

/-! ## The guest -/

/-- The vector an `RHint` of tag `t` owns: its offset (`Drop4.cls`) and element size (`u32`s for an `AllocArm`'s
sizes, bytes for a name). -/
def rhVec (t : Nat) : Option (Nat × Nat) := (Drop4.cls t).map fun o => (o, if t = 4 then 4 else 1)

/-- **An `RHint`'s view** at `h`: its 40 bytes, its vector's capacity and pointer cleared, then the vector's bytes. -/
def rhView (d : DataMem) (h : BitVec 64) : List UInt8 × List UInt8 :=
  match rhVec (Drop4.tg d h) with
  | none => (bytesAt d h 40, [])
  | some (o, e) => (bytesAt d h o ++ List.replicate 16 0 ++ bytesAt d (h + BitVec.ofNat 64 (o + 16)) (24 - o),
      bytesAt d (word d (h + BitVec.ofNat 64 (o + 8))) (e * (word d (h + BitVec.ofNat 64 (o + 16))).toNat))

/-- Hint group `g` of the program at `p` (32 bytes: the pc `u32` at 0, the `Vec<RHint>` at 8), `RHint` `j` of the
group at `e` (40 bytes). -/
def gEnt (d : DataMem) (p : BitVec 64) (g : Nat) : BitVec 64 := ptrAt d (p + 24#64) + BitVec.ofNat 64 (32 * g)
def gRh (d : DataMem) (e : BitVec 64) (j : Nat) : BitVec 64 := ptrAt d (e + 8#64) + BitVec.ofNat 64 (40 * j)

/-- **The guest at `p`** (`isa::Program`): `main_frame` (`u32` at 96), the 40-byte `Op`s (vector at 0), the hint
groups (vector at 24), each `RHint` by `RHint.rhintOf` of its view (its layout per tag), the stacked words (vector
at 104), the IV (at 128). -/
def progV (_F : Fns) (d : DataMem) (p : BitVec 64) : Guest where
  mainFrame := (wordN d (p + 96#64) 4).toNat
  ops := (List.range (lenAt d p)).map fun i => IsaFrom.opAt d (ptrAt d p + BitVec.ofNat 64 (40 * i))
  hints := (List.range (lenAt d (p + 24#64))).map fun g =>
    ((wordN d (gEnt d p g) 4).toNat, (List.range (lenAt d (gEnt d p g + 8#64))).map fun j =>
      RHint.rhintOf (rhView d (gRh d (gEnt d p g) j)).1 (rhView d (gRh d (gEnt d p g) j)).2)
  table := (List.range (lenAt d (p + 104#64))).map fun i => word d (ptrAt d (p + 104#64) + BitVec.ofNat 64 (8 * i))
  iv := bytesAt d (p + 128#64) 32

/-- The bytes `progV` reads: the program's first 160, the instructions, the groups, each group's `RHint`s and their
vectors, the stacked words. -/
def guestFoot (d : DataMem) (p : BitVec 64) : List (BitVec 64 × Nat) :=
  [(p, 160), (ptrAt d p, 40 * lenAt d p), (ptrAt d (p + 24#64), 32 * lenAt d (p + 24#64)),
    (ptrAt d (p + 104#64), 8 * lenAt d (p + 104#64))] ++
  (List.range (lenAt d (p + 24#64))).flatMap fun g =>
    (ptrAt d (gEnt d p g + 8#64), 40 * lenAt d (gEnt d p g + 8#64)) ::
      (List.range (lenAt d (gEnt d p g + 8#64))).filterMap fun j =>
        (rhVec (Drop4.tg d (gRh d (gEnt d p g) j))).map fun v =>
          (word d (gRh d (gEnt d p g) j + BitVec.ofNat 64 (v.1 + 8)),
            v.2 * (word d (gRh d (gEnt d p g) j + BitVec.ofNat 64 (v.1 + 16))).toNat)

/-! ## The shape -/

/-- What a callee may change: its writes `wr`, the registry, its stack, bytes not data memory. -/
def Frame (K : Nat) (m : MachineData) (wr : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop :=
  InAny wr q ∨ InRange base size q ∨ InRange (W K m) (stack + K) q ∨ m.dmem.get? q = none

/-- Every label of the program below `2 ^ 32` (the binary loads below 4 GiB, so a label fits a `movl`). -/
def LabelsLow : Prop :=
  ∀ (l : Label) (k : Nat), Host.prog[k]? = some (.label l) → (Labels.label l).toBitVec.toNat < 2 ^ 32

/-- **A callee's precondition**: `K` bytes of stack, the ABI's alignment, DF clear, the loaded image apart from its
writes, the stack and the registry, the labels below `2 ^ 32`, its arguments `A`, the ranges it reads (`rd`) and
writes (`wr`) mapped, the written ones apart from each other, the stack and the registry. -/
structure CPre (K : Nat) (A : MachineData → Prop) (rd wr : MachineData → List (BitVec 64 × Nat))
    (m : MachineData) : Prop where
  stk : Stk K m
  al : (rspOf m).toNat % 16 = 8
  df : m.df = false
  img : X86.Code.ImageLoaded m
  imgA : ImgApart (wr m ++ [(W K m, stack + K + 8), (base, size)])
  lab : LabelsLow
  args : A m
  rMap : ∀ r ∈ rd m ++ wr m, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2
  sep : Sep (wr m ++ [(W K m, stack + K + 8), (base, size)])

/-- **A callee's postcondition**: its result `R`, every byte outside its frame as it was, data memory outside the
blocks `fr` it frees kept with its registry entries, the callee-saved registers kept. -/
def CPost (K : Nat) (wr fr : MachineData → List (BitVec 64 × Nat)) (R : MachineData → MachineData → Prop)
    (m m' : MachineData) : Prop :=
  R m m' ∧ SameOutside m.dmem m'.dmem (Frame K m (wr m)) ∧ SavedOut m m' (InAny (fr m)) ∧
    ∀ q, (m.dmem.get? q).isSome → ¬InAny (fr m) q → live m'.dmem q = live m.dmem q

/-- A fresh vector at `o` in `m'`: a vector whose block was not data memory in `m`. -/
def FreshVec (m m' : MachineData) (o : BitVec 64) (e : Nat) : Prop :=
  VecAt m'.dmem o e ∧ NewBlk m.dmem 0 0 (blkR m'.dmem o e)

def a1 (m : MachineData) : BitVec 64 := reg m .rdi
def a2 (m : MachineData) : BitVec 64 := reg m .rsi
def a3 (m : MachineData) : BitVec 64 := reg m .rdx
def a4 (m : MachineData) : BitVec 64 := reg m .rcx
def a5 (m : MachineData) : BitVec 64 := reg m .r8
def a6 (m : MachineData) : BitVec 64 := reg m .r9

variable (F : Fns) (K : Nat)

/-! ## `Region::plan` -/

namespace PlanH
/-- Child `i`'s list of the scheme. -/
def lv (m : MachineData) (i : Nat) : BitVec 64 := a5 m + BitVec.ofNat 64 (48 * i + 24 * (a2 m).toNat)
/-- The children's lists of the scheme. -/
def lists (m : MachineData) : List (List Claim) := (List.range (a6 m).toNat).map fun i => claimsV m.dmem (lv m i)
def raw (m : MachineData) : List Claim := claimsB m.dmem (a3 m) (a4 m).toNat
/-- The raw claims, the lists' headers, the scheme's lists' claims. -/
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a3 m, 64 * (a4 m).toNat), (a5 m, 48 * (a6 m).toNat)] ++
  (List.range (a6 m).toNat).map fun i => (ptrAt m.dmem (lv m i), 64 * lenAt m.dmem (lv m i))
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 96)]
def A (m : MachineData) : Prop := (a2 m).toNat ≤ 1 ∧ (F.plan (raw m) (lists m)).isSome
def R (m m' : MachineData) : Prop := ∃ r, F.plan (raw m) (lists m) = some r ∧ RegionAt m'.dmem (a1 m) r ∧
  ∀ o ∈ [0, 24, 48, 72], FreshVec m m' (a1 m + BitVec.ofNat 64 o) (if o < 48 then 64 else 8)
abbrev Pre := CPre K (A F) rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end PlanH

/-! ## `bytecode_sums` -/

namespace BSumsH
def tbl (m : MachineData) : List (BitVec 64) :=
  (List.range (a3 m).toNat).map fun i => word m.dmem (a2 m + BitVec.ofNat 64 (8 * i))
def pt (m : MachineData) : List V := elV m.dmem (a4 m) (a5 m).toNat
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a2 m, 8 * (a3 m).toNat), (a4 m, 16 * (a5 m).toNat)]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 24)]
def A (m : MachineData) : Prop := (F.sums (tbl m) (pt m)).isSome
/-- A fresh vector, the model's sums, of `BLOCK = 1024` elements (`combine_rows` of `BLOCK`-entry rows, or the table's
first row). -/
def R (m m' : MachineData) : Prop := FreshVec m m' (a1 m) 16 ∧ F.sums (tbl m) (pt m) = some (vecV m'.dmem (a1 m)) ∧
  lenAt m'.dmem (a1 m) = 1024
abbrev Pre := CPre K (A F) rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end BSumsH

/-! ## `from_sums` -/

namespace FromSumsH
def pt (m : MachineData) : List V := vecV m.dmem (a2 m)
def sums (m : MachineData) : List V := elV m.dmem (a3 m) (a4 m).toNat
def rd (m : MachineData) : List (BitVec 64 × Nat) :=
  [(a2 m, 24), blkR m.dmem (a2 m) 16, (a3 m, 16 * (a4 m).toNat)]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 40)]
def A (m : MachineData) : Prop := VecAt m.dmem (a2 m) 16 ∧ (F.value (pt m) (sums m)).isSome
def R (m m' : MachineData) : Prop := ∃ v, F.value (pt m) (sums m) = some v ∧
  DeferAt m'.dmem (a1 m) (pt m, v) ∧ ptrAt m'.dmem (a1 m) = ptrAt m.dmem (a2 m) ∧
  capAt m'.dmem (a1 m) = capAt m.dmem (a2 m)
abbrev Pre := CPre K (A F) rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end FromSumsH

/-! ## `DeferredBytecodeClaim::cells` -/

namespace CellsH
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a2 m, 40), blkR m.dmem (a2 m) 16]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 24)]
def A (m : MachineData) : Prop := VecAt m.dmem (a2 m) 16
def R (m m' : MachineData) : Prop := FreshVec m m' (a1 m) 16 ∧
  vecV m'.dmem (a1 m) = F.dcells (vecV m.dmem (a2 m), word128 m.dmem (a2 m + 24#64))
abbrev Pre := CPre K A rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end CellsH

/-! ## `statement_digest` -/

namespace SdH
def rd (m : MachineData) : List (BitVec 64 × Nat) :=
  [(a2 m, 160), (a3 m, 48), (a4 m, 33), (a5 m, 40), blkR m.dmem (a5 m) 16, blkR m.dmem (a3 m) 64,
    blkR m.dmem (a3 m + 24#64) 64]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 32)]
/-- The model's value: the guest's IV, the lists, the commitment, the claim. -/
def val (m : MachineData) : Option (List V) :=
  F.digest (bytesAt m.dmem (a2 m + 128#64) 32) (claimsV m.dmem (a3 m)) (claimsV m.dmem (a3 m + 24#64))
    (daAt m.dmem (a4 m)) (vecV m.dmem (a5 m), word128 m.dmem (a5 m + 24#64))
def A (m : MachineData) : Prop :=
  VecAt m.dmem (a3 m) 64 ∧ VecAt m.dmem (a3 m + 24#64) 64 ∧ VecAt m.dmem (a5 m) 16 ∧ (val F m).isSome
def R (m m' : MachineData) : Prop := val F m = some (elV m'.dmem (a1 m) 2)
abbrev Pre := CPre K (A F) rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end SdH

/-! ## `da::digest` -/

namespace DaH
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a2 m, 33)]
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 32)]
def A (m : MachineData) : Prop := (F.daDigest (daAt m.dmem (a2 m))).isSome
def R (m m' : MachineData) : Prop := F.daDigest (daAt m.dmem (a2 m)) = some (bytesAt m'.dmem (a1 m) 32)
abbrev Pre := CPre K (A F) rd wr
abbrev Post := CPost K wr (fun _ => []) (R F)
end DaH

/-! ## `Hints::push_count`, `Hints::extend` -/

namespace PushCountH
def name (m : MachineData) : List UInt8 := bytesAt m.dmem (a2 m) (a3 m).toNat
def rd (m : MachineData) : List (BitVec 64 × Nat) := [(a2 m, (a3 m).toNat)]
def wr (hs : List Strm) (m : MachineData) : List (BitVec 64 × Nat) := (a1 m, 24) :: hBlksOf m.dmem (a1 m) hs
def A (hs : List Strm) (m : MachineData) : Prop := HintsAt m.dmem (a1 m) hs ∧ hs.length < 2 ^ 32
def R (hs : List Strm) (m m' : MachineData) : Prop :=
  HintsAt m'.dmem (a1 m) (hPush hs (name m) [F.count (a4 m).toNat])
abbrev Pre (hs : List Strm) := CPre K (A hs) rd (wr hs)
abbrev Post (hs : List Strm) := CPost K (wr hs) (fun m => hBlksOf m.dmem (a1 m) hs) (R F hs)
end PushCountH

namespace ExtendH
def wr (hs os : List Strm) (m : MachineData) : List (BitVec 64 × Nat) :=
  (a1 m, 24) :: (a2 m, 24) :: hBlksOf m.dmem (a1 m) hs ++ hBlksOf m.dmem (a2 m) os
def A (hs os : List Strm) (m : MachineData) : Prop := HintsAt m.dmem (a1 m) hs ∧ HintsAt m.dmem (a2 m) os
def R (hs os : List Strm) (m m' : MachineData) : Prop :=
  HintsAt m'.dmem (a1 m) (hExt hs os) ∧ HintsAt m'.dmem (a2 m) (os.map fun s => (s.1, []))
abbrev Pre (hs os : List Strm) := CPre K (A hs os) (fun _ => []) (wr hs os)
abbrev Post (hs os : List Strm) := CPost K (wr hs os)
  (fun m => hBlksOf m.dmem (a1 m) hs ++ hBlksOf m.dmem (a2 m) os) (R hs os)
end ExtendH

/-! ## The pool's task -/

namespace TaskH
open NewCall0Model (cw sOf eOf outE nC nX Z KS SlotV SlotB)

/-- The guest (closure word 32): its bytecode's length (word 120) and IV (at 128); `kbc` (word 40). -/
def gA (m : MachineData) : BitVec 64 := cw m 32
def nT (m : MachineData) : Nat := (word m.dmem (gA m + 120#64)).toNat
def ivT (m : MachineData) : List UInt8 := bytesAt m.dmem (gA m + 128#64) 32
def kbcT (m : MachineData) : Nat := (word m.dmem (cw m 40)).toNat
/-- `public_inputs[i]` (the vector at word 8), child `i` (words 16, 24; 160 bytes), its proof at 112. -/
def piA (m : MachineData) (i : Nat) : BitVec 64 := ptrAt m.dmem (cw m 8) + BitVec.ofNat 64 (32 * i)
def chA (m : MachineData) (i : Nat) : BitVec 64 := cw m 16 + BitVec.ofNat 64 (160 * i)
def prA (m : MachineData) (i : Nat) : BitVec 64 := chA m i + 112#64

/-- **Slot `i`'s model** over the inputs its arm reads: a child's (`F.witC`), a raw leanXMSS signer's element's
(`F.witX`), a raw leanSPHINCS one's (`F.witS`). -/
def resW (m : MachineData) (i : Nat) : Option (List V × List Strm) :=
  if i < nC m then F.witC (nT m) (ivT m) (kbcT m) (elV m.dmem (piA m i) 2) (proofOf m.dmem (prA m i))
  else if i < nC m + nX m then (F.witX (bytesAt m.dmem (NewCall0XModel.xT m i) 2468)).map fun hs => ([], hs)
  else (F.witS (bytesAt m.dmem (NewCall0SModel.sT m i) 7804)).map fun hs => ([], hs)

/-- **A slot's meaning**: `Ok((v, hints))` (a child's fresh point, else `Vec::new()`), or the error's words. -/
def RV : SlotV := fun m i d ws =>
  match resW F m i with
  | some (pt, hs) => (if i < nC m then (ws.getD 2 0).toNat = pt.length ∧ (ws.getD 2 0).toNat ≤ (ws.getD 0 0).toNat ∧
      elV d (ws.getD 1 0) pt.length = pt else ws.take 3 = [0, 8, 0]) ∧
      NewCall0XModel.HintsW d (ws.getD 3 0) (ws.getD 4 0) (ws.getD 5 0) hs
  | none => ws.take 2 = [BitVec.ofNat 64 (2 ^ 64 - 1), if i < nC m then 2 else 1]

/-- **A slot's blocks**: a child's fresh point's, the hints'. -/
def BL : SlotB := fun m i d ws =>
  match resW F m i with
  | some (_, hs) => ((if i < nC m then [(ws.getD 1 0, (ws.getD 0 0).toNat * 16)] else []) ++
      NewCall0XModel.hBlksW d (ws.getD 3 0) (ws.getD 4 0) hs.length fun j => (hs.getD j ([], [])).2.length).filter
      (·.2 ≠ 0)
  | none => []

/-- Read-only bytes: data memory, not wrapping, apart from the outputs, the stack window and the registry. -/
def RdOk (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (outE m (sOf m)) (48 * (eOf m - sOf m)) ∧
    Apart a n (Z m) (stack + KS + 8) ∧ Apart a n base size

/-- The ranges slot `i` reads: a child's guest words, `kbc`, statement, record and proof; a signer's raw order and
element. -/
def rdI (m : MachineData) (i : Nat) : List (BitVec 64 × Nat) :=
  if i < nC m then (gA m, 160) :: (cw m 40, 8) :: (cw m 8, 24) :: (piA m i, 32) :: (chA m i, 160) ::
    proofFoot m.dmem (prA m i)
  else if i < nC m + nX m then [(NewCall0XModel.roX m, 24),
    (ptrAt m.dmem (NewCall0XModel.roX m), 8 * lenAt m.dmem (NewCall0XModel.roX m)), (NewCall0XModel.rxV m, 24),
    (NewCall0XModel.xT m i, 2468)]
  else [(NewCall0SModel.roS m, 24), (ptrAt m.dmem (NewCall0SModel.roS m), 8 * lenAt m.dmem (NewCall0SModel.roS m)),
    (NewCall0SModel.rsV m, 24), (NewCall0SModel.sT m i, 7804)]

/-- Slot `i`'s indices in range: a child's statement and record; a signer's raw-order entry and element. -/
def IdxOk (m : MachineData) (i : Nat) : Prop :=
  if i < nC m then i < lenAt m.dmem (cw m 8) ∧ i < (cw m 24).toNat
  else if i < nC m + nX m then i - nC m < lenAt m.dmem (NewCall0XModel.roX m) ∧
    (NewCall0XModel.xJ m i).toNat < lenAt m.dmem (NewCall0XModel.rxV m)
  else NewCall0SModel.sI m i < lenAt m.dmem (NewCall0SModel.roS m) ∧
    (NewCall0SModel.sJ m i).toNat < lenAt m.dmem (NewCall0SModel.rsV m)

/-- **What the task needs of its inputs**: the loaded image at the binary's addresses, apart from the outputs, the
registry and the window; the labels below `2 ^ 32`; the registry nonempty; the closure's counts and raw-order words
and every slot's inputs readable, its indices in range; every slot's model a value (no slot errs or fails to
return). -/
structure TaskP (m : MachineData) : Prop where
  img : X86.Code.ImageLoaded m
  bin : X86.Code.image.AtBinary
  lab : LabelsLow
  imgA : ImgApart [(outE m (sOf m), 48 * (eOf m - sOf m)), (base, size), (Z m, stack + KS + 8)]
  sz : 0 < size
  cnt : RdOk m (cw m 0) 8 ∧ RdOk m (cw m 48) 8 ∧ RdOk m (cw m 64) 16
  ix : ∀ i, sOf m ≤ i → i < eOf m → IdxOk m i
  rd : ∀ i, sOf m ≤ i → i < eOf m → ∀ r ∈ rdI m i, RdOk m r.1 r.2
  ok : ∀ i, sOf m ≤ i → i < eOf m → (resW F m i).isSome
  /-- The raw orders' headers and blocks and the signers' headers readable, whatever the range (the signer arms read
  them at the entry). -/
  raw : RdOk m (NewCall0XModel.roX m) 24 ∧ RdOk m (NewCall0XModel.rxV m) 24 ∧ RdOk m (NewCall0SModel.roS m) 24 ∧
    RdOk m (NewCall0SModel.rsV m) 24 ∧
    RdOk m (ptrAt m.dmem (NewCall0XModel.roX m)) (8 * lenAt m.dmem (NewCall0XModel.roX m)) ∧
    RdOk m (ptrAt m.dmem (NewCall0SModel.roS m)) (8 * lenAt m.dmem (NewCall0SModel.roS m))
  nCX : nC m + nX m < 2 ^ 64
  /-- Every leanXMSS slot and every leanSPHINCS slot below the range's end, not only the range's (the signer arms'
  preconditions quantify over these): its indices in range, its inputs readable. -/
  sig : ∀ i, nC m ≤ i → (i < nC m + nX m ∨ i < eOf m) → IdxOk m i ∧ ∀ r ∈ rdI m i, RdOk m r.1 r.2
  /-- A leanSPHINCS slot's element ends below `2 ^ 64`. -/
  sEnd : ∀ i, nC m + nX m ≤ i → i < eOf m → (NewCall0SModel.sT m i).toNat + 7804 < 2 ^ 64

abbrev Pre : MachineData → Prop := fun m => NewCall0Model.Pre m ∧ TaskP F m
abbrev Post := NewCall0Model.Post (RV F) (BL F)
end TaskH

/-! ## `aggregate_deferred_claims` -/

namespace BatchH
def tbl (m : MachineData) : List (BitVec 64) :=
  (List.range (a3 m).toNat).map fun i => word m.dmem (a2 m + BitVec.ofNat 64 (8 * i))
def pis (m : MachineData) : List (List V) :=
  (List.range (a5 m).toNat).map fun i => elV m.dmem (a4 m + BitVec.ofNat 64 (32 * i)) 2
def nc (m : MachineData) : Nat := (word m.dmem (rspOf m + 8#64)).toNat
def cls (m : MachineData) : List Defer :=
  (List.range (nc m)).map fun i =>
    (vecV m.dmem (a6 m + BitVec.ofNat 64 (40 * i)), word128 m.dmem (a6 m + BitVec.ofNat 64 (40 * i + 24)))
def sv (m : MachineData) : BitVec 64 := word m.dmem (rspOf m + 16#64)
/-- The table, the statements, the claims, their points' blocks. -/
def rd (m : MachineData) : List (BitVec 64 × Nat) :=
  [(a2 m, 8 * (a3 m).toNat), (a4 m, 32 * (a5 m).toNat), (a6 m, 40 * nc m)] ++
    (List.range (nc m)).map fun i => blkR m.dmem (a6 m + BitVec.ofNat 64 (40 * i)) 16
/-- The result, the stack arguments, `sums`' header and block (moved in). -/
def wr (m : MachineData) : List (BitVec 64 × Nat) :=
  [(a1 m, 64), (rspOf m + 8#64, 16), (sv m, 24), blkR m.dmem (sv m) 16]
def val (m : MachineData) : Option (List Strm × Defer) := F.batch (tbl m) (pis m) (cls m) (vecV m.dmem (sv m))
/-- The reads apart from the writes, the callee's stack and the registry. -/
def RdSep (m : MachineData) : Prop :=
  ∀ r ∈ rd m, ∀ w ∈ wr m ++ [(W K m, stack + K + 8), (base, size)], r.2 ≠ 0 → w.2 ≠ 0 → Apart r.1 r.2 w.1 w.2
/-- `sums`' header and each claim's a vector, the model defined, the reads apart (`RdSep`). -/
def A (m : MachineData) : Prop := VecAt m.dmem (sv m) 16 ∧ (val F m).isSome ∧
  (∀ i < nc m, VecAt m.dmem (a6 m + BitVec.ofNat 64 (40 * i)) 16) ∧ RdSep K m
def R (m m' : MachineData) : Prop := ∃ hs c, val F m = some (hs, c) ∧
  HintsAt m'.dmem (a1 m) hs ∧ DeferAt m'.dmem (a1 m + 24#64) c
abbrev Pre := CPre K (A F K) rd wr
abbrev Post := CPost K wr (fun m => [blkR m.dmem (sv m) 16]) (R F)
end BatchH

/-! ## `prove` -/

namespace ProveH
/-- The guest (RSI), the statement (R8), the rate (R9). -/
def val (m : MachineData) (hs : List Strm) : Option ProofV :=
  F.prove (progV F m.dmem (a2 m)) hs (elV m.dmem (a5 m) 2) (a6 m).toNat
/-- The statement, the guest's bytes, the hints' header `v` and blocks. -/
def rd (v : BitVec 64) (hs : List Strm) (m : MachineData) : List (BitVec 64 × Nat) :=
  (a5 m, 32) :: (v, 24) :: hBlksOf m.dmem v hs ++ guestFoot m.dmem (a2 m)
def wr (m : MachineData) : List (BitVec 64 × Nat) := [(a1 m, 120)]
/-- The hints `hs` at the header `v`, passed as their slice (RDX:RCX). -/
def A (v : BitVec 64) (hs : List Strm) (m : MachineData) : Prop :=
  ptrAt m.dmem v = a3 m ∧ lenAt m.dmem v = (a4 m).toNat ∧ HintsAt m.dmem v hs ∧ (val F m hs).isSome
def R (hs : List Strm) (m m' : MachineData) : Prop := ∃ p, val F m hs = some p ∧ ProofAt m'.dmem (a1 m) p
abbrev Pre (v : BitVec 64) (hs : List Strm) := CPre K (A F v hs) (rd v hs) wr
abbrev Post (hs : List Strm) := CPost K wr (fun _ => []) (R F hs)
end ProveH

end

end

end X86.Pilot.NodeAggCallees

module

public import X86.Pilot.FvPSteps
public import X86.Pilot.FvPGuestKit
public import X86.Pilot.FvPHDec

/-!
# `leanvm_fv_prove`'s guest: the cuts and their composition

`Program::from_bytes`, inlined from directive 0 to 556, cut at its loops' heads:

- 49 (`IOp i`): the instructions' loop, instructions `< i` in the vector at 480 (`Op`s of 40 bytes, `OpsAt`);
- 157 (`IH0`): every instruction read; the hints' vector at 6384 set up next;
- 169 (`IHint j`): the hints' loop, records `< j` read, their groups in the vector at 6384 (`HintsAt`: 32-byte
  elements, each a pc and a `Vec<RHint>`, as `Drop4` reads them);
- 512 (`IHd`): every record read; the checks (nothing left, the count a power of two at most `2 ^ 30`),
  `Program::from` and the copy to 6152 next.

At each cut: the reader at 10608 (`RdAt`: the bytes left), the header and the arguments in the frame (`HdAt`), the
vectors, and the pending drops of the error path (`Own`: the instructions' buffer, then the hints' elements and
buffer). The steps `G0Ok` to `GHdOk` reach the next cuts or the error's index (`Err' .guest`); `guestOk` composes them
into `GuestOk`.
-/

namespace X86.Pilot.FvPCuts

open X86 X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPOwn
open X86.Code.F.Leanvm_fv_prove (code)

@[expose] public section

/-! ## The model's partial reads of the guest -/

/-- The hint records with the last pc (`hintsR`'s state): `count` more, the last pc, the groups `hs`. -/
def hintsA (n : Nat) : Nat → Nat → List (Nat × List HintV) → Rd (Nat × List (Nat × List HintV))
  | 0, last, hs => pure (last, hs)
  | k + 1, last, hs => do
    let w ← wordsR 11
    let pc := w.getD 0 0
    if pc < last ∨ n ≤ pc then failR
    else
      let h ← hintR (w.drop 1)
      hintsA n k pc (pushHint hs pc h)

/-- The header, instructions `< i`. -/
def opsPre (i : Nat) : Rd (List Nat × List (List Nat)) := do
  let hd ← wordsR 3
  return (hd, ← loopR opR i [])

/-- The header, every instruction. -/
def opsAll : Rd (List Nat × List (List Nat)) := do
  let hd ← wordsR 3
  return (hd, ← loopR opR (hd.getD 1 0) [])

/-- The header, the instructions, hint records `< j`: the last pc and the groups. -/
def hintsPre (j : Nat) : Rd (List Nat × List (List Nat) × Nat × List (Nat × List HintV)) := do
  let hd ← wordsR 3
  let ops ← loopR opR (hd.getD 1 0) []
  let (last, hs) ← hintsA (hd.getD 1 0) j 0 []
  return (hd, ops, last, hs)

/-- `R` read from the guest's start succeeds with a value and the bytes left satisfying `P`. -/
def GotG {α : Type} (R : Rd α) (m : MachineData) (P : α → List UInt8 → Prop) : Prop :=
  ∃ a rest, R.run (guestOf m) = some (a, rest) ∧ P a rest

/-- The header's counts (zero where it is not read). -/
def nOp (m : MachineData) : Nat := match (wordsR 3).run (guestOf m) with | some (hd, _) => hd.getD 1 0 | none => 0
def nH (m : MachineData) : Nat := match (wordsR 3).run (guestOf m) with | some (hd, _) => hd.getD 2 0 | none => 0

/-! ## The frame's values -/

section
variable [AllocModel]

/-- The reader at 10608 holds the bytes `rest` left of the guest, its suffix. -/
structure RdAt (m : MachineData) (d : DataMem) (rest : List UInt8) : Prop where
  ws : WordsAt d (G m) [(10608, gP m + BitVec.ofNat 64 (gN m - rest.length)), (10616, BitVec.ofNat 64 rest.length)]
  le : rest.length ≤ gN m
  sfx : rest = (guestOf m).drop (gN m - rest.length)

/-- The header (`main_frame` at 112 and the hints' count at 104 as `u32`s, the instructions' count at 32) and the
arguments' words kept for later. -/
def HdAt (m : MachineData) (d : DataMem) (hd : List Nat) : Prop :=
  WordsAt d (G m) [(32, BitVec.ofNat 64 (hd.getD 1 0)), (48, iP m), (88, reg m .rcx), (256, oP m), (264, reg m .r9)] ∧
    wordN d (fa m 112) 4 = BitVec.ofNat 64 (hd.getD 0 0) ∧ wordN d (fa m 104) 4 = BitVec.ofNat 64 (hd.getD 2 0)

/-- An `Op` at `a` decoding to the words `w` (`u32`s), valid. -/
def OpM (d : DataMem) (a : BitVec 64) (w : List Nat) : Prop :=
  IsaFrom.opAt d a = opOfW w ∧ IsaFrom.OpOk d a ∧ ∀ i, w.getD i 0 < 2 ^ 32

/-- **The instructions' vector at `v`** holds `ops`; its buffer 8-aligned (`grow_one`'s). -/
structure OpsAt (d : DataMem) (v : BitVec 64) (ops : List (List Nat)) : Prop where
  vec : VecAt d v 40
  len : lenAt d v = ops.length
  op : ∀ j (h : j < ops.length), OpM d (ptrAt d v + BitVec.ofNat 64 (40 * j)) ops[j]
  al : capAt d v ≠ 0 → (ptrAt d v).toNat % 8 = 0

/-- **The hints' vector at `v`** holds the groups `hs`: their pcs (`u32`s at 0), each group's `Vec<RHint>` within
its buffer and its tags below 16 (`Drop4.Good`), the groups' blocks nonempty; with no buffer, the dangling 8; each
group's `Vec<RHint>` a vector of 40-byte elements holding the group's hints; the pcs `u32`s; every `RHint` decodes to
its hint (`HDec`). -/
structure HintsAt (d : DataMem) (v : BitVec 64) (hs : List (Nat × List HintV)) : Prop where
  vec : VecAt d v 32
  len : lenAt d v = hs.length
  pc : ∀ g (h : g < hs.length), wordN d (ptrAt d v + BitVec.ofNat 64 (32 * g)) 4 = BitVec.ofNat 64 hs[g].1
  good : Drop4.Good d (ptrAt d v) hs.length
  pos : ∀ b ∈ Drop4.blks d (ptrAt d v) hs.length, b.2 ≠ 0
  p8 : capAt d v = 0 → ptrAt d v = 8#64
  inner : ∀ g (h : g < hs.length), VecAt d (Drop4.vv (Drop4.eAt (ptrAt d v) g)) 40 ∧
    lenAt d (Drop4.vv (Drop4.eAt (ptrAt d v) g)) = hs[g].2.length
  pcLt : ∀ g (h : g < hs.length), hs[g].1 < 2 ^ 32
  dec : FvPH.HDec d (ptrAt d v) hs

variable [XHost]

/-- `<Vec<(u32, Vec<RHint>)> as Drop>::drop` of `n` elements at `a`. -/
def d4P (a n : BitVec 64) : Pd := ⟨Drop4.d4C, a, n, 0, 0⟩

/-- The instructions' buffer's free, if any. -/
def opsDrop (m : MachineData) (d : DataMem) : List Pd := optF (word d (fa m 480)) (word d (fa m 488))

/-- The error path's drops once the hints' vector exists: its elements, its buffer, the instructions' buffer. -/
def hintDrops (m : MachineData) (d : DataMem) : List Pd :=
  [d4P (word d (fa m 6392)) (word d (fa m 6400))] ++ optF (word d (fa m 6384)) (word d (fa m 6392)) ++ opsDrop m d

/-! ## The cuts' facts -/

/-- **At 49**: instructions `< i` read and in the vector, more to read; RBP its pointer, R12 `32 + 40 i`, R13 `i`. -/
structure IOp (K : Nat) (m : MachineData) (i : Nat) (d : MachineData) : Prop where
  lt : i < nOp m
  got : GotG (opsPre i) m fun r rest =>
    RdAt m d.dmem rest ∧ HdAt m d.dmem r.1 ∧ OpsAt d.dmem (fa m 480) r.2
  rbp : reg d .rbp = word d.dmem (fa m 488)
  r12 : reg d .r12 = BitVec.ofNat 64 (32 + 40 * i)
  r13 : reg d .r13 = BitVec.ofNat 64 i
  own : Own K m d (opsDrop m d.dmem)

/-- **At 157**: every instruction read. -/
structure IH0 (K : Nat) (m : MachineData) (d : MachineData) : Prop where
  got : GotG opsAll m fun r rest => RdAt m d.dmem rest ∧ HdAt m d.dmem r.1 ∧ OpsAt d.dmem (fa m 480) r.2
  own : Own K m d (opsDrop m d.dmem)

/-- **At 169**: hint records `< j` read, their groups in the vector, more to read; RBX the last pc, R12 `j`, R15 the
reader, the hints' pointer also at 24. -/
structure IHint (K : Nat) (m : MachineData) (j : Nat) (d : MachineData) : Prop where
  lt : j < nH m
  got : GotG (hintsPre j) m fun r rest => RdAt m d.dmem rest ∧ HdAt m d.dmem r.1 ∧ OpsAt d.dmem (fa m 480) r.2.1 ∧
    HintsAt d.dmem (fa m 6384) r.2.2.2 ∧ reg d .rbx = BitVec.ofNat 64 r.2.2.1
  p24 : word d.dmem (fa m 24) = word d.dmem (fa m 6392)
  r12 : reg d .r12 = BitVec.ofNat 64 j
  r15 : reg d .r15 = fa m 10608
  own : Own K m d (hintDrops m d.dmem)

/-- **At 512**: every record read. -/
structure IHd (K : Nat) (m : MachineData) (d : MachineData) : Prop where
  got : GotG (hintsPre (nH m)) m fun r rest => RdAt m d.dmem rest ∧ HdAt m d.dmem r.1 ∧
    OpsAt d.dmem (fa m 480) r.2.1 ∧ HintsAt d.dmem (fa m 6384) r.2.2.2
  own : Own K m d (hintDrops m d.dmem)

/-! ## The steps -/

variable (M : Ms) (k K Kn Kc : Nat)

/-- **The header** (0 to 49): the prologue, `fill` of three words; the vector set up; with no instruction, 157. -/
def G0Ok : Prop := Step M k K Kn Kc fun m =>
  Eventually stepX (fun st => At k K m 49 (IOp K m 0) st ∨ At k K m 157 (IH0 K m) st ∨ Err' M k K m .guest st)
    ⟨m, Host.addrOf k⟩

/-- **An instruction** (49): `fill` of twelve words, the dispatch through `.LJTI79_0`, the checks, `grow_one`, the
store. -/
def GOpOk : Prop := Step M k K Kn Kc fun m => ∀ i st, At k K m 49 (IOp K m i) st →
  Eventually stepX (fun st' => At k K m 49 (IOp K m (i + 1)) st' ∨ At k K m 157 (IH0 K m) st' ∨
    Err' M k K m .guest st') st

/-- **The hints' vector** (157): set up; with no record, 512. -/
def GH0Ok : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 157 (IH0 K m) st →
  Eventually stepX (fun st' => At k K m 169 (IHint K m 0) st' ∨ At k K m 512 (IHd K m) st' ∨
    Err' M k K m .guest st') st

/-- **A hint record** (169): `fill` of eleven words, the pc's checks, the dispatch through `.LJTI79_1` (`string`, the
sizes' loop over `fill` and `grow_one`), the push to the last group (`grow_one`) or a new one (`malloc`,
`grow_one`). -/
def GHintOk : Prop := Step M k K Kn Kc fun m => ∀ j st, At k K m 169 (IHint K m j) st →
  Eventually stepX (fun st' => At k K m 169 (IHint K m (j + 1)) st' ∨ At k K m 512 (IHd K m) st' ∨
    Err' M k K m .guest st') st

/-- **The program** (512): the checks, `Program::from` (its niche refuted), the copy to 6152 (`memcpy`). -/
def GHdOk : Prop := Step M k K Kn Kc fun m => ∀ st, At k K m 512 (IHd K m) st →
  Eventually stepX (fun st' => At k K m 556 (IDec K m) st' ∨ Err' M k K m .guest st') st

/-- **The guest's steps.** -/
structure GSteps : Prop where
  g0 : G0Ok M k K Kn Kc
  op : GOpOk M k K Kn Kc
  h0 : GH0Ok M k K Kn Kc
  hint : GHintOk M k K Kn Kc
  hd : GHdOk M k K Kn Kc

variable {M k K Kn Kc}

section Comp
variable (hs : GSteps M k K Kn Kc) (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) {m : MachineData}
  (hpre : Pre K Kn M m)
include hs hp hc hpre

theorem gFromHd {st : MachineState} (h : At k K m 512 (IHd K m) st) :
    Eventually stepX (fun st' => At k K m 556 (IDec K m) st' ∨ Err' M k K m .guest st') st :=
  hs.hd hp hc m hpre st h

theorem gFromHint {j : Nat} {st : MachineState} (h : At k K m 169 (IHint K m j) st) :
    Eventually stepX (fun st' => At k K m 556 (IDec K m) st' ∨ Err' M k K m .guest st') st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 512 (IHd K m) st ∨ Err' M k K m .guest st) (nH m)
    (fun _ _ h => Nat.le_of_lt h.inv.lt)
    (fun j st h => Eventually.mono (hs.hint hp hc m hpre j st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (gFromHd hs hp hc hpre) fun h => .done _ (.inr h)

theorem gFromH0 {st : MachineState} (h : At k K m 157 (IH0 K m) st) :
    Eventually stepX (fun st' => At k K m 556 (IDec K m) st' ∨ Err' M k K m .guest st') st :=
  Eventually.bind (hs.h0 hp hc m hpre st h) fun _ h =>
    h.elim (gFromHint hs hp hc hpre) fun h => h.elim (gFromHd hs hp hc hpre) fun h => .done _ (.inr h)

theorem gFromOp {i : Nat} {st : MachineState} (h : At k K m 49 (IOp K m i) st) :
    Eventually stepX (fun st' => At k K m 556 (IDec K m) st' ∨ Err' M k K m .guest st') st :=
  Eventually.bind (loopTo (Q := fun st => At k K m 157 (IH0 K m) st ∨ Err' M k K m .guest st) (nOp m)
    (fun _ _ h => Nat.le_of_lt h.inv.lt)
    (fun i st h => Eventually.mono (hs.op hp hc m hpre i st h) fun _ h' => h'.elim .inl .inr) h)
    fun _ h => h.elim (gFromH0 hs hp hc hpre) fun h => .done _ (.inr h)

end Comp

/-- **`GuestOk` from the guest's steps.** -/
theorem guestOk (hs : GSteps M k K Kn Kc) : GuestOk M k K Kn Kc := fun hp hc m hpre =>
  Eventually.bind (hs.g0 hp hc m hpre) fun _ h =>
    h.elim (gFromOp hs hp hc hpre) fun h => h.elim (gFromH0 hs hp hc hpre) fun h => .done _ (.inr h)

end

end

end X86.Pilot.FvPCuts

/-
  Rv64mcFaithful.ProofF.Main.Cut

  **The cut predicates of the guest's `main`** (`Rv64mc.GenF.Main`, 581 instructions; `campaign/faithful/maps/main.md`,
  section 3), in order from the entry, for the parts wave E2 proves. Label `N` is instruction `N`, at
  `0x8002b7ec + 4N`. Throughout, `R0` and `m0` are the entry's registers and memory and `sp = R0 .x2 - 0x1a0`
  (`spOf`). Each cut is a structure whose fields the Python twin (`contract-fuzz/contracts/main_cuts.py`, `CUTS`)
  checks one by one, under the same names.

  **What every cut carries.**
  * The frame (`Fr`): the entry's precondition and the image's allocator, `sp`, the write set since the entry
    (`FrameW` of `MainC`'s `HeapW env [] []`), the static data and the code as at entry, the callee-saved area, the
    input's words (outside the write set), and `s4 = ALLOC` (label 16).
  * The reader (`Rd`): the decoder's state `s` at word `pos` (`Tracks`: `decodeInput words` is what the rest of the
    reads give on the words not yet read), the reader's pointer at that word and the count of the words left.
  * The heap (`HeapM`): the live set the blocks the cut names, in the heap and distinct, the allocator in memory, and
    the top within the fresh heap's bottom plus what was allocated so far (`decodeP`'s prefix, which `MainStopH`'s
    `HeapStop` reads).
  * The values the rest reads, in registers and frame slots, with each buffer's capacity, pointer and length.

  **The cuts** (labels): `M1` (38, after `Bytecode::new`, both results), `M2` (123, the stream's loop head), `M3P`
  (173, the phases' loop head), `M3Q` (202, the paths' loop head), `M3L` (228, a leaf's copy loop), `M3S` (286, the
  siblings' loop head), `M4` (414, after `walk`, both results), `M5P` (452, freeing the phases), `M5Q` (467, freeing a
  phase's paths), `M5B` (524, freeing the bytecode's blocks), `M5R` (537, freeing a block's members), `M5V` (577, the
  verdict). The entry (`M0`) is `MainC`'s precondition.

  ## Main definitions

  * `spOf`, `sl`, `Saved`, `Fr`, `Rd`, `HeapM`, `BufPre`, the spent counts and the cuts
-/

import Rv64mcFaithful.ProofF.Main.Defs

namespace Rv64mc.ProofF.Main.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.Heap.Budget Rv64mc.MainDecode
  LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Main
open Rv64mc.ProofF.Walk (walkFail)
open Rv64mc.ProofF.BytecodeNew (BytecodeAtH BlocksAt BlockAtH ResAt)

/-! ## The frame -/

/-- `main`'s stack pointer: the entry's less the frame (`0x1a0` bytes, label 0). -/
abbrev spOf (R0 : Reg → Word) : Word := R0 .x2 - 0x1a0#64

/-- The frame slot at `sp + o`. -/
abbrev sl (R0 : Reg → Word) (o : Nat) : Word := spOf R0 + BitVec.ofNat 64 o

/-- The allocator's static, `ALLOC` (`s4` from label 16). -/
abbrev allocW (env : EnvH) : Word := BitVec.ofNat 64 env.alloc.heap

/-- The `Err` niche of `Result<Bytecode, _>`'s and `Result<Summary, _>`'s first word. -/
abbrev errW : Word := 0xffffffffffffffff#64

/-- **The callee-saved area** (labels 1 to 13, restored by 100 to 112): `ra` and `s0 .. s11` of the entry. -/
def Saved (R0 : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (sl R0 0x198) = R0 .x1 ∧ M.getMem (sl R0 0x190) = R0 .x8 ∧ M.getMem (sl R0 0x188) = R0 .x9 ∧
    M.getMem (sl R0 0x180) = R0 .x18 ∧ M.getMem (sl R0 0x178) = R0 .x19 ∧ M.getMem (sl R0 0x170) = R0 .x20 ∧
    M.getMem (sl R0 0x168) = R0 .x21 ∧ M.getMem (sl R0 0x160) = R0 .x22 ∧ M.getMem (sl R0 0x158) = R0 .x23 ∧
    M.getMem (sl R0 0x150) = R0 .x24 ∧ M.getMem (sl R0 0x148) = R0 .x25 ∧ M.getMem (sl R0 0x140) = R0 .x26 ∧
    M.getMem (sl R0 0x138) = R0 .x27

/-- **The first `xs.length` elements of a buffer** of capacity `cap` at `ptr` (`sz` bytes an element), each given by
`ElemAt` with the blocks it owns: `VecAtH` without the header, for a `Vec` being filled in registers. -/
def BufPre {α : Type} (sz : Nat) (ElemAt : MachineState → Word → α → List Hole → Prop) (M : MachineState)
    (ptr : Word) (cap : Nat) (xs : List α) (bs : List Hole) : Prop :=
  ∃ (buf : List Hole) (ebs : List (List Hole)), xs.length ≤ cap ∧ cap < 2 ^ 64 ∧
    ptr.toNat + sz * cap < 2 ^ 64 ∧
    BufH ptr (sz * cap) buf ∧ (cap = 0 → ptr = 8#64) ∧ ebs.length = xs.length ∧
    (∀ k (h : k < xs.length) (h' : k < ebs.length), ElemAt M (ptr + BitVec.ofNat 64 (sz * k)) xs[k] ebs[k]) ∧
    bs = buf ++ ebs.flatten

/-- A scalar's limbs as words. -/
abbrev limbsW (e : E) : Word × Word := Model.limbs e

/-- The bytecode `Bytecode::new` prepares from the words `bc` (`Model.newRust`). -/
abbrev newOf (bc : List K) : Option Model.BytecodeRust := Model.newRust (bc.map BF64.toBitVec)

/-- The counts of one phase's paths. -/
abbrev pathCounts (ph : List Opening) : List (Nat × Nat) := ph.map fun o => (o.leaf.length, o.path.length)

variable (env : EnvH) (words : List Word) (R0 : Reg → Word) (m0 : MachineState) (live : List Hole)
  (regs : Reg → Word) (m : MachineState)

/-- **What every cut keeps**: the entry's precondition and input bound, the image's allocator, the stack pointer,
the write set since the entry, the static data and the code as at entry, the callee-saved area, the input's words,
`ALLOC` in `s4`. -/
structure Fr : Prop where
  pre : MainPreH words R0 m0
  len : words.length < maxDecodeWords
  image : env.alloc = AllocEnv.image
  sp : regs .x2 = spOf R0
  frame : FrameW (HeapW env [] [] (fun _ _ _ => False) R0 m0) m0 m
  static : env.Static m
  code : m.code = m0.code
  saved : Saved R0 m
  input : ∀ i (h : i < words.length), m.getMem (inputBase + BitVec.ofNat 64 (8 * i)) = words[i]
  alloc : regs .x20 = allocW env

/-- **The reader**: the decoder in state `s` at word `pos`, the reader's pointer `ptr` at that word, `left` the words
left. -/
def Rd (s : St) (pos : Nat) (ptr left : Word) : Prop :=
  ptr = inputBase + BitVec.ofNat 64 (8 * pos) ∧ left = BitVec.ofNat 64 (words.length - pos) ∧
    pos ≤ words.length ∧ Tracks words s (words.drop pos)

/-- **The heap at a cut**: the live set `own` up to order, in the heap and distinct, the allocator in memory, the
top within the fresh heap's bottom plus `spent`. -/
structure HeapM (own : List Hole) (spent : Nat) : Prop where
  perm : live.Perm own
  heap : ∀ b ∈ own, InHeapB env b
  nodup : own.Nodup
  budget : ∃ τ, HeapPre env.alloc live [] τ m ∧ τ ≤ env.alloc.bottom + spent

/-- **The bytecode** at `sp + 0x58` (copied at 50 to 58), prepared from the words `bc`, owning `bbs`. -/
def BcAt (bc : List K) (b : Model.BytecodeRust) (bbs : List Hole) : Prop :=
  newOf bc = some b ∧ BytecodeAtH m (sl R0 0x58) b bbs

/-- **The public input** at `sp + 0x98` (labels 67 to 70). -/
def PiAt (pi : Digest) : Prop := DigestAtH m (sl R0 0x98) (Model.digestBits pi)

/-- `Bytecode::new`'s share of the budget for a bytecode of `nb` words. -/
abbrev newSpent (nb : Nat) : Nat := newShare (newK nb)

/-! ## From the entry to the openings -/

/-- **`M1`, label 38**: after `Bytecode::new` (its result slot at `sp + 0xe8`), by cases on the Model; `s0` the
bytecode's count `n`, `s1` the first code word's address, `s2` the words left after the count. -/
structure M1 : Prop where
  fr : Fr env words R0 m0 regs m
  count : ∃ n, words[0]? = some n ∧ regs .x8 = n ∧ n.toNat ≤ words.length - 1 ∧
    regs .x9 = inputBase + 8#64 ∧ regs .x18 = BitVec.ofNat 64 (words.length - 1) ∧
    Tracks words (.code n.toNat) (words.drop 1)
  result : match Model.newRust ((words.drop 1).take (words.getD 0 0).toNat) with
    | none => m.getMem (sl R0 0xe8) = errW ∧ HeapM env live m [] 0
    | some b => ∃ bbs, BytecodeAtH m (sl R0 0xe8) b bbs ∧
        HeapM env live m bbs (newSpent ((words.getD 0 0).toNat))

/-- **What the cuts from the stream on share**: the frame, the bytecode at `0x58` and the public input at `0x98`
(read before the stream's count), the decoder's head (`bc`, `pi`). -/
structure Hd (bc : List K) (pi : Digest) (b : Model.BytecodeRust) (bbs : List Hole) : Prop where
  fr : Fr env words R0 m0 regs m
  bytecode : BcAt R0 m bc b bbs
  pub : PiAt R0 m pi

/-- **`M2`, label 123**: the stream's loop with `acc` scalars read and `k` left (`a2`); `s6` the buffer (capacity
`s9`, `ns = s8` scalars), `a0` the next scalar's slot plus 8, `s7` the reader, `s2` the words left. -/
structure M2 (bc : List K) (pi : Digest) (b : Model.BytecodeRust) (bbs bst : List Hole) (acc : List E) (k : Nat) :
    Prop where
  hd : Hd env words R0 m0 regs m bc pi b bbs
  count : regs .x24 = BitVec.ofNat 64 (acc.length + k) ∧ regs .x25 = regs .x24 ∧ 0 < k ∧
    regs .x12 = BitVec.ofNat 64 k ∧ regs .x11 = 1#64
  buf : BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = []) m (regs .x22)
      (acc.length + k) acc bst ∧ regs .x10 = regs .x22 + BitVec.ofNat 64 (16 * acc.length + 8)
  reader : ∃ pos, Rd words (.stream bc pi k acc) pos (regs .x23) (regs .x18)
  heap : HeapM env live m (bbs ++ bst) (newSpent bc.length + vecBytes (acc.length + k) 16)

/-- **The stream, read**: `ns` scalars in the buffer at `s6` (capacity `s9`, length `s8`), owning `bst`. -/
def StreamAt (h : Head) (bst : List Hole) : Prop :=
  regs .x24 = BitVec.ofNat 64 h.stream.length ∧ regs .x25 = regs .x24 ∧
    BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = []) m (regs .x22) h.stream.length
      h.stream bst

/-- The stream as saved at 180 and 201 (`0x30` its pointer, `0x10` its capacity), inside the paths' loop. -/
def StreamSaved (h : Head) (bst : List Hole) : Prop :=
  regs .x24 = BitVec.ofNat 64 h.stream.length ∧ m.getMem (sl R0 0x10) = BitVec.ofNat 64 h.stream.length ∧
    BufPre GenF.Layouts.E.byteSize (fun M a e eb => EAtH M a (limbsW e) ∧ eb = []) m (m.getMem (sl R0 0x30))
      h.stream.length h.stream bst

/-- What decoding allocated up to phase `acc.length` of `nph`, after the stream. -/
def phasesSpent (h : Head) (nph : Nat) (acc : List (List Opening)) : Nat :=
  newSpent h.bytecode.length + vecBytes h.stream.length 16 + vecBytes nph 24 +
    ((acc.map pathCounts).map phaseBytes).sum

/-- **`M3P`, label 173**: the phases' loop at phase `acc.length` of `nph = s5` (`a2`), the outer buffer at `s0`
(capacity `s11`, also at `0x50`) holding the phases built, `s7` the reader, `s10` the words left, `s1` the paths'
capacity bound, `s3 = 1`. -/
structure M3P (h : Head) (b : Model.BytecodeRust) (bbs bst bop : List Hole) (nph : Nat)
    (acc : List (List Opening)) : Prop where
  hd : Hd env words R0 m0 regs m h.bytecode h.publicInput b bbs
  stream : StreamAt regs m h bst
  idx : acc.length < nph ∧ regs .x12 = BitVec.ofNat 64 acc.length ∧ regs .x21 = BitVec.ofNat 64 nph ∧
    regs .x27 = BitVec.ofNat 64 nph ∧ m.getMem (sl R0 0x50) = regs .x27 ∧ regs .x19 = 1#64
  outer : BufPre GenF.Layouts.Vec.byteSize PhaseAtH m (regs .x8) nph acc bop
  bound : regs .x9 = 0x0249249249249249#64
  reader : ∃ pos, Rd words (.phase h (nph - acc.length) acc) pos (regs .x23) (regs .x26)
  heap : HeapM env live m (bbs ++ bst ++ bop) (phasesSpent h nph acc)

/-- **What the paths' cuts share** (labels 202 to 353): phase `k = q.acc.length` of `nph` (`k` at `0x20`), the
outer buffer at `s0` holding the phases built, the stream saved, the paths' buffer (pointer at `0x48`, capacity
`npa` at `0x18`) holding the paths built (`q.pacc`), path `i = q.pacc.length` (at `0x40`). -/
structure Pq (h : Head) (b : Model.BytecodeRust) (bbs bst bop bpa : List Hole) (nph npa : Nat) (q : Loop) :
    Prop where
  hd : Hd env words R0 m0 regs m h.bytecode h.publicInput b bbs
  head : q.head = h
  stream : StreamSaved R0 regs m h bst
  phase : q.acc.length < nph ∧ m.getMem (sl R0 0x20) = BitVec.ofNat 64 q.acc.length ∧
    regs .x21 = BitVec.ofNat 64 nph ∧ m.getMem (sl R0 0x50) = BitVec.ofNat 64 nph ∧
    q.phases + 1 + q.acc.length = nph
  outer : BufPre GenF.Layouts.Vec.byteSize PhaseAtH m (regs .x8) nph q.acc bop
  paths : m.getMem (sl R0 0x18) = BitVec.ofNat 64 npa ∧ q.pacc.length < npa ∧
    BufPre GenF.Layouts.MerklePath.byteSize PathAtH m (m.getMem (sl R0 0x48)) npa q.pacc bpa
  bound : m.getMem (sl R0 0x28) = 0x0249249249249249#64

/-- What decoding allocated inside phase `q.acc.length` of `npa` paths, through the paths built. -/
def pathsSpent (h : Head) (nph npa : Nat) (q : Loop) : Nat :=
  phasesSpent h nph q.acc + vecBytes npa 56 + ((pathCounts q.pacc).map fun c => pathBytes c.1 c.2).sum

/-- **`M3Q`, label 202**: the paths' loop at path `i` (`a0`, `i < npa = s11`); `s1` the reader, `s6` the words
left, `s3 = 1`. -/
structure M3Q (h : Head) (b : Model.BytecodeRust) (bbs bst bop bpa : List Hole) (nph npa : Nat) (q : Loop) :
    Prop where
  pq : Pq env words R0 m0 regs m h b bbs bst bop bpa nph npa q
  idx : regs .x10 = BitVec.ofNat 64 q.pacc.length ∧ regs .x27 = BitVec.ofNat 64 npa ∧ regs .x19 = 1#64 ∧
    q.paths + q.pacc.length = npa
  reader : ∃ pos, Rd words (.path q) pos (regs .x9) (regs .x22)
  heap : HeapM env live m (bbs ++ bst ++ bop ++ bpa) (pathsSpent h nph npa q)

/-- **`M3L`, label 228**: path `i`'s leaf of `l = s2` words being copied, `w < l` copied: the leaf's buffer at `t4`
(`a0` its end), `a1` the next source word, `a2` the next destination; `s7` the leaf index, `s3` the leaf's first
word, `s6` the words left before the leaf's (`s1` at the index); the leaf within the words left (checked at 206). -/
structure M3L (h : Head) (b : Model.BytecodeRust) (bbs bst bop bpa bl : List Hole) (nph npa : Nat) (q : Loop)
    (idx l w : Nat) : Prop where
  pq : Pq env words R0 m0 regs m h b bbs bst bop bpa nph npa q
  ix : m.getMem (sl R0 0x40) = BitVec.ofNat 64 q.pacc.length ∧ q.paths + 1 + q.pacc.length = npa ∧
    regs .x23 = BitVec.ofNat 64 idx ∧ regs .x18 = BitVec.ofNat 64 l ∧ regs .x26 = BitVec.ofNat 64 (8 * l)
  lf : w < l ∧ BufH (regs .x29) (8 * l) bl ∧ regs .x10 = regs .x29 + BitVec.ofNat 64 (8 * l) ∧
    regs .x11 = regs .x19 + BitVec.ofNat 64 (8 * w) ∧ regs .x12 = regs .x29 + BitVec.ofNat 64 (8 * w) ∧
    ∀ j < w, m.getMem (regs .x29 + BitVec.ofNat 64 (8 * j)) = m.getMem (regs .x19 + BitVec.ofNat 64 (8 * j))
  npaReg : regs .x27 = BitVec.ofNat 64 npa
  reader : ∃ pos, Rd words (.leaf q idx l) pos (regs .x19) (BitVec.ofNat 64 (words.length - pos)) ∧
    regs .x9 + 16#64 = regs .x19 ∧ regs .x22 = BitVec.ofNat 64 (words.length - pos + 2) ∧ l ≤ words.length - pos
  heap : HeapM env live m (bbs ++ bst ++ bop ++ bpa ++ bl) (pathsSpent h nph npa q + vecBytes l 8)

/-- **`M3S`, label 286**: path `i`'s siblings' loop, `sacc` read of `hs = s9`: the leaf at `t4` (`s2` words, `bl`),
the siblings' buffer at `a0` (capacity `a1`), `a2` the next sibling's slot plus 16, `s7` the reader, `a3` the
siblings' end in the input, `s10` the words left; the leaf index at `0x38`, `8 l` at `0x8`; the siblings left
within the words left (checked at 280). -/
structure M3S (h : Head) (b : Model.BytecodeRust) (bbs bst bop bpa bl bsb : List Hole) (nph npa : Nat) (q : Loop)
    (idx : Nat) (leaf : List K) (hs : Nat) (sacc : List Digest) : Prop where
  pq : Pq env words R0 m0 regs m h b bbs bst bop bpa nph npa q
  ix : m.getMem (sl R0 0x40) = BitVec.ofNat 64 q.pacc.length ∧ q.paths + 1 + q.pacc.length = npa ∧
    m.getMem (sl R0 0x38) = BitVec.ofNat 64 idx ∧ m.getMem (sl R0 0x8) = BitVec.ofNat 64 (8 * leaf.length)
  lf : regs .x18 = BitVec.ofNat 64 leaf.length ∧
    BufPre GenF.Layouts.K.byteSize (fun M a k eb => M.getMem a = k.toBitVec ∧ eb = []) m (regs .x29) leaf.length
      leaf bl
  sibs : sacc.length < hs ∧ regs .x25 = BitVec.ofNat 64 hs ∧ regs .x11 = regs .x25 ∧
    BufPre GenF.Layouts.Digest.byteSize (fun M a d eb => DigestAtH M a (Model.digestBits d) ∧ eb = []) m
      (regs .x10) hs sacc bsb ∧ regs .x12 = regs .x10 + BitVec.ofNat 64 (32 * sacc.length + 16)
  npaReg : regs .x27 = BitVec.ofNat 64 npa
  reader : ∃ pos, Rd words (.sib q idx leaf (hs - sacc.length) sacc) pos (regs .x23)
      (BitVec.ofNat 64 (words.length - pos)) ∧
    regs .x13 = regs .x23 + BitVec.ofNat 64 (32 * (hs - sacc.length)) ∧
    regs .x26 = BitVec.ofNat 64 (words.length - pos) ∧ 4 * (hs - sacc.length) ≤ words.length - pos
  heap : HeapM env live m (bbs ++ bst ++ bop ++ bpa ++ bl ++ bsb)
    (pathsSpent h nph npa q + vecBytes leaf.length 8 + vecBytes hs 32)

/-! ## The call and the frees -/

/-- **The decoded input and its pieces in the frame**: `decodeInput`'s `some`, the bytecode at `0x58`, the public
input at `0x98`, the `Proof` at `0xb8` (stores 401 to 406), the bytecode prepared. -/
structure Dec (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) (bbs pbs : List Hole) : Prop where
  fr : Fr env words R0 m0 regs m
  dec : decodeInput words = some (bc, pi, pf)
  bytecode : BcAt R0 m bc b bbs
  pub : PiAt R0 m pi

/-- **`M4`, label 414**: after `walk`, by cases on the Model; the proof at `0xb8` (and in `s9`, `s6`, `s8`, `s11`,
`s0`, `s5`), `walk`'s `¬ walkFail`, the result slot at `0xe8` (`Summary`, owning `bS`, or the `Err` niche). -/
structure M4 (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) (bbs pbs : List Hole) : Prop where
  dec : Dec env words R0 m0 regs m bc pi pf b bbs pbs
  proof : ProofAtH env m (sl R0 0xb8) pf pbs ∧ regs .x25 = m.getMem (sl R0 0xb8) ∧
    regs .x22 = m.getMem (sl R0 0xc0) ∧ regs .x24 = m.getMem (sl R0 0xc8) ∧ regs .x27 = m.getMem (sl R0 0xd0) ∧
    regs .x8 = m.getMem (sl R0 0xd8) ∧ regs .x21 = m.getMem (sl R0 0xe0)
  noFail : ¬ walkFail b (Model.digestBits pi) pf
  result : match Model.verifyExecutionRust b (Model.digestBits pi) pf with
    | some s => ∃ bS, SummaryAtH m (sl R0 0xe8) s bS ∧ m.getMem (sl R0 0xe8) ≠ errW ∧
        ∃ τ, HeapPre env.alloc live [] τ m ∧ live.Perm (bS ++ bbs ++ pbs) ∧ (bS ++ bbs ++ pbs).Nodup
    | none => m.getMem (sl R0 0xe8) = errW ∧
        ∃ τ, HeapPre env.alloc live [] τ m ∧ live.Perm (bbs ++ pbs) ∧ (bbs ++ pbs).Nodup

/-- **The verdict word**: `s3` the result slot's first word, the `Err` niche exactly where the Model rejects. -/
def Verdict (b : Model.BytecodeRust) (pi : Digest) (pf : Proof) (w : Word) : Prop :=
  (Model.verifyExecutionRust b (Model.digestBits pi) pf = none ↔ w = errW)

/-- **What the frees share** (labels 452 to 562): the decoded input, `¬ walkFail`, the verdict in `s3`, `s1` the
allocator's list (`ALLOC + 8`). -/
structure Fz (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) (bbs pbs : List Hole) : Prop where
  dec : Dec env words R0 m0 regs m bc pi pf b bbs pbs
  noFail : ¬ walkFail b (Model.digestBits pi) pf
  verdict : Verdict b pi pf (regs .x19)
  list : regs .x9 = allocW env + 8#64

/-- **`M5P`, label 452**: phases `0 ..= k` of the openings freed (`s6 = k < s5`, the outer buffer at `s0`, its capacity
word in `s11`); the bytecode's blocks and the outer buffer `bo` live with the later phases' blocks. -/
structure M5P (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo : List Hole) (k : Nat)
    (later : List (List Hole)) : Prop where
  fz : Fz env words R0 m0 regs m bc pi pf b bbs pbs
  idx : k < pf.openings.length ∧ regs .x22 = BitVec.ofNat 64 k ∧
    regs .x21 = BitVec.ofNat 64 pf.openings.length
  outer : (∃ c, regs .x27 = BitVec.ofNat 64 c ∧ pf.openings.length ≤ c ∧
      BufH (regs .x8) (GenF.Layouts.Vec.byteSize * c) bo) ∧ later.length + k + 1 = pf.openings.length ∧
    ∀ j (h : j < later.length), ∃ ph, pf.openings[k + 1 + j]? = some ph ∧
      PhaseAtH m (regs .x8 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * (k + 1 + j))) ph later[j]
  heap : ∃ τ, HeapPre env.alloc live [] τ m ∧ live.Perm (bbs ++ bo ++ later.flatten) ∧
    (bbs ++ bo ++ later.flatten).Nodup

/-- **`M5Q`, label 467**: inside phase `k`'s free (`s7` its header, `s2` its paths' buffer `bp`), paths `0 ..= i`
freed (`s8` path `i`'s leaf header plus `0x20`, `s9` the end). -/
structure M5Q (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) (bbs pbs bo bp : List Hole)
    (k i : Nat) (paths later : List (List Hole)) : Prop where
  fz : Fz env words R0 m0 regs m bc pi pf b bbs pbs
  idx : regs .x22 = BitVec.ofNat 64 k ∧ regs .x21 = BitVec.ofNat 64 pf.openings.length ∧
    regs .x23 = regs .x8 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k) ∧ regs .x18 = m.getMem (regs .x23 + 8#64)
  outer : (∃ c, regs .x27 = BitVec.ofNat 64 c ∧ pf.openings.length ≤ c ∧
      BufH (regs .x8) (GenF.Layouts.Vec.byteSize * c) bo) ∧ later.length + k + 1 = pf.openings.length ∧
    ∀ j (h : j < later.length), ∃ ph, pf.openings[k + 1 + j]? = some ph ∧
      PhaseAtH m (regs .x8 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * (k + 1 + j))) ph later[j]
  phase : ∃ ph, pf.openings[k]? = some ph ∧ i < ph.length ∧
    m.getMem (regs .x23 + 16#64) = BitVec.ofNat 64 ph.length ∧
    (∃ c, m.getMem (regs .x23) = BitVec.ofNat 64 c ∧ ph.length ≤ c ∧
      BufH (regs .x18) (GenF.Layouts.MerklePath.byteSize * c) bp) ∧
    regs .x24 = regs .x18 + BitVec.ofNat 64 (GenF.Layouts.MerklePath.byteSize * i + 0x20) ∧
    regs .x25 = regs .x18 + BitVec.ofNat 64 (GenF.Layouts.MerklePath.byteSize * ph.length + 0x20) ∧
    paths.length + i + 1 = ph.length ∧
    ∀ j (h : j < paths.length), ∃ o, ph[i + 1 + j]? = some o ∧
      PathAtH m (regs .x18 + BitVec.ofNat 64 (GenF.Layouts.MerklePath.byteSize * (i + 1 + j))) o paths[j]
  heap : ∃ τ, HeapPre env.alloc live [] τ m ∧ live.Perm (bbs ++ bo ++ bp ++ paths.flatten ++ later.flatten) ∧
    (bbs ++ bo ++ bp ++ paths.flatten ++ later.flatten).Nodup

/-- **What the bytecode's frees share** (labels 524 to 562): the bytecode's header at `0x58` (its outer buffer `o`
at `0x60`, in `s0`; its block count at `0x68`, in `s5`), the proof's blocks freed. -/
structure Fb (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) (o : Hole) : Prop where
  fr : Fr env words R0 m0 regs m
  dec : decodeInput words = some (bc, pi, pf) ∧ newOf bc = some b
  noFail : ¬ walkFail b (Model.digestBits pi) pf
  verdict : Verdict b pi pf (regs .x19)
  list : regs .x9 = allocW env + 8#64
  header : m.getMem (sl R0 0x58) = BitVec.ofNat 64 b.blocks.length ∧ m.getMem (sl R0 0x60) = regs .x8 ∧
    m.getMem (sl R0 0x68) = BitVec.ofNat 64 b.blocks.length ∧ regs .x21 = BitVec.ofNat 64 b.blocks.length ∧
    regs .x8 = BitVec.ofNat 64 o.addr ∧ o.size = alignSize (24 * b.blocks.length)

/-- **`M5B`, label 524**: blocks `0 ..= k` freed (`s6 = k`); the outer buffer and the later blocks' buffers live. -/
structure M5B (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) (o : Hole) (k : Nat)
    (later : List (List Hole)) : Prop where
  fb : Fb env words R0 m0 regs m bc pi pf b o
  idx : k < b.blocks.length ∧ regs .x22 = BitVec.ofNat 64 k ∧ later.length + k + 1 = b.blocks.length
  blocks : BlocksAt m (regs .x8 + BitVec.ofNat 64 (24 * (k + 1))) (b.blocks.drop (k + 1)) later
  heap : ∃ τ, HeapPre env.alloc live [] τ m ∧ live.Perm (o :: later.flatten) ∧ (o :: later.flatten).Nodup

/-- **`M5R`, label 537**: inside block `k`'s free (`s7` its header, `s2` its members' buffer `r`), members
`0 ..= j` freed (`s8` member `j`'s positions header plus `0x10`, `s9` the end). -/
structure M5R (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) (o r : Hole) (k j : Nat)
    (mems later : List (List Hole)) : Prop where
  fb : Fb env words R0 m0 regs m bc pi pf b o
  idx : k < b.blocks.length ∧ regs .x22 = BitVec.ofNat 64 k ∧ later.length + k + 1 = b.blocks.length ∧
    regs .x23 = regs .x8 + BitVec.ofNat 64 (24 * k) ∧ regs .x18 = m.getMem (regs .x23 + 8#64)
  blocks : BlocksAt m (regs .x8 + BitVec.ofNat 64 (24 * (k + 1))) (b.blocks.drop (k + 1)) later
  block : ∃ ms, b.blocks[k]? = some ms ∧ j < ms.length ∧ m.getMem (regs .x23) = BitVec.ofNat 64 ms.length ∧
    regs .x18 = BitVec.ofNat 64 r.addr ∧ r.size = alignSize (32 * ms.length) ∧
    regs .x24 = regs .x18 + BitVec.ofNat 64 (32 * j + 0x10) ∧
    regs .x25 = regs .x18 + BitVec.ofNat 64 (32 * ms.length + 0x10) ∧ mems.length + j + 1 = ms.length ∧
    ∀ i (h : i < mems.length), ∃ cnt, m.getMem (regs .x18 + BitVec.ofNat 64 (32 * (j + 1 + i) + 8)) = cnt ∧
      (mems[i] = [] ∧ cnt = 0#64 ∨ ∃ p, mems[i] = [p] ∧
        m.getMem (regs .x18 + BitVec.ofNat 64 (32 * (j + 1 + i) + 0x10)) = BitVec.ofNat 64 p.addr ∧
        p.size = alignSize (2 * cnt.toNat) ∧ 0 < cnt.toNat)
  heap : ∃ τ, HeapPre env.alloc live [] τ m ∧ live.Perm (o :: r :: mems.flatten ++ later.flatten) ∧
    (o :: r :: mems.flatten ++ later.flatten).Nodup

/-- **`M5V`, label 577**: everything freed but the bytecode's outer buffer when it was empty; `s3` the result's
first word plus one, `0` exactly where the Model rejects. -/
structure M5V (bc : List K) (pi : Digest) (pf : Proof) (b : Model.BytecodeRust) : Prop where
  fr : Fr env words R0 m0 regs m
  dec : decodeInput words = some (bc, pi, pf) ∧ newOf bc = some b
  noFail : ¬ walkFail b (Model.digestBits pi) pf
  verdict : (Model.verifyExecutionRust b (Model.digestBits pi) pf = none ↔ regs .x19 = 0#64)
  heap : ∃ τ, HeapPre env.alloc live [] τ m

end Rv64mc.ProofF.Main.Cut

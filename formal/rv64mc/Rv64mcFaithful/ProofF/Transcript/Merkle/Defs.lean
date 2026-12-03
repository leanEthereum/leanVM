/-
  Rv64mcFaithful.ProofF.Transcript.Merkle.Defs

  **The cut predicates of `Transcript::merkle` on the faithful image**
  (`GenF.Idx.Verifier.Transcript.Transcript.Merkle`, template
  `Rv64mc/GenF/Tmpl/Verifier/Transcript/Transcript/Merkle.lean`, 376 instructions, entry `0x80010aa4`), for track T:
  the frame every cut keeps and the predicates at the labels where the parts meet. The contract is
  `Shared/Contracts/Merkle.lean`'s `MerkleC` (`merkleC_iff` restates it over `Pre`, `Spec`, `Out` by name); the map
  is `campaign/faithful/maps/merkle.md`. Label `N` is the template's `Llabel N`, the executor's pc `2 N`, the
  image's address `0x80010aa4 + 4 N`.

  ## Arguments and frame

  `a0` the result's slot, `a1` the transcript, `a2` the root's address, `a3` `block_length`, `a4`, `a5` the queries'
  pointer and length, `a6` `leaf_words`. The frame is `0x180` bytes; `ra`, `s0`, `s1`, `s2` to `s11` are saved at
  `0x178` down to `0x118`. Its words (labels where written): `0x0` the phase's header (72), `0x8` the slot (79, or
  340 unchecked), `0x10` the paths' end (75), `0x18` the root's address (73), `0x20` the current path (141, before a
  sibling loop only), `0x28` `1 << 63`, the last rate lane's pad bit (78), `0x30 .. 0x48` the node (`keccak_hash`'s
  output at 127, the empty leaf's stores at 300 to 303, the check's stores at 83 to 86), `0x50 .. 0x110` the Keccak
  state of `hash_pair` and of the empty leaf, and `allocate_first_fit`'s result at `0x50 .. 0x60` (110).

  ## Cuts and parts

  The cuts, each a predicate of the registers `r` and memory `M` at its label:

  * `PathAt k` (label 98, `k < n`): path `k`'s turn, checked, the first `k` roots matched;
  * `SibAt k j` (label 174, `j < height`): level `j` of path `k`, the node `climbTo (P k) j` in registers;
  * `Chk' k` (label 83): path `k` climbed, its root in registers, the path at `0x20`;
  * `Chk k` (label 306): path `k` has no sibling, its root at `0x30` (`hash_leaf`'s output);
  * `Coll` (label 348): the phase accepted, the Model's `Ok` known, before the result's allocation;
  * `Ret` (label 325, the epilogue): `RetS` (the frame and `MerkleC`'s heap post in memory) and `ErrSlot` (on
    `Err`, the niche and the exact code, `errCode`: `1`, `4`, `5`, `6` or `7`) (both the `Ok` and every `Err` exit meet
    here, so the epilogue is proved once).

  The parts (from, to; the labels; the calls):

  1. `entry`: the entry to `PathAt 0`, `Coll` or `Ret`; 0 to 82, 319 to 324, 340 to 344, 370 to 373; none.
  2. `leaf`: `PathAt k` to `SibAt k 0`, `Chk k` or the stop; 98 to 149, 279 to 305, 374, 375;
     `allocate_first_fit`, `memcpy`, `keccak_hash`, `deallocate` or two `memset` and `keccak_f`, `halt`.
  3. `sib`: `SibAt k j` to `SibAt k (j + 1)` or `Chk' k`; 150 to 278; `memset`, `keccak_f`.
  4. `check`: `Chk' k` or `Chk k` to `PathAt (k + 1)`, `Coll` or `Ret` (code `7`); 83 to 97, 306 to 318, 345 to 347;
     `memcmp`.
  5. `collect`: `Coll` to `Ret`; 348 to 369, 370 to 373; `__rust_alloc`.
  6. `exit`: `Ret` to the return (the contract's post); 325 to 339; none.

  ## Dead on purpose (WFcommon rule 17)

  `campaign/faithful/contract-fuzz/liveness.py` over the template at every cut label, with `--exact-args`, each
  callee's arity, the saves `0x118 .. 0x178` (`Fr`), the result slots of `allocate_first_fit` (24 bytes at `0x50`)
  and `keccak_hash` (32 bytes at `0x30`) and `--ret` without `a0`, `a1` (`merkle` returns through the slot)
  (`contract-fuzz/liveness_merkle.log`), reports, beyond what each cut names, only these:

  * `0x58`, `0x60`, `0x68` at 98, 83 and 306: loaded at 297 to 299 on the empty leaf's path, after `memset(sp +
    0x58, 0, 0x70)` (290) and `keccak_f(sp + 0x50)` (295) wrote them (the tool does not know a callee's stores
    through a pointer); on the other paths `allocate_first_fit`'s result or the sibling level's stores write them
    first.

  Not reported by the tool and stated anyway: the node at `0x30 .. 0x48` in `Chk` (read by `memcmp` at 310 through
  `a0 = sp + 0x30`). Read through pointers, each restated at every cut before its read or read before the first cut:
  the root (`memcmp`'s second argument, at 91 and 310), by `Loop`'s `DigestAtH M (X.regs .x12) X.root` (`Pre` keeps
  it apart from the transcript but not from the slot, which is in `Out`, so `FrameW` alone does not keep it); the
  proof's blocks (the phase's header, each path's leaf, siblings and position, the leaves `collect` copies) and the
  `Proof`, by `Tr`'s `TranscriptAtH` at `M` (owning the entry's `bs`, `proofAddr` kept); the static words, by `Fr`'s
  `Static`. The queries are read only in part 1 (55 to 68), before any cut; `Ph` keeps what they decide.

  ## `Err` side apart (WFcommon rule 18)

  An `Err` exit's part proves `RetS` (whose `Post` now asks `MerkleC`'s `ErrWordOk`, from `ErrAt.errWordOk` and the
  literal's bound by `decide`) and `ErrAt X c M` (the niche and its own literal code `c`, facts of the run) in its
  main theorem, and `ErrSlot` in a lemma of its own, by `errSlot_of_errAt` from `errCode X = c` (a Model lemma of
  the branch); an `Ok` exit's part proves `ErrSlot` by `errSlot_of_some` from the Model's `some`. `exit` reads only
  `RetS`, so a later scope cut deletes those lemmas and `ErrSlot`, not a part proof.

  ## Main definitions

  * `Out`, `Pre`, `Spec`, `Ctx`, `Ctx.Ok`, `LinkOk`, `tabW`
  * `Fr`, `Hp`, `Tr`, `Ph`, `Fx`, `Ck`, `Loop`, `NodeR`, `Post`, `errCode`, `ErrAt`, `ErrSlot`
  * `PathAt`, `SibAt`, `Chk'`, `Chk`, `Coll`, `RetS`, `Ret`

  ## Main results

  * `merkleC_iff`, `offsets`, `debruijn_table`, `errSlot_of_errAt`, `errSlot_of_some`, `errCode_lt`,
    `ErrAt.errWordOk`, `ErrSlot.errWordOk`
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Merkle
import Rv64mc.Proof.Merkle.RootP
import Rv64mc.GenF.Needs
import Rv64mc.GenF.Tmpl.Verifier.Transcript.Transcript.Merkle

namespace Rv64mc.ProofF.Transcript.Merkle

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Compile

/-! ## `MerkleC` by name -/

/-- `MerkleC`'s write set beyond the heap's: the slot's 24 bytes and the transcript's 360. -/
abbrev Out : (Reg → Word) → MachineState → Word → Prop :=
  fun regs _ a => ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultVecE.byteSize) ∨
    ((regs .x11).toNat ≤ a.toNat ∧ a.toNat < (regs .x11).toNat + GenF.Layouts.Transcript.byteSize)

/-- `MerkleC`'s precondition. -/
abbrev Pre (env : EnvH) (t : Model.TState) (bs : List Hole) (root : List (BitVec 8)) (qs : List Word) :
    List Hole → List Hole → Nat → (Reg → Word) → MachineState → Prop :=
  fun live own _ regs m => own = [] ∧
    TranscSlotPre env live bs (regs .x2) (regs .x11) (regs .x10) GenF.Layouts.ResultVecE.byteSize t m ∧
    DigestAtH m (regs .x12) root ∧
    InputOk env live (regs .x2) (regs .x11) (regs .x12) GenF.Layouts.Digest.byteSize ∧
    regs .x15 = BitVec.ofNat 64 qs.length ∧ WordsAt m (regs .x14) qs ∧ (qs = [] ∨ (regs .x14).toNat % 8 = 0) ∧
    InputOk env live (regs .x2) (regs .x11) (regs .x14) (GenF.Layouts.K.byteSize * qs.length) ∧
    regs .x13 ≠ 0#64

/-- `MerkleC`'s postcondition on the live set `live'` (its unused result registers dropped). -/
abbrev Spec (env : EnvH) (t : Model.TState) (bs : List Hole) (root : List (BitVec 8)) (qs : List Word)
    (live : List Hole) (regs : Reg → Word) (m m' : MachineState) (live' : List Hole) : Prop :=
  match (Model.TM.merkle root (regs .x13) qs (regs .x16).toNat).run t with
  | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
      PVecAtH GenF.Layouts.SliceE.byteSize (KSliceAtH bs) m' (regs .x10) rows bufs ∧
      TranscriptAtH env m' (regs .x11) t' bs ∧ proofAddr m' (regs .x11) = proofAddr m (regs .x11)
  | none => live'.Perm live ∧ m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.tagOffset) =
      BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
      ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0)

/-- **`MerkleC` is `ContractXTH` over `Pre`, `Spec` and `Out`**, by definition. -/
theorem merkleC_iff {env : EnvH} {p : Lprog (Op Reg) Reg} {i need : Nat} :
    MerkleC env p i need ↔ ∀ (t : Model.TState) (bs : List Hole) (root : List (BitVec 8)) (qs : List Word),
      ContractXTH env p i need (Pre env t bs root qs)
        (fun live _ _ regs m _ m' live' => Spec env t bs root qs live regs m m' live') Out
        (fun regs _ => merkleP (regs .x16).toNat (regs .x15).toNat) (fun regs _ => merkleD (regs .x15).toNat)
        (fun _ _ _ _ _ => False) :=
  Iff.rfl

/-- **The literals the cuts use, against `GenF.Layouts`**: the openings' pointer in a `Proof`, a phase's header
size, a `Vec`'s pointer and length, a `MerklePath`'s size and its siblings' pointer, a `Digest`'s size, the frame's
size (`0xfffffffffffffe80` is `-0x180`), the pad bit, the slot's tag offset, a `K`'s size. -/
theorem offsets :
    32 = GenF.Layouts.Proof.merkle_openings + GenF.Layouts.Vec.ptr ∧ 24 = GenF.Layouts.Vec.byteSize ∧
      8 = GenF.Layouts.Vec.ptr ∧ 16 = GenF.Layouts.Vec.len ∧ 56 = GenF.Layouts.MerklePath.byteSize ∧
      32 = GenF.Layouts.MerklePath.siblings + GenF.Layouts.Vec.ptr ∧ 32 = GenF.Layouts.Digest.byteSize ∧
      0xfffffffffffffe80#64 = -(0x180#64) ∧ 0x8000000000000000#64 = 1#64 <<< 63 ∧
      0 = GenF.Layouts.ResultVecE.tagOffset ∧ 8 = GenF.Layouts.ResultVecE.Err.f0 ∧ 8 = GenF.Layouts.K.byteSize ∧
      [1, 4, 5, 6, 7] = [GenF.Layouts.VerifierError.NotPowerOfTwo.tag,
        GenF.Layouts.VerifierError.MerkleOpeningMissing.tag, GenF.Layouts.VerifierError.MerkleOpeningShape.tag,
        GenF.Layouts.VerifierError.MerkleOpeningPosition.tag, GenF.Layouts.VerifierError.MerkleRootMismatch.tag] := by
  decide

/-- The image's nine doublewords from `0xa0000600`, holding the de Bruijn table's 64 bytes from `0xa0000603`. -/
def tabW : List Word := [0x0307020100726f72#64, 0x091c0e190413080d#64, 0x0f261a1105281422#64,
  0x1536231f0a301d2e#64, 0x18120c063f392932#64, 0x1e2f2d251027211b#64, 0x2420170b3e383135#64,
  0x3c332b163d37342c#64, 0x03070201003a3b2a#64]

/-! ## One call -/

/-- **One call of `merkle`**: the entry's registers and memory, its stack top, and the contract's ghosts (the
transcript's state and its proof's blocks, the root, the queries, the blocks in use, the top bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  top : Word
  t : Model.TState
  bs : List Hole
  root : List (BitVec 8)
  qs : List Word
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: `top - 0x180`. -/
def sp : Word := X.top + 0xfffffffffffffe80#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- The entry's write set (the contract's `HeapW`, owning nothing). -/
def Wr : Word → Prop := HeapW X.env X.live [] Out X.regs X.m

/-- `leaf_words`. -/
def w : Nat := (X.regs .x16).toNat

/-- The tree's height, `log2_strict(block_length)` where it succeeds. -/
def height : Nat := (Model.log2StrictRust (X.regs .x13)).getD 0

/-- The phase the call reads, where it exists. -/
def phase : List Opening := (X.t.proof.openings[X.t.openingOffset]?).getD []

/-- The phase's paths. -/
def paths : List Model.MerklePathRust := X.phase.map Model.MerklePathRust.ofOpening

/-- The number of paths. -/
def n : Nat := X.paths.length

/-- Path `k`. -/
def P (k : Nat) : Model.MerklePathRust := X.paths.getD k ⟨0#64, [], []⟩

/-- The transcript after the opening offset's store (label 33), the Model's on `Ok`. -/
def t1 : Model.TState := { X.t with openingOffset := X.t.openingOffset + 1 }

/-- The `Proof`'s address. -/
def q : Word := proofAddr X.m (X.regs .x11)

/-- The phase's header: the openings' buffer plus `24` per earlier phase (labels 23 to 27). -/
def hdr : Word := X.m.getMem (X.q + 32#64) + BitVec.ofNat 64 (24 * X.t.openingOffset)

/-- The paths' buffer (label 29). -/
def pp : Word := X.m.getMem (X.hdr + 8#64)

/-- Path `k`'s address. -/
def path (k : Nat) : Word := X.pp + BitVec.ofNat 64 (56 * k)

/-- Path `k`'s siblings' buffer (label 140). -/
def sibs (k : Nat) : Word := X.m.getMem (X.path k + 32#64)

/-- **The call's constants every part takes**, with `need` bytes of stack; none depends on the state at a cut:
* `need_ge`, `room`, `align`: the generated need, `HoldsTH`'s entry room and the stack top's alignment (the frame's
  `0x180` bytes and the callees' needs below `X.sp`).
* `win`: the windows at the entry (at a cut's state by `WindowsH.after` from `Fr`'s `M.code = X.m.code`).
* `alloc`: the image's allocator (parts 2, 5: the allocator's sites).
* `dmul`, `dtab`: the de Bruijn multiplier and the nine doublewords holding its 64-byte table from `0xa0000603`
  (part 1, labels 37 and 45; `debruijn_table`). -/
structure Ok (need : Nat) : Prop where
  need_ge : GenF.Needs.Verifier.Transcript.Transcript.Merkle ≤ need
  room : X.env.stackLimit.toNat + need ≤ X.top.toNat
  align : X.top.toNat % 16 = 0
  win : WindowsH X.env X.top X.m
  alloc : X.env.alloc = AllocEnv.image
  dmul : (0xa00003d0#64, 0x0218a392cd3d5dbf#64) ∈ X.env.data
  dtab : ∀ k (h : k < 9), (0xa0000600#64 + BitVec.ofNat 64 (8 * k), tabW[k]) ∈ X.env.data

end Ctx

/-- **The template's Link facts the parts take**: the allocator's static and the two static objects' addresses
(`d_c8_14ca7de5` the multiplier, `d_c64_b1d69b10` the table). `rfl` at the image's link. -/
def LinkOk (L : GenF.Verifier.Transcript.Transcript.Merkle.Link) : Prop :=
  L.d_ALLOCATOR.addr = 0xa0002008#64 ∧ L.d_c8_14ca7de5.addr = 0xa00003d0#64 ∧
    L.d_c64_b1d69b10.addr = 0xa0000603#64

/-- **The de Bruijn table's entry for `2^h`** (labels 38 to 45) read from `tabW`: `h`. -/
theorem debruijn_table : ∀ h : Fin 64, ∃ k, ∃ hk : k < 9,
    alignToDword (0xa0000603#64 + ((BitVec.ofNat 64 (2 ^ h.val) &&& 0#64 - BitVec.ofNat 64 (2 ^ h.val)) *
      0x0218a392cd3d5dbf#64) >>> 58) = 0xa0000600#64 + BitVec.ofNat 64 (8 * k) ∧
    BitVec.zeroExtend 64 (extractByte tabW[k] (byteOffset (0xa0000603#64 +
      ((BitVec.ofNat 64 (2 ^ h.val) &&& 0#64 - BitVec.ofNat 64 (2 ^ h.val)) * 0x0218a392cd3d5dbf#64) >>> 58))) =
      BitVec.ofNat 64 h.val := by
  decide

/-! ## What every cut keeps -/

/-- **The entry and the frame**: the contract's precondition at the entry (every input's window, constant over the
call), `sp`, the thirteen saved registers; the memory outside the entry's write set kept, the static data, the
code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Pre X.env X.t X.bs X.root X.qs X.live [] X.τ X.regs X.m ∧ X.regs .x2 = X.top ∧ r .x2 = X.sp ∧
    M.getMem (X.at_ 0x178) = X.regs .x1 ∧ M.getMem (X.at_ 0x170) = X.regs .x8 ∧
    M.getMem (X.at_ 0x168) = X.regs .x9 ∧ M.getMem (X.at_ 0x160) = X.regs .x18 ∧
    M.getMem (X.at_ 0x158) = X.regs .x19 ∧ M.getMem (X.at_ 0x150) = X.regs .x20 ∧
    M.getMem (X.at_ 0x148) = X.regs .x21 ∧ M.getMem (X.at_ 0x140) = X.regs .x22 ∧
    M.getMem (X.at_ 0x138) = X.regs .x23 ∧ M.getMem (X.at_ 0x130) = X.regs .x24 ∧
    M.getMem (X.at_ 0x128) = X.regs .x25 ∧ M.getMem (X.at_ 0x120) = X.regs .x26 ∧
    M.getMem (X.at_ 0x118) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The heap at a cut**: the ghost allocator in memory with the entry's blocks in use and the top at most `τ`
(each leaf's buffer freed before the next cut restores the hole list; a looser top, `τ` plus the leaf's charge,
would let the result's buffer end above `τ + merkleD`, past `MerkleC`'s drift). -/
def Hp (X : Ctx) (M : MachineState) : Prop :=
  ∃ h, AllocAt X.env.alloc M h X.live ∧ h.list.hi ≤ X.τ

/-- **The transcript** at `t1` (the opening offset advanced), owning the entry's proof blocks, its proof where it
was. -/
def Tr (X : Ctx) (M : MachineState) : Prop :=
  TranscriptAtH X.env M (X.regs .x11) X.t1 X.bs ∧ proofAddr M (X.regs .x11) = X.q

/-- **The phase accepted** (`Model.TM.merkle`'s first four tests): `log2_strict` succeeds, the phase exists, every
path has `leaf_words` words and `height` siblings, and the positions are the queries. -/
def Ph (X : Ctx) : Prop :=
  Model.log2StrictRust (X.regs .x13) = some X.height ∧
    X.t.proof.openings[X.t.openingOffset]? = some X.phase ∧
    X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = true ∧
    X.paths.map (·.leafIndex) = X.qs

/-- **The frame's fixed words** (labels 72 to 79): the phase's header, the slot, the paths' end, the root's address,
the pad bit. -/
def Fx (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x0) = X.hdr ∧ M.getMem (X.at_ 0x8) = X.regs .x10 ∧
    M.getMem (X.at_ 0x10) = X.pp + BitVec.ofNat 64 (56 * X.n) ∧ M.getMem (X.at_ 0x18) = X.regs .x12 ∧
    M.getMem (X.at_ 0x28) = 0x8000000000000000#64

/-- **Path `k`'s turn in checked mode**: the transcript checked, `k < n`, the first `k` roots the root. -/
def Ck (X : Ctx) (k : Nat) : Prop :=
  X.t.checked = true ∧ k < X.n ∧ (X.paths.take k).all (·.root == X.root) = true

/-- **What the checking loop's cuts share**, the root at `M` among them (`memcmp` reads it in part 4; `Pre` leaves
it free to overlap the slot, which `FrameW` does not keep). -/
def Loop (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Hp X M ∧ Tr X M ∧ Ph X ∧ Fx X M ∧ Ck X k ∧ DigestAtH M (X.regs .x12) X.root

/-- **The node `d` in `s10`, `s11`, `s0`, `s2`**: its four little-endian doublewords (`Digest::words`). -/
def NodeR (r : Reg → Word) (d : List (BitVec 8)) : Prop :=
  r .x26 = (Model.digestWordsRust d).getD 0 0 ∧ r .x27 = (Model.digestWordsRust d).getD 1 0 ∧
    r .x8 = (Model.digestWordsRust d).getD 2 0 ∧ r .x18 = (Model.digestWordsRust d).getD 3 0

/-- **`MerkleC`'s heap post** at `M`, over the entry's live set and top. -/
def Post (X : Ctx) (M : MachineState) : Prop :=
  HeapPost X.env.alloc X.live [] X.τ (merkleD (X.regs .x15).toNat)
    (Spec X.env X.t X.bs X.root X.qs X.live X.regs X.m M) M

/-! ## The cuts -/

/-- **Path `k`'s turn** (label 98): `s2` its address. -/
def PathAt (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M ∧ r .x18 = X.path k

/-- **Level `j` of path `k`** (label 174, `j < height`): the path at `0x20`; `j` in `s5`, the sibling's address
and the siblings' end in `s6`, `s8`, the position in `s7`; the node `climbTo (P k) j` in registers. -/
def SibAt (X : Ctx) (k j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M ∧ M.getMem (X.at_ 0x20) = X.path k ∧ j < X.height ∧ r .x21 = BitVec.ofNat 64 j ∧
    r .x22 = X.sibs k + BitVec.ofNat 64 (32 * j) ∧ r .x24 = X.sibs k + BitVec.ofNat 64 (32 * X.height) ∧
    r .x23 = (X.P k).leafIndex ∧ NodeR r (Proof.Merkle.RootP.climbTo (X.P k) j)

/-- **Path `k` climbed** (label 83): the path at `0x20`, its root in registers. -/
def Chk' (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M ∧ M.getMem (X.at_ 0x20) = X.path k ∧ NodeR r (X.P k).root

/-- **Path `k` has no sibling** (label 306): `s2` its address, its root at `0x30`. -/
def Chk (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Loop X k r M ∧ r .x18 = X.path k ∧ DigestAtH M (X.at_ 0x30) (X.P k).root

/-- **The phase accepted** (label 348): the slot at `0x8`, the paths' buffer in `s2`, their number in `a5`, the
queries' count (`merkleP`, `merkleD` take `|qs|`); the Model's `Ok` with the leaves and `t1`. -/
def Coll (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Hp X M ∧ Tr X M ∧ M.getMem (X.at_ 0x8) = X.regs .x10 ∧ r .x18 = X.pp ∧
    r .x15 = BitVec.ofNat 64 X.n ∧ X.n = X.qs.length ∧
    (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = some (X.paths.map (·.leaf), X.t1)

/-- **The error the code stores where the Model fails**, in `Model.TM.merkle`'s order of tests: `NotPowerOfTwo`
(`1`, label 17), `MerkleOpeningMissing` (`4`, 81), `MerkleOpeningShape` (`5`, 319), `MerkleOpeningPosition` (`6`,
321, a count or a position), `MerkleRootMismatch` (`7`, 313). -/
def errCode (X : Ctx) : Nat :=
  if Model.log2StrictRust (X.regs .x13) = none then GenF.Layouts.VerifierError.NotPowerOfTwo.tag
  else if X.t.proof.openings[X.t.openingOffset]? = none then GenF.Layouts.VerifierError.MerkleOpeningMissing.tag
  else if X.paths.all (fun p ↦ p.leaf.length == X.w && p.siblings.length == X.height) = false then
    GenF.Layouts.VerifierError.MerkleOpeningShape.tag
  else if X.paths.map (·.leafIndex) ≠ X.qs then GenF.Layouts.VerifierError.MerkleOpeningPosition.tag
  else GenF.Layouts.VerifierError.MerkleRootMismatch.tag

/-- **One `Err` exit's stores**: the niche at `sret + 0`, the code `c` at `sret + 8` (the exit's literal: `1` at
label 17, `4` at 81, `5` at 319, `6` at 321, `7` at 313). -/
def ErrAt (X : Ctx) (c : Nat) (M : MachineState) : Prop :=
  M.getMem (X.regs .x10) = BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.tag ∧
    M.getMem (X.regs .x10 + 8#64) = BitVec.ofNat 64 c

/-- **The slot's error, exactly** where the Model fails: `ErrAt` at `errCode` (`MerkleC`'s `Err` post pins the niche
and only bounds the code, `ErrWordOk`; `ErrSlot.errWordOk`). -/
def ErrSlot (X : Ctx) (M : MachineState) : Prop :=
  (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none → ErrAt X (errCode X) M

/-- **The epilogue's safety half** (label 325): the frame and `MerkleC`'s heap post in memory, all that `exit`
reads. -/
def RetS (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Post X M

/-- **The epilogue** (label 325): `RetS`, and on `Err` the exact code. -/
def Ret (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  RetS X r M ∧ ErrSlot X M

/-- An `Err` exit's `ErrSlot` lemma: its stores and the branch's code. -/
theorem errSlot_of_errAt {X : Ctx} {c : Nat} {M : MachineState} (h : ErrAt X c M) (hc : errCode X = c) :
    ErrSlot X M :=
  fun _ => hc ▸ h

/-- Every code `errCode` names is a `VerifierError` variant. -/
theorem errCode_lt (X : Ctx) : errCode X < errVariants := by
  unfold errCode; split_ifs <;> decide

/-- An `Err` exit's stores give `MerkleC`'s `ErrWordOk`, for a code naming a variant. -/
theorem ErrAt.errWordOk {X : Ctx} {c : Nat} {M : MachineState} (h : ErrAt X c M) (hc : c < errVariants) :
    ErrWordOk M (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) := by
  unfold ErrWordOk
  rw [show X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0 = X.regs .x10 + 8#64 from rfl, h.2,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hc (by decide))]
  exact hc

/-- `ErrSlot` implies `MerkleC`'s `Err` word bound. -/
theorem ErrSlot.errWordOk {X : Ctx} {M : MachineState} (h : ErrSlot X M)
    (hn : (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = none) :
    ErrWordOk M (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) :=
  (h hn).errWordOk (errCode_lt X)

/-- An `Ok` exit's `ErrSlot` lemma: the Model succeeds. -/
theorem errSlot_of_some {X : Ctx} {M : MachineState} {v : List (List Word) × Model.TState}
    (h : (Model.TM.merkle X.root (X.regs .x13) X.qs X.w).run X.t = some v) : ErrSlot X M :=
  fun hn => absurd (h.symm.trans hn) (by simp)

end Rv64mc.ProofF.Transcript.Merkle

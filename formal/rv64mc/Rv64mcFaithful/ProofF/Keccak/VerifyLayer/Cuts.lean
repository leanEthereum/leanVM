/-
  Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Cuts

  **The cut predicates of `verify_layer`** (`campaign/faithful/maps/verify-layer.md`, section 5), the states between
  the parts of its proof. Each is a predicate on the registers `r` and the memory `M` at a label of the template
  (instruction `2 N` of its body for label `N`), over the call's entry `E` (`Ent`: the program, the entry's
  registers, memory, live set, `τ`, the transcript state, the shape, the step, the claim). Their Python twins are
  `campaign/faithful/contract-fuzz/contracts/k2_verifylayer.py`'s `CUTS`, checked by `capture.py --cut` at every
  dynamic visit on the fixtures.

  **Every cut** (`Base`): `sp` the entry's minus the frame (`0x4e0`); the 13 callee-saved registers' slots; the memory
  changed since the entry only within the contract's write set (`HeapW` at the entry, `FrameW`); the static data;
  the code; the heap (`Heap`): the ghost allocator in memory with the entry's blocks in use and the call's own
  `bs`, fresh, distinct, ending at most `spent` above `τ`, the top at most `τ + spent`; every word of an entry block
  as at the entry (the call writes none: it owns nothing). `spent` is the sum of the charges of the allocations made
  so far (each callee's drift), so that a callee entered there finds its room within `vlP`.

  **The Model's state** at a cut is the transcript state `tk` the Model has reached, given by the run equations of
  the steps of `Model.verifyLayerRust` taken so far (`(Model.TM.nextScalars 47).run V.t = some (product, t1)`, ...),
  with the transcript in memory at `tk` (`Tr`). The values computed so far are the Model's prefixes
  (`projAcc`, `funcAcc`, `iotaAcc`, `rcAcc`, `powersAcc`).

  ## Main definitions

  * `Ent`, `At`, `savedRegs`, `Saved`, `Wr`, `Heap`, `Base`, `Tr`, `EBuf`
  * the Model's prefixes: `projTerm`, `projAcc`, `funcAcc`, `iotaAcc`, `rcAcc`, `powersAcc`
  * the cuts, by label: `C74`, `J` (the 14 joins), `C300`, `C421`, `C449`, `C361`, `C459`, `C465`, `C549`, `C1193`,
    `C627`, `C684`, `C764`, `C857`, `C1093`, `C1185`, `C1249`, `C1257`, `C1267`, `C1351`, `C1589`, `C1658`, `C1444`,
    `C1487`, `C1497`, `C1508`, `C1519`, `C1529`, `C1539`, `C1561`, `C1572`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Defs
import Rv64mc.Core.Repr

namespace Rv64mc.ProofF.Keccak.VerifyLayer

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending

/-! ## The entry and every cut's common part -/

/-- **The call's entry**: the program and the function's index, the continuation's goal `Q`, the frame it returns
to, the entry's registers and memory, the ghost live set and bound, and the contract's universally quantified
arguments. -/
structure Ent where
  env : EnvH
  p : Lprog (Op Reg) Reg
  i : Nat
  Q : State rvIsa → Prop
  ret : Word
  top : Word
  rest : List Frame
  regs : Reg → Word
  m : MachineState
  live : List Hole
  τ : Nat
  t : Model.TState
  bs : List Hole
  shape : Model.KeccakShape
  step : Nat
  c : KeccakClaim
  cbs : List Hole

namespace Ent

/-- The frame's base, `top - 0x4e0`. -/
def sp (V : Ent) : Word := V.top + 0xfffffffffffffb20#64

/-- The frame slot at `sp + off`. -/
def sl (V : Ent) (off : Nat) : Word := V.sp + BitVec.ofNat 64 off

/-- The transcript, the result's slot, the claim's header. -/
def tr (V : Ent) : Word := V.regs .x11
def res (V : Ent) : Word := V.regs .x10
def ca (V : Ent) : Word := V.regs .x15

/-- `pack_bits`. -/
def pb (V : Ent) : Nat := V.shape.logSteps - 4

/-- The segments `iota` visits: `segments()`, or fewer where `eq_kernel`'s vector is shorter (`zip`'s `take`). -/
def nseg (V : Ent) : Nat := min V.shape.segments (2 ^ (V.c.point.length - V.pb))

end Ent

/-- **The state at instruction `pc` of `verify_layer`**, with registers `r` and memory `M`. -/
abbrev At (V : Ent) (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total V.p stmtCtx (WinOk V.p) V.Q ⟨⟨V.i, pc, V.ret, V.top⟩ :: V.rest, r, M⟩

/-- The callee-saved registers, in the order of their slots from `sp + 0x4d8` down. -/
def savedRegs : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- **The prologue's slots**: each callee-saved register's entry value at `sp + 0x4d8 - 8 k`. -/
def Saved (V : Ent) (M : MachineState) : Prop :=
  ∀ k (h : k < savedRegs.length), M.getMem (V.sl (0x4d8 - 8 * k)) = V.regs savedRegs[k]

/-- The contract's write set at the entry. -/
def Wr (V : Ent) : Word → Prop := HeapW V.env V.live [] VlOut V.regs V.m

/-- **The heap at a cut**: the ghost allocator in memory with the entry's blocks and the call's own `bs` in use, the
top at most `τ + spent`; `bs` fresh, distinct, each ending at most `spent` above `τ`; every word of an entry block as
at the entry. -/
def Heap (V : Ent) (bs : List Hole) (spent : Nat) (M : MachineState) : Prop :=
  (∃ h, AllocAt V.env.alloc M h (bs ++ V.live) ∧ h.list.hi ≤ V.τ + spent) ∧ bs.Nodup ∧
    (∀ b ∈ bs, b ∉ V.live ∧ b.stop ≤ V.τ + spent) ∧
    ∀ b ∈ V.live, ∀ a : Word, b.Mem a.toNat → M.getMem a = V.m.getMem a

/-- **Every cut's common part.** -/
def Base (V : Ent) (bs : List Hole) (spent : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = V.sp ∧ Saved V M ∧ FrameW (Wr V) V.m M ∧ V.env.Static M ∧ M.code = V.m.code ∧ Heap V bs spent M

/-- **The transcript at the Model's state `tk`**, owning the entry's proof blocks `V.bs` (T's explicit form, carried
from the entry), its proof where it was (`_bs`, the call's blocks, is unused and kept so that every cut reads
alike). -/
def Tr (V : Ent) (_bs : List Hole) (tk : Model.TState) (M : MachineState) : Prop :=
  TranscriptAtH V.env M V.tr tk V.bs ∧ proofAddr M V.tr = proofAddr V.m V.tr

/-- **A buffer of `E`s** at `ptr` of capacity `cap` holding `xs`, owning `b` (`BufH`). -/
def EBuf (M : MachineState) (ptr : Word) (cap : Nat) (xs : List E) (b : List Hole) : Prop :=
  BufH ptr (GenF.Layouts.E.byteSize * cap) b ∧ xs.length ≤ cap ∧
    ptr.toNat + GenF.Layouts.E.byteSize * cap < 2 ^ 64 ∧ EListAt M ptr (xs.map Model.limbs)

/-- `mu`'s buffer pointer, read from the claim's header. -/
def muPtr (V : Ent) (M : MachineState) : Word :=
  M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr))

/-- `x` holds the limbs of `e`. -/
def LimbsIn (lo hi : Word) (e : E) : Prop := lo = (Model.limbs e).1 ∧ hi = (Model.limbs e).2

/-! ## The Model's prefixes -/

/-- The projected value's term `c`: the instance weights of the masks holding `c`, times `product[c]`. -/
def projTerm (mu product : List E) (c : Nat) : E :=
  Model.sumRust (((List.range 16).filter fun i ↦ Model.bit64 (Model.rmfeProjectRust.getD i 0#64) c).map
    fun i ↦ mu.getD i 0) * product.getD c 0

/-- The projected value's first `c` terms (`Model.projectedRust` at `c = 47`). -/
def projAcc (mu product : List E) (c : Nat) : E := Model.sumRust ((List.range c).map (projTerm mu product))

/-- The functional of `c` over the first `k` masks (`projTerm`'s sum at `k = 16`). -/
def funcAcc (mu : List E) (c k : Nat) : E :=
  Model.sumRust (((List.range k).filter fun i ↦ Model.bit64 (Model.rmfeProjectRust.getD i 0#64) c).map
    fun i ↦ mu.getD i 0)

/-- The round constant of segment `seg` at `step`. -/
def rc (shape : Model.KeccakShape) (step seg : Nat) : Word :=
  Model.keccakRCRust.getD (shape.depth * (seg + 1) - step - 1) 0#64

/-- The xor of the first `z` position weights selected by `constant`'s bits (`iotaRust`'s inner sum at `z = 64`). -/
def rcAcc (weights : List E) (constant : Word) (z : Nat) : E :=
  Model.sumRust (((List.range z).filter fun z' ↦ Model.bit64 constant z').map fun z' ↦ weights.getD z' 0)

/-- `iota` over the first `n` segments (`Model.iotaRust` at `n = segments`). -/
def iotaAcc (shape : Model.KeccakShape) (step : Nat) (claim : KeccakClaim) (n : Nat) : E :=
  ((Model.eqKernelRust (claim.point.drop shape.packBits)).zipIdx.take n).foldl
    (fun iota (ws : E × ℕ) ↦ iota + ws.1 * rcAcc claim.weights (rc shape step ws.2) 64) 0

/-- The powers after the first `b` (`Model.instancePowersRust` at `b = 24`). -/
def powersAcc (s : E) (b : Nat) : List E :=
  (List.range' 1 (b - 1)).foldl (fun p b ↦ p.set b (p.getD (b - 1) 0 * s)) (List.replicate 24 1)

/-! ## The frame's slots before the instance weights (labels 29 to 548) -/

/-- **The slots of the first steps**: the transcript, the result, the claim, `step`, `log_steps` (until label 306),
`depth`, the product's header (`0x50` cap, `0x58` ptr, `0x238` len). -/
def Sl1 (V : Ent) (M : MachineState) (pcap : Nat) (pptr : Word) : Prop :=
  M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x1f8) = BitVec.ofNat 64 V.step ∧ M.getMem (V.sl 0x208) = BitVec.ofNat 64 V.shape.depth ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧
    M.getMem (V.sl 0x238) = BitVec.ofNat 64 47

/-- **The product's check** (`whenChecked (require (projected + iota · Σ mu = value))`), passed or skipped at `t1`:
carried from label 549 to the end, where the whole run's equation needs it. -/
def PC (V : Ent) (product : List E) (t1 : Model.TState) : Prop :=
  (Model.TM.whenChecked (Model.TM.require (Model.projectedRust V.c.mu product +
    Model.iotaRust V.shape V.step V.c * Model.sumRust V.c.mu = V.c.value))).run t1 = some ((), t1)

/-- **The product** (`next_scalars(47)`'s `Ok`): the Model's step, the vector's buffer `bP`, the transcript at `t1`. -/
def Prod (V : Ent) (product : List E) (t1 : Model.TState) (pcap : Nat) (pptr : Word) (bP : List Hole)
    (M : MachineState) : Prop :=
  (Model.TM.nextScalars 47).run V.t = some (product, t1) ∧ product.length = 47 ∧ EBuf M pptr pcap product bP

/-- The `RMFE_PROJECT` masks the loop reads from its frame, `(offset, index)`: the prologue copies them there
(labels 47 to 72, from the static data and one built constant); the loop reads masks 2, 10, 11, 12, 14 and 15 from
the static data or as immediates. Read off the template, checked by `capture.py --cut vl-proj-head`. -/
def maskSlots : List (Nat × Nat) :=
  [(0x210, 13), (0x218, 9), (0x220, 8), (0x228, 7), (0x230, 6), (0x240, 5), (0x248, 4), (0x250, 3)]

/-- **The masks' slots.** -/
def Masks (V : Ent) (M : MachineState) : Prop :=
  ∀ q ∈ maskSlots, M.getMem (V.sl q.1) = Model.rmfeProjectRust.getD q.2 0#64

/-! ## The projected loop (labels 74 to 299) -/

/-- **Label 74, the projected loop's head** at `c < 47`: `c` in `x20`, `mu`'s pointer and length (16) in `x21`, `x16`
and the slot `0x258`, the product's cursor `x17 = ptr + 16 c + 8`, `(x8, x24)` the first `c` terms; the slots and the
masks. -/
def C74 (V : Ent) (c : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP, c < 47 ∧ Base V bP (nsD 47) r M ∧ Tr V bP t1 M ∧ Prod V product t1 pcap pptr bP M ∧
    Sl1 V M pcap pptr ∧ M.getMem (V.sl 0x200) = BitVec.ofNat 64 V.shape.logSteps ∧ Masks V M ∧
    M.getMem (V.sl 0x258) = 16#64 ∧ V.t.checked ∧
    r .x20 = BitVec.ofNat 64 c ∧ r .x16 = 16#64 ∧
    r .x21 = muPtr V M ∧
    r .x17 = pptr + BitVec.ofNat 64 (16 * c + 8) ∧
    LimbsIn (r .x8) (r .x24) (projAcc V.c.mu product c)

/-- **The join of diamond `k`** (`k < 14`; labels 101, 111, ..., 225, 234): `C74`'s state at `c`, with
`(x25, x26)` the functional of `c` over the first `k + 3` masks and, before the last join, `x10 = 1 << c`. -/
def J (V : Ent) (c k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP, c < 47 ∧ k < 14 ∧ Base V bP (nsD 47) r M ∧ Tr V bP t1 M ∧
    Prod V product t1 pcap pptr bP M ∧ Sl1 V M pcap pptr ∧
    M.getMem (V.sl 0x200) = BitVec.ofNat 64 V.shape.logSteps ∧ Masks V M ∧ M.getMem (V.sl 0x258) = 16#64 ∧
    V.t.checked ∧ r .x20 = BitVec.ofNat 64 c ∧ r .x16 = 16#64 ∧
    r .x21 = muPtr V M ∧
    r .x17 = pptr + BitVec.ofNat 64 (16 * c + 8) ∧ LimbsIn (r .x8) (r .x24) (projAcc V.c.mu product c) ∧
    (k < 13 → r .x10 = 1#64 <<< c) ∧ LimbsIn (r .x25) (r .x26) (funcAcc V.c.mu c (k + 3))

/-- The labels of the 14 joins. -/
def joinLabel : List Nat := [101, 111, 121, 131, 141, 151, 161, 171, 182, 193, 204, 214, 225, 234]

/-- **Label 300, past the projected loop**: `(x8, x24)` the projected value. -/
def C300 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP, Base V bP (nsD 47) r M ∧ Tr V bP t1 M ∧ Prod V product t1 pcap pptr bP M ∧
    Sl1 V M pcap pptr ∧ M.getMem (V.sl 0x200) = BitVec.ofNat 64 V.shape.logSteps ∧ V.t.checked ∧
    M.getMem (V.sl 0x258) = 16#64 ∧ r .x21 = muPtr V M ∧
    LimbsIn (r .x8) (r .x24) (Model.projectedRust V.c.mu product)

/-! ## `iota` (labels 300 to 458) -/

/-- **The round constants' table at `a`** (the static data's `KECCAK_RC`, 24 words): 8-aligned, its 192 bytes in a
window (label 440 loads through it) below `lim` (the stack limit, so no frame store or callee reaches it), each
word the Model's. -/
def RcTab (lim : Word) (M : MachineState) (a : Word) : Prop :=
  a.toNat % 8 = 0 ∧ inWindow a 192 = true ∧ a.toNat + 184 < lim.toNat ∧
    ∀ k, k < 24 → M.getMem (a + BitVec.ofNat 64 (8 * k)) = Model.keccakRCRust.getD k 0#64

/-- **`iota`'s state** after `eq_kernel(&point[pack_bits..])`: the segments' vector (`0x210` its pointer, its block
`bS`, `2^(point.len - pack_bits)` elements), the projected value spilled (`0x1f0` its low limb, `0x200` its high
limb), `!step` at `0x228`, the round constants' table's address at `0x218`, `weights.ptr + 8` at `0x220`, the
segments' end (`sptr + 16 · 2^(point.len - pack_bits)`) at `0x230`. -/
def Io (V : Ent) (product : List E) (t1 : Model.TState) (pcap : Nat) (pptr : Word) (bP bS : List Hole)
    (sptr : Word) (M : MachineState) : Prop :=
  Prod V product t1 pcap pptr bP M ∧ Sl1 V M pcap pptr ∧ V.t.checked ∧
    (∃ scap, M.getMem (V.sl 0x2b0) = BitVec.ofNat 64 scap ∧
      EBuf M sptr scap (Model.eqKernelRust (V.c.point.drop V.pb)) bS) ∧
    M.getMem (V.sl 0x210) = sptr ∧ M.getMem (V.sl 0x258) = 16#64 ∧
    M.getMem (V.sl 0x1f0) = (Model.limbs (Model.projectedRust V.c.mu product)).1 ∧
    M.getMem (V.sl 0x200) = (Model.limbs (Model.projectedRust V.c.mu product)).2 ∧
    M.getMem (V.sl 0x228) = ~~~(BitVec.ofNat 64 V.step) ∧ RcTab V.env.stackLimit M (M.getMem (V.sl 0x218)) ∧
    M.getMem (V.sl 0x220) = M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights +
      GenF.Layouts.Vec.ptr)) + 8#64 ∧
    M.getMem (V.sl 0x230) = sptr + BitVec.ofNat 64 (16 * 2 ^ (V.c.point.length - V.pb))

/-- **Label 421, the segment loop's head** after `seg` segments (`seg ≤ nseg`, and `seg < segments`: the count's
exit at label 420 is taken before 421): `seg` in `x25`, the cursor
`x16 = sptr + 16 seg`, `depth` in `x15`, the count left in `x14` (the first entry sets it in the register, the loop
reloads it from `0x248`), `(x24, x20)` the first `seg` terms of `iota`, `x23` the weights' length, `x26 = 64`. -/
def C421 (V : Ent) (seg : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP bS sptr, seg ≤ V.nseg ∧ seg < V.shape.segments ∧
    Base V (bP ++ bS) (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V (bP ++ bS) t1 M ∧
    Io V product t1 pcap pptr bP bS sptr M ∧
    r .x25 = BitVec.ofNat 64 seg ∧ r .x16 = sptr + BitVec.ofNat 64 (16 * seg) ∧
    r .x15 = BitVec.ofNat 64 V.shape.depth ∧ r .x26 = 64#64 ∧ r .x23 = BitVec.ofNat 64 V.c.weights.length ∧
    r .x14 = BitVec.ofNat 64 (V.shape.segments - seg) ∧ r .x21 = muPtr V M ∧
    LimbsIn (r .x24) (r .x20) (iotaAcc V.shape V.step V.c seg)

/-- **Label 449, the bit loop's head** at `z < 64` of segment `seg` (`seg < segments`): `C421`'s state for `seg`
with the segment's weight in `(x9, x19)`, the round constant in `x11`, the cursor `x12 = weights.ptr + 8 + 16 z`,
`(x27, x8)` the first `z` selected weights; `iota`'s prefix spilled at `0x250`, `0x260`. -/
def C449 (V : Ent) (seg z : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP bS sptr, seg < V.nseg ∧ z < 64 ∧
    Base V (bP ++ bS) (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V (bP ++ bS) t1 M ∧
    Io V product t1 pcap pptr bP bS sptr M ∧
    r .x25 = BitVec.ofNat 64 (seg + 1) ∧ r .x16 = sptr + BitVec.ofNat 64 (16 * (seg + 1)) ∧
    r .x15 = BitVec.ofNat 64 V.shape.depth ∧ r .x26 = 64#64 ∧ r .x23 = BitVec.ofNat 64 V.c.weights.length ∧
    M.getMem (V.sl 0x248) = BitVec.ofNat 64 (V.shape.segments - (seg + 1)) ∧
    M.getMem (V.sl 0x250) = (Model.limbs (iotaAcc V.shape V.step V.c seg)).1 ∧
    M.getMem (V.sl 0x260) = (Model.limbs (iotaAcc V.shape V.step V.c seg)).2 ∧
    LimbsIn (r .x9) (r .x19) ((Model.eqKernelRust (V.c.point.drop V.pb)).getD seg 0) ∧
    r .x11 = rc V.shape V.step seg ∧ r .x10 = BitVec.ofNat 64 z ∧ r .x21 = muPtr V M ∧
    r .x12 = M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.weights + GenF.Layouts.Vec.ptr)) +
      BitVec.ofNat 64 (16 * z + 8) ∧
    LimbsIn (r .x27) (r .x8) (rcAcc V.c.weights (rc V.shape V.step seg) z)

/-- **Label 361, past the bit loop** of segment `seg`: `(x27, x8)` its whole sum (`rcAcc … 64`), to be multiplied
by the weight and added to `iota` (labels 361 to 420). -/
def C361 (V : Ent) (seg : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP bS sptr, seg < V.nseg ∧
    Base V (bP ++ bS) (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V (bP ++ bS) t1 M ∧
    Io V product t1 pcap pptr bP bS sptr M ∧
    r .x25 = BitVec.ofNat 64 (seg + 1) ∧ r .x16 = sptr + BitVec.ofNat 64 (16 * (seg + 1)) ∧
    r .x26 = 64#64 ∧ r .x23 = BitVec.ofNat 64 V.c.weights.length ∧
    M.getMem (V.sl 0x248) = BitVec.ofNat 64 (V.shape.segments - (seg + 1)) ∧
    M.getMem (V.sl 0x250) = (Model.limbs (iotaAcc V.shape V.step V.c seg)).1 ∧
    M.getMem (V.sl 0x260) = (Model.limbs (iotaAcc V.shape V.step V.c seg)).2 ∧
    LimbsIn (r .x9) (r .x19) ((Model.eqKernelRust (V.c.point.drop V.pb)).getD seg 0) ∧
    LimbsIn (r .x27) (r .x8) (rcAcc V.c.weights (rc V.shape V.step seg) 64) ∧ r .x21 = muPtr V M

/-- **Label 459, past `iota`**: `(x24, x20)` the whole `iota`, `mu`'s pointer `x21`. -/
def C459 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP bS sptr,
    Base V (bP ++ bS) (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V (bP ++ bS) t1 M ∧
    Io V product t1 pcap pptr bP bS sptr M ∧
    r .x21 = muPtr V M ∧
    M.getMem (V.sl 0x258) = 16#64 ∧ LimbsIn (r .x24) (r .x20) (Model.iotaRust V.shape V.step V.c)

/-- **Label 465, `E::sum(mu)`'s head** after `k < 16` elements: the cursor `x21 = mu + 16 k + 8`, the end
`x10 = mu + 264`, `(x22, x19)` the xor of the first `k`, `iota` in `(x24, x20)`. -/
def C465 (V : Ent) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP bS sptr, k < 16 ∧
    Base V (bP ++ bS) (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V (bP ++ bS) t1 M ∧
    Io V product t1 pcap pptr bP bS sptr M ∧
    r .x21 = muPtr V M +
      BitVec.ofNat 64 (16 * k + 8) ∧
    r .x10 = M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.mu + GenF.Layouts.Vec.ptr)) +
      BitVec.ofNat 64 264 ∧
    LimbsIn (r .x24) (r .x20) (Model.iotaRust V.shape V.step V.c) ∧
    LimbsIn (r .x22) (r .x19) (Model.sumRust (V.c.mu.take k))

/-- **Label 1193, `KeccakProduct`**: the check failed (`projected + iota · Σ mu ≠ value`, on the checked
transcript); the segments' vector still to free (its capacity in the slot `0x2b0`). -/
def C1193 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP bS sptr,
    Base V (bP ++ bS) (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V (bP ++ bS) t1 M ∧
    Io V product t1 pcap pptr bP bS sptr M ∧
    Model.projectedRust V.c.mu product + Model.iotaRust V.shape V.step V.c * Model.sumRust V.c.mu ≠ V.c.value

/-! ## The instance weights (labels 549 to 1184) -/

/-- **Label 549, `grind_check(3)`'s call**: the product's check passed or was skipped (`whenChecked`), the
segments freed; `x9` the transcript, `x8` the result, `x18`, `x22`, `x20` the product's header. -/
def C549 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP, Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V bP t1 M ∧
    Prod V product t1 pcap pptr bP M ∧
    PC V product t1 ∧ r .x9 = V.tr ∧ r .x8 = V.res ∧ r .x18 = BitVec.ofNat 64 pcap ∧ r .x22 = pptr ∧ r .x20 = 47#64 ∧
    M.getMem (V.sl 0x208) = BitVec.ofNat 64 V.shape.depth ∧ M.getMem (V.sl 0x60) = V.ca

/-- **The sample `s`** (`grind_check(3)` then `Transcript::sample`, inlined): the Model's two steps from `t1`. -/
def Samp (t1 : Model.TState) (s : E) (t2 : Model.TState) : Prop :=
  ∃ tg, (Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128 46))).run t1 = some ((), tg) ∧
    Model.TM.sample.run tg = some (s, t2)

/-- **Label 627, the powers loop's head** at `1 ≤ b < 24`: `s` in `(x25, x26)`, the cursor `x23 = sp + 0x2c0 +
16 (b - 1)`, the end `x24 = sp + 0x430`, the 24 `E`s at `sp + 0x2b0` the powers' prefix. -/
def C627 (V : Ent) (b : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2, 1 ≤ b ∧ b < 24 ∧
    Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V bP t2 M ∧ Prod V product t1 pcap pptr bP M ∧
    PC V product t1 ∧ Samp t1 s t2 ∧ LimbsIn (r .x25) (r .x26) s ∧ r .x21 = r .x25 ^^^ r .x26 ∧
    r .x23 = V.sl (0x2c0 + 16 * (b - 1)) ∧ r .x24 = V.sl 0x430 ∧
    EListAt M (V.sl 0x2b0) ((powersAcc s b).map Model.limbs) ∧
    M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧ M.getMem (V.sl 0x238) = 47#64

/-- **Label 684, the powers built**: `C627`'s state with all 24 powers. -/
def C684 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2,
    Base V bP (nsD 47 + ekD (V.c.point.length - V.pb)) r M ∧ Tr V bP t2 M ∧ Prod V product t1 pcap pptr bP M ∧
    PC V product t1 ∧ Samp t1 s t2 ∧ LimbsIn (r .x25) (r .x26) s ∧
    EListAt M (V.sl 0x2b0) ((Model.instancePowersRust s).map Model.limbs) ∧
    M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧ M.getMem (V.sl 0x238) = 47#64

/-- **`mu`'s buffer and `s`** (labels 696 on): `s` at `0x30`, `0x28`, the buffer `mptr` (256 bytes, its block `bM`),
the allocator's static at `0x8` and its `HoleList` at `0x10`. -/
def MuBuf (V : Ent) (s : E) (mptr : Word) (bM : List Hole) (M : MachineState) : Prop :=
  M.getMem (V.sl 0x30) = (Model.limbs s).1 ∧ M.getMem (V.sl 0x28) = (Model.limbs s).2 ∧
    BufH mptr 256 bM ∧ mptr.toNat % 8 = 0 ∧ mptr.toNat + 256 < 2 ^ 64 ∧
    M.getMem (V.sl 0x8) = 0xa0002008#64 ∧ M.getMem (V.sl 0x10) = 0xa0002010#64

/-- **The instance weights' frame** (labels 855 to 1184): `MuBuf`, and the buffer's pointer at `0x38` (label 854). -/
def Mu0 (V : Ent) (s : E) (mptr : Word) (bM : List Hole) (M : MachineState) : Prop :=
  MuBuf V s mptr bM M ∧ M.getMem (V.sl 0x38) = mptr

/-- The powers' copies the code makes into its frame by label 764 (labels 696 to 763): `(offset, b, high limb)`,
read off the template and checked at every visit by `capture.py --cut vl-w2`. -/
def copies764 : List (Nat × Nat × Bool) :=
  [(0x18, 23, true), (0x20, 23, false), (0x178, 22, true), (0x180, 22, false), (0x188, 14, true), (0x190, 14, false),
    (0x198, 10, true), (0x1a0, 10, false), (0x1a8, 8, true), (0x1b0, 8, false), (0x1b8, 3, true), (0x1c0, 3, false),
    (0x1d8, 15, true), (0x1e0, 11, true), (0x1e8, 15, false), (0x1f0, 9, true), (0x1f8, 11, false), (0x200, 9, false),
    (0x218, 2, true), (0x220, 1, true), (0x228, 2, false), (0x230, 1, false)]

/-- The copies by label 857 (labels 764 to 856 add the rest): every power from 1 to 23 has its two limbs in a slot. -/
def copies857 : List (Nat × Nat × Bool) :=
  [(0x18, 23, true), (0x20, 23, false), (0x178, 22, true), (0x180, 22, false), (0x188, 14, true), (0x190, 14, false),
    (0x198, 10, true), (0x1a0, 10, false), (0x1a8, 8, true), (0x1b0, 8, false), (0x1b8, 3, true), (0x1c0, 3, false),
    (0x1d8, 15, true), (0x1e0, 11, true), (0x1e8, 15, false), (0x1f0, 9, true), (0x1f8, 11, false), (0x200, 9, false),
    (0x218, 2, true), (0x220, 1, true), (0x228, 2, false), (0x230, 1, false), (0xd8, 21, true), (0xe0, 21, false),
    (0xe8, 20, true), (0xf0, 20, false), (0xf8, 19, true), (0x100, 19, false), (0x108, 18, true), (0x110, 18, false),
    (0x118, 17, true), (0x120, 17, false), (0x128, 13, true), (0x130, 13, false), (0x138, 12, true), (0x140, 12,
    false), (0x148, 7, true), (0x150, 7, false), (0x158, 6, true), (0x160, 6, false), (0x168, 5, true), (0x170, 5,
    false), (0x1c8, 4, true), (0x1d0, 4, false), (0x208, 16, true), (0x210, 16, false)]

/-- The fourteen 16-bit constants the code builds at labels 813 to 853 (`lui`, `addi`), the masks its embedding
loop tests with `1 << i` (`i` the instance weight's index), read off the template. -/
def embedConsts : List (Nat × Nat) :=
  [(0xd0, 0xd5bd), (0xc8, 0xcb9d), (0xc0, 0xc02d), (0xb8, 0xa6b5), (0xb0, 0x9945), (0xa8, 0x50cd), (0xa0, 0x3d08),
    (0x98, 0x3017), (0x90, 0xe482), (0x88, 0x1d2b), (0x80, 0x6499), (0x78, 0x8005), (0x70, 0x8e60), (0x68, 0x6dbe)]

/-- **The powers' copies hold `instancePowersRust s`'s limbs.** -/
def Copies (V : Ent) (s : E) (tbl : List (Nat × Nat × Bool)) (M : MachineState) : Prop :=
  ∀ q ∈ tbl, M.getMem (V.sl q.1) =
    (if q.2.2 then (Model.limbs ((Model.instancePowersRust s).getD q.2.1 0)).2
      else (Model.limbs ((Model.instancePowersRust s).getD q.2.1 0)).1)

/-- **The masks' slots hold the constants.** -/
def Consts (V : Ent) (M : MachineState) : Prop := ∀ q ∈ embedConsts, M.getMem (V.sl q.1) = BitVec.ofNat 64 q.2

/-- **Label 764**: `mu`'s buffer allocated (`bM`, 256 bytes, its pointer in `x20`), the first instance weight in
`(x11, x10)` (stored at label 812), the powers' copies of `copies764` made. -/
def C764 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM,
    Base V (bP ++ bM) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r M ∧ Tr V (bP ++ bM) t2 M ∧
    Prod V product t1 pcap pptr bP M ∧ PC V product t1 ∧ Samp t1 s t2 ∧ MuBuf V s mptr bM M ∧ r .x20 = mptr ∧
    EListAt M (V.sl 0x2b0) ((Model.instancePowersRust s).map Model.limbs) ∧ Copies V s copies764 M ∧
    LimbsIn (r .x11) (r .x10) ((Model.instanceWeightsRust s).getD 0 0) ∧
    M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧ M.getMem (V.sl 0x238) = 47#64

/-- **Label 857, the instance weights' loop** at `1 ≤ i < 15` (the loop tests `i ≠ 15` at its bottom, label 1092,
and runs for `i = 1 .. 14`; the sixteenth weight is V-Y's): the first `i` weights in `mu`'s buffer, the cursor
`x20 = mptr + 16 i + 8`, `i` in `x1`. -/
def C857 (V : Ent) (i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM, 1 ≤ i ∧ i < 15 ∧
    Base V (bP ++ bM) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r M ∧ Tr V (bP ++ bM) t2 M ∧
    Prod V product t1 pcap pptr bP M ∧ PC V product t1 ∧ Samp t1 s t2 ∧ Mu0 V s mptr bM M ∧
    r .x1 = BitVec.ofNat 64 i ∧ r .x20 = mptr + BitVec.ofNat 64 (16 * i + 8) ∧
    EListAt M mptr (((Model.instanceWeightsRust s).take i).map Model.limbs) ∧
    Copies V s copies857 M ∧ Consts V M ∧
    M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧ M.getMem (V.sl 0x238) = 47#64

/-- **Label 1093, the 16 weights' first 15 written**, the last one's pieces in the frame (labels 1093 to 1184 finish
it, write it and call `poly_eval`). -/
def C1093 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM,
    Base V (bP ++ bM) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r M ∧ Tr V (bP ++ bM) t2 M ∧
    Prod V product t1 pcap pptr bP M ∧ PC V product t1 ∧ Samp t1 s t2 ∧ Mu0 V s mptr bM M ∧
    r .x20 = mptr + BitVec.ofNat 64 (16 * 15 + 8) ∧
    EListAt M mptr (((Model.instanceWeightsRust s).take 15).map Model.limbs) ∧ Copies V s copies857 M ∧
    M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧ M.getMem (V.sl 0x238) = 47#64

/-- An instance weight's limb: `(index, high limb)`. -/
def wLimb (s : E) (q : Nat × Bool) : Word :=
  if q.2 then (Model.limbs ((Model.instanceWeightsRust s).getD q.1 0)).2
  else (Model.limbs ((Model.instanceWeightsRust s).getD q.1 0)).1

/-- **Where `kappa`'s inputs are from label 1185 on** (the layer's check, labels 1355 to 1404, reads `E::sum(mu)`
from them): the frame slots and the callee-saved registers V-X and V-Y leave the instance weights' limbs in,
`(offset or register, weight, high limb)`. Read off the dynamic state, checked at every visit by `capture.py`'s
cuts `vl-mu-done` to `vl-layer`. Labels 1216, 1217 and 1238 move `x22`, `x8` and `x20` to `0x190`, `0x208`, `0x188`
(so `0x208`, `depth`'s slot until label 791, holds `w14`'s low limb from 1217 on). -/
def kappaSlots1185 : List (Nat × Nat × Bool) :=
  [(0x198, 1, true), (0x1a0, 2, true), (0x1a8, 0, false), (0x1b0, 0, true), (0x1b8, 7, false), (0x1c0, 5, false),
    (0x1c8, 6, false), (0x1d0, 7, true), (0x1d8, 5, true), (0x1e0, 6, true), (0x1e8, 9, false), (0x1f0, 9, true),
    (0x1f8, 4, false), (0x200, 11, false), (0x218, 4, true), (0x220, 10, false), (0x228, 11, true), (0x230, 8, false),
    (0x240, 13, false), (0x248, 10, true), (0x250, 8, true), (0x258, 12, false), (0x260, 13, true)]

/-- The slots from label 1239 on: `kappaSlots1185` and the three moved. -/
def kappaSlots : List (Nat × Nat × Bool) :=
  kappaSlots1185 ++ [(0x188, 14, true), (0x190, 12, true), (0x208, 14, false)]

/-- The registers at label 1185. -/
def kappaRegs1185 : List (Reg × Nat × Bool) :=
  [(.x8, 14, false), (.x9, 2, false), (.x18, 1, false), (.x19, 3, false), (.x20, 14, true), (.x21, 15, false), (.x22,
    12, true), (.x26, 3, true), (.x27, 15, true)]

/-- The registers in the fill (labels 1239 to 1266): `x20` still holds `w14`'s high limb. -/
def kappaRegs1249 : List (Reg × Nat × Bool) :=
  [(.x9, 2, false), (.x18, 1, false), (.x19, 3, false), (.x20, 14, true), (.x21, 15, false), (.x26, 3, true), (.x27,
    15, true)]

/-- The registers from label 1267 on (the callees keep them: callee-saved). -/
def kappaRegs : List (Reg × Nat × Bool) :=
  [(.x9, 2, false), (.x18, 1, false), (.x19, 3, false), (.x21, 15, false), (.x26, 3, true), (.x27, 15, true)]

/-- **The slots hold the instance weights' limbs.** -/
def KSl (V : Ent) (s : E) (tbl : List (Nat × Nat × Bool)) (M : MachineState) : Prop :=
  ∀ q ∈ tbl, M.getMem (V.sl q.1) = wLimb s q.2

/-- **The registers hold the instance weights' limbs.** -/
def KRg (s : E) (tbl : List (Reg × Nat × Bool)) (r : Reg → Word) : Prop := ∀ q ∈ tbl, r q.1 = wLimb s q.2

/-- **Label 1185, `poly_eval`'s return**: `mu`'s 16 weights written (`instanceWeightsRust s`), the value
`polyEvalRust product s` in `(x10, x11)`. -/
def C1185 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM,
    Base V (bP ++ bM) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256) r M ∧ Tr V (bP ++ bM) t2 M ∧
    Prod V product t1 pcap pptr bP M ∧ PC V product t1 ∧ Samp t1 s t2 ∧ Mu0 V s mptr bM M ∧
    EListAt M mptr ((Model.instanceWeightsRust s).map Model.limbs) ∧
    LimbsIn (r .x10) (r .x11) (Model.polyEvalRust product s) ∧
    KSl V s kappaSlots1185 M ∧ KRg s kappaRegs1185 r ∧
    M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr

/-! ## The sumchecks and the layer's check (labels 1185 to 1443) -/

/-- **What holds from label 1185 on**: `C1185`'s Model state, `mu` built, the value `v0 = polyEval product s`. -/
def Mid (V : Ent) (product : List E) (t1 : Model.TState) (pcap : Nat) (pptr : Word) (bP : List Hole) (s : E)
    (t2 : Model.TState) (mptr : Word) (bM : List Hole) (M : MachineState) : Prop :=
  Prod V product t1 pcap pptr bP M ∧ PC V product t1 ∧ Samp t1 s t2 ∧ Mu0 V s mptr bM M ∧
    EListAt M mptr ((Model.instanceWeightsRust s).map Model.limbs) ∧
    M.getMem (V.sl 0x40) = V.tr ∧ M.getMem (V.sl 0x48) = V.res ∧ M.getMem (V.sl 0x60) = V.ca ∧
    M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr

/-- **Label 1249, the `equalities` fill's head** after `k < point.length` entries: the buffer `eptr` (its block
`bE`, `24 point.len` bytes) at `0x210` (the fill writes `x15`), the entries `Some point[k']` so far, the cursors
`x22 = point.ptr + 16 k + 8`, `x10 = eptr + 24 k + 16`, the end `x8 = eptr + 24 point.len + 16`, the value in `x23`,
`x25` and the point's length at `0x238`. -/
def C1249 (V : Ent) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE, k < V.c.point.length ∧
    Base V (bP ++ bM ++ bE) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256 +
      alignSize (24 * V.c.point.length)) r M ∧ Tr V (bP ++ bM ++ bE) t2 M ∧
    Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    r .x15 = eptr ∧ OptionsAtH M eptr ((V.c.point.map some).take k) ∧
    r .x22 = M.getMem (V.ca + BitVec.ofNat 64 (GenF.Layouts.KeccakClaim.point + GenF.Layouts.Vec.ptr)) +
      BitVec.ofNat 64 (16 * k + 8) ∧
    r .x10 = eptr + BitVec.ofNat 64 (24 * k + 16) ∧
    r .x8 = eptr + BitVec.ofNat 64 (24 * V.c.point.length + 16) ∧
    LimbsIn (r .x23) (r .x25) (Model.polyEvalRust product s) ∧ r .x11 = 1#64 ∧
    r .x24 = BitVec.ofNat 64 V.c.point.length ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    KSl V s kappaSlots M ∧ KRg s kappaRegs1249 r

/-- **Label 1257, `equalities` filled** (`point.map some`; an empty point allocates nothing: `eptr = 8`, `bE = []`),
the first `sumcheck`'s arguments being set up. -/
def C1257 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE,
    Base V (bP ++ bM ++ bE) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256 +
      alignSize (24 * V.c.point.length)) r M ∧ Tr V (bP ++ bM ++ bE) t2 M ∧
    Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧ r .x15 = eptr ∧
    OptionsAtH M eptr (V.c.point.map some) ∧ LimbsIn (r .x23) (r .x25) (Model.polyEvalRust product s) ∧
    r .x24 = BitVec.ofNat 64 V.c.point.length ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    KSl V s kappaSlots M ∧ KRg s kappaRegs1249 r

/-- **The first `sumcheck`'s `Ok`**: the Model's step from `t2` on `polyEval product s`, degree 3, the claim's
point. -/
def Sc1 (product : List E) (s : E) (t2 : Model.TState) (point : List E) (v1 : E) (t3 : Model.TState)
    (c : KeccakClaim) : Prop :=
  (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (c.point.map some)).run t2 = some ((point, v1), t3)

/-- **Label 1267, the first `sumcheck`'s return**: the scratch slot `0x2b0` its result; where `Ok`, the point's
vector (`x23` cap, `x24` ptr, `x25` len, its block `bPt`) and `v1` at `0x2c8`, `0x2d0`; where `Err`, its error
words; `x20` the transcript. -/
def C1267 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE,
    Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x210) = eptr ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧ r .x20 = V.tr ∧
    KSl V s kappaSlots M ∧ KRg s kappaRegs r ∧
    match (Model.TM.sumcheck (Model.polyEvalRust product s) 3 (V.c.point.map some)).run t2 with
    | some ((point, v1), t3) => ∃ bPt, Base V (bP ++ bM ++ bE ++ bPt) (nsD 47 + ekD (V.c.point.length - V.pb) +
          alignSize 256 + alignSize (24 * V.c.point.length) + scD V.c.point.length) r M ∧
        Tr V (bP ++ bM ++ bE ++ bPt) t3 M ∧ M.getMem (V.sl 0x2b0) ≠ 0xffffffffffffffff#64 ∧
        EBuf M (M.getMem (V.sl 0x2b8)) (M.getMem (V.sl 0x2b0)).toNat point bPt ∧
        M.getMem (V.sl 0x2c0) = BitVec.ofNat 64 point.length ∧
        M.getMem (V.sl 0x2c8) = (Model.limbs v1).1 ∧ M.getMem (V.sl 0x2d0) = (Model.limbs v1).2
    | none => Base V (bP ++ bM ++ bE) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256 +
          alignSize (24 * V.c.point.length)) r M ∧ M.getMem (V.sl 0x2b0) = 0xffffffffffffffff#64 ∧
        ¬ sumcheckFail 3 (V.c.point.map some) ([], Model.polyEvalRust product s) t2

/-- **The second `sumcheck`, `next_scalars(3)` and the two kernels**: the Model's steps from `t3`. -/
def Sc2 (v1 : E) (t3 : Model.TState) (lp : List E) (v2 : E) (t4 : Model.TState) (tt : List E)
    (t5 : Model.TState) : Prop :=
  (Model.TM.sumcheck v1 4 (List.replicate 11 none)).run t3 = some ((lp, v2), t4) ∧
    (Model.TM.nextScalars 3).run t4 = some (tt, t5)

/-- **The layer's buffers** from label 1286 on: the point (`0x170` ptr, `0x168` len, cap `cpt`, block `bPt`),
`local` (`0x178` cap, `0x180` ptr, block `bL`), `v2`'s low limb at `0x160` (its high limb at `0x128` is stored only on
the checked path, label 1332, so `C1351` and `C1444` pin it, not `Bufs`), `t` (`0x158` cap, `x25` ptr, `x24 = 3`,
block `bT`), `eq_z`'s header at `0x268` (block `bZ`), `eq_lane`'s at `0x148` cap, `0x150` ptr, `0x140` len
(block `bN`). -/
def Bufs (V : Ent) (point lp tt : List E) (v2 : E) (cpt : Nat) (bPt bL bT bZ bN : List Hole) (r : Reg → Word)
    (M : MachineState) : Prop :=
  (∃ pp, M.getMem (V.sl 0x170) = pp ∧ M.getMem (V.sl 0x168) = BitVec.ofNat 64 point.length ∧
      EBuf M pp cpt point bPt) ∧
    (∃ cl lptr, M.getMem (V.sl 0x178) = BitVec.ofNat 64 cl ∧ M.getMem (V.sl 0x180) = lptr ∧ EBuf M lptr cl lp bL) ∧
    M.getMem (V.sl 0x160) = (Model.limbs v2).1 ∧
    (∃ ct, M.getMem (V.sl 0x158) = BitVec.ofNat 64 ct ∧ EBuf M (r .x25) ct tt bT) ∧ r .x24 = 3#64 ∧
    EVecAtH M (V.sl 0x268) ((Model.eqKernelRust (lp.take 6)).map Model.limbs) bZ ∧
    (∃ cn nptr, M.getMem (V.sl 0x148) = BitVec.ofNat 64 cn ∧ M.getMem (V.sl 0x150) = nptr ∧
      M.getMem (V.sl 0x140) = BitVec.ofNat 64 (Model.eqKernelRust (lp.drop 6)).length ∧
      EBuf M nptr cn (Model.eqKernelRust (lp.drop 6)) bN)

/-- The charges up to the two kernels. -/
def spentL (V : Ent) : Nat :=
  nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256 + alignSize (24 * V.c.point.length) +
    scD V.c.point.length + scD 11 + nsD 3 + ekD 6 + ekD 5

/-- **Label 1351, closure 3's return** (checked): `at_local` in `(x10, x11)` (`Model.atLocalRust`'s value). -/
def C1351 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN al,
    Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x210) = eptr ∧ Sc1 product s t2 point v1 t3 V.c ∧ Sc2 v1 t3 lp v2 t4 tt t5 ∧ t5.checked ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M ∧
    Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M ∧
    Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    Model.atLocalRust V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)) = some al ∧
    LimbsIn (r .x10) (r .x11) al ∧ r .x23 = BitVec.ofNat 64 cpt ∧ KSl V s kappaSlots M ∧ KRg s kappaRegs r ∧
    M.getMem (V.sl 0x128) = (Model.limbs v2).2

/-- **Label 1589, `sample`'s call**: the layer's check passed (or was skipped), `x21` the transcript, the buffers. -/
def C1589 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN,
    Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x210) = eptr ∧ Sc1 product s t2 point v1 t3 V.c ∧ Sc2 v1 t3 lp v2 t4 tt t5 ∧
    (Model.TM.whenChecked (do
      let atLocal ← Model.TM.ofOption
        (Model.atLocalRust V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)))
      Model.TM.require (atLocal * (Model.sumRust (Model.instanceWeightsRust s) * tt.getD 0 0 +
        (Model.sumRust (Model.instanceWeightsRust s) + tt.getD 1 0) * tt.getD 2 0) = v2))).run t5 = some ((), t5) ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M ∧
    Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) t5 M ∧
    Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    r .x21 = V.tr ∧ r .x22 = pptr ∧ r .x23 = BitVec.ofNat 64 cpt

/-- **Label 1444, `KeccakLayer`**: the layer's check failed on the checked transcript; every buffer still to free.
-/
def C1444 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN,
    Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x210) = eptr ∧ Sc1 product s t2 point v1 t3 V.c ∧ Sc2 v1 t3 lp v2 t4 tt t5 ∧ t5.checked ∧
    (Model.TM.whenChecked (do
      let atLocal ← Model.TM.ofOption
        (Model.atLocalRust V.c.weights (Model.eqKernelRust (lp.take 6)) (Model.eqKernelRust (lp.drop 6)))
      Model.TM.require (atLocal * (Model.sumRust (Model.instanceWeightsRust s) * tt.getD 0 0 +
        (Model.sumRust (Model.instanceWeightsRust s) + tt.getD 1 0) * tt.getD 2 0) = v2))).run t5 = none ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN) (spentL V) r M ∧
    Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M ∧ r .x20 = V.res ∧ r .x18 = BitVec.ofNat 64 pcap ∧
    M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧
    r .x22 = pptr ∧ r .x23 = BitVec.ofNat 64 cpt ∧ M.getMem (V.sl 0x128) = (Model.limbs v2).2

/-! ## The `Ok` path's tail (labels 1589 to 1736) -/

/-- **Label 1658, `linear_transpose`'s return**: the result's claim written (`mu`, `point`, `value`) and its
`weights` (`linear_transpose`'s fresh `Vec`, block `bW`) in the slot; the next weights' `Vec` (block `bX`, its
header at `0x440`) and the layer's buffers still to free; the Model's `some`. -/
def C1658 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ product t1 pcap pptr bP s t2 mptr bM eptr bE point v1 t3 lp v2 t4 tt t5 cpt bPt bL bT bZ bN c' t' bX bW,
    (Model.verifyLayerRust V.shape V.step V.c).run V.t = some (c', t') ∧
    Mid V product t1 pcap pptr bP s t2 mptr bM M ∧ BufH eptr (24 * V.c.point.length) bE ∧
    M.getMem (V.sl 0x210) = eptr ∧ Sc1 product s t2 point v1 t3 V.c ∧ Sc2 v1 t3 lp v2 t4 tt t5 ∧
    Base V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX ++ bW)
      (spentL V + NextWeights.nwP 0 1600 + LinearTranspose.ltP) r M ∧
        Tr V (bP ++ bM ++ bE ++ bPt ++ bL ++ bT ++ bZ ++ bN ++ bX ++ bW) t' M ∧
    Bufs V point lp tt v2 cpt bPt bL bT bZ bN r M ∧
    KeccakClaimAtH M V.res c' (bM ++ bPt ++ bW) ∧
    (∃ xs : List E, EVecAtH M (V.sl 0x440) (xs.map Model.limbs) bX) ∧ r .x19 = V.res ∧
    r .x9 = 0xa0002008#64 ∧ r .x18 = 0xa0002010#64 ∧ r .x22 = pptr ∧ r .x8 = M.getMem (V.sl 0x448) ∧
    r .x13 = M.getMem (V.sl 0x440) ∧ r .x26 = M.getMem (V.sl 0x150) ∧ r .x23 = BitVec.ofNat 64 cpt ∧
    M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length

/-! ## The error paths' drops (labels 1444 to 1571) and the epilogue -/

/-- **The `Err` paths' state**: the result's slot holds `Err`'s niche and its error; the Model's `none`; the blocks
`bs` still to free, the allocator's static at `x9`'s `HoleList` (`x8`, `x9`). -/
def ErrSt (V : Ent) (bs : List Hole) (spent : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  (Model.verifyLayerRust V.shape V.step V.c).run V.t = none ∧ ¬ vlFail V.shape V.step V.c V.t ∧
    Base V bs spent r M ∧ M.getMem V.res = 0xffffffffffffffff#64

/-- **The forwarded `Err`s' state before the tag's store** (labels 1487, 1497, 1508): `ErrSt` without the slot's
tag, which the label's own stores write, and with the slot's address at `0x48`, which they load. -/
def ErrSt0 (V : Ent) (bs : List Hole) (spent : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  (Model.verifyLayerRust V.shape V.step V.c).run V.t = none ∧ ¬ vlFail V.shape V.step V.c V.t ∧
    Base V bs spent r M ∧ M.getMem (V.sl 0x48) = V.res

/-- **Label 1487, the first `sumcheck`'s `Err` forwarded**: `product`, `mu`, `equalities` to free. -/
def C1487 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bP bM bE pcap pptr eptr, ErrSt0 V (bP ++ bM ++ bE) (nsD 47 + ekD (V.c.point.length - V.pb) + alignSize 256 +
      alignSize (24 * V.c.point.length)) r M ∧
    BufH pptr (16 * pcap) bP ∧ M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧
    M.getMem (V.sl 0x8) = 0xa0002008#64 ∧ M.getMem (V.sl 0x10) = 0xa0002010#64 ∧
    (∃ mptr, M.getMem (V.sl 0x38) = mptr ∧ BufH mptr 256 bM) ∧
    BufH eptr (24 * V.c.point.length) bE ∧ M.getMem (V.sl 0x210) = eptr ∧
    M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length ∧ r .x22 = 0xffffffffffffffff#64

/-- **Label 1497, the second `sumcheck`'s `Err` forwarded**: the point too (`x23` cap, `x24` ptr). -/
def C1497 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bP bM bE bPt pcap pptr eptr, ErrSt0 V (bP ++ bM ++ bE ++ bPt) (nsD 47 + ekD (V.c.point.length - V.pb) +
      alignSize 256 + alignSize (24 * V.c.point.length) + scD V.c.point.length) r M ∧
    BufH pptr (16 * pcap) bP ∧ M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧
    M.getMem (V.sl 0x8) = 0xa0002008#64 ∧ M.getMem (V.sl 0x10) = 0xa0002010#64 ∧
    (∃ mptr, M.getMem (V.sl 0x38) = mptr ∧ BufH mptr 256 bM) ∧
    BufH eptr (24 * V.c.point.length) bE ∧ M.getMem (V.sl 0x210) = eptr ∧
    BufH (r .x24) (16 * (r .x23).toNat) bPt ∧ M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length

/-- **Label 1508, `next_scalars(3)`'s `Err` forwarded**: `local` too. -/
def C1508 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bP bM bE bPt bL pcap pptr eptr, ErrSt0 V (bP ++ bM ++ bE ++ bPt ++ bL) (nsD 47 + ekD (V.c.point.length - V.pb) +
      alignSize 256 + alignSize (24 * V.c.point.length) + scD V.c.point.length + scD 11) r M ∧
    BufH pptr (16 * pcap) bP ∧ M.getMem (V.sl 0x50) = BitVec.ofNat 64 pcap ∧ M.getMem (V.sl 0x58) = pptr ∧
    M.getMem (V.sl 0x8) = 0xa0002008#64 ∧ M.getMem (V.sl 0x10) = 0xa0002010#64 ∧
    (∃ mptr, M.getMem (V.sl 0x38) = mptr ∧ BufH mptr 256 bM) ∧
    BufH eptr (24 * V.c.point.length) bE ∧ M.getMem (V.sl 0x210) = eptr ∧
    (∃ pp cp, M.getMem (V.sl 0x170) = pp ∧ BufH pp (16 * cp) bPt ∧ r .x23 = BitVec.ofNat 64 cp) ∧
    r .x10 = 0xffffffffffffffff#64 ∧
    (∃ cl lptr, M.getMem (V.sl 0x178) = BitVec.ofNat 64 cl ∧ M.getMem (V.sl 0x180) = lptr ∧ BufH lptr (16 * cl) bL) ∧
    M.getMem (V.sl 0x238) = BitVec.ofNat 64 V.c.point.length

/-- **The ladder** (labels 1519, 1529, 1539, 1561): from the step `n` on (`n = 3` from 1519: `local`, then the
point, then `equalities` and `mu`, then `product`), the blocks still to free; `x20` `local`'s capacity, `x23` the
point's, `x19` the point's length, `x18` the product's capacity, `x22` its pointer; above the last step `x8` the
allocator's static and `x9` its `HoleList` (label 1561 is also entered from 557 and 1213 with other `x8`, `x9`,
and sets its own from `ALLOCATOR`). -/
def Ladder (V : Ent) (n : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bs spent, ErrSt V bs spent r M ∧ (n ≠ 0 → r .x8 = 0xa0002008#64 ∧ r .x9 = 0xa0002010#64) ∧
    (∃ pcap bP, r .x18 = BitVec.ofNat 64 pcap ∧ BufH (r .x22) (16 * pcap) bP ∧
      match n with
      | 0 => bs = bP ∧ pcap ≠ 0
      | 1 => ∃ bM bE, (∃ mptr, M.getMem (V.sl 0x38) = mptr ∧ BufH mptr 256 bM) ∧
          (∃ eptr, M.getMem (V.sl 0x210) = eptr ∧ BufH eptr (24 * V.c.point.length) bE) ∧
          r .x19 = BitVec.ofNat 64 V.c.point.length ∧ bs = bP ++ bM ++ bE
      | 2 => ∃ bM bE bPt, (∃ mptr, M.getMem (V.sl 0x38) = mptr ∧ BufH mptr 256 bM) ∧
          (∃ eptr, M.getMem (V.sl 0x210) = eptr ∧ BufH eptr (24 * V.c.point.length) bE) ∧
          r .x19 = BitVec.ofNat 64 V.c.point.length ∧ BufH (r .x24) (16 * (r .x23).toNat) bPt ∧
          bs = bP ++ bM ++ bE ++ bPt
      | _ => ∃ bM bE bPt bL, (∃ mptr, M.getMem (V.sl 0x38) = mptr ∧ BufH mptr 256 bM) ∧
          (∃ eptr, M.getMem (V.sl 0x210) = eptr ∧ BufH eptr (24 * V.c.point.length) bE) ∧
          r .x19 = BitVec.ofNat 64 V.c.point.length ∧ BufH (r .x24) (16 * (r .x23).toNat) bPt ∧
          BufH (M.getMem (V.sl 0x180)) (16 * (r .x20).toNat) bL ∧ bs = bP ++ bM ++ bE ++ bPt ++ bL)

/-- The ladder's entries: label 1519 (step 3), 1529 (2), 1539 (1), 1561 (0). -/
def C1519 (V : Ent) : (Reg → Word) → MachineState → Prop := Ladder V 3
def C1529 (V : Ent) : (Reg → Word) → MachineState → Prop := Ladder V 2
def C1539 (V : Ent) : (Reg → Word) → MachineState → Prop := Ladder V 1
def C1561 (V : Ent) : (Reg → Word) → MachineState → Prop := Ladder V 0

/-- **Label 1572, the epilogue**: the frame's slots and `sp` as every cut has them, and the post: the slot and the
heap as `VlPost` says, at some ghost allocator in memory whose live set is a `PostRel` of the entry's at the drift. -/
def C1572 (V : Ent) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = V.sp ∧ Saved V M ∧ FrameW (Wr V) V.m M ∧ V.env.Static M ∧ M.code = V.m.code ∧
    HeapPost V.env.alloc V.live [] V.τ (vlPR V.regs V.m)
      (VlPost V.env V.t V.bs V.shape V.step V.c V.live [] V.τ V.regs V.m r M) M

end Rv64mc.ProofF.Keccak.VerifyLayer

/-
  Rv64mcFaithful.ProofF.RingSwitch2.Cuts

  **The cut predicates of `ring_switch`** (the map is `Defs.lean`'s docstring), at the program counters where its
  parts meet: `grind_check`'s return (label 23), sample `k`'s `duplex` set-up (`sampLabel k`), a coefficients' row
  (412), a product's head (588) and end (1203), a squaring (1226), the coefficients done (1343), a `ring_psi` step's
  head (1416) and end (2321), the target's loop (2339) and its exit (2420). The executor's pc is twice the label.

  Each pins what the code reads before it writes on some path from its label (path-aware liveness): the registers
  and frame slots, with their Model values; the inputs (`RingSwitchPre` at the entry, so every region's window, and
  the point and `s` kept in memory), the transcript at its Model state, the allocator with the blocks in use. The
  products between 588 and 1203 and between 1416 and 2321 are cut further by the parts' own lemmas (`Defs.lean`'s
  parts H1 to H5 and L1 to L7), at the labels the map names.

  `capture.py --cut rs-*` (`contracts/t3rs.py`) checks the Python twin of each at every visit on the fixtures.

  ## Main definitions

  * `Fr`, `Inp`, `Hp`, `Tr`, `Fresh`, `pre`, `Fx`, `Masks`, `Ch`, `Co`, `Im`
  * `GrindAt`, `SampAt`, `CoefAt`, `MulAt`, `MulEnd`, `SqAt`, `CoefDone`, `PsiAt`, `PsiEnd`, `TgtAt`, `TgtDone`
-/

import Rv64mcFaithful.ProofF.RingSwitch2.Defs

namespace Rv64mc.ProofF.RingSwitch2

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## What every cut keeps -/

/-- **The entry and the frame**: the contract's precondition at the entry (every input region's window, constant
over the call), `sp`, the thirteen saved registers; the memory outside the entry's write set kept, the static data,
the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  RingSwitchPre X.env X.t X.bs X.point X.s X.bp X.live X.bp X.τ X.regs X.m ∧ X.regs .x2 = X.top ∧
    r .x2 = X.sp ∧
    M.getMem (X.at_ 0x288) = X.regs .x1 ∧ M.getMem (X.at_ 0x280) = X.regs .x8 ∧
    M.getMem (X.at_ 0x278) = X.regs .x9 ∧ M.getMem (X.at_ 0x270) = X.regs .x18 ∧
    M.getMem (X.at_ 0x268) = X.regs .x19 ∧ M.getMem (X.at_ 0x260) = X.regs .x20 ∧
    M.getMem (X.at_ 0x258) = X.regs .x21 ∧ M.getMem (X.at_ 0x250) = X.regs .x22 ∧
    M.getMem (X.at_ 0x248) = X.regs .x23 ∧ M.getMem (X.at_ 0x240) = X.regs .x24 ∧
    M.getMem (X.at_ 0x238) = X.regs .x25 ∧ M.getMem (X.at_ 0x230) = X.regs .x26 ∧
    M.getMem (X.at_ 0x228) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The inputs kept**: the point's `Vec` (its header and elements) and `s`'s elements. -/
def Inp (X : Ctx) (M : MachineState) : Prop :=
  EVecAtH M (X.regs .x11) (X.point.map Model.limbs) X.bp ∧ EListAtH M (X.regs .x12) (X.s.map Model.limbs)

/-- **The ghost allocator** in memory with `lv` in use and the top at most `τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (lv : List Hole) (δ : Nat) : Prop :=
  ∃ h, AllocAt X.env.alloc M h lv ∧ h.list.hi ≤ X.τ + δ

/-- **The transcript** at `t'`, owning the entry's proof blocks, its proof where it was. -/
def Tr (X : Ctx) (t' : Model.TState) (M : MachineState) : Prop :=
  TranscriptAtH X.env M (X.regs .x14) t' X.bs ∧ proofAddr M (X.regs .x14) = proofAddr X.m (X.regs .x14)

/-- **A block of `n` bytes the call allocated**: not in use at the entry, `alignSize n` long, 8-aligned, its `n`
bytes inside the heap, apart from the slot, the transcript and its `Proof` (all written or read while it is). -/
def Fresh (X : Ctx) (b : Hole) (n : Nat) : Prop :=
  b ∉ X.live ∧ b.size = alignSize n ∧ b.addr % 8 = 0 ∧ X.env.alloc.bottom ≤ b.addr ∧
    b.addr + n ≤ X.env.alloc.top ∧
    Apart (BitVec.ofNat 64 b.addr) b.size (X.regs .x10) GenF.Layouts.ResultERingWeight.byteSize ∧
    Apart (BitVec.ofNat 64 b.addr) b.size (X.regs .x14) GenF.Layouts.Transcript.byteSize ∧
    Apart (BitVec.ofNat 64 b.addr) b.size (proofAddr X.m (X.regs .x14)) GenF.Layouts.Proof.byteSize

/-- The arguments in their callee-saved registers (labels 14 to 18): the slot, the header, `|s|`, the transcript,
`s`'s pointer. -/
def Args (X : Ctx) (r : Reg → Word) : Prop :=
  r .x18 = X.regs .x10 ∧ r .x20 = X.regs .x11 ∧ r .x21 = X.regs .x13 ∧ r .x22 = X.regs .x14 ∧
    r .x23 = X.regs .x12

/-- **The Model's prefix**: `grind_check(13)`, then `k` samples. -/
def pre (X : Ctx) (k : Nat) : Option (List E × Model.TState) :=
  (do Model.TM.grindCheck 13; Model.TM.samples k).run X.t

/-! ## `grind_check` and the samples -/

/-- **`grind_check` returned** (label 23): the arguments kept, nothing allocated; `Ok` (`x10` the unit's tag) with
the transcript at the grind's state, or an `Err` (another `x10`, naming a `VerifierError` variant) that is no
panic. -/
def GrindAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Args X r ∧ Hp X M X.live 0 ∧
    match (Model.TM.grindCheck 13).run X.t with
    | some ((), t1) => r .x10 = BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ Tr X t1 M
    | none => r .x10 ≠ BitVec.ofNat 64 GenF.Layouts.ResultUnit.Ok.tag ∧ (r .x10).toNat < errVariants ∧
        ¬ grindFail 13 X.t

/-- **The challenges' buffer** `cb` (16 `E`s), the first `k` samples `chs` in it, the transcript at `t'`. -/
def Ch (X : Ctx) (M : MachineState) (k : Nat) (chs : List E) (t' : Model.TState) (cb : Hole) : Prop :=
  pre X k = some (chs, t') ∧ Tr X t' M ∧ Fresh X cb 256 ∧
    EListAtH M (BitVec.ofNat 64 cb.addr) (chs.map Model.limbs)

/-- **Sample `k`'s `duplex` set-up** (`sampLabel k`, `1 ≤ k ≤ 15`): samples `0 .. k` in `cb` at `x26`; `x9`, `x19`
the allocator's static and its `HoleList`; from sample 9 on, `x8` is `g`'s address `cb + 0x80`. -/
def SampAt (X : Ctx) (k : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Args X r ∧ 1 ≤ k ∧ k ≤ 15 ∧
    r .x9 = 0xa0002008#64 ∧ r .x19 = 0xa0002010#64 ∧
    ∃ chs t' cb, Ch X M k chs t' cb ∧ r .x26 = BitVec.ofNat 64 cb.addr ∧
      (9 ≤ k → r .x8 = r .x26 + 0x80#64) ∧ Hp X M (cb :: X.live) (alignSize 256)

/-! ## The coefficients: `f = chs[..8]`, `g = chs[8..]` -/

/-- **The frame's fixed words** (labels 317 to 387): the header, the slot, the allocator's static and `HoleList`,
`s`'s pointer, `|s|`, `cb`. -/
def Fx (X : Ctx) (M : MachineState) (cb : Hole) : Prop :=
  M.getMem (X.at_ 0x0) = X.regs .x11 ∧ M.getMem (X.at_ 0x8) = X.regs .x10 ∧
    M.getMem (X.at_ 0x10) = 0xa0002008#64 ∧ M.getMem (X.at_ 0x18) = 0xa0002010#64 ∧
    M.getMem (X.at_ 0x20) = X.regs .x12 ∧ M.getMem (X.at_ 0x48) = X.regs .x13 ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 cb.addr

/-- **The masks** the coefficients' loops keep: in the frame (labels 348 to 410) and in registers. -/
def Masks (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x28) = 0x00ff00ff00ff00ff#64 ∧ M.getMem (X.at_ 0x60) = 0xaaaaaaaaaaaaaaaa#64 ∧
    M.getMem (X.at_ 0x128) = 0x5555555555555555#64 ∧ M.getMem (X.at_ 0x180) = 0xff000000#64 ∧
    M.getMem (X.at_ 0x188) = 0xff00#64 ∧ M.getMem (X.at_ 0x190) = 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x198) = 0x1111111111111111#64 ∧ M.getMem (X.at_ 0x1a0) = 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x1a8) = 0x8888888888888888#64 ∧
    r .x8 = 0x8888888888888888#64 ∧ r .x9 = 0x5555555555555555#64 ∧ r .x18 = 0x3333333333333333#64 ∧
    r .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ r .x22 = 0x2222222222222222#64 ∧ r .x23 = 0x1111111111111111#64 ∧
    r .x24 = 0x0000ffff0000ffff#64 ∧ r .x25 = 0x00000000ffffffff#64 ∧ r .x27 = 0x4444444444444444#64

/-- **The coefficients' phase**: the sixteen samples `chs` in `cb`, the transcript at `t'` (its last state); the
coefficients' buffer `kb` (64 `E`s, its `Vec` at `0x1f8` with capacity 64) and the powers' `pw` (8 `E`s, at `0x38`,
`pw + 8` at `0x30`), both new; the top within the three buffers (`ringSwitchP 0`: the images are not allocated
yet, so part K can charge them); `kb` ends within the contract's drift. -/
def Co (X : Ctx) (M : MachineState) (chs : List E) (t' : Model.TState) (cb kb pw : Hole) : Prop :=
  Ch X M 16 chs t' cb ∧ Fx X M cb ∧ Fresh X kb 1024 ∧ Fresh X pw 128 ∧ cb ≠ kb ∧ cb ≠ pw ∧ kb ≠ pw ∧
    Hp X M (pw :: kb :: cb :: X.live) (ringSwitchP 0) ∧ kb.addr + kb.size ≤ X.τ + ringSwitchD ∧
    M.getMem (X.at_ 0x1f8) = 64#64 ∧ M.getMem (X.at_ 0x200) = BitVec.ofNat 64 kb.addr ∧
    M.getMem (X.at_ 0x38) = BitVec.ofNat 64 pw.addr ∧ M.getMem (X.at_ 0x30) = BitVec.ofNat 64 (pw.addr + 8)

/-- **Row `p`'s head** (label 412, `p < 8`): the coefficients and the powers after rows `f[..p]` in `kb` and `pw`,
the `Vec`'s length `8 p`; `x12 = 16 p`, `x30 = 8 p`, `x26 = cb`, `x6`, `x13` two masks. -/
def CoefAt (X : Ctx) (p : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Masks X r M ∧ p < 8 ∧
    ∃ chs t' cb kb pw, Co X M chs t' cb kb pw ∧
      r .x26 = BitVec.ofNat 64 cb.addr ∧ r .x12 = BitVec.ofNat 64 (16 * p) ∧ r .x30 = BitVec.ofNat 64 (8 * p) ∧
      r .x6 = 0xff000000#64 ∧ r .x13 = 0xff00#64 ∧ M.getMem (X.at_ 0x208) = BitVec.ofNat 64 (8 * p) ∧
      EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) p).1.map Model.limbs) ∧
      EListAtH M (BitVec.ofNat 64 pw.addr) ((coefAcc (chs.take 8) (chs.drop 8) p).2.map Model.limbs)

/-- **The pieces at a run of descending frame slots**: piece `j` at `hi - 8 j`. -/
def PiecesAt (X : Ctx) (M : MachineState) (hi : Nat) (x : E) : Prop :=
  ∀ j < 24, M.getMem (X.at_ (hi - 8 * j)) = (pieces x).getD j 0#64

/-- What row `p`'s products keep (labels 588 to 1203): `0x50 = 8 p`, `0x58 = 16 (p + 1)`, `f_p`'s pieces at `0x68 ..
0x120`, the powers after `p` rows in `pw`, and in `kb` the coefficients after `p` rows then `f_p` times the first
`b` powers. -/
def Row (X : Ctx) (M : MachineState) (chs : List E) (kb pw : Hole) (p b : Nat) : Prop :=
  p < 8 ∧ b < 8 ∧ M.getMem (X.at_ 0x50) = BitVec.ofNat 64 (8 * p) ∧
    M.getMem (X.at_ 0x58) = BitVec.ofNat 64 (16 * (p + 1)) ∧ PiecesAt X M 0x120 (chs.getD p 0) ∧
    EListAtH M (BitVec.ofNat 64 pw.addr) ((coefAcc (chs.take 8) (chs.drop 8) p).2.map Model.limbs) ∧
    EListAtH M (BitVec.ofNat 64 kb.addr)
      (((coefAcc (chs.take 8) (chs.drop 8) p).1 ++
        ((coefAcc (chs.take 8) (chs.drop 8) p).2.take b).map (chs.getD p 0 * ·)).map Model.limbs)

/-- **A product's head** (label 588): `kb[8 p + b] = f_p * pw[b]` next; `x10 = -b`, `x11` 8 past `kb[8 p + b]`,
`x12` 8 past `pw[b]`, `x30 = 0xff00`. -/
def MulAt (X : Ctx) (p b : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Masks X r M ∧
    ∃ chs t' cb kb pw, Co X M chs t' cb kb pw ∧ Row X M chs kb pw p b ∧
      r .x10 = 0#64 - BitVec.ofNat 64 b ∧ r .x11 = BitVec.ofNat 64 (kb.addr + 16 * (8 * p + b) + 8) ∧
      r .x12 = BitVec.ofNat 64 (pw.addr + 16 * b + 8) ∧ r .x30 = 0xff00#64

/-- **A product's end** (label 1203): `f_p * pw[b]`'s limbs in `x11`, `x10`; the cursor in the frame (`0x168` 8 past
`pw[b]`, `0x170 = -b`, `0x178` 8 past `kb[8 p + b]`); `x7 = -8`, the loop's bound. -/
def MulEnd (X : Ctx) (p b : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Masks X r M ∧
    ∃ chs t' cb kb pw, Co X M chs t' cb kb pw ∧ Row X M chs kb pw p b ∧
      r .x11 = (Model.limbs (chs.getD p 0 * (coefAcc (chs.take 8) (chs.drop 8) p).2.getD b 0)).1 ∧
      r .x10 = (Model.limbs (chs.getD p 0 * (coefAcc (chs.take 8) (chs.drop 8) p).2.getD b 0)).2 ∧
      M.getMem (X.at_ 0x168) = BitVec.ofNat 64 (pw.addr + 16 * b + 8) ∧
      M.getMem (X.at_ 0x170) = 0#64 - BitVec.ofNat 64 b ∧
      M.getMem (X.at_ 0x178) = BitVec.ofNat 64 (kb.addr + 16 * (8 * p + b) + 8) ∧
      r .x7 = 0xfffffffffffffff8#64 ∧ r .x30 = 0xff00#64

/-- **A squaring** (label 1226): power `j` of row `p`'s Frobenius update after `i < 8` squarings in `x14`, `x13`;
`x12 = 8 - i`, `x10` its address, `x11 = pw`, `x29 = 16 j`, `x28 = 0x80`, `x30 = 8 (p + 1)`, `x26 = cb`, `x7`, `x20`
two masks; `kb` holds the coefficients after `p + 1` rows (its length `8 (p + 1)`), `pw` the powers after `j`
updates. -/
def SqAt (X : Ctx) (p j i : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Masks X r M ∧ p < 8 ∧ j < 8 ∧ i < 8 ∧
    ∃ chs t' cb kb pw, Co X M chs t' cb kb pw ∧
      M.getMem (X.at_ 0x58) = BitVec.ofNat 64 (16 * (p + 1)) ∧
      M.getMem (X.at_ 0x208) = BitVec.ofNat 64 (8 * (p + 1)) ∧
      EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) (p + 1)).1.map Model.limbs) ∧
      EListAtH M (BitVec.ofNat 64 pw.addr)
        ((frobRow (coefAcc (chs.take 8) (chs.drop 8) p).2 j).map Model.limbs) ∧
      r .x14 = (Model.limbs ((List.range i).foldl (fun v _ ↦ Model.squareE v)
        ((coefAcc (chs.take 8) (chs.drop 8) p).2.getD j 0))).1 ∧
      r .x13 = (Model.limbs ((List.range i).foldl (fun v _ ↦ Model.squareE v)
        ((coefAcc (chs.take 8) (chs.drop 8) p).2.getD j 0))).2 ∧
      r .x12 = BitVec.ofNat 64 (8 - i) ∧ r .x10 = BitVec.ofNat 64 (pw.addr + 16 * j) ∧
      r .x11 = BitVec.ofNat 64 pw.addr ∧ r .x29 = BitVec.ofNat 64 (16 * j) ∧ r .x28 = 0x80#64 ∧
      r .x30 = BitVec.ofNat 64 (8 * (p + 1)) ∧ r .x26 = BitVec.ofNat 64 cb.addr ∧
      r .x7 = 0xaaaaaaaaaaaaaaaa#64 ∧ r .x20 = 0x00ff00ff00ff00ff#64

/-- **The coefficients done** (label 1343): `kb` holds the 64 coefficients (its length 64), `pw` the powers after
eight rows, `x11 = pw` (to free), `x26 = cb`, `x20` a mask. -/
def CoefDone (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ Masks X r M ∧
    ∃ chs t' cb kb pw, Co X M chs t' cb kb pw ∧ M.getMem (X.at_ 0x208) = 64#64 ∧
      EListAtH M (BitVec.ofNat 64 kb.addr) ((coefAcc (chs.take 8) (chs.drop 8) 8).1.map Model.limbs) ∧
      EListAtH M (BitVec.ofNat 64 pw.addr) ((coefAcc (chs.take 8) (chs.drop 8) 8).2.map Model.limbs) ∧
      r .x11 = BitVec.ofNat 64 pw.addr ∧ r .x26 = BitVec.ofNat 64 cb.addr ∧ r .x20 = 0x00ff00ff00ff00ff#64

/-! ## The target: the images `s.map (ring_psi · g)`, then `(0..8).rev()` -/

/-- **The target's phase**: the challenges and the transcript as before; the coefficients' `Vec` copied to `0x1b0`
(capacity 64, `kb`, length 64) holding the coefficients; the powers freed; the images' block `ibs` (none for an empty
`s`, else one of `16 |s|` bytes at `0xf0`); `0xd0 = 16 |s|`; the class masks still in the frame. -/
def Im (X : Ctx) (M : MachineState) (chs : List E) (t' : Model.TState) (cb kb : Hole) (ibs : List Hole) : Prop :=
  Ch X M 16 chs t' cb ∧ Fx X M cb ∧ Fresh X kb 1024 ∧ cb ≠ kb ∧
    kb.addr + kb.size ≤ X.τ + ringSwitchD ∧
    M.getMem (X.at_ 0x1b0) = 64#64 ∧ M.getMem (X.at_ 0x1b8) = BitVec.ofNat 64 kb.addr ∧
    M.getMem (X.at_ 0x1c0) = 64#64 ∧
    EListAtH M (BitVec.ofNat 64 kb.addr) ((Model.ringCoefficientsRust (chs.take 8) (chs.drop 8)).map Model.limbs) ∧
    M.getMem (X.at_ 0xd0) = BitVec.ofNat 64 (16 * X.s.length) ∧
    (X.s = [] ∧ ibs = [] ∨
      ∃ ib, ibs = [ib] ∧ Fresh X ib (16 * X.s.length) ∧ ib ≠ cb ∧ ib ≠ kb ∧
        M.getMem (X.at_ 0xf0) = BitVec.ofNat 64 ib.addr) ∧
    Hp X M (ibs ++ kb :: cb :: X.live) (ringSwitchP X.s.length)

/-- The images' block's address (`0xf0`, the dangling `8` for an empty `s`). -/
def ibAddr (M : MachineState) (X : Ctx) : Word := M.getMem (X.at_ 0xf0)

/-- The masks the images' loop keeps: in the frame (labels 1395 to 1404, and 0x60, 0x128, 0x190 .. 0x1a8 from
before) and in registers. -/
def PMasks (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x60) = 0xaaaaaaaaaaaaaaaa#64 ∧ M.getMem (X.at_ 0x128) = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0x168) = 0xff000000#64 ∧ M.getMem (X.at_ 0x170) = 0x3333333333333333#64 ∧
    M.getMem (X.at_ 0x178) = 0x5555555555555555#64 ∧ M.getMem (X.at_ 0x180) = 0x0f0f0f0f0f0f0f0f#64 ∧
    M.getMem (X.at_ 0x188) = 0xff00#64 ∧ M.getMem (X.at_ 0x190) = 0x2222222222222222#64 ∧
    M.getMem (X.at_ 0x198) = 0x1111111111111111#64 ∧ M.getMem (X.at_ 0x1a0) = 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0x1a8) = 0x8888888888888888#64 ∧
    r .x1 = 0x3333333333333333#64 ∧ r .x5 = 0x5555555555555555#64 ∧ r .x18 = 0x3333333333333333#64 ∧
    r .x19 = 0x0f0f0f0f0f0f0f0f#64 ∧ r .x20 = 0x00ff00ff00ff00ff#64 ∧ r .x22 = 0x2222222222222222#64 ∧
    r .x23 = 0x1111111111111111#64 ∧ r .x24 = 0x0000ffff0000ffff#64 ∧ r .x25 = 0x00000000ffffffff#64 ∧
    r .x27 = 0x4444444444444444#64 ∧ r .x30 = 0x0f0f0f0f0f0f0f0f#64

/-- What image `i`'s steps keep: `i < |s|`; `0xd8 = cb + 0x88` (8 past `g[0]`), `0xe0 = 16 i`, `0xe8 = i`,
`0xf8 = cb + 0x108`; the images before `i` in the images' block. -/
def Img (X : Ctx) (M : MachineState) (chs : List E) (cb : Hole) (i : Nat) : Prop :=
  i < X.s.length ∧ M.getMem (X.at_ 0xd8) = BitVec.ofNat 64 (cb.addr + 0x88) ∧
    M.getMem (X.at_ 0xe0) = BitVec.ofNat 64 (16 * i) ∧ M.getMem (X.at_ 0xe8) = BitVec.ofNat 64 i ∧
    M.getMem (X.at_ 0xf8) = BitVec.ofNat 64 (cb.addr + 0x108) ∧
    EListAtH M (ibAddr M X) (((X.images (chs.drop 8)).take i).map Model.limbs)

/-- **A `ring_psi` step's head** (label 1416): image `i`, step `b < 8`; `(psi, power)` after `g[..b]` from
`(ZERO, s[i])` in `(x21, x17)` and `(x11, x12)`; `x10` 8 past `g[b]`. -/
def PsiAt (X : Ctx) (i b : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ PMasks X r M ∧ b < 8 ∧
    ∃ chs t' cb kb ibs, Im X M chs t' cb kb ibs ∧ Img X M chs cb i ∧
      r .x10 = BitVec.ofNat 64 (cb.addr + 0x88 + 16 * b) ∧
      r .x21 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD i 0) b).1).1 ∧
      r .x17 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD i 0) b).1).2 ∧
      r .x11 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD i 0) b).2).1 ∧
      r .x12 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD i 0) b).2).2

/-- **A `ring_psi` step's end** (label 2321): as `PsiAt` after step `b`, with `x10` 8 past `g[b + 1]` and
`x6 = cb + 0x108`, the bound. -/
def PsiEnd (X : Ctx) (i b : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ PMasks X r M ∧ b < 8 ∧
    ∃ chs t' cb kb ibs, Im X M chs t' cb kb ibs ∧ Img X M chs cb i ∧
      r .x10 = BitVec.ofNat 64 (cb.addr + 0x88 + 16 * (b + 1)) ∧ r .x6 = BitVec.ofNat 64 (cb.addr + 0x108) ∧
      r .x21 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD i 0) (b + 1)).1).1 ∧
      r .x17 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD i 0) (b + 1)).1).2 ∧
      r .x11 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD i 0) (b + 1)).2).1 ∧
      r .x12 = (Model.limbs (psiAcc (chs.drop 8) (X.s.getD i 0) (b + 1)).2).2

/-- What the target's loop keeps: every image in the images' block (an empty `s`: the dangling `8` at `0xf0`). -/
def Tgt (X : Ctx) (M : MachineState) (chs : List E) : Prop :=
  EListAtH M (ibAddr M X) ((X.images (chs.drop 8)).map Model.limbs) ∧ (X.s = [] → ibAddr M X = 8#64)

/-- **The target's loop** (label 2339): `q < 8` of `(0..8).rev()` done, `p = 7 - q` next in `x21`, `x23` 8 past
`f[p]`; `(target, z)` after `q` steps in `(x18, x19)` and `(x24, x25)`. -/
def TgtAt (X : Ctx) (q : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧ q < 8 ∧
    ∃ chs t' cb kb ibs, Im X M chs t' cb kb ibs ∧ Tgt X M chs ∧
      r .x21 = BitVec.ofNat 64 (7 - q) ∧ r .x23 = BitVec.ofNat 64 (cb.addr + 16 * (7 - q) + 8) ∧
      r .x18 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).1).1 ∧
      r .x19 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).1).2 ∧
      r .x24 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2).1 ∧
      r .x25 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) q).2).2

/-- **The target done** (label 2420): its limbs in `x18`, `x19`. -/
def TgtDone (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Inp X M ∧
    ∃ chs t' cb kb ibs, Im X M chs t' cb kb ibs ∧ Tgt X M chs ∧
      r .x18 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 8).1).1 ∧
      r .x19 = (Model.limbs (tgtAcc (X.images (chs.drop 8)) (chs.take 8) 8).1).2

end Rv64mc.ProofF.RingSwitch2

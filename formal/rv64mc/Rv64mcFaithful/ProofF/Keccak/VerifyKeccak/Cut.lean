/-
  Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Cut

  **The cut predicates of `verify_keccak`** (`campaign/faithful/maps/verify-keccak.md`, section 5), the states
  where the parts of its proof meet. Each is a predicate on the registers `r` and the memory `M` at a label of the
  template (instruction `2 N` of its body for label `N`, `pc = 0x800223f4 + 4 N`), over one call (`Ctx`: the entry's
  registers, memory, stack top and the contract's ghosts `t bs inst output live τ`). Their Python twins are
  `campaign/faithful/contract-fuzz/contracts/k3_cuts.py`'s `CUTS` (`vk-*`), checked by `capture.py --cut` and
  `wk3_verifykeccak.py` at every visit.

  **Every cut** carries the frame (`Fr`: the entry's `VkPre` and `sp = top`, `sp` the entry's minus `0xa50`, the
  thirteen saved registers at `sp + 0xa48` down to `sp + 0x9e8`, the memory changed only within the contract's write
  set, the static data, the code), the registers the next part reads, the frame slots it reads with what each holds
  at that label (`0x80`, `0x88`, `0x50`, `0x40`, `0x30`, `0x28` and `0x1c0` change meaning along the call), and the
  heap (`Heap`): the live set the call's own blocks, named, then `live`; the top at most `τ` plus a named partial sum
  of `vkP` (`vkS k`, the first `k` charges of `charges`, with `vkS_add_rest`: it and the rest are `vkP`).

  **The Model** at a cut on the `Ok` side: the prefix's run equations reaching the transcript state `tk` with the
  values so far (`Vals`; `Run1` to `RunN`), the transcript in memory at `tk` (`Tr`), and the continuation (`Cont`):
  `verifyKeccakRust … .run t = (rest values).run tk` and `vkFail … t ↔ restFail values tk`, the rests `kSeg`,
  `kLanes`, `kBody`, `kFrom`, `kTail`, `kInputs`, `kFinish` and their failures (`vkBodyFail`, `vkTailFail`,
  `vkInputsFail` are the Model's own at 488, 682, 823). At an `Err` entry (`EBase`): the Model's run is `none` and
  `vkFail` false, where the error word sits, and exactly the blocks left to free.

  ## Main definitions

  * `Ctx`, `Vals`, `Fr`, `Heap`, `Tr`, `EB`, `EVecW`, `Sized`, `charges`, `vkS`, `vkRest`
  * the runs `Run1`, `Run2`, `Run3`, `Run4`, `RunL`, `RunO`, `RunS`, `RunI`, `RunN`; the rests and `Cont`
  * the cuts, by label: `C109`, `C149`, `C252`, `C294`, `C336`, `C488`, `C564`, `C541`, `C682`, `C823`, `C892`,
    `C1094`, `C1174`, `C1096`; the `Err` entries `E627`, `E637`, `E670`, `E902`, `E917`, `E925`, `E929`, `E1034`,
    `E1042`, `E1051`, `E948`, `E957`, `E1015`, `E1023`

  ## Main results

  * `charges_sum`, `vkS_add_rest`, `vkS_le`: the partial sums and the rest are `vkP`
  * `vkS_succ`, `vkSL_succ`: the next allocation's charge, a layer's `vlP`
-/

import Rv64mcFaithful.ProofF.Keccak.VerifyKeccak.Defs
import Rv64mcFaithful.ProofF.Keccak.VerifyLayer.Cuts
import Rv64mcFaithful.ProofF.Shared.Lemmas.Free

namespace Rv64mc.ProofF.Keccak.VerifyKeccak

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Keccak.Pending
open Rv64mc.ProofF.Keccak.VerifyLayer (vlP LimbsIn)

/-! ## One call -/

/-- **One call of `verify_keccak`**: the entry's registers and memory, its stack top, and the contract's ghosts (the
transcript's state and its proof's blocks, `instance`, `output`, the blocks in use, the top bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  top : Word
  t : Model.TState
  bs : List Hole
  inst : List E
  output : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: `top - 0xa50`. -/
def sp : Word := X.top + 0xfffffffffffff5b0#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

def shape : Model.KeccakShape := shapeOf X.regs
def ls : Nat := (X.regs .x12).toNat
def tr : Word := X.regs .x11
def res : Word := X.regs .x10
def ip : Word := X.regs .x14
def op : Word := X.regs .x16
/-- `segment_bits`, one at `depth = 12`. -/
def sbits : Nat := Model.log2CeilRust (BitVec.ofNat 64 X.shape.segments)
def gbits : Nat := Model.grindingBitsRust (BitVec.ofNat 128 (X.sbits + 5))
/-- The entry's write set. -/
def Wr : Word → Prop := HeapW X.env X.live [] VkOut X.regs X.m

end Ctx

/-- `ALLOCATOR`'s hole list (`x23 + 8`; `x23` is `Shared.allocA` from label 109). -/
abbrev holesA : Word := 0xa0002010#64

/-- `Err`'s niche, the slot's first word. -/
abbrev errTag : Word := BitVec.ofNat 64 GenF.Layouts.ResultKeccakOpenings.Err.tag

/-- `xs` from `p`. -/
def ES (M : MachineState) (p : Word) (xs : List E) : Prop := EListAtH M p (xs.map Model.limbs)

/-- **A buffer of `E`s of capacity `cap` at `ptr` owning `b`**, as a drop reads it (`cap << 4` bytes). -/
def EB (ptr cap : Word) (b : List Hole) : Prop := 16 * cap.toNat < 2 ^ 64 ∧ BufH ptr (16 * cap.toNat) b

/-- **A `Vec<E>` whose header words are `cap`, `ptr`, `len`** (in registers or scattered slots), holding `es`,
owning `b` (`EVecAtH`'s conjuncts). -/
def EVecW (M : MachineState) (cap ptr len : Word) (es : List E) (b : List Hole) : Prop :=
  len = BitVec.ofNat 64 es.length ∧ es.length ≤ cap.toNat ∧ ptr.toNat + 16 * cap.toNat < 2 ^ 64 ∧
    BufH ptr (16 * cap.toNat) b ∧ ES M ptr es

/-- **A claim of the layers' shape**: `|point| = log_steps - 3`, `|mu| = 16`, 1,600 weights (`KeccakSized`). -/
def Sized (ls : Nat) (c : KeccakClaim) : Prop :=
  c.point.length = ls - 3 ∧ c.mu.length = 16 ∧ c.weights.length = 1600

/-! ## The charges: `vkP`'s terms in program order, and their partial sums -/

/-- **The charges of `vkP`**, one per allocation of the call or of a callee, in program order: the segment's sample,
the first point, the lanes' samples, their kernel, the weights, the segment's kernel, `mu`, the twelve layers, the
outputs' `open`, the outputs' point, the pack's `sumcheck`, the inputs' `open`, the slices, `multilinear_eval`, the
inputs' point. -/
def charges (ls : Nat) : List Nat :=
  [allocP 16, allocP (16 * (ls - 3)), alignSize 80, ekP 5, alignSize (16 * 1600), ekP 1, ekP 4] ++
    List.replicate 12 (vlP ls (ls - 3)) ++
    [vkOpenP, allocP (16 * (ls + 6)), scP 3 4, vkOpenP, nsP 64, mleP 16 4, allocP (16 * (4 + (ls - 4) + 6))]

/-- **The first `k` charges**: the top's bound above `τ` after the `k`-th allocation. -/
def vkS (k ls : Nat) : Nat := ((charges ls).take k).sum

/-- The charges after the first `k`. -/
def vkRest (k ls : Nat) : Nat := ((charges ls).drop k).sum

theorem charges_sum (ls : Nat) : (charges ls).sum = vkP ls := by
  simp only [charges, vkP, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate, smul_eq_mul]
  omega

theorem vkS_add_rest (k ls : Nat) : vkS k ls + vkRest k ls = vkP ls := by
  rw [vkS, vkRest, ← List.sum_append, List.take_append_drop, charges_sum]

/-- The named partial sums, by cut: after the segment's sample (149), the lanes' samples (252), the weights (294,
336), `mu` (488), `s` layers (564, 541, 682), the outputs (823), the slices (892, 1094) and `multilinear_eval`
(1174, 1096). -/
abbrev vkS149 (ls : Nat) : Nat := vkS 1 ls
abbrev vkS252 (ls : Nat) : Nat := vkS 3 ls
abbrev vkS294 (ls : Nat) : Nat := vkS 5 ls
abbrev vkS488 (ls : Nat) : Nat := vkS 7 ls
abbrev vkSL (s ls : Nat) : Nat := vkS (7 + s) ls
abbrev vkS823 (ls : Nat) : Nat := vkS 21 ls
abbrev vkS892 (ls : Nat) : Nat := vkS 24 ls
abbrev vkS1174 (ls : Nat) : Nat := vkS 25 ls

theorem vkS149_le (ls : Nat) : vkS149 ls + vkRest 1 ls ≤ vkP ls := (vkS_add_rest 1 ls).le
theorem vkS252_le (ls : Nat) : vkS252 ls + vkRest 3 ls ≤ vkP ls := (vkS_add_rest 3 ls).le
theorem vkS294_le (ls : Nat) : vkS294 ls + vkRest 5 ls ≤ vkP ls := (vkS_add_rest 5 ls).le
theorem vkS488_le (ls : Nat) : vkS488 ls + vkRest 7 ls ≤ vkP ls := (vkS_add_rest 7 ls).le
theorem vkSL_le (s ls : Nat) : vkSL s ls + vkRest (7 + s) ls ≤ vkP ls := (vkS_add_rest (7 + s) ls).le
theorem vkS823_le (ls : Nat) : vkS823 ls + vkRest 21 ls ≤ vkP ls := (vkS_add_rest 21 ls).le
theorem vkS892_le (ls : Nat) : vkS892 ls + vkRest 24 ls ≤ vkP ls := (vkS_add_rest 24 ls).le
theorem vkS1174_le (ls : Nat) : vkS1174 ls + vkRest 25 ls ≤ vkP ls := (vkS_add_rest 25 ls).le

theorem vkS_le (k ls : Nat) : vkS k ls ≤ vkP ls := by
  have := vkS_add_rest k ls; omega

/-- One more allocation charges its term. -/
theorem vkS_succ (k ls : Nat) : vkS (k + 1) ls = vkS k ls + (charges ls).getD k 0 := by
  simp only [vkS, List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD]
  cases (charges ls)[k]? <;> simp

/-- One more layer charges one `vlP`. -/
theorem vkSL_succ {s : Nat} (ls : Nat) (h : s < 12) : vkSL (s + 1) ls = vkSL s ls + vlP ls (ls - 3) := by
  rw [vkSL, vkSL, show 7 + (s + 1) = 7 + s + 1 by omega, vkS_succ]
  congr 1
  simp only [charges, List.append_assoc, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp), List.getElem?_append_left (by simp; omega)]
  rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
    List.length_cons, List.length_nil, show 7 + s - 7 = s by omega, List.getElem?_replicate]
  simp [h]

/-! ## The frame and the heap -/

/-- The callee-saved registers, in the order of their slots from `sp + 0xa48` down. -/
def savedRegs : List Reg := [.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27]

/-- **The prologue's slots**: each callee-saved register's entry value at `sp + 0xa48 - 8 k`. -/
def Saved (X : Ctx) (M : MachineState) : Prop :=
  ∀ k (h : k < savedRegs.length), M.getMem (X.at_ (0xa48 - 8 * k)) = X.regs savedRegs[k]

/-- **The entry's facts**, constant over the call: `sp = top` and `VkPre` (the slot's window, `DstOk`, `OffFree` and
apartness, the transcript's `TranscSlotPre` with `bs`, `depth = 12`, `instance`'s and `output`'s windows, `OffFree`
and apartness; `a2` the `log_steps` of `vkPR`). -/
def Ent (X : Ctx) : Prop :=
  X.regs .x2 = X.top ∧ VkPre X.env X.t X.bs X.inst X.output X.live [] X.τ X.regs X.m

/-- **The frame**: the entry's facts, `sp`, the saved registers, the memory outside the entry's write set kept, the
static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Ent X ∧ r .x2 = X.sp ∧ Saved X M ∧ FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The heap at a cut**: the ghost allocator in memory with the call's own blocks `bs` and then `live` in use, the
top at most `τ + δ`; `bs` fresh, distinct, 8-aligned, each ending at most `δ` above `τ`; every word of an entry block
as at the entry (the call owns nothing and writes none). -/
def Heap (X : Ctx) (bs : List Hole) (δ : Nat) (M : MachineState) : Prop :=
  (∃ h, AllocAt X.env.alloc M h (bs ++ X.live) ∧ h.list.hi ≤ X.τ + δ) ∧ bs.Nodup ∧
    (∀ b ∈ bs, b ∉ X.live ∧ b.stop ≤ X.τ + δ ∧ b.addr % 8 = 0) ∧
    ∀ b ∈ X.live, ∀ a : Word, b.Mem a.toNat → M.getMem a = X.m.getMem a

/-- **The transcript at the Model's state `tk`**, owning the entry's proof blocks, its proof where it was. -/
def Tr (X : Ctx) (tk : Model.TState) (M : MachineState) : Prop :=
  TranscriptAtH X.env M X.tr tk X.bs ∧ proofAddr M X.tr = proofAddr X.m X.tr

/-- `instance` readable at its entry slice, for callees below this frame. -/
def InstH (X : Ctx) (M : MachineState) : Prop := ESliceH X.env X.sp X.ip (X.regs .x15) X.inst M

/-- `output` readable (until `dot` at label 375). -/
def OutH (X : Ctx) (M : MachineState) : Prop :=
  ESliceH X.env X.sp X.op (BitVec.ofNat 64 X.output.length) X.output M

/-- The shape at `0x90`, `0x98` (`segments()` takes `&shape` at 844). -/
def Sh (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x90) = X.regs .x12 ∧ M.getMem (X.at_ 0x98) = 12#64

/-- **The segment samples' buffer** (`0x68` its pointer, `0x58` its byte size, `0x78` its length `sbits = 1`). -/
def SegB (X : Ctx) (M : MachineState) (bS : List Hole) : Prop :=
  BufH (M.getMem (X.at_ 0x68)) 16 bS ∧ M.getMem (X.at_ 0x58) = 16#64 ∧ M.getMem (X.at_ 0x78) = 1#64

/-- The slots constant from label 252: the result's pointer at `0x60`, `pack_bits` at `0x48`. -/
def Sres (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x60) = X.res ∧ M.getMem (X.at_ 0x48) = BitVec.ofNat 64 (X.ls - 4)

/-- The slots of labels 252 to 823: `instance`'s pointer at `0x50` (until 839), `log_steps` at `0x88` (until 860). -/
def Sin (X : Ctx) (M : MachineState) : Prop :=
  M.getMem (X.at_ 0x50) = X.ip ∧ M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls

/-! ## The Model's values and runs -/

/-- **The Model's values of a run**, as far as a cut reaches: the segment's and the lanes' challenges, the dot, the
committed value, the current claim, the outputs' `open` (slot, row, value) and word, the pack's point and value, the
inputs' `open`, the slices. -/
structure Vals where
  seg : List E
  lp : List E
  d : E
  c : E
  cl : KeccakClaim
  os : List E × List E × E
  w : E
  low : List E
  v : E
  is : List E × List E × E
  sl : List E

namespace Vals

variable (V : Vals) (X : Ctx)

def lanes : List E := Model.eqKernelRust V.lp
def first : KeccakClaim := vkFirst X.shape X.inst V.seg V.lp V.c V.d
def outs : Option (List E × E) := some (X.inst ++ V.os.1, V.w)
def opening : Model.KeccakOpenings :=
  ⟨V.outs X, (V.low ++ V.cl.point.take X.shape.packBits ++ V.is.1, V.sl)⟩

end Vals

/-- The shapes' `require` passed. -/
def ReqOk (X : Ctx) : Prop := X.inst.length = X.ls ∧ X.output.length = 25 ∧ 4 ≤ X.ls

/-- After `grind_check`. -/
def Run1 (X : Ctx) (t1 : Model.TState) : Prop :=
  ReqOk X ∧ (Model.TM.grindCheck X.gbits).run X.t = some ((), t1)

/-- After the segment's samples. -/
def Run2 (X : Ctx) (V : Vals) (t2 : Model.TState) : Prop :=
  ∃ t1, Run1 X t1 ∧ (Model.TM.samples X.sbits).run t1 = some (V.seg, t2)

/-- After the lanes' samples. -/
def Run3 (X : Ctx) (V : Vals) (t3 : Model.TState) : Prop :=
  ∃ t2, Run2 X V t2 ∧ (Model.TM.samples 5).run t2 = some (V.lp, t3)

/-- After the dot and `committed` (two segments at `depth = 12`, so it is read). -/
def Run4 (X : Ctx) (V : Vals) (t4 : Model.TState) : Prop :=
  ∃ t3, Run3 X V t3 ∧ Model.dotRust ((V.lanes).take 25) X.output = some V.d ∧
    Model.TM.nextScalar.run t3 = some (V.c, t4)

/-- **The layers' prefix**: steps `0 :: 1 .. s - 1` from `first` (`s` steps; at `s = depth`, `vkBodyFail`'s fold). -/
def layersTo (shape : Model.KeccakShape) (first : KeccakClaim) (s : Nat) : Model.TM KeccakClaim :=
  (0 :: List.range' 1 (s - 1)).foldlM (fun c st ↦ Model.verifyLayerRust shape st c) first

/-- After `s` layers, the current claim `V.cl`. -/
def RunL (X : Ctx) (V : Vals) (s : Nat) (ts : Model.TState) : Prop :=
  ∃ t4, Run4 X V t4 ∧ (layersTo X.shape (V.first X) s).run t4 = some (V.cl, ts)

/-- After the outputs: their `open`, the word, the check passed or skipped. -/
def RunO (X : Ctx) (V : Vals) (t7 : Model.TState) : Prop :=
  ∃ t5 t6, RunL X V 12 t5 ∧
    (Model.openRust X.shape (V.first X) 1 (X.shape.segments - 1) V.c).run t5 = some (V.os, t6) ∧
    Model.TM.nextScalar.run t6 = some (V.w, t7) ∧
    (Model.TM.whenChecked (Model.TM.require (V.os.2.1.getD 0 0 * V.w = V.os.2.2))).run t7 = some ((), t7)

/-- After the pack's `sumcheck`. -/
def RunS (X : Ctx) (V : Vals) (t8 : Model.TState) : Prop :=
  ∃ t7, RunO X V t7 ∧ (Model.TM.sumcheck V.cl.value 3 (List.replicate 4 none)).run t7 = some ((V.low, V.v), t8)

/-- After the inputs' `open`. -/
def RunI (X : Ctx) (V : Vals) (t9 : Model.TState) : Prop :=
  ∃ t8, RunS X V t8 ∧ (Model.openRust X.shape V.cl 0 X.shape.segments V.v).run t8 = some (V.is, t9)

/-- After the slices. -/
def RunN (X : Ctx) (V : Vals) (t10 : Model.TState) : Prop :=
  ∃ t9, RunI X V t9 ∧ (Model.TM.nextScalars 64).run t9 = some (V.sl, t10)

/-! ## The continuations: the rest of `Model.verifyKeccakRust` from each cut, and its panic -/

/-- **From the slices on**: the inputs' check (`whenChecked`), then the openings. -/
def kFinish (shape : Model.KeccakShape) (claim : KeccakClaim) (outs : Option (List E × E)) (low : List E)
    (is : List E × List E × E) (slices : List E) : Model.TM Model.KeccakOpenings := do
  Model.TM.whenChecked (do
    let atLow ← Model.TM.ofOption (Model.multilinearEvalRust claim.mu low)
    let d ← Model.TM.ofOption (Model.dotRust is.2.1 slices)
    Model.TM.require (atLow * d = is.2.2))
  Pure.pure ⟨outs, (low ++ claim.point.take shape.packBits ++ is.1, slices)⟩

/-- **From the outputs on** (823): the pack's `sumcheck`, the inputs' `open`, the slices, the check. -/
def kInputs (shape : Model.KeccakShape) (claim : KeccakClaim) (outs : Option (List E × E)) :
    Model.TM Model.KeccakOpenings := do
  let (low, value) ← Model.TM.sumcheck claim.value 3 (List.replicate 4 none)
  let is ← Model.openRust shape claim 0 shape.segments value
  let slices ← Model.TM.nextScalars 64
  kFinish shape claim outs low is slices

/-- **From the layers' end on** (682): the outputs where there are two segments, then the inputs. -/
def kTail (shape : Model.KeccakShape) (inst : List E) (first claim : KeccakClaim) (committed : E) :
    Model.TM Model.KeccakOpenings := do
  let outputs ← if 1 < shape.segments then do
      let (slot, row, value) ← Model.openRust shape first 1 (shape.segments - 1) committed
      let word ← Model.TM.nextScalar
      Model.TM.whenChecked (Model.TM.require (row.getD 0 0 * word = value))
      Pure.pure (some (inst ++ slot, word))
    else Pure.pure none
  kInputs shape claim outputs

/-- **From `s` layers on** (564, 541): steps `s .. depth - 1`, then the tail. -/
def kFrom (shape : Model.KeccakShape) (inst : List E) (first : KeccakClaim) (committed : E) (s : Nat)
    (claim : KeccakClaim) : Model.TM Model.KeccakOpenings := do
  let claim ← (List.range' s (shape.depth - s)).foldlM (fun c st ↦ Model.verifyLayerRust shape st c) claim
  kTail shape inst first claim committed

/-- **From the first claim on** (488): the layers `0 :: 1 .. depth - 1`, then the tail. -/
def kBody (shape : Model.KeccakShape) (inst : List E) (first : KeccakClaim) (committed : E) :
    Model.TM Model.KeccakOpenings := do
  let claim ← (0 :: List.range' 1 (shape.depth - 1)).foldlM (fun c s ↦ Model.verifyLayerRust shape s c) first
  kTail shape inst first claim committed

/-- **From the lanes' samples on** (252, 294, 336): the dot, `committed`, the body. -/
def kLanes (shape : Model.KeccakShape) (inst output seg lp : List E) : Model.TM Model.KeccakOpenings := do
  let d ← Model.TM.ofOption (Model.dotRust ((Model.eqKernelRust lp).take 25) output)
  let c ← if 1 < shape.segments then Model.TM.nextScalar else Pure.pure 0
  kBody shape inst (vkFirst shape inst seg lp c d) c

/-- **From the segment's samples on** (149). -/
def kSeg (shape : Model.KeccakShape) (inst output seg : List E) : Model.TM Model.KeccakOpenings := do
  let lp ← Model.TM.samples 5
  kLanes shape inst output seg lp

/-- **From `grind_check` on** (109). -/
def kGrind (shape : Model.KeccakShape) (inst output : List E) : Model.TM Model.KeccakOpenings := do
  let seg ← Model.TM.samples (Model.log2CeilRust (BitVec.ofNat 64 shape.segments))
  kSeg shape inst output seg

/-- `kLanes`'s panic. -/
def kLanesFail (shape : Model.KeccakShape) (inst output seg lp : List E) (t : Model.TState) : Prop :=
  ∃ d, Model.dotRust ((Model.eqKernelRust lp).take 25) output = some d ∧
    if 1 < shape.segments then
      nextScalarFail t ∨ ∃ c t', Model.TM.nextScalar.run t = some (c, t') ∧
        vkBodyFail shape (vkFirst shape inst seg lp c d) c t'
    else vkBodyFail shape (vkFirst shape inst seg lp 0 d) 0 t

/-- `kSeg`'s panic. -/
def kSegFail (shape : Model.KeccakShape) (inst output seg : List E) (t : Model.TState) : Prop :=
  ∃ lp t', (Model.TM.samples 5).run t = some (lp, t') ∧ kLanesFail shape inst output seg lp t'

/-- `kGrind`'s panic. -/
def kGrindFail (shape : Model.KeccakShape) (inst output : List E) (t : Model.TState) : Prop :=
  ∃ seg t', (Model.TM.samples (Model.log2CeilRust (BitVec.ofNat 64 shape.segments))).run t = some (seg, t') ∧
    kSegFail shape inst output seg t'

/-- `kFrom`'s panic: a remaining layer, or the tail. -/
def kFromFail (shape : Model.KeccakShape) (first : KeccakClaim) (committed : E) (s : Nat) (claim : KeccakClaim)
    (t : Model.TState) : Prop :=
  layersFail shape (List.range' s (shape.depth - s)) claim t ∨
    ∃ cl t', ((List.range' s (shape.depth - s)).foldlM (fun c st ↦ Model.verifyLayerRust shape st c) claim).run t =
      some (cl, t') ∧ vkTailFail shape first cl committed t'

/-- **The continuation at a cut**: the whole run is the rest `k` from `tk`, and its panic is `kf`'s at `tk`. -/
def Cont (X : Ctx) (k : Model.TM Model.KeccakOpenings) (kf : Model.TState → Prop) (tk : Model.TState) : Prop :=
  (Model.verifyKeccakRust X.shape X.inst X.output).run X.t = k.run tk ∧
    (vkFail X.shape X.inst X.output X.t ↔ kf tk)

/-- **The Model has failed without a panic**: its run is `none` and `vkFail` false (the `Err` entries). -/
def MNone (X : Ctx) : Prop :=
  (Model.verifyKeccakRust X.shape X.inst X.output).run X.t = none ∧ ¬ vkFail X.shape X.inst X.output X.t

/-! ## Part A: after `grind_check` (label 109) -/

/-- **Label 109, `grind_check` passed**: the shapes' `require` passed; `x18 = segment_bits = 1`, `x21` and `x26`
`instance`'s length and pointer, `x24 = depth`, `x22` the transcript, `x25` the result's pointer; the shape and
`output`'s pointer in the frame; no block yet. -/
def C109 (X : Ctx) (t1 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Heap X [] 0 M ∧ Run1 X t1 ∧ Tr X t1 M ∧
    Cont X (kGrind X.shape X.inst X.output) (kGrindFail X.shape X.inst X.output) t1 ∧
    Sh X M ∧ M.getMem (X.at_ 0x80) = X.op ∧ InstH X M ∧ OutH X M ∧
    r .x18 = 1#64 ∧ r .x21 = X.regs .x15 ∧ r .x26 = X.ip ∧ r .x24 = 12#64 ∧ r .x22 = X.tr ∧ r .x25 = X.res

/-! ## Parts B to D: the first point, the lanes, the weights -/

/-- **Label 149, the segment sampled**: its buffer at `x20` (`x19 = 16 sbits`, `x18 = sbits`), the block `bS`. -/
def C149 (X : Ctx) (V : Vals) (t2 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS, Fr X r M ∧ Heap X bS (vkS149 X.ls) M ∧ Run2 X V t2 ∧ Tr X t2 M ∧
    Cont X (kSeg X.shape X.inst X.output V.seg) (kSegFail X.shape X.inst X.output V.seg) t2 ∧
    Sh X M ∧ M.getMem (X.at_ 0x80) = X.op ∧ InstH X M ∧ OutH X M ∧
    r .x18 = 1#64 ∧ r .x19 = 16#64 ∧ BufH (r .x20) 16 bS ∧ ES M (r .x20) V.seg ∧ r .x21 = X.regs .x15 ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x25 = X.res ∧ r .x26 = X.ip

/-- **Label 252, the lanes sampled**: the first point at `0xa0` (`bP`), four lane samples in the buffer at `x9`
(`bL`), the fifth in `x10`, `x11`; `log_steps` at `0x88`, `pack_bits` at `0x48`; `x21` the hole list. -/
def C252 (X : Ctx) (V : Vals) (t3 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL, Fr X r M ∧ Heap X (bL ++ bP ++ bS) (vkS252 X.ls) M ∧ Run3 X V t3 ∧ Tr X t3 M ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    Sh X M ∧ M.getMem (X.at_ 0x80) = X.op ∧ M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls ∧
    M.getMem (X.at_ 0x48) = BitVec.ofNat 64 (X.ls - 4) ∧ InstH X M ∧ OutH X M ∧
    EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP ∧
    BufH (r .x9) 80 bL ∧ ES M (r .x9) (V.lp.take 4) ∧ LimbsIn (r .x10) (r .x11) (V.lp.getD 4 0) ∧
    r .x18 = 1#64 ∧ r .x19 = 16#64 ∧ BufH (r .x20) 16 bS ∧ ES M (r .x20) V.seg ∧ r .x21 = holesA ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x25 = X.res ∧ r .x26 = X.ip

/-- **The weights' frame after `j` of them** (labels 294 and 336): the slots of 252 stored (`0x50`, `0x60`, `0x68`,
`0x58`, `0x78`), `lanes` at `0xb8` (`bL`), the weights' buffer at `0x70` (`bW`, 25,600 bytes) holding the first `j`
of `vkWeights lanes`; `x27`, `x9` the lanes' pointer and length. -/
def Wt (X : Ctx) (V : Vals) (t3 : Model.TState) (j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL bW, Fr X r M ∧ Heap X (bW ++ bL ++ bP ++ bS) (vkS294 X.ls) M ∧ Run3 X V t3 ∧ Tr X t3 M ∧
    Cont X (kLanes X.shape X.inst X.output V.seg V.lp) (kLanesFail X.shape X.inst X.output V.seg V.lp) t3 ∧
    Sh X M ∧ M.getMem (X.at_ 0x80) = X.op ∧ Sres X M ∧ Sin X M ∧ SegB X M bS ∧
    ES M (M.getMem (X.at_ 0x68)) V.seg ∧ InstH X M ∧ OutH X M ∧
    EVecAtH M (X.at_ 0xa0) ((X.inst.drop 4 ++ V.seg).map Model.limbs) bP ∧
    EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL ∧
    BufH (M.getMem (X.at_ 0x70)) 25600 bW ∧ ES M (M.getMem (X.at_ 0x70)) ((vkWeights V.lanes).take j) ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x27 = M.getMem (X.at_ 0xc0) ∧
    r .x9 = M.getMem (X.at_ 0xc8)

/-- **Label 294, the weights loop's head** at `j < 1600`: `x11 = j`, `x20` the store cursor (8 past weight `j`),
`x21 = 1`, `x25 = 1600`. -/
def C294 (X : Ctx) (V : Vals) (t3 : Model.TState) (j : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  Wt X V t3 j r M ∧ j < 1600 ∧ r .x11 = BitVec.ofNat 64 j ∧
    r .x20 = M.getMem (X.at_ 0x70) + BitVec.ofNat 64 (16 * j + 8) ∧ r .x21 = 1#64 ∧ r .x25 = 1600#64

/-- **Label 336, the weights written** (`vkWeights lanes`). -/
def C336 (X : Ctx) (V : Vals) (t3 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  Wt X V t3 1600 r M

/-! ## Part E: the first claim (label 488) -/

/-- **Label 488, the first claim's parts**: `mu` at `0xd0` (`bMu`), the point at `0xa0`, the weights at `0x70`,
the value in `x8`, `x9`; `committed`'s limbs at `0x80` and in `x20`; the segment's samples now only a block. -/
def C488 (X : Ctx) (V : Vals) (t4 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bP bL bW bMu, Fr X r M ∧ Heap X (bMu ++ bW ++ bL ++ bP ++ bS) (vkS488 X.ls) M ∧ Run4 X V t4 ∧
    Tr X t4 M ∧ Cont X (kBody X.shape X.inst (V.first X) V.c) (vkBodyFail X.shape (V.first X) V.c) t4 ∧
    Sh X M ∧ Sres X M ∧ Sin X M ∧ SegB X M bS ∧ InstH X M ∧
    M.getMem (X.at_ 0x80) = (Model.limbs V.c).1 ∧ r .x20 = (Model.limbs V.c).2 ∧
    EVecAtH M (X.at_ 0xa0) ((V.first X).point.map Model.limbs) bP ∧
    EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL ∧
    BufH (M.getMem (X.at_ 0x70)) 25600 bW ∧ ES M (M.getMem (X.at_ 0x70)) (V.first X).weights ∧
    EVecAtH M (X.at_ 0xd0) ((V.first X).mu.map Model.limbs) bMu ∧ LimbsIn (r .x8) (r .x9) (V.first X).value ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x27 = M.getMem (X.at_ 0xc0)

/-! ## Parts F and G: the layers -/

/-- **What the layer cuts keep** (564, 541, 682): the first claim at `0xd0` (`bF`, its weights' pointer also at
`0x70`), `lanes` at `0xb8`, the weights' capacity `1600` at `0x100` (the `Err` paths free them by that constant, label
1008), the segment's block, `committed` at `0x80` and `0x40`, the slots of 252. -/
def Lp (X : Ctx) (V : Vals) (bS bL bF : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Sh X M ∧ Sres X M ∧ Sin X M ∧ SegB X M bS ∧ InstH X M ∧
    M.getMem (X.at_ 0x80) = (Model.limbs V.c).1 ∧ M.getMem (X.at_ 0x40) = (Model.limbs V.c).2 ∧
    EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL ∧ KeccakClaimAtH M (X.at_ 0xd0) (V.first X) bF ∧
    M.getMem (X.at_ 0x70) = M.getMem (X.at_ 0x108) ∧ M.getMem (X.at_ 0x100) = 1600#64 ∧ Sized X.ls V.cl ∧
    r .x22 = X.tr ∧ r .x23 = allocA ∧ r .x24 = 12#64 ∧ r .x27 = M.getMem (X.at_ 0xc0)

/-- **Label 564, the layer loop's head** at step `s` (`1 ≤ s < 12`): the claim after the steps `0 :: 1 .. s - 1`
at `0x128` (`bC`), `x18 = s`, `x8`, `x26` its `mu`'s pointer and capacity, `x19 = sp + 0x140`, `x21 = sp + 0x5d8`. -/
def C564 (X : Ctx) (V : Vals) (s : Nat) (ts : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC, Lp X V bS bL bF r M ∧ Heap X (bC ++ bF ++ bL ++ bS) (vkSL s X.ls) M ∧ 1 ≤ s ∧ s < 12 ∧
    RunL X V s ts ∧ Tr X ts M ∧
    Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts ∧
    KeccakClaimAtH M (X.at_ 0x128) V.cl bC ∧ r .x18 = BitVec.ofNat 64 s ∧
    r .x8 = M.getMem (X.at_ 0x130) ∧ r .x26 = M.getMem (X.at_ 0x128) ∧
    r .x19 = X.at_ 0x140 ∧ r .x21 = X.at_ 0x5d8

/-- **Label 541, a later entry to the head**, `s` steps done (`2 ≤ s ≤ 12`, `x18 = s - 1`): the old claim freed, the
new claim staged: its `mu` in `x20`, `x9`, `x25`, its point, weights and value at `0x180 .. 0x1b8`. -/
def C541 (X : Ctx) (V : Vals) (s : Nat) (ts : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bm bp bw, Lp X V bS bL bF r M ∧ Heap X (bm ++ bp ++ bw ++ bF ++ bL ++ bS) (vkSL s X.ls) M ∧
    2 ≤ s ∧ s ≤ 12 ∧ RunL X V s ts ∧ Tr X ts M ∧
    Cont X (kFrom X.shape X.inst (V.first X) V.c s V.cl) (kFromFail X.shape (V.first X) V.c s V.cl) ts ∧
    EVecW M (r .x20) (r .x9) (r .x25) V.cl.mu bm ∧
    EVecAtH M (X.at_ 0x180) (V.cl.point.map Model.limbs) bp ∧
    EVecAtH M (X.at_ 0x198) (V.cl.weights.map Model.limbs) bw ∧
    EAtH M (X.at_ 0x1b0) (Model.limbs V.cl.value) ∧ r .x18 = BitVec.ofNat 64 (s - 1) ∧
    r .x19 = X.at_ 0x140 ∧ r .x21 = X.at_ 0x5d8

/-- **Label 682, the layers done**: the claim after all twelve at `0x128`, its `mu` in `x20`, `x9`, `x25`. -/
def C682 (X : Ctx) (V : Vals) (t5 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC, Lp X V bS bL bF r M ∧ Heap X (bC ++ bF ++ bL ++ bS) (vkSL 12 X.ls) M ∧ RunL X V 12 t5 ∧
    Tr X t5 M ∧ Cont X (kTail X.shape X.inst (V.first X) V.cl V.c) (vkTailFail X.shape (V.first X) V.cl V.c) t5 ∧
    KeccakClaimAtH M (X.at_ 0x128) V.cl bC ∧ r .x20 = M.getMem (X.at_ 0x128) ∧
    r .x9 = M.getMem (X.at_ 0x130) ∧ r .x25 = M.getMem (X.at_ 0x138)

/-! ## Parts H to K: the openings -/

/-- **What the cuts after the layers keep**: the slots `0x48`, `0x60`, the segment's block, `lanes`, the first
claim, the last claim at `0x128` with its `mu` in `x20`, `x9`; `x23`, `x27`. -/
def Tl (X : Ctx) (V : Vals) (bS bL bF bC : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Sres X M ∧ SegB X M bS ∧ EVecAtH M (X.at_ 0xb8) (V.lanes.map Model.limbs) bL ∧
    KeccakClaimAtH M (X.at_ 0xd0) (V.first X) bF ∧ M.getMem (X.at_ 0x70) = M.getMem (X.at_ 0x108) ∧
    M.getMem (X.at_ 0x100) = 1600#64 ∧ KeccakClaimAtH M (X.at_ 0x128) V.cl bC ∧ Sized X.ls V.cl ∧
    r .x20 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130) ∧ r .x23 = allocA ∧
    r .x27 = M.getMem (X.at_ 0xc0)

/-- **Label 823, the outputs done**: their point (`instance ++ slot`, `bO`) at `0x1c0` with its capacity in `x19`,
its pointer and length copied to `0x30`, `0x28`; the word at `0x40`, `0x38`; the slot freed; `x25` `mu`'s length. -/
def C823 (X : Ctx) (V : Vals) (t7 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO, Tl X V bS bL bF bC r M ∧ Heap X (bO ++ bC ++ bF ++ bL ++ bS) (vkS823 X.ls) M ∧
    RunO X V t7 ∧ Tr X t7 M ∧ Cont X (kInputs X.shape V.cl (V.outs X)) (vkInputsFail X.shape V.cl) t7 ∧
    Sh X M ∧ M.getMem (X.at_ 0x88) = BitVec.ofNat 64 X.ls ∧
    EVecAtH M (X.at_ 0x1c0) ((X.inst ++ V.os.1).map Model.limbs) bO ∧ r .x19 = M.getMem (X.at_ 0x1c0) ∧
    M.getMem (X.at_ 0x30) = M.getMem (X.at_ 0x1c8) ∧ M.getMem (X.at_ 0x28) = M.getMem (X.at_ 0x1d0) ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2 ∧
    r .x25 = M.getMem (X.at_ 0x138) ∧ r .x22 = X.tr ∧ r .x24 = 12#64

/-- **What the cuts after the slices keep** (892, 1094, 1174, 1096): `Tl`; the outputs' `Vec` (`0x50` capacity,
`0x30`, `0x28`) and word; `low` (`x18` capacity, `0x80` pointer, `x21` length, `bLow`); the inputs' slot (`x19`,
`0x88`, `x8`, `bIs`); the row at `0x1c0`; the slices (`x24`, `0x20`, `0x18`, `bSl`); the value's low limb at
`0x10`; the transcript at `t10`. -/
def In (X : Ctx) (V : Vals) (bs : List Hole) (δ : Nat) (t10 : Model.TState) (r : Reg → Word)
    (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow bIs bSl, Tl X V bS bL bF bC r M ∧
    bs = bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS ∧ Heap X bs δ M ∧ RunN X V t10 ∧ Tr X t10 M ∧
    EVecW M (M.getMem (X.at_ 0x50)) (M.getMem (X.at_ 0x30)) (M.getMem (X.at_ 0x28)) (X.inst ++ V.os.1) bO ∧
    M.getMem (X.at_ 0x40) = (Model.limbs V.w).1 ∧ M.getMem (X.at_ 0x38) = (Model.limbs V.w).2 ∧
    EVecW M (r .x18) (M.getMem (X.at_ 0x80)) (r .x21) V.low bLow ∧
    EVecW M (r .x19) (M.getMem (X.at_ 0x88)) (r .x8) V.is.1 bIs ∧ ES M (X.at_ 0x1c0) V.is.2.1 ∧
    EVecW M (r .x24) (M.getMem (X.at_ 0x20)) (M.getMem (X.at_ 0x18)) V.sl bSl ∧
    M.getMem (X.at_ 0x10) = (Model.limbs V.is.2.2).1

/-- The rest from the slices on, and no panic left. -/
def ContF (X : Ctx) (V : Vals) (t10 : Model.TState) : Prop :=
  Cont X (kFinish X.shape V.cl (V.outs X) V.low V.is V.sl) (fun _ ↦ False) t10

/-- **Label 892, `multilinear_eval(&claim.mu, &low)`** on a checked transcript: the arguments (the slot
`sp + 0x5c0`, `mu`, `low`), the call's address register (`hi`: part I gives the site's `L.s40.hi`, set at 891),
the value's high limb at `0x8`, and the slot apart from both (`f671125ee2`'s `MultilinearEvalEPre`: the slot is in
this frame, `mu` and `low` heap blocks). -/
def C892 (X : Ctx) (V : Vals) (t10 : Model.TState) (hi : Word) (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bs, In X V bs (vkS892 X.ls) t10 r M) ∧ t10.checked ∧ ContF X V t10 ∧ r .x1 = hi ∧
    M.getMem (X.at_ 0x8) = (Model.limbs V.is.2.2).2 ∧
    r .x10 = X.at_ 0x5c0 ∧ r .x11 = r .x9 ∧ r .x12 = r .x25 ∧ r .x25 = M.getMem (X.at_ 0x138) ∧
    r .x13 = M.getMem (X.at_ 0x80) ∧ r .x14 = r .x21 ∧
    Apart (X.at_ 0x5c0) GenF.Layouts.ResultE.byteSize (r .x11) (GenF.Layouts.E.byteSize * V.cl.mu.length) ∧
    Apart (X.at_ 0x5c0) GenF.Layouts.ResultE.byteSize (r .x13) (GenF.Layouts.E.byteSize * V.low.length)

/-- **Label 1094, the unchecked transcript** (the test at 884): the check is skipped. -/
def C1094 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bs, In X V bs (vkS892 X.ls) t10 r M) ∧ ¬ t10.checked ∧ ContF X V t10

/-- **Label 1174, `multilinear_eval` returned `Ok`**: `atLow` in `x25`, `x22`; `x26` the hole list. -/
def C1174 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bs, In X V bs (vkS1174 X.ls) t10 r M) ∧ t10.checked ∧ ContF X V t10 ∧
    M.getMem (X.at_ 0x8) = (Model.limbs V.is.2.2).2 ∧
    (∃ a, Model.multilinearEvalRust V.cl.mu V.low = some a ∧ LimbsIn (r .x25) (r .x22) a) ∧ r .x26 = holesA

/-- **Label 1096, the `Ok` join** (the check passed or skipped): the Model's `some` with the openings; `x25` the
result's pointer, `x26` the hole list. -/
def C1096 (X : Ctx) (V : Vals) (t10 : Model.TState) (r : Reg → Word) (M : MachineState) : Prop :=
  (∃ bs, In X V bs (vkS1174 X.ls) t10 r M) ∧
    (Model.verifyKeccakRust X.shape X.inst X.output).run X.t = some (V.opening X, t10) ∧
    ¬ vkFail X.shape X.inst X.output X.t ∧ r .x25 = X.res ∧ r .x26 = holesA

/-! ## The `Err` entries -/

/-- **Every `Err` entry**: the frame, the Model's `none` without a panic, the result's pointer at `0x60`, `x23`. -/
def EBase (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ MNone X ∧ M.getMem (X.at_ 0x60) = X.res ∧ r .x23 = allocA

/-- `lanes`' block (its `Vec` at `0xb8`). -/
def LanesB (X : Ctx) (M : MachineState) (bL : List Hole) : Prop := ∃ es, EVecAtH M (X.at_ 0xb8) es bL

/-- The first claim's blocks (at `0xd0`; its weights' pointer at `0x70`, its capacity 1,600: the drop frees
`0x6400` bytes from `0x70`). -/
def FirstB (X : Ctx) (M : MachineState) (bF : List Hole) : Prop :=
  (∃ c, KeccakClaimAtH M (X.at_ 0xd0) c bF) ∧ M.getMem (X.at_ 0x70) = M.getMem (X.at_ 0x108) ∧
    M.getMem (X.at_ 0x100) = 1600#64

/-- The current claim's blocks (at `0x128`), its `mu`'s capacity and pointer in `x26` (or `x20`) and `x9` (or
`x8`) as the entry says. -/
def CurB (X : Ctx) (M : MachineState) (bC : List Hole) : Prop := ∃ c, KeccakClaimAtH M (X.at_ 0x128) c bC

/-- **The blocks of the shared drops** (from 948): the current claim, the first, `lanes`, the segment's. -/
def Drops (X : Ctx) (M : MachineState) (bC bF bL bS : List Hole) : Prop :=
  CurB X M bC ∧ FirstB X M bF ∧ LanesB X M bL ∧ SegB X M bS

/-- **Label 627, the first layer's `Err`** (in `x10` the niche, `x9`, `x25`, not yet stored): left to free the
first claim, `lanes`, the segment's samples. -/
def E627 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF, EBase X r M ∧ Heap X (bF ++ bL ++ bS) (vkP X.ls) M ∧ FirstB X M bF ∧ LanesB X M bL ∧
    SegB X M bS ∧ r .x10 = errTag

/-- **Label 637, `committed`'s `next_scalar` ran out** (the error built here): left to free the weights (`0x70`),
`lanes` (its pointer in `x27`), the first point at `0xa0`, the segment's samples. -/
def E637 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bP bW, EBase X r M ∧ Heap X (bW ++ bL ++ bP ++ bS) (vkP X.ls) M ∧
    BufH (M.getMem (X.at_ 0x70)) 25600 bW ∧ LanesB X M bL ∧ r .x27 = M.getMem (X.at_ 0xc0) ∧
    (∃ es, EVecAtH M (X.at_ 0xa0) es bP) ∧ SegB X M bS

/-- **Label 670, a later layer's `Err`** (its words at `0x5c8`, `0x5d0`): left to free the current claim (its `mu`
in `x26`, `x8`), the first, `lanes`, the segment's. -/
def E670 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC, EBase X r M ∧ Heap X (bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ Drops X M bC bF bL bS ∧
    r .x26 = M.getMem (X.at_ 0x128) ∧ r .x8 = M.getMem (X.at_ 0x130)

/-- **Label 917, the outputs' `open` failed** (`x10` the niche): left to free the current claim (`mu` in `x26`,
`x9`), the first, `lanes`, the segment's. -/
def E917 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC, EBase X r M ∧ Heap X (bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ Drops X M bC bF bL bS ∧
    r .x10 = errTag ∧ r .x26 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130)

/-- **Label 925, the word's `next_scalar` ran out**: also the outputs' `open` slot (`x18` capacity, `x21`
pointer, `bOs`). -/
def E925 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bOs, EBase X r M ∧ Heap X (bOs ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
    Drops X M bC bF bL bS ∧ EB (r .x21) (r .x18) bOs ∧ r .x26 = M.getMem (X.at_ 0x128) ∧
    r .x9 = M.getMem (X.at_ 0x130)

/-- **Label 929, the outputs' error stored at `slot + x12`**: from 925 (`x12 = 16`, `slot + 8` written) or from the
failed check at 793, 795 (`x12 = 8`); the blocks as at 925. -/
def E929 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  E925 X r M ∧ (r .x12 = 8#64 ∨ r .x12 = 16#64)

/-- **The tail's blocks after the outputs**: the outputs' point (`0x30` pointer, capacity at `0x50` or in `x19`),
then `Drops`'s. -/
def OutB (X : Ctx) (M : MachineState) (cap : Word) (bO : List Hole) : Prop := EB (M.getMem (X.at_ 0x30)) cap bO

/-- **Label 902, the inputs' error** (`KeccakInputOpening` from the check at 1193, 1195, or `multilinear_eval`'s
forwarded at 898) **at `slot + x12`**: left to free the slices (`x24`, `0x20`), the inputs' slot (`x19`, `0x88`),
`low` (`x18`, `0x80`), the outputs' point, the current claim (`mu` in `x20`, `x9`), the first, `lanes`, the
segment's; `x25` the result's pointer, `x26` the hole list. -/
def E902 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow bIs bSl, EBase X r M ∧
    Heap X (bSl ++ bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ Drops X M bC bF bL bS ∧
    EB (M.getMem (X.at_ 0x20)) (r .x24) bSl ∧ EB (M.getMem (X.at_ 0x88)) (r .x19) bIs ∧
    EB (M.getMem (X.at_ 0x80)) (r .x18) bLow ∧ OutB X M (M.getMem (X.at_ 0x50)) bO ∧
    r .x20 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130) ∧ r .x25 = X.res ∧
    (r .x12 = 8#64 ∨ r .x12 = 16#64) ∧ r .x26 = holesA

/-- **Label 1034, the pack's `sumcheck` failed** (`x26` the niche): left to free the outputs' point (capacity in
`x19`), then `Drops`'s (`mu` in `x20`, `x9`). -/
def E1034 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO, EBase X r M ∧ Heap X (bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ Drops X M bC bF bL bS ∧
    OutB X M (r .x19) bO ∧ r .x26 = errTag ∧ r .x20 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130)

/-- **Label 1042, the inputs' `open` failed**: left to free `low` (`x18`, `0x80`), the outputs' point (capacity at
`0x50`), then `Drops`'s. -/
def E1042 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow, EBase X r M ∧ Heap X (bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
    Drops X M bC bF bL bS ∧ EB (M.getMem (X.at_ 0x80)) (r .x18) bLow ∧ OutB X M (M.getMem (X.at_ 0x50)) bO ∧
    r .x20 = M.getMem (X.at_ 0x128) ∧ r .x9 = M.getMem (X.at_ 0x130)

/-- **Label 1051, `next_scalars(64)` failed** (`x10` the niche): left to free the inputs' slot (`x19`, `0x88`),
`low`, the outputs' point, then `Drops`'s. -/
def E1051 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC bO bLow bIs, EBase X r M ∧ Heap X (bIs ++ bLow ++ bO ++ bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
    Drops X M bC bF bL bS ∧ EB (M.getMem (X.at_ 0x88)) (r .x19) bIs ∧ EB (M.getMem (X.at_ 0x80)) (r .x18) bLow ∧
    OutB X M (M.getMem (X.at_ 0x50)) bO ∧ r .x10 = errTag ∧ r .x20 = M.getMem (X.at_ 0x128) ∧
    r .x9 = M.getMem (X.at_ 0x130)

/-- **The shared drops' entries**: the `Err` stored (the niche in the slot's first word), `x8 = sbits`, `x21 = 16
sbits`. -/
def EDone (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  EBase X r M ∧ M.getMem X.res = errTag ∧ r .x8 = 1#64 ∧ r .x21 = 16#64

/-- **Label 948, the current claim's `mu` to free** (`x26 ≠ 0` its capacity, `x9` its pointer), then its point and
weights, the first, `lanes`, the segment's. -/
def E948 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bC, EDone X r M ∧ Heap X (bC ++ bF ++ bL ++ bS) (vkP X.ls) M ∧ Drops X M bC bF bL bS ∧
    r .x26 = M.getMem (X.at_ 0x128) ∧ r .x26 ≠ 0#64 ∧ r .x9 = M.getMem (X.at_ 0x130)

/-- **Label 957, `mu` freed**: left the current claim's point and weights (`0x140`, `0x158`), the first, `lanes`, the
segment's. -/
def E957 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS bL bF bp bw, EDone X r M ∧ Heap X (bp ++ bw ++ bF ++ bL ++ bS) (vkP X.ls) M ∧
    (∃ es, EVecAtH M (X.at_ 0x140) es bp) ∧ (∃ es, EVecAtH M (X.at_ 0x158) es bw) ∧ FirstB X M bF ∧
    LanesB X M bL ∧ SegB X M bS

/-- **Label 1015, one buffer to free** (`x11` its pointer, `x13 ≠ 0` its capacity: `lanes` from 1014, the first
point from 669), then the segment's; `x9` the hole list. -/
def E1015 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS b, EDone X r M ∧ Heap X (b ++ bS) (vkP X.ls) M ∧ EB (r .x11) (r .x13) b ∧ r .x13 ≠ 0#64 ∧ SegB X M bS ∧
    r .x9 = holesA

/-- **Label 1023, the segment's samples left** (`x9` the hole list). -/
def E1023 (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  ∃ bS, EDone X r M ∧ Heap X bS (vkP X.ls) M ∧ SegB X M bS ∧ r .x9 = holesA

end Rv64mc.ProofF.Keccak.VerifyKeccak
